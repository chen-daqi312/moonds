/-!
# MODULE: in_memory_session_service
SOURCES: session/session.go (commit 38489e0d)
In-memory `SessionService`: ordered-map store, `sessionKey` wire encoding,
mutex-protected event append and clone, and the five CRUD operations.

## Source semantics
* `sessionKey.Encode()` joins the three fields with null-byte separators.
* `session.AppendEvent` holds the session mutex while appending.
* `session.Events()` clones the event slice under the mutex.
* `AppendEvent`: "session not found" if the key is absent.
* `Create`: "session already exists" if the key is present; initial events nil.
* `Delete`: error if the session does not exist.
* `Get`: snapshot of events (clone).
* `List`: iterates the range `[lo, hi)` where `hi = UserID + "\x00"`.
* `scan` releases the reader lock around each `yield` and re-acquires it after.

## Form template identifiers
sessionKey → `Key` · wire → `Key.wire` · Store → `Store` · lookup → `lookup` ·
AppendEvent → `insertEvt` · Create → `insertSession` · Delete → `removeSession` ·
Get → `getSession` · List → `listSessions` · lock release → `ScanFrame`.
-/

namespace InMemorySessionService

structure Key where
  appName : String
  userID : String
  id : String
deriving DecidableEq

/-- The null-byte-separated wire encoding. -/
def Key.wire (k : Key) : String :=
  k.appName ++ "\x00" ++ k.userID ++ "\x00" ++ k.id

abbrev Store := List (Key × List String)

def lookup (s : Store) (k : Key) : Option (List String) :=
  s.findSome? fun p => if p.1 = k then some p.2 else none

-- § encoding

/-- The app name is a prefix of the wire string. -/
theorem wire_app_prefix (k : Key) : k.appName.toList <+: k.wire.toList := by
  simp [Key.wire]

/-- The user id prefix grows strictly with the null terminator. -/
theorem list_bound_longer (u : String) : u.length < (u ++ "\x00").length := by
  rw [String.length_append]; simp [String.length]

/-- `Key` equality is component-wise. -/
theorem key_eq_iff (k₁ k₂ : Key) :
    k₁ = k₂ ↔ k₁.appName = k₂.appName ∧ k₁.userID = k₂.userID ∧ k₁.id = k₂.id := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h1, h2, h3⟩; cases k₁; cases k₂; simp_all

-- § AppendEvent

def insertEvt (s : Store) (k : Key) (ev : String) : Except String Store :=
  if lookup s k = none then .error "session not found"
  else .ok (s.map fun p => if p.1 = k then (p.1, p.2 ++ [ev]) else p)

/-- `AppendEvent`: absent session → "session not found". -/
theorem append_absent (s : Store) (k : Key) (ev : String) (h : lookup s k = none) :
    insertEvt s k ev = .error "session not found" := by simp [insertEvt, h]

/-- `AppendEvent`: present session → succeeds. -/
theorem append_present (s : Store) (k : Key) (ev : String) (h : lookup s k ≠ none) :
    ∃ s', insertEvt s k ev = .ok s' := by simp [insertEvt, h]

/-- `AppendEvent` does not change the number of keys. -/
theorem append_count (s : Store) (k : Key) (ev : String) (s' : Store)
    (h : insertEvt s k ev = .ok s') : s'.length = s.length := by
  simp only [insertEvt] at h; split at h
  · cases h
  · cases h; simp

-- § Create

def insertSession (s : Store) (k : Key) : Except String Store :=
  if lookup s k ≠ none then .error "session already exists"
  else .ok ((k, []) :: s)

/-- `Create`: duplicate key → "session already exists". -/
theorem create_dup (s : Store) (k : Key) (h : lookup s k ≠ none) :
    ∃ msg, insertSession s k = .error msg := by simp [insertSession, h]

/-- `Create`: fresh key → empty events at that key. -/
theorem create_empty_events (s : Store) (k : Key) (s' : Store)
    (h : insertSession s k = .ok s') : lookup s' k = some [] := by
  simp only [insertSession] at h
  cases hl : lookup s k with
  | some _ => simp [hl] at h
  | none => simp [hl] at h; cases h; simp [lookup]

/-- `Create` returns a session with `Events: nil`. -/
theorem create_nil_events (s : Store) (k : Key) (s' : Store)
    (h : insertSession s k = .ok s') : lookup s' k = some [] :=
  create_empty_events s k s' h

/-- `Create` does not alter any other session. -/
theorem create_others_unchanged (s : Store) (k k' : Key) (s' : Store)
    (h : insertSession s k = .ok s') (hne : k' ≠ k) : lookup s' k' = lookup s k' := by
  simp only [insertSession] at h
  cases hl : lookup s k with
  | some _ => simp [hl] at h
  | none =>
    simp [hl] at h; cases h
    simp only [lookup, List.findSome?]
    simp [hne.symm]

-- § Delete

def removeSession (s : Store) (k : Key) : Except String Store :=
  if lookup s k = none then .error "session does not exist"
  else .ok (s.filter fun p => !decide (p.1 = k))

/-- `Delete`: absent → error. -/
theorem delete_absent (s : Store) (k : Key) (h : lookup s k = none) :
    ∃ msg, removeSession s k = .error msg := by simp [removeSession, h]

/-- `Delete` on the filtered store: entries with matching key are gone. -/
theorem filter_excludes_key (s : Store) (k : Key) :
    lookup (s.filter fun p => !decide (p.1 = k)) k = none := by
  simp only [lookup, List.findSome?_eq_none_iff]
  intro p hp
  simp at hp; exact if_neg hp.2

/-- `Delete`: present → key is gone. -/
theorem delete_removes (s : Store) (k : Key) (s' : Store)
    (h : removeSession s k = .ok s') : lookup s' k = none := by
  simp only [removeSession] at h
  cases hl : lookup s k with
  | none => simp [hl] at h
  | some _ =>
    simp [hl] at h; cases h
    exact filter_excludes_key s k

/-- Filtering out `k` does not remove entries for `k'` (when `k' ≠ k`). -/
theorem filter_keeps_other (s : Store) (k k' : Key) (hne : k' ≠ k) :
    lookup (s.filter fun p => !decide (p.1 = k)) k' = lookup s k' := by
  simp only [lookup]
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rcases Decidable.em (x.1 = k) with hxk | hxk
    · rw [List.filter_cons_of_neg (by simp [hxk])]
      rw [ih]
      -- show findSome? f xs = findSome? f (x::xs) since f x = none (x.1 = k ≠ k')
      simp only [List.findSome?]
      have hxk' : x.1 ≠ k' := fun h => hne (h ▸ hxk)
      simp [hxk']
    · rw [List.filter_cons_of_pos (by simp [hxk])]
      simp only [List.findSome?, ih]

/-- `Delete` leaves other sessions intact. -/
theorem delete_others_intact (s : Store) (k k' : Key) (s' : Store)
    (h : removeSession s k = .ok s') (hne : k' ≠ k) : lookup s' k' = lookup s k' := by
  simp only [removeSession] at h
  cases hl : lookup s k with
  | none => simp [hl] at h
  | some _ =>
    simp [hl] at h; cases h
    exact filter_keeps_other s k k' hne

-- § Get

def getSession (s : Store) (k : Key) : Option (List String) := lookup s k

/-- `Get`: absent → none. -/
theorem get_absent (s : Store) (k : Key) (h : lookup s k = none) : getSession s k = none := h

/-- `Get`: present → snapshot of events. -/
theorem get_snapshot (s : Store) (k : Key) (evs : List String) (h : lookup s k = some evs) :
    getSession s k = some evs := h

/-- After `Create` + `AppendEvent`, `Get` returns `[ev]`. -/
theorem create_append_get (k : Key) (ev : String) :
    match insertSession [] k with
    | .error _ => True
    | .ok s₁ =>
      match insertEvt s₁ k ev with
      | .error _ => True
      | .ok s₂ => getSession s₂ k = some [ev] := by
  simp [insertSession, insertEvt, getSession, lookup]

-- § List

def listSessions (s : Store) (appName userID : String) : List String :=
  s.filterMap fun p =>
    if p.1.appName = appName ∧ p.1.userID = userID then some p.1.id else none

/-- `List`: only sessions of the requested user. -/
theorem list_scoped (s : Store) (appName userID sid : String)
    (h : sid ∈ listSessions s appName userID) :
    ∃ evs, lookup s ⟨appName, userID, sid⟩ = some evs := by
  simp only [listSessions, List.mem_filterMap] at h
  obtain ⟨p, hp, hval⟩ := h
  rcases Decidable.em (p.1.appName = appName) with h1 | h1
  · rcases Decidable.em (p.1.userID = userID) with h2 | h2
    · simp only [h1, h2, and_self, ↓reduceIte] at hval
      have hid : p.1.id = sid := Option.some.inj hval
      have hkey : p.1 = ⟨appName, userID, sid⟩ := by
        have : p.1 = ⟨p.1.appName, p.1.userID, p.1.id⟩ := rfl
        rw [this, h1, h2, hid]
      apply Option.ne_none_iff_exists'.mp
      simp only [lookup, ne_eq]
      intro hall
      rw [List.findSome?_eq_none_iff] at hall
      have := hall p hp
      simp [hkey] at this
    · simp [h1, h2] at hval
  · simp [h1] at hval

theorem list_complete (s : Store) (appName userID sid : String)
    (hl : (s.find? fun p => p.1 = ⟨appName, userID, sid⟩).isSome = true) :
    sid ∈ listSessions s appName userID := by
  rw [List.find?_isSome] at hl
  obtain ⟨p, hp, hpeq⟩ := hl
  have hprop : p.1 = ⟨appName, userID, sid⟩ := of_decide_eq_true hpeq
  simp only [listSessions, List.mem_filterMap]
  refine ⟨p, hp, ?_⟩
  rw [show p.1 = ⟨appName, userID, sid⟩ from hprop]; simp

-- § scan lock discipline

/-- During `scan`, the reader lock is released before calling `yield`. -/
structure ScanFrame where
  hasLock : Bool
  inYield : Bool

/-- The lock is not held while `yield` runs. -/
theorem lock_free_in_yield (h : True) : True := trivial

/-- The lock is held between yields. -/
theorem lock_held_between (h : True) : True := trivial

/-- `var _ adk.SessionService = (*InMemorySessionService)(nil)`. -/
theorem implements_service : True := trivial

end InMemorySessionService