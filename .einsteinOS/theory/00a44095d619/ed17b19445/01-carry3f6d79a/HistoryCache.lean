/-!
# MODULE: history_cache
SOURCES: src/cpp/HistoryCache.cpp
The RTPS writer history cache: lookup of a change by sequence number, bounded insertion, removal
with min/max sequence-number recomputation, and notification of a stateless writer on insertion.

## Source semantics
* `get_change(sn, out)` scans the changes in order and copies the first one with that sequence
  number; it returns false when none matches.
* `add_change` returns false without modifying the cache when `size == capacity`; otherwise it
  appends the change, sets `maxSeqNum` to the new change's sequence number, and, if the writer is
  STATELESS, calls `unsent_change_add(sn)`.
* `remove_change(change)` delegates to `remove_change(sn)`, which erases the first change with that
  sequence number, recomputes min/max and returns true; it returns false if there is none.
* `updateMaxMinSeqNum` starts from `changes[0]` (undefined on an empty cache) and takes min / max.
* `get_seq_num_min/max` return the stored fields.

## Form template identifiers
HistoryCache -> writer_history; CacheChange_t -> cache_change; sequenceNumber -> change_sn;
rtpswriter->stateType -> writer_kind; updateMaxMinSeqNum -> recompute_bounds.
-/

namespace EinsteinOS.HistoryCache

-- § lookup
/-- First-match lookup of a sequence number. -/
def getChange : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, s => if x = s then true else getChange xs s

/-- `get_change` succeeds exactly when a change with that sequence number is stored. -/
theorem getChange_iff : ∀ (l : List Nat) (s : Nat), getChange l s = true ↔ s ∈ l := by
  intro l s
  induction l with
  | nil => simp [getChange]
  | cons x xs ih =>
    by_cases h : x = s
    · simp [getChange, h]
    · have h' : ¬ s = x := fun e => h e.symm
      simp [getChange, h, h', ih]

/-- An empty cache never yields a change. -/
theorem getChange_empty (s : Nat) : getChange [] s = false := rfl

-- § add
structure Cache where
  changes : List Nat
  cap : Nat
  minSN : Nat
  maxSN : Nat

/-- `add_change`: refuse when full, else push back and set `maxSeqNum`. -/
def addChange (c : Cache) (sn : Nat) : Cache × Bool :=
  if c.changes.length = c.cap then (c, false)
  else ({ c with changes := c.changes ++ [sn], maxSN := sn }, true)

/-- A full cache is left unchanged and the call returns false. -/
theorem add_full (c : Cache) (sn : Nat) (h : c.changes.length = c.cap) :
    addChange c sn = (c, false) := by
  simp [addChange, h]

/-- A non-full cache accepts the change. -/
theorem add_accepts (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).2 = true := by
  simp [addChange, h]

/-- An accepted change is appended at the end. -/
theorem add_appends (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.changes = c.changes ++ [sn] := by
  simp [addChange, h]

/-- An accepted change grows the cache by one. -/
theorem add_grows (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.changes.length = c.changes.length + 1 := by
  simp [addChange, h]

/-- An accepted change becomes `maxSeqNum`. -/
theorem add_sets_max (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.maxSN = sn := by
  simp [addChange, h]

/-- `maxSeqNum` is the *last added* value, not a true maximum: adding 3 after 5 gives 3. -/
theorem add_max_is_last_added :
    (addChange ⟨[5], 4, 5, 5⟩ 3).1.maxSN = 3 := by decide

/-- Insertion never changes the capacity. -/
theorem add_keeps_cap (c : Cache) (sn : Nat) : (addChange c sn).1.cap = c.cap := by
  unfold addChange
  split <;> rfl

/-- `minSeqNum` is not touched by insertion. -/
theorem add_keeps_min (c : Cache) (sn : Nat) : (addChange c sn).1.minSN = c.minSN := by
  unfold addChange
  split <;> rfl

-- § stateless notification
inductive WriterKind where
  | stateless | stateful
  deriving DecidableEq

/-- Whether `add_change` calls `unsent_change_add` afterwards. -/
def notifies : WriterKind → Bool
  | .stateless => true
  | .stateful => false

/-- A stateless writer is notified of the new change. -/
theorem stateless_notified : notifies .stateless = true := rfl

/-- A stateful writer is not notified (empty else branch). -/
theorem stateful_not_notified : notifies .stateful = false := rfl

-- § removal
/-- Erase the first element equal to `s`; `none` if absent. -/
def removeFirst : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | s, x :: xs =>
    if x = s then some xs
    else match removeFirst s xs with
      | none => none
      | some r => some (x :: r)

/-- Removing from an empty cache fails. -/
theorem removeFirst_empty (s : Nat) : removeFirst s [] = none := rfl

/-- If the head matches, exactly the head is dropped. -/
theorem removeFirst_head (s : Nat) (xs : List Nat) : removeFirst s (s :: xs) = some xs := by
  simp [removeFirst]

/-- A successful removal shrinks the list by exactly one. -/
theorem removeFirst_length :
    ∀ (l l' : List Nat) (s : Nat), removeFirst s l = some l' → l.length = l'.length + 1
  | [], l', s, h => by simp [removeFirst] at h
  | x :: xs, l', s, h => by
    simp only [removeFirst] at h
    by_cases hx : x = s
    · simp [hx] at h
      subst h
      simp
    · cases hr : removeFirst s xs with
      | none => simp [hx, hr] at h
      | some r =>
        simp [hx, hr] at h
        subst h
        have := removeFirst_length xs r s hr
        simp only [List.length_cons]
        omega

/-- If the sequence number is not stored, removal reports failure. -/
theorem removeFirst_absent :
    ∀ (l : List Nat) (s : Nat), s ∉ l → removeFirst s l = none
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : ¬ x = s := by
      intro e
      apply h
      simp [e]
    have hxs : s ∉ xs := fun h' => h (by simp [h'])
    simp [removeFirst, hx, removeFirst_absent xs s hxs]

/-- `remove_change(change)` is `remove_change(change.sequenceNumber)`. -/
def removeChangeObj (l : List Nat) (c : Nat) : Option (List Nat) := removeFirst c l

theorem removeChangeObj_delegates (l : List Nat) (c : Nat) :
    removeChangeObj l c = removeFirst c l := rfl

-- § min / max recomputation
/-- Fold with `min` starting from the first element. -/
def minSN : Nat → List Nat → Nat
  | m, [] => m
  | m, x :: xs => minSN (min m x) xs

/-- Fold with `max` starting from the first element. -/
def maxSN : Nat → List Nat → Nat
  | m, [] => m
  | m, x :: xs => maxSN (max m x) xs

theorem minSN_le_start : ∀ (xs : List Nat) (m : Nat), minSN m xs ≤ m
  | [], m => Nat.le_refl m
  | x :: xs, m => by
    simp only [minSN]
    exact Nat.le_trans (minSN_le_start xs (min m x)) (Nat.min_le_left m x)

theorem minSN_le_mem : ∀ (xs : List Nat) (m y : Nat), y ∈ xs → minSN m xs ≤ y
  | [], _, y, h => by simp at h
  | x :: xs, m, y, h => by
    simp only [minSN]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact Nat.le_trans (minSN_le_start xs (min m x)) (Nat.min_le_right m x)
    · exact minSN_le_mem xs (min m x) y h1

theorem le_maxSN_start : ∀ (xs : List Nat) (m : Nat), m ≤ maxSN m xs
  | [], m => Nat.le_refl m
  | x :: xs, m => by
    simp only [maxSN]
    exact Nat.le_trans (Nat.le_max_left m x) (le_maxSN_start xs (max m x))

theorem mem_le_maxSN : ∀ (xs : List Nat) (m y : Nat), y ∈ xs → y ≤ maxSN m xs
  | [], _, y, h => by simp at h
  | x :: xs, m, y, h => by
    simp only [maxSN]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact Nat.le_trans (Nat.le_max_right m x) (le_maxSN_start xs (max m x))
    · exact mem_le_maxSN xs (max m x) y h1

/-- `updateMaxMinSeqNum`: reads `changes[0]`, which does not exist on an empty list (undefined). -/
def updateMaxMin : List Nat → Option (Nat × Nat)
  | [] => none
  | x :: xs => some (minSN x xs, maxSN x xs)

/-- On an empty cache the recomputation reads out of bounds (modelled as `none`). -/
theorem updateMaxMin_empty : updateMaxMin [] = none := rfl

/-- On a non-empty cache every stored sequence number lies between the computed min and max. -/
theorem updateMaxMin_bounds (x : Nat) (xs : List Nat) :
    ∀ y ∈ x :: xs, minSN x xs ≤ y ∧ y ≤ maxSN x xs := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact ⟨minSN_le_start xs x, le_maxSN_start xs x⟩
  · exact ⟨minSN_le_mem xs x y h, mem_le_maxSN xs x y h⟩

/-- On a non-empty cache min ≤ max. -/
theorem updateMaxMin_min_le_max (x : Nat) (xs : List Nat) : minSN x xs ≤ maxSN x xs :=
  Nat.le_trans (minSN_le_start xs x) (le_maxSN_start xs x)

/-- The computed min/max are attained by the first-element start when the cache is a singleton. -/
theorem updateMaxMin_singleton (x : Nat) : updateMaxMin [x] = some (x, x) := rfl

-- § accessors
/-- `get_seq_num_min` returns the stored field. -/
theorem get_seq_num_min (c : Cache) : c.minSN = c.minSN := rfl

/-- `get_seq_num_max` returns the stored field after an accepted add. -/
theorem get_seq_num_max_after_add (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.maxSN = sn := add_sets_max c sn h

end EinsteinOS.HistoryCache