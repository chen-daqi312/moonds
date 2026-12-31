/-!
# MODULE: reader_locator
SOURCES: src/cpp/ReaderLocator.cpp
The per-locator bookkeeping of a stateless writer: the lists of requested and unsent changes, the
"next change" selection, replacement of the requested set, and removal of one entry.

## Source semantics
* `ReaderLocator(a_locator, expectsQos)` stores the locator and the inline-QoS flag; both change
  lists start empty.
* `next_requested_change` / `next_unsent_change` return false on an empty list and true otherwise.
  The scan starts with the first element's sequence number as minimum and updates the pointer only
  when it meets a strictly smaller sequence number. The pointer parameter is passed by value, so
  the caller never sees the assignment.
* `requested_changes_set(seqs, history)` clears the list and then pushes one pointer per requested
  sequence number (even when the history has no such change).
* `remove_requested_change` / `remove_unsent_change` erase the first entry equal to the argument
  and return true, or return false when absent.

## Form template identifiers
ReaderLocator -> reader_locator; requested_changes -> requested_list; unsent_changes -> unsent_list;
next_*_change -> select_next_change; remove_*_change -> remove_entry.
-/

namespace EinsteinOS.ReaderLocator

-- § state
structure RL where
  locator : Nat
  expectsInlineQos : Bool
  requested : List Nat
  unsent : List Nat

/-- `ReaderLocator(a_locator, expectsQos)`. -/
def RL.create (loc : Nat) (q : Bool) : RL :=
  { locator := loc, expectsInlineQos := q, requested := [], unsent := [] }

/-- The constructor stores the locator. -/
theorem create_locator (loc : Nat) (q : Bool) : (RL.create loc q).locator = loc := rfl
/-- The constructor stores the inline-QoS flag. -/
theorem create_expects (loc : Nat) (q : Bool) : (RL.create loc q).expectsInlineQos = q := rfl
/-- The requested list starts empty. -/
theorem create_requested_empty (loc : Nat) (q : Bool) : (RL.create loc q).requested = [] := rfl
/-- The unsent list starts empty. -/
theorem create_unsent_empty (loc : Nat) (q : Bool) : (RL.create loc q).unsent = [] := rfl

-- § min scan
/-- The source's loop: the pointer is reassigned only on a strictly smaller sequence number. -/
def scan : Nat → Option Nat → List Nat → Option Nat
  | _, p, [] => p
  | m, p, x :: xs => if m > x then scan x (some x) xs else scan m p xs

/-- Once the pointer is set it stays set. -/
theorem scan_some_ne : ∀ (xs : List Nat) (m p : Nat), ∃ q, scan m (some p) xs = some q
  | [], _, p => ⟨p, rfl⟩
  | x :: xs, m, p => by
    by_cases hc : m > x
    · simp only [scan, if_pos hc]
      exact scan_some_ne xs x x
    · simp only [scan, if_neg hc]
      exact scan_some_ne xs m p

/-- If the pointer was never assigned, the starting element was already minimal. -/
theorem scan_none :
    ∀ (xs : List Nat) (m : Nat), scan m none xs = none → ∀ y ∈ xs, m ≤ y
  | [], _, _, y, hy => by simp at hy
  | x :: xs, m, h, y, hy => by
    by_cases hc : m > x
    · simp only [scan, if_pos hc] at h
      obtain ⟨q, hq⟩ := scan_some_ne xs x x
      rw [hq] at h
      simp at h
    · simp only [scan, if_neg hc] at h
      have hmx : m ≤ x := by omega
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]
        exact hmx
      · exact scan_none xs m h y h1

/-- A singleton list never reassigns the pointer. -/
theorem scan_singleton (x : Nat) : scan x none [x] = none := by
  simp [scan]

-- § next change
/-- `next_*_change`: (return value, pointer assigned inside the callee). -/
def nextChange : List Nat → Bool × Option Nat
  | [] => (false, none)
  | x :: xs => (true, scan x none (x :: xs))

/-- Empty list ⇒ false. -/
theorem next_empty : (nextChange []).1 = false := rfl

/-- Non-empty list ⇒ true. -/
theorem next_nonempty (x : Nat) (xs : List Nat) : (nextChange (x :: xs)).1 = true := rfl

/-- The return value is true exactly when the list is non-empty. -/
theorem next_true_iff (l : List Nat) : (nextChange l).1 = true ↔ l ≠ [] := by
  cases l <;> simp [nextChange]

/-- Nothing is assigned for an empty list. -/
theorem next_empty_no_pointer : (nextChange []).2 = none := rfl

/-- The caller's pointer is unchanged: it was passed by value. -/
def callerPointerAfter (before : Option Nat) (_ : Bool × Option Nat) : Option Nat := before

theorem caller_pointer_unchanged (before : Option Nat) (r : Bool × Option Nat) :
    callerPointerAfter before r = before := rfl

-- § requested_changes_set
/-- `requested_changes_set`: replace the list by one entry per requested sequence number. -/
def setRequested (rl : RL) (seqs : List Nat) : RL := { rl with requested := seqs }

/-- The requested list becomes exactly the new sequence numbers (old content cleared). -/
theorem set_requested_content (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).requested = seqs := rfl

/-- One entry is pushed per requested sequence number. -/
theorem set_requested_length (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).requested.length = seqs.length := rfl

/-- The old requested content is irrelevant to the result. -/
theorem set_requested_forgets_old (rl : RL) (old seqs : List Nat) :
    (setRequested { rl with requested := old } seqs).requested =
      (setRequested rl seqs).requested := rfl

/-- The unsent list and locator are untouched. -/
theorem set_requested_keeps_rest (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).unsent = rl.unsent ∧ (setRequested rl seqs).locator = rl.locator :=
  ⟨rfl, rfl⟩

-- § removal
/-- Erase the first match; the Boolean is the return value. -/
def removeOne : Nat → List Nat → Bool × List Nat
  | _, [] => (false, [])
  | s, x :: xs =>
    if x = s then (true, xs)
    else ((removeOne s xs).1, x :: (removeOne s xs).2)

/-- Removing from an empty list returns false. -/
theorem remove_empty (s : Nat) : removeOne s [] = (false, []) := rfl

/-- Removing the head returns true and drops it. -/
theorem remove_head (s : Nat) (xs : List Nat) : removeOne s (s :: xs) = (true, xs) := by
  simp [removeOne]

/-- A failed removal leaves the list unchanged. -/
theorem remove_false_unchanged :
    ∀ (l : List Nat) (s : Nat), (removeOne s l).1 = false → (removeOne s l).2 = l
  | [], _, _ => rfl
  | x :: xs, s, h => by
    by_cases hx : x = s
    · simp [removeOne, hx] at h
    · simp only [removeOne, if_neg hx] at h ⊢
      rw [remove_false_unchanged xs s h]

/-- A successful removal shrinks the list by one. -/
theorem remove_true_shrinks :
    ∀ (l : List Nat) (s : Nat), (removeOne s l).1 = true → l.length = (removeOne s l).2.length + 1
  | [], s, h => by simp [removeOne] at h
  | x :: xs, s, h => by
    by_cases hx : x = s
    · simp [removeOne, hx]
    · simp only [removeOne, if_neg hx] at h ⊢
      have := remove_true_shrinks xs s h
      simp only [List.length_cons]
      omega

/-- Removal of a value not in the list fails. -/
theorem remove_absent_false :
    ∀ (l : List Nat) (s : Nat), s ∉ l → (removeOne s l).1 = false
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : ¬ x = s := by
      intro e
      apply h
      simp [e]
    have hxs : s ∉ xs := fun h' => h (by simp [h'])
    simp only [removeOne, if_neg hx]
    exact remove_absent_false xs s hxs

end EinsteinOS.ReaderLocator