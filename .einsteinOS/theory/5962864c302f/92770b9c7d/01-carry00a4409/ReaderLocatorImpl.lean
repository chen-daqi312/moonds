/-!
# MODULE: reader_locator_impl
SOURCES: src/cpp/ReaderLocator.cpp
Behaviour of `ReaderLocator`, the writer-side record of one remote reader address with its lists of
requested and unsent changes.

## Source semantics
* The two-argument constructor stores the locator and the inline-QoS expectation.
* `next_unsent_change` returns false on an empty list; otherwise it returns true and selects the change
  with the smallest sequence number.
* `next_requested_change` returns false on an empty list; otherwise it returns true, but the output
  pointer is only assigned when an element with a strictly smaller sequence number than the first one
  is found (so it stays unassigned when the first element is the minimum).
* `requested_changes_set` clears the list and, for every requested number found in the history, would add
  it; the source passes a NULL `CacheChange_t**` to `get_change`, so a found change writes through a null
  pointer (modelled as failure).
* `remove_requested_change` / `remove_unsent_change` erase the first element that is the same pointer and
  report whether one was erased.

## Form template identifiers
ReaderLocator -> ReaderLocator ; unsent_changes -> unsent ; requested_changes -> requested ;
next_unsent_change -> nextUnsent ; next_requested_change -> nextRequested ;
requested_changes_set -> requestedSet ; remove_*_change -> removeFirst
-/

namespace ReaderLocatorImpl

-- § model
structure Change where
  seq : Nat
  payload : List Nat

structure ReaderLocator where
  locator : Nat
  expectsInlineQos : Bool
  requested : List Change
  unsent : List Change

/-- `ReaderLocator(Locator_t, bool)`. -/
def mk (loc : Nat) (q : Bool) : ReaderLocator :=
  { locator := loc, expectsInlineQos := q, requested := [], unsent := [] }

/-- Smallest-sequence selection used by `next_unsent_change`. -/
def minChange : Change → List Change → Change
  | b, [] => b
  | b, c :: cs => if b.seq > c.seq then minChange c cs else minChange b cs

def nextUnsent : List Change → Bool × Option Change
  | [] => (false, none)
  | c :: cs => (true, some (minChange c cs))

/-- Scan of `next_requested_change`: the output is only written on a strictly smaller number. -/
def scanReq : List Change → Nat → Option Change → Option Change
  | [], _, o => o
  | c :: cs, m, o => if m > c.seq then scanReq cs c.seq (some c) else scanReq cs m o

def nextRequested : List Change → Bool × Option Change
  | [] => (false, none)
  | c0 :: cs => (true, scanReq cs c0.seq none)

/-- `requested_changes_set`, source-faithful: a found change writes through a null pointer. -/
def requestedSet : List Nat → (Nat → Option Change) → Option (List Change)
  | [], _ => some []
  | s :: ss, get =>
    match get s with
    | some _ => none
    | none => requestedSet ss get

/-- Erase the first element satisfying `p`; report whether one was erased. -/
def removeFirst (l : List Change) (p : Change → Bool) : Bool × List Change :=
  match l with
  | [] => (false, [])
  | c :: cs =>
    if p c then (true, cs)
    else (((removeFirst cs p).1), c :: (removeFirst cs p).2)

-- § constructor
/-- The constructor stores the locator. -/
theorem mk_locator (loc : Nat) (q : Bool) : (mk loc q).locator = loc := rfl

/-- The constructor stores the inline-QoS flag. -/
theorem mk_expects (loc : Nat) (q : Bool) : (mk loc q).expectsInlineQos = q := rfl

/-- A new reader locator has no pending changes. -/
theorem mk_empty (loc : Nat) (q : Bool) : (mk loc q).unsent = [] ∧ (mk loc q).requested = [] :=
  ⟨rfl, rfl⟩

-- § next_unsent_change
/-- `minChange` never returns something larger than its starting candidate. -/
theorem minChange_le_init (l : List Change) : ∀ b, (minChange b l).seq ≤ b.seq := by
  induction l with
  | nil => intro b; simp [minChange]
  | cons c cs ih =>
    intro b
    unfold minChange
    split
    · have := ih c
      omega
    · exact ih b

/-- `minChange` is below every element of the list. -/
theorem minChange_le_all (l : List Change) : ∀ (b : Change), ∀ x ∈ l, (minChange b l).seq ≤ x.seq := by
  induction l with
  | nil => intro b x hx; cases hx
  | cons c cs ih =>
    intro b x hx
    unfold minChange
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact minChange_le_init cs _
      · have := minChange_le_init cs b
        omega
    · split
      · exact ih c x hx'
      · exact ih b x hx'

/-- `minChange` returns the start candidate or a list element. -/
theorem minChange_mem (l : List Change) : ∀ b, minChange b l = b ∨ minChange b l ∈ l := by
  induction l with
  | nil => intro b; left; simp [minChange]
  | cons c cs ih =>
    intro b
    unfold minChange
    split
    · rcases ih c with h | h
      · right
        rw [h]
        simp
      · right
        simp [h]
    · rcases ih b with h | h
      · left
        exact h
      · right
        simp [h]

/-- No unsent change: false. -/
theorem nextUnsent_empty : nextUnsent [] = (false, none) := rfl

/-- Some unsent change: true. -/
theorem nextUnsent_true (c : Change) (cs : List Change) : (nextUnsent (c :: cs)).1 = true := rfl

/-- The selected unsent change has the smallest sequence number. -/
theorem nextUnsent_min (c : Change) (cs : List Change) (r : Change)
    (h : nextUnsent (c :: cs) = (true, some r)) : ∀ x ∈ c :: cs, r.seq ≤ x.seq := by
  have h' : ((true, some (minChange c cs)) : Bool × Option Change) = (true, some r) := h
  injection h' with _ h2
  injection h2 with h3
  subst h3
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact minChange_le_init cs _
  · exact minChange_le_all cs c x hx'

/-- The selected unsent change is one of the pending changes. -/
theorem nextUnsent_mem (c : Change) (cs : List Change) (r : Change)
    (h : nextUnsent (c :: cs) = (true, some r)) : r = c ∨ r ∈ cs := by
  have h' : ((true, some (minChange c cs)) : Bool × Option Change) = (true, some r) := h
  injection h' with _ h2
  injection h2 with h3
  subst h3
  exact minChange_mem cs c

-- § next_requested_change
/-- No requested change: false. -/
theorem nextRequested_empty : nextRequested [] = (false, none) := rfl

/-- One requested change: true, but the output stays unassigned. -/
theorem nextRequested_single (c : Change) : nextRequested [c] = (true, none) := by
  simp [nextRequested, scanReq]

/-- A strictly smaller second element gets selected. -/
theorem nextRequested_second_smaller (c0 c1 : Change) (h : c1.seq < c0.seq) :
    nextRequested [c0, c1] = (true, some c1) := by
  simp [nextRequested, scanReq, h]

/-- If the first element is not larger than the second, the output stays unassigned. -/
theorem nextRequested_first_min (c0 c1 : Change) (h : c0.seq ≤ c1.seq) :
    nextRequested [c0, c1] = (true, none) := by
  have : ¬ (c0.seq > c1.seq) := by omega
  simp [nextRequested, scanReq, this]

/-- Non-empty requested list: always reports true. -/
theorem nextRequested_true (c : Change) (cs : List Change) : (nextRequested (c :: cs)).1 = true := rfl

-- § requested_changes_set
/-- Setting an empty request list yields the empty list. -/
theorem requestedSet_nil (get : Nat → Option Change) : requestedSet [] get = some [] := rfl

/-- A found number hits the null-pointer write. -/
theorem requestedSet_found (get : Nat → Option Change) (s : Nat) (ss : List Nat) (c : Change)
    (h : get s = some c) : requestedSet (s :: ss) get = none := by
  simp [requestedSet, h]

/-- If no requested number is in the history, the result is the empty list. -/
theorem requestedSet_none_found (get : Nat → Option Change) (seqs : List Nat)
    (hs : ∀ s ∈ seqs, get s = none) : requestedSet seqs get = some [] := by
  induction seqs with
  | nil => rfl
  | cons s ss ih =>
    have h1 : get s = none := hs s (by simp)
    have h2 : ∀ t ∈ ss, get t = none := fun t ht => hs t (by simp [ht])
    simp [requestedSet, h1, ih h2]

-- § removals
/-- Nothing to remove from the empty list. -/
theorem removeFirst_nil (p : Change → Bool) : removeFirst [] p = (false, []) := rfl

/-- The head is erased when it matches. -/
theorem removeFirst_head (c : Change) (cs : List Change) (p : Change → Bool) (h : p c = true) :
    removeFirst (c :: cs) p = (true, cs) := by
  simp [removeFirst, h]

/-- Without a match nothing is removed. -/
theorem removeFirst_absent (p : Change → Bool) (l : List Change) (h : ∀ x ∈ l, p x = false) :
    removeFirst l p = (false, l) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have h1 : p c = false := h c (by simp)
    have h2 : ∀ x ∈ cs, p x = false := fun x hx => h x (by simp [hx])
    have := ih h2
    simp [removeFirst, h1, this]

/-- A successful removal shrinks the list by one. -/
theorem removeFirst_length (p : Change → Bool) (l : List Change)
    (h : (removeFirst l p).1 = true) : (removeFirst l p).2.length + 1 = l.length := by
  induction l with
  | nil => simp [removeFirst] at h
  | cons c cs ih =>
    by_cases hp : p c = true
    · simp [removeFirst, hp]
    · simp [removeFirst, hp] at h ⊢
      have := ih h
      omega

end ReaderLocatorImpl