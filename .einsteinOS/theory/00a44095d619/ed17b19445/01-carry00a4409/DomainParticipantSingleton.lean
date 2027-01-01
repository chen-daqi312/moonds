/-!
# MODULE: domain_participant_singleton
SOURCES: include/eprosimartps/DomainParticipant.hpp
A process-wide lazily created singleton that hands out entity ids from a per-instance
counter. This module models the singleton's flag/pointer state machine and the counter.

## Source semantics
[S1] Before any call, the instance flag is false and the stored pointer is NULL.
[S2] The first `getInstance` allocates a new object whose id counter starts at 0, sets the flag, and returns that object.
[S3] While the flag is set, `getInstance` returns the stored object and changes nothing.
[S4] Two consecutive `getInstance` calls return the same object.
[S5] `getNewId` pre-increments the counter and returns the new value.
[S6] Ids returned by `getNewId` are never 0.
[S7] Successive `getNewId` calls on one instance return 1, 2, …, n: strictly increasing and pairwise distinct.
[S8] The destructor only clears the flag; the stored pointer is left dangling.
[S9] After destruction, `getInstance` allocates a fresh object whose counter restarts at 0, so ids repeat (hazard the C++ port must avoid).
[S10] The invariant "flag set ⇒ pointer non-NULL" holds in every reachable state.

## Form template identifiers
DomainParticipant → Obj; instanceFlag → St.flag; single → St.single; id → Obj.id;
getInstance → getInstance; getNewId → getNewId; ~DomainParticipant → destroy;
allocation counter (new) → St.allocs / Obj.handle.
-/

namespace DomainParticipantSingleton

structure Obj where
  handle : Nat
  id : Nat
  deriving DecidableEq, Repr

structure St where
  flag : Bool
  single : Option Obj
  allocs : Nat
  deriving DecidableEq, Repr

def init : St := ⟨false, none, 0⟩

def getInstance (s : St) : Option Obj × St :=
  if s.flag then (s.single, s)
  else
    let o : Obj := ⟨s.allocs, 0⟩
    (some o, ⟨true, some o, s.allocs + 1⟩)

/-- `getNewId` on the singleton; `none` models a NULL dereference (UB in C++). -/
def getNewId (s : St) : Option Nat × St :=
  match s.single with
  | some o => (some (o.id + 1), { s with single := some { o with id := o.id + 1 } })
  | none => (none, s)

def destroy (s : St) : St := { s with flag := false }

def Inv (s : St) : Prop := s.flag = true → s.single.isSome = true

/-- `n` successive `getNewId` calls: returned ids, final state. -/
def getIds : Nat → St → List (Option Nat) × St
  | 0, s => ([], s)
  | n + 1, s =>
    let (r, s1) := getNewId s
    let (rs, s2) := getIds n s1
    (r :: rs, s2)

-- § initial state

/-- [S1] Initially the flag is false and the pointer is NULL. -/
theorem init_empty : init.flag = false ∧ init.single = none := ⟨rfl, rfl⟩

-- § getInstance

/-- [S2] The first `getInstance` creates an object with counter 0 and sets the flag. -/
theorem first_getInstance :
    getInstance init = (some ⟨0, 0⟩, ⟨true, some ⟨0, 0⟩, 1⟩) := rfl

/-- [S2] In general, with the flag clear, `getInstance` allocates a fresh handle with id 0. -/
theorem getInstance_unset (s : St) (h : s.flag = false) :
    (getInstance s).1 = some ⟨s.allocs, 0⟩ ∧ (getInstance s).2.flag = true ∧
    (getInstance s).2.single = some ⟨s.allocs, 0⟩ := by
  simp [getInstance, h]

/-- [S3] With the flag set, `getInstance` returns the stored object and leaves the state unchanged. -/
theorem getInstance_set (s : St) (h : s.flag = true) :
    getInstance s = (s.single, s) := by
  simp [getInstance, h]

/-- [S4] Two consecutive calls return the same object. -/
theorem getInstance_twice (s : St) :
    (getInstance (getInstance s).2).1 = (getInstance s).1 := by
  cases h : s.flag <;> simp [getInstance, h]

-- § getNewId

/-- [S5] `getNewId` returns the incremented counter and stores it. -/
theorem getNewId_pre_increment (s : St) (o : Obj) (h : s.single = some o) :
    getNewId s = (some (o.id + 1), { s with single := some { o with id := o.id + 1 } }) := by
  simp [getNewId, h]

/-- [S6] An id returned by `getNewId` is never 0. -/
theorem getNewId_ne_zero (s : St) (n : Nat) (h : (getNewId s).1 = some n) : n ≠ 0 := by
  unfold getNewId at h
  cases hs : s.single with
  | none => simp [hs] at h
  | some o => simp [hs] at h; omega

theorem getIds_from (o : Obj) (s : St) (h : s.single = some o) (n : Nat) :
    (getIds n s).1 = (List.range n).map (fun i => some (o.id + i + 1)) := by
  induction n generalizing o s with
  | zero => rfl
  | succ n ih =>
    simp only [getIds, getNewId, h]
    rw [ih { o with id := o.id + 1 } _ rfl, List.range_succ_eq_map]
    simp [Function.comp_def]
    intro i _; omega

/-- [S7] From a fresh instance, `n` calls return exactly `1, 2, …, n`. -/
theorem getIds_fresh (s : St) (h : s.flag = false) (n : Nat) :
    (getIds n (getInstance s).2).1 = (List.range n).map (fun i => some (i + 1)) := by
  rw [getIds_from ⟨s.allocs, 0⟩ _ (getInstance_unset s h).2.2]
  simp

/-- [S7] The i-th and j-th ids (i < j) of a run are strictly increasing, hence distinct. -/
theorem getIds_strict (o : Obj) (s : St) (h : s.single = some o) (n i j : Nat)
    (hi : i < j) (hj : j < n) :
    ∃ a b, (getIds n s).1[i]? = some (some a) ∧ (getIds n s).1[j]? = some (some b) ∧ a < b := by
  rw [getIds_from o s h]
  refine ⟨o.id + i + 1, o.id + j + 1, ?_, ?_, by omega⟩ <;>
    simp [show i < n by omega, hj]

-- § destruction

/-- [S8] The destructor clears the flag and keeps the (dangling) pointer. -/
theorem destroy_spec (s : St) : (destroy s).flag = false ∧ (destroy s).single = s.single :=
  ⟨rfl, rfl⟩

/-- [S9] Destroy-then-reacquire restarts the counter: the next id equals the very first id. -/
theorem ids_repeat_after_destroy :
    let s1 := (getInstance init).2
    let (id1, s2) := getNewId s1
    let s3 := (getInstance (destroy s2)).2
    (getNewId s3).1 = id1 := rfl

/-- [S9] For any state with the flag clear, the first id after acquisition is 1. -/
theorem first_id_after_acquire (s : St) (h : s.flag = false) :
    (getNewId (getInstance s).2).1 = some 1 := by
  simp [getInstance, getNewId, h]

-- § invariant

/-- [S10] The initial state satisfies the invariant. -/
theorem inv_init : Inv init := by simp [Inv, init]

/-- [S10] `getInstance` preserves the invariant. -/
theorem inv_getInstance (s : St) (h : Inv s) : Inv (getInstance s).2 := by
  unfold Inv getInstance at *
  cases hf : s.flag <;> simp_all

/-- [S10] `getNewId` preserves the invariant. -/
theorem inv_getNewId (s : St) (h : Inv s) : Inv (getNewId s).2 := by
  unfold Inv getNewId at *
  cases hs : s.single <;> simp_all

/-- [S10] `destroy` preserves the invariant. -/
theorem inv_destroy (s : St) : Inv (destroy s) := by simp [Inv, destroy]

end DomainParticipantSingleton