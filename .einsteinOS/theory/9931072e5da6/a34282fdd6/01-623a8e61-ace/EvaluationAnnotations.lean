/-!
# MODULE: evaluation_annotations
SOURCES: internal/jsonschema/annotations.go
Bookkeeping of which array items and object properties a validation pass has
successfully evaluated, as needed by `unevaluatedItems` / `unevaluatedProperties`.

## Source semantics
* `noteIndex i` marks index `i` evaluated (allocating the set on first use).
* `noteEndIndex end` raises `endIndex` to `end` and never lowers it.
* `noteProperty p` marks property `p`; `noteProperties ps` marks every property in `ps`.
* `merge a b` is a no-op for nil `b`; otherwise the flags are or-ed, `endIndex` is the
  maximum, and the evaluated sets are unioned.
* the helper `merge s t` returns `s` with `t`'s keys added; a nil `s` yields a copy of
  `t` (so nil ∪ nil stays nil).

## Form template identifiers
annotations → `Ann` {allItems, endIndex, evaluatedIndexes, allProperties, evaluatedProperties};
map[K]bool (nil-able) → `Set K := Option (List K)` with membership `Set.mem`;
merge[K] → `mergeSet`; noteIndex → `noteIndex`; noteEndIndex → `noteEndIndex`;
noteProperty → `noteProperty`; noteProperties → `noteProperties`; (*annotations).merge → `Ann.merge`.
-/

namespace EinsteinOS.Annotations

-- § Nil-able sets

/-- A Go `map[K]bool` used as a set; `none` is the nil map. -/
abbrev Set (K : Type) := Option (List K)

/-- Membership `m[k]` in a nil-able set. -/
def Set.mem {K : Type} [DecidableEq K] (s : Set K) (k : K) : Bool :=
  match s with
  | none => false
  | some l => decide (k ∈ l)

/-- `merge(s, t)`: add `t`'s keys to `s`; a nil `s` gives a copy of `t`. -/
def mergeSet {K : Type} (s t : Set K) : Set K :=
  match s with
  | none => t
  | some l => some (l ++ t.getD [])

/-- The nil set contains nothing. -/
theorem mem_none {K : Type} [DecidableEq K] (k : K) : Set.mem (none : Set K) k = false := rfl

/-- Merging nil with nil stays nil (a clone of a nil map is nil). -/
theorem mergeSet_nil_nil {K : Type} : mergeSet (none : Set K) none = none := rfl

/-- Merging into a nil set yields (a copy of) the other set. -/
theorem mergeSet_nil {K : Type} (t : Set K) : mergeSet none t = t := rfl

/-- The merged set is exactly the union of the two sets. -/
theorem mem_mergeSet {K : Type} [DecidableEq K] (s t : Set K) (k : K) :
    (mergeSet s t).mem k = (s.mem k || t.mem k) := by
  cases s <;> cases t <;> simp [mergeSet, Set.mem]

/-- Merging never forgets a key of the receiver. -/
theorem mem_mergeSet_left {K : Type} [DecidableEq K] (s t : Set K) (k : K)
    (h : s.mem k = true) : (mergeSet s t).mem k = true := by
  rw [mem_mergeSet, h]; rfl

/-- Merging adds every key of the argument. -/
theorem mem_mergeSet_right {K : Type} [DecidableEq K] (s t : Set K) (k : K)
    (h : t.mem k = true) : (mergeSet s t).mem k = true := by
  rw [mem_mergeSet, h]; simp

-- § Annotations

/-- `annotations`. -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  evaluatedIndexes : Set Nat := none
  allProperties : Bool := false
  evaluatedProperties : Set String := none

/-- `noteIndex`: mark `i` as evaluated. -/
def noteIndex (a : Ann) (i : Nat) : Ann :=
  { a with evaluatedIndexes := some (i :: a.evaluatedIndexes.getD []) }

/-- `noteEndIndex`: items with index below `end` are evaluated. -/
def noteEndIndex (a : Ann) (e : Nat) : Ann :=
  if e > a.endIndex then { a with endIndex := e } else a

/-- `noteProperty`: mark `p` as evaluated. -/
def noteProperty (a : Ann) (p : String) : Ann :=
  { a with evaluatedProperties := some (p :: a.evaluatedProperties.getD []) }

/-- `noteProperties`: mark every property of `ps` as evaluated. -/
def noteProperties (a : Ann) (ps : Set String) : Ann :=
  { a with evaluatedProperties := mergeSet a.evaluatedProperties ps }

/-- `(*annotations).merge`: add `b`'s annotations to `a`. -/
def Ann.merge (a : Ann) (b : Option Ann) : Ann :=
  match b with
  | none => a
  | some b =>
    { allItems := a.allItems || b.allItems
      endIndex := max a.endIndex b.endIndex
      evaluatedIndexes := mergeSet a.evaluatedIndexes b.evaluatedIndexes
      allProperties := a.allProperties || b.allProperties
      evaluatedProperties := mergeSet a.evaluatedProperties b.evaluatedProperties }

-- § noteIndex / noteEndIndex

/-- After `noteIndex i`, index `i` is evaluated. -/
theorem noteIndex_mem (a : Ann) (i : Nat) : (noteIndex a i).evaluatedIndexes.mem i = true := by
  simp [noteIndex, Set.mem]

/-- `noteIndex` keeps previously evaluated indexes. -/
theorem noteIndex_preserves (a : Ann) (i j : Nat) (h : a.evaluatedIndexes.mem j = true) :
    (noteIndex a i).evaluatedIndexes.mem j = true := by
  cases hs : a.evaluatedIndexes with
  | none => simp [hs, Set.mem] at h
  | some l => simp [hs, Set.mem] at h; simp [noteIndex, hs, Set.mem, h]

/-- `noteIndex` touches nothing but the index set. -/
theorem noteIndex_other (a : Ann) (i : Nat) :
    (noteIndex a i).endIndex = a.endIndex ∧ (noteIndex a i).allItems = a.allItems ∧
    (noteIndex a i).evaluatedProperties = a.evaluatedProperties := ⟨rfl, rfl, rfl⟩

/-- `noteEndIndex` sets `endIndex` to the maximum of the old value and `end`. -/
theorem noteEndIndex_max (a : Ann) (e : Nat) :
    (noteEndIndex a e).endIndex = max a.endIndex e := by
  unfold noteEndIndex
  split
  · show e = max a.endIndex e; omega
  · omega

/-- `noteEndIndex` never lowers `endIndex`. -/
theorem noteEndIndex_mono (a : Ann) (e : Nat) : a.endIndex ≤ (noteEndIndex a e).endIndex := by
  rw [noteEndIndex_max]; omega

/-- After `noteEndIndex e`, all items with index below `e` are covered. -/
theorem noteEndIndex_covers (a : Ann) (e : Nat) : e ≤ (noteEndIndex a e).endIndex := by
  rw [noteEndIndex_max]; omega

-- § noteProperty / noteProperties

/-- After `noteProperty p`, property `p` is evaluated. -/
theorem noteProperty_mem (a : Ann) (p : String) :
    (noteProperty a p).evaluatedProperties.mem p = true := by
  simp [noteProperty, Set.mem]

/-- After `noteProperties ps`, every property in `ps` is evaluated. -/
theorem noteProperties_mem (a : Ann) (ps : Set String) (p : String) (h : ps.mem p = true) :
    (noteProperties a ps).evaluatedProperties.mem p = true :=
  mem_mergeSet_right _ _ _ h

/-- `noteProperties` keeps previously evaluated properties. -/
theorem noteProperties_preserves (a : Ann) (ps : Set String) (p : String)
    (h : a.evaluatedProperties.mem p = true) :
    (noteProperties a ps).evaluatedProperties.mem p = true :=
  mem_mergeSet_left _ _ _ h

-- § merge

/-- Merging a nil annotation set changes nothing. -/
theorem merge_none (a : Ann) : a.merge none = a := rfl

/-- If either side evaluated all items, the merge has evaluated all items. -/
theorem merge_allItems (a b : Ann) :
    (a.merge (some b)).allItems = (a.allItems || b.allItems) := rfl

/-- If either side evaluated all properties, so has the merge. -/
theorem merge_allProperties (a b : Ann) :
    (a.merge (some b)).allProperties = (a.allProperties || b.allProperties) := rfl

/-- The merged `endIndex` is the larger of the two. -/
theorem merge_endIndex (a b : Ann) :
    (a.merge (some b)).endIndex = max a.endIndex b.endIndex := rfl

/-- The merged `endIndex` is at least each side's. -/
theorem merge_endIndex_ge (a b : Ann) :
    a.endIndex ≤ (a.merge (some b)).endIndex ∧ b.endIndex ≤ (a.merge (some b)).endIndex := by
  simp [merge_endIndex]; omega

/-- An index is evaluated after merging iff it was evaluated on either side. -/
theorem merge_indexes (a b : Ann) (i : Nat) :
    (a.merge (some b)).evaluatedIndexes.mem i =
      (a.evaluatedIndexes.mem i || b.evaluatedIndexes.mem i) :=
  mem_mergeSet _ _ _

/-- A property is evaluated after merging iff it was evaluated on either side. -/
theorem merge_properties (a b : Ann) (p : String) :
    (a.merge (some b)).evaluatedProperties.mem p =
      (a.evaluatedProperties.mem p || b.evaluatedProperties.mem p) :=
  mem_mergeSet _ _ _

/-- Merging into fresh annotations reproduces the merged-in flags and index. -/
theorem merge_into_empty (b : Ann) :
    (({} : Ann).merge (some b)).allItems = b.allItems ∧
    (({} : Ann).merge (some b)).endIndex = b.endIndex := by
  simp [Ann.merge]

end EinsteinOS.Annotations
