/-!
# MODULE: evaluation_annotations
SOURCES: internal/jsonschema/annotations.go
Tracks which array items and object properties were successfully evaluated, so that the
`unevaluatedItems` and `unevaluatedProperties` keywords know what is left. Annotations from
sub-validations are merged into the caller's.

## Source semantics
* `noteIndex i` marks index `i`; `noteEndIndex e` marks every index below `e`
  (endIndex only grows); `noteProperty p` marks property `p`.
* `merge a b` (a non-nil) ORs the `all*` flags, takes the larger endIndex and unions the
  evaluated sets; merging nil changes nothing.
* The generic set `merge s t` returns a copy of `t` when `s` is nil and otherwise adds
  `t`'s keys to `s`.
* Annotations only ever grow: nothing marked evaluated is unmarked.

## Form template identifiers
annotations → `Ann`; map[K]bool (nil-able) → `Set K := Option (K → Bool)`;
noteIndex/noteEndIndex/noteProperty/noteProperties/merge → same names;
generic merge → `mergeSet`; "evaluated" query → `itemEvaluated` / `propEvaluated`.
-/

namespace EvaluationAnnotations

-- § Sets

/-- A Go `map[K]bool` used as a set; `none` is the nil map. -/
abbrev Set (K : Type) := Option (K → Bool)

/-- Membership; a nil map contains nothing. -/
def Set.mem {K : Type} (s : Set K) (k : K) : Bool :=
  match s with | none => false | some f => f k

/-- Generic `merge`: "If s is nil, it returns a copy of t"; else adds t's keys to s. -/
def mergeSet {K : Type} (s t : Set K) : Set K :=
  match s with
  | none => t
  | some f => some (fun k => f k || t.mem k)

/-- Adding one key (`a.evaluatedIndexes[i] = true` after allocating if nil). -/
def Set.add {K : Type} [DecidableEq K] (s : Set K) (k : K) : Set K :=
  some (fun j => decide (j = k) || s.mem j)

/-- A nil `s` merges to exactly `t`. -/
theorem mergeSet_nil_left {K : Type} (t : Set K) : mergeSet none t = t := rfl

/-- Membership after merge is the union of memberships. -/
theorem mem_mergeSet {K : Type} (s t : Set K) (k : K) :
    (mergeSet s t).mem k = (s.mem k || t.mem k) := by
  cases s <;> simp [mergeSet, Set.mem]

/-- Merging with nil keeps every member ("maps.Copy(s, nil)" is a no-op). -/
theorem mem_mergeSet_nil_right {K : Type} (s : Set K) (k : K) :
    (mergeSet s none).mem k = s.mem k := by
  rw [mem_mergeSet]; simp [Set.mem]

/-- An added key is a member. -/
theorem mem_add_self {K : Type} [DecidableEq K] (s : Set K) (k : K) : (s.add k).mem k = true := by
  simp [Set.add, Set.mem]

/-- Adding a key keeps old members. -/
theorem mem_add_of_mem {K : Type} [DecidableEq K] (s : Set K) (k j : K) (h : s.mem j = true) :
    (s.add k).mem j = true := by
  show (decide (j = k) || s.mem j) = true
  rw [h]; simp

-- § Annotations

/-- The annotations record. -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  evaluatedIndexes : Set Nat := none
  allProperties : Bool := false
  evaluatedProperties : Set String := none

/-- `noteIndex`: mark `i` as evaluated. -/
def Ann.noteIndex (a : Ann) (i : Nat) : Ann := { a with evaluatedIndexes := a.evaluatedIndexes.add i }

/-- `noteEndIndex`: mark items with index less than `e`; only grows. -/
def Ann.noteEndIndex (a : Ann) (e : Nat) : Ann :=
  if e > a.endIndex then { a with endIndex := e } else a

/-- `noteProperty`: mark `p` as evaluated. -/
def Ann.noteProperty (a : Ann) (p : String) : Ann :=
  { a with evaluatedProperties := a.evaluatedProperties.add p }

/-- `noteProperties`: mark all properties in `ps`. -/
def Ann.noteProperties (a : Ann) (ps : Set String) : Ann :=
  { a with evaluatedProperties := mergeSet a.evaluatedProperties ps }

/-- `merge a b`, with `b = none` for a nil pointer. -/
def Ann.merge (a : Ann) : Option Ann → Ann
  | none => a
  | some b =>
    { allItems := a.allItems || b.allItems
      endIndex := max a.endIndex b.endIndex
      evaluatedIndexes := mergeSet a.evaluatedIndexes b.evaluatedIndexes
      allProperties := a.allProperties || b.allProperties
      evaluatedProperties := mergeSet a.evaluatedProperties b.evaluatedProperties }

/-- An item counts as evaluated if all items were, it is below endIndex, or it was noted. -/
def Ann.itemEvaluated (a : Ann) (i : Nat) : Bool :=
  a.allItems || decide (i < a.endIndex) || a.evaluatedIndexes.mem i

/-- A property counts as evaluated if all were or it was noted. -/
def Ann.propEvaluated (a : Ann) (p : String) : Bool :=
  a.allProperties || a.evaluatedProperties.mem p

-- § noteIndex / noteEndIndex / noteProperty

/-- "noteIndex marks i as evaluated." -/
theorem noteIndex_marks (a : Ann) (i : Nat) : (a.noteIndex i).itemEvaluated i = true := by
  simp [Ann.noteIndex, Ann.itemEvaluated, mem_add_self]

/-- "noteEndIndex marks items with index less than end as evaluated." -/
theorem noteEndIndex_marks (a : Ann) (e i : Nat) (h : i < e) :
    (a.noteEndIndex e).itemEvaluated i = true := by
  unfold Ann.noteEndIndex Ann.itemEvaluated; split <;> simp_all <;> omega

/-- endIndex never shrinks: it becomes the maximum. -/
theorem noteEndIndex_endIndex (a : Ann) (e : Nat) : (a.noteEndIndex e).endIndex = max a.endIndex e := by
  unfold Ann.noteEndIndex; split
  · show e = max a.endIndex e; omega
  · show a.endIndex = max a.endIndex e; omega

/-- "noteProperty marks prop as evaluated." -/
theorem noteProperty_marks (a : Ann) (p : String) : (a.noteProperty p).propEvaluated p = true := by
  simp [Ann.noteProperty, Ann.propEvaluated, mem_add_self]

/-- "noteProperties marks all the properties in props as evaluated." -/
theorem noteProperties_marks (a : Ann) (ps : Set String) (p : String) (h : ps.mem p = true) :
    (a.noteProperties ps).propEvaluated p = true := by
  simp [Ann.noteProperties, Ann.propEvaluated, mem_mergeSet, h]

-- § merge

/-- "If b == nil return": merging nil changes nothing. -/
theorem merge_none (a : Ann) : a.merge none = a := rfl

/-- "if b.allItems { a.allItems = true }". -/
theorem merge_allItems (a b : Ann) : (a.merge (some b)).allItems = (a.allItems || b.allItems) := rfl

/-- endIndex becomes the larger of the two. -/
theorem merge_endIndex (a b : Ann) : (a.merge (some b)).endIndex = max a.endIndex b.endIndex := rfl

/-- "if b.allProperties { a.allProperties = true }". -/
theorem merge_allProperties (a b : Ann) :
    (a.merge (some b)).allProperties = (a.allProperties || b.allProperties) := rfl

/-- After merging, an item is evaluated iff it was evaluated in either side. -/
theorem merge_item (a b : Ann) (i : Nat) :
    (a.merge (some b)).itemEvaluated i = (a.itemEvaluated i || b.itemEvaluated i) := by
  unfold Ann.itemEvaluated
  rw [merge_allItems, merge_endIndex]
  have he : (a.merge (some b)).evaluatedIndexes = mergeSet a.evaluatedIndexes b.evaluatedIndexes := rfl
  rw [he, mem_mergeSet]
  have hm : decide (i < max a.endIndex b.endIndex) = (decide (i < a.endIndex) || decide (i < b.endIndex)) := by
    by_cases h1 : i < a.endIndex <;> by_cases h2 : i < b.endIndex <;> simp [h1, h2] <;> omega
  rw [hm]
  generalize a.allItems = x1; generalize b.allItems = x2
  generalize a.evaluatedIndexes.mem i = x3; generalize b.evaluatedIndexes.mem i = x4
  generalize decide (i < a.endIndex) = x5; generalize decide (i < b.endIndex) = x6
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> rfl

/-- After merging, a property is evaluated iff it was evaluated in either side. -/
theorem merge_prop (a b : Ann) (p : String) :
    (a.merge (some b)).propEvaluated p = (a.propEvaluated p || b.propEvaluated p) := by
  simp only [Ann.merge, Ann.propEvaluated, mem_mergeSet]
  cases a.allProperties <;> cases b.allProperties <;> cases a.evaluatedProperties.mem p <;>
    cases b.evaluatedProperties.mem p <;> rfl

/-- Annotations only grow: whatever the caller had evaluated stays evaluated. -/
theorem merge_monotone_item (a : Ann) (b : Option Ann) (i : Nat) (h : a.itemEvaluated i = true) :
    (a.merge b).itemEvaluated i = true := by
  cases b with
  | none => exact h
  | some b => rw [merge_item, h]; rfl

/-- Merged-in evaluations are visible to the caller ("Our caller wants to know what we've
validated"). -/
theorem merge_receives_item (a b : Ann) (i : Nat) (h : b.itemEvaluated i = true) :
    (a.merge (some b)).itemEvaluated i = true := by
  rw [merge_item, h]; simp

/-- Same for properties. -/
theorem merge_receives_prop (a b : Ann) (p : String) (h : b.propEvaluated p = true) :
    (a.merge (some b)).propEvaluated p = true := by
  rw [merge_prop, h]; simp

/-- A fresh annotation has evaluated nothing. -/
theorem empty_nothing (i : Nat) (p : String) :
    ({} : Ann).itemEvaluated i = false ∧ ({} : Ann).propEvaluated p = false := by
  simp [Ann.itemEvaluated, Ann.propEvaluated, Set.mem]

end EvaluationAnnotations
