/-!
# MODULE: evaluation_annotations
SOURCES: internal/jsonschema/annotations.go
Annotations record which array items and object properties were successfully
evaluated, so that `unevaluatedItems` / `unevaluatedProperties` can apply to the rest.
They are accumulated by `note*` operations and combined by `merge`.

## Source semantics
* `annotations` = `allItems`, `endIndex` (1 + largest prefixItems index evaluated),
  `evaluatedIndexes` (set from `contains`), `allProperties`, `evaluatedProperties`.
* `noteIndex i` adds `i` (allocating the set if nil); `noteEndIndex e` raises `endIndex`
  to `max endIndex e`; `noteProperty p` adds `p`; `noteProperties ps` unions `ps` in.
* `merge a b`: nil `b` is a no-op; otherwise the booleans are or-ed, `endIndex` is the max,
  and both sets are unioned.
* generic `merge s t`: nil `s` yields a copy of `t`; otherwise `t`'s keys are added to `s`.

## Form template identifiers
* `annotations` → `Ann`, `map[K]bool` (nil-able set) → `Option (List K)`, membership → `mem`
* generic `merge[K]` → `mergeSet`, `(*annotations).merge` → `Ann.merge`
* `noteIndex/noteEndIndex/noteProperty/noteProperties` → same names
-/

namespace EinsteinOS.Annotations

abbrev Str := List Char

-- § sets

/-- Membership in a nil-able set: nil contains nothing. -/
def mem {α} (x : α) : Option (List α) → Prop
  | none => False
  | some l => x ∈ l

/-- Generic `merge`: nil `s` → copy of `t`; otherwise `t`'s keys are added to `s`. -/
def mergeSet {α} : Option (List α) → Option (List α) → Option (List α)
  | none, t => t
  | some s, none => some s
  | some s, some t => some (s ++ t)

/-- If s is nil, merge returns a copy of t. -/
theorem mergeSet_nil_left {α} (t : Option (List α)) : mergeSet none t = t := rfl

/-- Merging a nil t leaves s unchanged. -/
theorem mergeSet_nil_right {α} (s : Option (List α)) : mergeSet s none = s := by
  cases s <;> rfl

/-- Merging two nil sets stays nil. -/
theorem mergeSet_nil_nil {α} : mergeSet (none : Option (List α)) none = none := rfl

/-- After merge, a key is present iff it was in s or in t ("adds t's keys to s"). -/
theorem mem_mergeSet {α} (x : α) (s t : Option (List α)) :
    mem x (mergeSet s t) ↔ mem x s ∨ mem x t := by
  cases s <;> cases t <;> simp [mergeSet, mem]

-- § annotations

/-- The `annotations` struct. -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  evaluatedIndexes : Option (List Nat) := none
  allProperties : Bool := false
  evaluatedProperties : Option (List Str) := none

/-- `noteIndex`: mark i as evaluated (allocating the set if nil). -/
def Ann.noteIndex (a : Ann) (i : Nat) : Ann :=
  { a with evaluatedIndexes := some (i :: a.evaluatedIndexes.getD []) }

/-- `noteEndIndex`: items below `end` are evaluated. -/
def Ann.noteEndIndex (a : Ann) (e : Nat) : Ann :=
  { a with endIndex := if e > a.endIndex then e else a.endIndex }

/-- `noteProperty`: mark prop as evaluated. -/
def Ann.noteProperty (a : Ann) (p : Str) : Ann :=
  { a with evaluatedProperties := some (p :: a.evaluatedProperties.getD []) }

/-- `noteProperties`: mark all props as evaluated. -/
def Ann.noteProperties (a : Ann) (ps : Option (List Str)) : Ann :=
  { a with evaluatedProperties := mergeSet a.evaluatedProperties ps }

/-- `merge`: add b's annotations to a; nil b does nothing. -/
def Ann.merge (a : Ann) : Option Ann → Ann
  | none => a
  | some b =>
    { allItems := a.allItems || b.allItems
      endIndex := if b.endIndex > a.endIndex then b.endIndex else a.endIndex
      evaluatedIndexes := mergeSet a.evaluatedIndexes b.evaluatedIndexes
      allProperties := a.allProperties || b.allProperties
      evaluatedProperties := mergeSet a.evaluatedProperties b.evaluatedProperties }

-- § noteIndex

/-- noteIndex marks i as evaluated. -/
theorem noteIndex_marks (a : Ann) (i : Nat) : mem i (a.noteIndex i).evaluatedIndexes := by
  simp [Ann.noteIndex, mem]

/-- noteIndex keeps every index already marked. -/
theorem noteIndex_keeps (a : Ann) (i j : Nat) (h : mem j a.evaluatedIndexes) :
    mem j (a.noteIndex i).evaluatedIndexes := by
  cases hx : a.evaluatedIndexes with
  | none => rw [hx] at h; exact h.elim
  | some l => rw [hx] at h; simp [Ann.noteIndex, mem, hx]; exact Or.inr h

/-- noteIndex marks nothing else. -/
theorem noteIndex_only (a : Ann) (i j : Nat) (h : mem j (a.noteIndex i).evaluatedIndexes) :
    j = i ∨ mem j a.evaluatedIndexes := by
  cases hx : a.evaluatedIndexes with
  | none => simp [Ann.noteIndex, mem, hx] at h; exact Or.inl h
  | some l => simp [Ann.noteIndex, mem, hx] at h; simpa [mem] using h

-- § noteEndIndex

/-- noteEndIndex makes endIndex the maximum of the old value and `end`. -/
theorem noteEndIndex_max (a : Ann) (e : Nat) :
    (a.noteEndIndex e).endIndex = max a.endIndex e := by
  simp only [Ann.noteEndIndex]; split <;> omega

/-- noteEndIndex never lowers endIndex. -/
theorem noteEndIndex_mono (a : Ann) (e : Nat) : a.endIndex ≤ (a.noteEndIndex e).endIndex := by
  rw [noteEndIndex_max]; omega

/-- After noteEndIndex e, every index below e is below endIndex. -/
theorem noteEndIndex_covers (a : Ann) (e i : Nat) (h : i < e) : i < (a.noteEndIndex e).endIndex := by
  rw [noteEndIndex_max]; omega

-- § properties

/-- noteProperty marks prop as evaluated. -/
theorem noteProperty_marks (a : Ann) (p : Str) : mem p (a.noteProperty p).evaluatedProperties := by
  simp [Ann.noteProperty, mem]

/-- noteProperty keeps previously evaluated properties. -/
theorem noteProperty_keeps (a : Ann) (p q : Str) (h : mem q a.evaluatedProperties) :
    mem q (a.noteProperty p).evaluatedProperties := by
  cases hx : a.evaluatedProperties with
  | none => rw [hx] at h; exact h.elim
  | some l => rw [hx] at h; simp [Ann.noteProperty, mem, hx]; exact Or.inr h

/-- noteProperties marks all the properties in props, and keeps the old ones. -/
theorem noteProperties_union (a : Ann) (ps : Option (List Str)) (q : Str) :
    mem q (a.noteProperties ps).evaluatedProperties ↔ mem q a.evaluatedProperties ∨ mem q ps := by
  simp [Ann.noteProperties, mem_mergeSet]

-- § merge

/-- merge with a nil b is a no-op. -/
theorem merge_nil (a : Ann) : a.merge none = a := rfl

/-- allItems after merge is set iff it was set in a or b. -/
theorem merge_allItems (a b : Ann) : (a.merge (some b)).allItems = (a.allItems || b.allItems) := rfl

/-- endIndex after merge is the larger of the two. -/
theorem merge_endIndex (a b : Ann) : (a.merge (some b)).endIndex = max a.endIndex b.endIndex := by
  simp only [Ann.merge]; split <;> omega

/-- The evaluated indexes after merge are the union. -/
theorem merge_indexes (a b : Ann) (i : Nat) :
    mem i (a.merge (some b)).evaluatedIndexes ↔ mem i a.evaluatedIndexes ∨ mem i b.evaluatedIndexes :=
  mem_mergeSet _ _ _

/-- allProperties after merge is set iff it was set in a or b. -/
theorem merge_allProperties (a b : Ann) :
    (a.merge (some b)).allProperties = (a.allProperties || b.allProperties) := rfl

/-- The evaluated properties after merge are the union. -/
theorem merge_properties (a b : Ann) (p : Str) :
    mem p (a.merge (some b)).evaluatedProperties ↔
      mem p a.evaluatedProperties ∨ mem p b.evaluatedProperties :=
  mem_mergeSet _ _ _

/-- merge only adds: anything a already recorded as evaluated stays evaluated. -/
theorem merge_monotone (a : Ann) (b : Option Ann) :
    (a.allItems = true → (a.merge b).allItems = true) ∧
    a.endIndex ≤ (a.merge b).endIndex ∧
    (∀ i, mem i a.evaluatedIndexes → mem i (a.merge b).evaluatedIndexes) ∧
    (a.allProperties = true → (a.merge b).allProperties = true) ∧
    (∀ p, mem p a.evaluatedProperties → mem p (a.merge b).evaluatedProperties) := by
  cases b with
  | none => exact ⟨id, Nat.le_refl _, fun _ h => h, id, fun _ h => h⟩
  | some b =>
    refine ⟨fun h => by simp [merge_allItems, h], by rw [merge_endIndex]; omega,
      fun i h => (merge_indexes a b i).2 (Or.inl h), fun h => by simp [merge_allProperties, h],
      fun p h => (merge_properties a b p).2 (Or.inl h)⟩

end EinsteinOS.Annotations
