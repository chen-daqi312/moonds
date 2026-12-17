/-!
# MODULE: validation_annotations
SOURCES: internal/jsonschema/annotations.go
The annotation record that validation threads through in-place applicators so that
`unevaluatedItems` / `unevaluatedProperties` know which items and properties were already
evaluated: note operations and merging of two annotation records.

## Source semantics
* `noteIndex i` marks exactly `i` as evaluated and leaves other indexes unchanged.
* `noteEndIndex end` keeps `endIndex` as the maximum of the old value and `end`
  ("1 + largest index evaluated by prefixItems").
* `noteProperty p` marks `p`; `noteProperties ps` adds every property of `ps`.
* `merge a b` makes `a` the union of both: booleans are or-ed, `endIndex` is the maximum,
  sets are unioned; merging `nil` leaves `a` unchanged; the generic map `merge s t` adds
  `t`'s keys to `s` and returns a copy of `t` when `s` is nil.
* Consequently merge is monotone, commutative on its content, associative and idempotent.

## Form template identifiers
annotations → Ann; allItems → allItems; endIndex → endIndex; evaluatedIndexes → idx (Nat → Bool);
allProperties → allProps; evaluatedProperties → props (String → Bool); noteIndex → noteIndex;
noteEndIndex → noteEndIndex; noteProperty → noteProperty; noteProperties → noteProperties;
(*annotations).merge → Ann.merge with Option for a nil argument; merge[K] → setUnion.
-/

namespace ValidationAnnotations

/-- `annotations`, with sets represented by their characteristic functions
(a nil map is the empty set). -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  idx : Nat → Bool := fun _ => false
  allProps : Bool := false
  props : String → Bool := fun _ => false

-- § set union (generic `merge[K]`)

/-- `merge(s, t)`: add `t`'s keys to `s`. -/
def setUnion {K : Type} (s t : K → Bool) : K → Bool := fun k => s k || t k

/-- "If s is nil, it returns a copy of t." -/
theorem setUnion_empty_left {K : Type} (t : K → Bool) : setUnion (fun _ => false) t = t := by
  funext k; simp [setUnion]

/-- Adding the empty set changes nothing. -/
theorem setUnion_empty_right {K : Type} (s : K → Bool) : setUnion s (fun _ => false) = s := by
  funext k; simp [setUnion]

/-- "merge adds t's keys to s": every key of `t` is in the result. -/
theorem setUnion_contains_right {K : Type} (s t : K → Bool) (k : K) (h : t k = true) :
    setUnion s t k = true := by simp [setUnion, h]

/-- … and every key already in `s` stays. -/
theorem setUnion_contains_left {K : Type} (s t : K → Bool) (k : K) (h : s k = true) :
    setUnion s t k = true := by simp [setUnion, h]

/-- Nothing else is added. -/
theorem setUnion_only {K : Type} (s t : K → Bool) (k : K) (h : setUnion s t k = true) :
    s k = true ∨ t k = true := by simpa [setUnion] using h

-- § note operations

/-- `noteIndex`. -/
def noteIndex (a : Ann) (i : Nat) : Ann := { a with idx := fun j => j == i || a.idx j }

/-- `noteEndIndex`. -/
def noteEndIndex (a : Ann) (e : Nat) : Ann :=
  { a with endIndex := if e > a.endIndex then e else a.endIndex }

/-- `noteProperty`. -/
def noteProperty (a : Ann) (p : String) : Ann := { a with props := fun q => q == p || a.props q }

/-- `noteProperties`. -/
def noteProperties (a : Ann) (ps : String → Bool) : Ann := { a with props := setUnion a.props ps }

/-- "noteIndex marks i as evaluated." -/
theorem noteIndex_marks (a : Ann) (i : Nat) : (noteIndex a i).idx i = true := by
  simp [noteIndex]

/-- noteIndex does not touch other indexes. -/
theorem noteIndex_other (a : Ann) (i j : Nat) (h : j ≠ i) : (noteIndex a i).idx j = a.idx j := by
  simp [noteIndex, h]

/-- "noteEndIndex marks items with index less than end": endIndex ≥ end afterwards. -/
theorem noteEndIndex_ge (a : Ann) (e : Nat) : e ≤ (noteEndIndex a e).endIndex := by
  simp only [noteEndIndex]; split <;> omega

/-- endIndex never decreases. -/
theorem noteEndIndex_mono (a : Ann) (e : Nat) : a.endIndex ≤ (noteEndIndex a e).endIndex := by
  simp only [noteEndIndex]; split <;> omega

/-- endIndex is exactly the maximum. -/
theorem noteEndIndex_max (a : Ann) (e : Nat) :
    (noteEndIndex a e).endIndex = max a.endIndex e := by
  simp only [noteEndIndex]; split <;> omega

/-- "noteProperty marks prop as evaluated." -/
theorem noteProperty_marks (a : Ann) (p : String) : (noteProperty a p).props p = true := by
  simp [noteProperty]

/-- "noteProperties marks all the properties in props as evaluated." -/
theorem noteProperties_marks (a : Ann) (ps : String → Bool) (p : String) (h : ps p = true) :
    (noteProperties a ps).props p = true := by
  simp [noteProperties, setUnion, h]

/-- noteProperties keeps previously evaluated properties. -/
theorem noteProperties_keeps (a : Ann) (ps : String → Bool) (p : String) (h : a.props p = true) :
    (noteProperties a ps).props p = true := by
  simp [noteProperties, setUnion, h]

-- § merge

/-- `(*annotations).merge`, where `none` is a nil `b`. -/
def Ann.merge (a : Ann) : Option Ann → Ann
  | none => a
  | some b =>
    { allItems := a.allItems || b.allItems
      endIndex := if b.endIndex > a.endIndex then b.endIndex else a.endIndex
      idx := setUnion a.idx b.idx
      allProps := a.allProps || b.allProps
      props := setUnion a.props b.props }

/-- "if b == nil { return }". -/
theorem merge_nil (a : Ann) : a.merge none = a := rfl

/-- "if b.allItems { a.allItems = true }". -/
theorem merge_allItems (a b : Ann) (h : b.allItems = true) : (a.merge (some b)).allItems = true := by
  simp [Ann.merge, h]

/-- a.allItems survives a merge. -/
theorem merge_keeps_allItems (a b : Ann) (h : a.allItems = true) :
    (a.merge (some b)).allItems = true := by
  simp [Ann.merge, h]

/-- "if b.allProperties { a.allProperties = true }". -/
theorem merge_allProps (a b : Ann) (h : b.allProps = true) : (a.merge (some b)).allProps = true := by
  simp [Ann.merge, h]

/-- "if b.endIndex > a.endIndex { a.endIndex = b.endIndex }": the maximum. -/
theorem merge_endIndex (a b : Ann) : (a.merge (some b)).endIndex = max a.endIndex b.endIndex := by
  simp only [Ann.merge]; split <;> omega

/-- Evaluated indexes become the union. -/
theorem merge_idx (a b : Ann) (i : Nat) :
    (a.merge (some b)).idx i = (a.idx i || b.idx i) := rfl

/-- Evaluated properties become the union. -/
theorem merge_props (a b : Ann) (p : String) :
    (a.merge (some b)).props p = (a.props p || b.props p) := rfl

/-- Merge is commutative on its content. -/
theorem merge_comm (a b : Ann) : a.merge (some b) = b.merge (some a) := by
  simp only [Ann.merge, setUnion]
  congr 1
  · exact Bool.or_comm _ _
  · split <;> split <;> omega
  · funext i; exact Bool.or_comm _ _
  · exact Bool.or_comm _ _
  · funext p; exact Bool.or_comm _ _

/-- Merging a record into itself is the identity. -/
theorem merge_idem (a : Ann) : a.merge (some a) = a := by
  cases a
  simp only [Ann.merge, Bool.or_self]
  congr 1
  · split <;> omega
  · funext i; simp [setUnion]
  · funext p; simp [setUnion]

/-- Merge is associative. -/
theorem merge_assoc (a b c : Ann) :
    (a.merge (some b)).merge (some c) = a.merge (some (b.merge (some c))) := by
  simp only [Ann.merge, setUnion]
  congr 1
  · exact Bool.or_assoc _ _ _
  · (repeat' split) <;> omega
  · funext i; exact Bool.or_assoc _ _ _
  · exact Bool.or_assoc _ _ _
  · funext p; exact Bool.or_assoc _ _ _

/-- Merging into the zero record copies `b` (the nil-map clone case). -/
theorem merge_from_empty (b : Ann) : ({} : Ann).merge (some b) = b := by
  cases b
  simp only [Ann.merge, setUnion, Bool.false_or]
  congr 1
  split <;> omega

end ValidationAnnotations
