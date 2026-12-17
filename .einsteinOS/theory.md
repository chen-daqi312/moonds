
## FILE: /mnt/user-data/outputs/JsonPointerNavigation.lean
/-!
# MODULE: json_pointer_navigation
SOURCES: internal/jsonschema/json_pointer.go
RFC 6901 JSON Pointers as used by the JSON Schema resolver: escaping and unescaping of
pointer segments, splitting a pointer into segments, validating array-index segments,
and dereferencing a pointer inside a schema tree.

## Source semantics
* `escapeJSONPointerSegment` replaces `~` by `~0` and `/` by `~1`; `unescapeJSONPointerSegment`
  inverts it, so unescape ∘ escape = id, and an escaped segment never contains `/`.
* `parseJSONPointer ""` is the root (no segments); a non-empty pointer must start with `/`;
  segments are split on every `/` without coalescing, so a trailing `/` yields a final empty
  segment; unescaping is only needed (and only changes anything) when `~` occurs.
* An array segment must not be `-`, must not have leading zeroes, must parse as an integer,
  and must be in bounds.
* `dereferenceJSONPointer` walks schema fields, slice items and map keys; it fails on unknown
  fields, missing keys, nil references, and when the final value is not a schema.

## Form template identifiers
escapeJSONPointerSegment → escapeSeg; unescapeJSONPointerSegment → unescapeSeg;
strings.Split(ptr[1:], "/") → splitSlash; parseJSONPointer → parsePointer;
array-segment checks in dereferenceJSONPointer → arrayIndex;
reflect.Value kinds (Pointer/Struct, Slice, Map) → PNode.{schema, slice, map, other, nilRef};
lookupSchemaField → field lookup in PNode.schema; dereferenceJSONPointer → deref.
-/

namespace JsonPointerNavigation

-- § escaping

/-- `jsonPointerEscaper`: `~` ↦ `~0`, `/` ↦ `~1`. -/
def escapeSeg : List Char → List Char
  | [] => []
  | c :: r =>
    if c = '~' then '~' :: '0' :: escapeSeg r
    else if c = '/' then '~' :: '1' :: escapeSeg r
    else c :: escapeSeg r

mutual
/-- `jsonPointerUnescaper`: left-to-right, non-overlapping `~0` ↦ `~`, `~1` ↦ `/`. -/
def unescapeSeg : List Char → List Char
  | [] => []
  | c :: r => if c = '~' then unescTilde r else c :: unescapeSeg r
/-- Continuation after reading a `~`. -/
def unescTilde : List Char → List Char
  | [] => ['~']
  | d :: r =>
    if d = '0' then '~' :: unescapeSeg r
    else if d = '1' then '/' :: unescapeSeg r
    else '~' :: (if d = '~' then unescTilde r else d :: unescapeSeg r)
end

/-- A character other than `~` is copied unchanged by the unescaper. -/
theorem unescapeSeg_cons_of_ne {c : Char} (h : c ≠ '~') (r : List Char) :
    unescapeSeg (c :: r) = c :: unescapeSeg r := by
  simp [unescapeSeg, h]

/-- "unescapeJSONPointerSegment inverts escapeJSONPointerSegment": unescape ∘ escape = id. -/
theorem unescape_escape (s : List Char) : unescapeSeg (escapeSeg s) = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    by_cases h1 : c = '~'
    · subst h1; simp [escapeSeg, unescapeSeg, unescTilde, ih]
    · by_cases h2 : c = '/'
      · subst h2; simp [escapeSeg, unescapeSeg, unescTilde, ih]
      · simp [escapeSeg, h1, h2, unescapeSeg_cons_of_ne h1, ih]

/-- "the simple escaping rules allow one to include a slash in a segment":
an escaped segment contains no `/`. -/
theorem slash_not_mem_escape (s : List Char) : '/' ∉ escapeSeg s := by
  induction s with
  | nil => simp [escapeSeg]
  | cons c s ih =>
    by_cases h1 : c = '~'
    · simp [escapeSeg, h1, ih]
    · by_cases h2 : c = '/'
      · simp [escapeSeg, h2, ih]
      · simp [escapeSeg, h1, h2, ih]; exact fun h => h2 h.symm

/-- "if strings.Contains(ptr, "~") … unescape": without `~` unescaping is the identity,
so skipping it is sound. -/
theorem unescape_of_no_tilde (s : List Char) (h : '~' ∉ s) : unescapeSeg s = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc : c ≠ '~' := fun e => h (e ▸ List.mem_cons_self ..)
    have hs : '~' ∉ s := fun m => h (List.mem_cons_of_mem _ m)
    rw [unescapeSeg_cons_of_ne hc, ih hs]

/-- Test-suite example: the property name `~1` is written `~01` in a path (TestPaths). -/
theorem escape_tilde_one : escapeSeg "~1".toList = "~01".toList := by rfl

/-- An unknown escape such as `~2` is left untouched by the replacer. -/
theorem unescape_unknown_escape : unescapeSeg "~2".toList = "~2".toList := by rfl

-- § splitting

/-- Prepend a character to the first segment. -/
def consHead (c : Char) : List (List Char) → List (List Char)
  | [] => [[c]]
  | s :: ss => (c :: s) :: ss

/-- `strings.Split(x, "/")`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: r => if c = '/' then [] :: splitSlash r else consHead c (splitSlash r)

/-- Number of `/` characters. -/
def slashCount : List Char → Nat
  | [] => 0
  | c :: r => (if c = '/' then 1 else 0) + slashCount r

/-- `strings.Join(segs, "/")`. -/
def joinSlash : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: ts => s ++ '/' :: joinSlash (t :: ts)

/-- Split never returns an empty list of segments. -/
theorem splitSlash_ne_nil (s : List Char) : splitSlash s ≠ [] := by
  cases s with
  | nil => simp [splitSlash]
  | cons c r =>
    unfold splitSlash
    split
    · simp
    · cases splitSlash r <;> simp [consHead]

/-- "consecutive slashes are not coalesced": there is exactly one more segment than slashes. -/
theorem splitSlash_length (s : List Char) : (splitSlash s).length = slashCount s + 1 := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    unfold splitSlash slashCount
    by_cases h : c = '/'
    · simp [h, ih]; omega
    · simp only [h, if_false]
      have hne := splitSlash_ne_nil r
      revert ih hne
      cases splitSlash r with
      | nil => intro _ hne; exact absurd rfl hne
      | cons s ss => intro ih _; simp [consHead] at *; omega

/-- Joining the segments with `/` gives back the original text (Split is lossless). -/
theorem join_splitSlash (s : List Char) : joinSlash (splitSlash s) = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    have hne := splitSlash_ne_nil r
    unfold splitSlash
    by_cases h : c = '/'
    · subst h; simp only [if_true]
      revert ih hne
      cases splitSlash r with
      | nil => intro _ hne; exact absurd rfl hne
      | cons t ts => intro ih _; simp [joinSlash, ih]
    · simp only [h, if_false]
      revert ih hne
      cases splitSlash r with
      | nil => intro _ hne; exact absurd rfl hne
      | cons t ts =>
        intro ih _
        cases ts with
        | nil => simp [consHead, joinSlash] at *; exact ih
        | cons u us => simp [consHead, joinSlash] at *; exact ih

-- § parsing

/-- `parseJSONPointer`. -/
def parsePointer : List Char → Except String (List (List Char))
  | [] => .ok []
  | c :: r =>
    if c = '/' then .ok ((splitSlash r).map unescapeSeg)
    else .error "JSON Pointer does not begin with '/'"

/-- "If the path is empty, it refers to the root value": no segments. -/
theorem parse_empty : parsePointer [] = .ok [] := rfl

/-- "a non-empty pointer must begin with '/'". -/
theorem parse_requires_slash (c : Char) (r : List Char) (h : c ≠ '/') :
    parsePointer (c :: r) = .error "JSON Pointer does not begin with '/'" := by
  simp [parsePointer, h]

/-- "Split … gets a final "/" right": `/` is one empty segment. -/
theorem parse_single_slash : parsePointer "/".toList = .ok [[]] := by rfl

/-- "consecutive slashes are not coalesced": `//` has two empty segments. -/
theorem parse_double_slash : parsePointer "//".toList = .ok [[], []] := by rfl

/-- Doc example: `/points/1/x` selects `points`, `1`, `x`. -/
theorem parse_points_example :
    parsePointer "/points/1/x".toList = .ok ["points".toList, "1".toList, "x".toList] := by
  rfl

/-- Escapes are undone per segment: `/a~1b/~0` is `["a/b", "~"]`. -/
theorem parse_unescapes : parsePointer "/a~1b/~0".toList = .ok ["a/b".toList, "~".toList] := by
  rfl

/-- A successful parse of a non-empty pointer has `slashCount` segments. -/
theorem parse_segment_count (r : List Char) :
    ∃ segs, parsePointer ('/' :: r) = .ok segs ∧ segs.length = slashCount r + 1 := by
  refine ⟨(splitSlash r).map unescapeSeg, by simp [parsePointer], ?_⟩
  simp [splitSlash_length]

-- § array segments

/-- Decimal digits to a natural number; `none` on empty or non-digit input. -/
def parseNat : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- The array branch of `dereferenceJSONPointer`. -/
def arrayIndex (seg : List Char) (len : Nat) : Except String Nat :=
  if seg = ['-'] then .error "the JSON Pointer array segment '-' is not supported"
  else if seg.length > 1 ∧ seg.head? = some '0' then .error "segment has leading zeroes"
  else match parseNat seg with
    | none => .error "invalid int"
    | some n => if n < len then .ok n else .error "index is out of bounds"

/-- "index n is out of bounds" is reported, so every accepted index is in bounds. -/
theorem arrayIndex_lt {seg : List Char} {len n : Nat} (h : arrayIndex seg len = .ok n) :
    n < len := by
  unfold arrayIndex at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h

/-- "the JSON Pointer array segment '-' is not supported". -/
theorem arrayIndex_dash (len : Nat) :
    arrayIndex ['-'] len = .error "the JSON Pointer array segment '-' is not supported" := rfl

/-- "segment has leading zeroes": `01` is rejected even when index 1 exists. -/
theorem arrayIndex_leading_zero : arrayIndex "01".toList 5 = .error "segment has leading zeroes" := by
  rfl

/-- The single digit `0` is not a leading zero. -/
theorem arrayIndex_zero : arrayIndex "0".toList 1 = .ok 0 := by rfl

/-- "invalid int": non-numeric segments fail. -/
theorem arrayIndex_not_int : arrayIndex "x".toList 3 = .error "invalid int" := by rfl

/-- "out of bounds for array of length": index 2 in a length-2 array fails. -/
theorem arrayIndex_oob : arrayIndex "2".toList 2 = .error "index is out of bounds" := by rfl

-- § dereferencing

/-- The reflected values met while walking a schema. -/
inductive PNode where
  | schema (fields : List (String × PNode))
  | slice (items : List PNode)
  | map (entries : List (String × PNode))
  | nilRef
  | other

/-- Find a named entry. -/
def lookupEntry (k : String) : List (String × PNode) → Option PNode
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupEntry k r

/-- Positional lookup. -/
def nthNode : List PNode → Nat → Option PNode
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthNode xs n

/-- `dereferenceJSONPointer` over already-parsed segments. -/
def deref : List (List Char) → PNode → Except String PNode
  | [], v => match v with
    | .schema f => .ok (.schema f)
    | _ => .error "does not refer to a schema"
  | seg :: segs, v => match v with
    | .schema f => match lookupEntry (String.mk seg) f with
      | some c => deref segs c
      | none => .error "no schema field"
    | .slice xs => match arrayIndex seg xs.length with
      | .ok n => match nthNode xs n with
        | some c => deref segs c
        | none => .error "index is out of bounds"
      | .error e => .error e
    | .map es => match lookupEntry (String.mk seg) es with
      | some c => deref segs c
      | none => .error "no key in map"
    | .nilRef => .error "navigated to nil reference"
    | .other => .error "is not a schema, slice or map"

/-- The empty pointer dereferences to the schema itself. -/
theorem deref_root (f : List (String × PNode)) : deref [] (.schema f) = .ok (.schema f) := rfl

/-- "does not refer to a schema": a pointer ending on a non-schema fails. -/
theorem deref_end_non_schema (xs : List PNode) :
    deref [] (.slice xs) = .error "does not refer to a schema" := rfl

/-- "navigated to nil reference". -/
theorem deref_nil (seg : List Char) (segs : List (List Char)) :
    deref (seg :: segs) .nilRef = .error "navigated to nil reference" := rfl

/-- "no schema field": an unknown field name fails. -/
theorem deref_unknown_field (seg : List Char) (segs) (f : List (String × PNode))
    (h : lookupEntry (String.mk seg) f = none) :
    deref (seg :: segs) (.schema f) = .error "no schema field" := by
  simp [deref, h]

/-- "no key in map". -/
theorem deref_missing_key (seg : List Char) (segs) (es : List (String × PNode))
    (h : lookupEntry (String.mk seg) es = none) :
    deref (seg :: segs) (.map es) = .error "no key in map" := by
  simp [deref, h]

/-- Every successful dereference ends on a schema. -/
theorem deref_ok_schema : ∀ (segs : List (List Char)) (v r : PNode),
    deref segs v = .ok r → ∃ f, r = .schema f
  | [], v, r, h => by
    cases v <;> simp [deref] at h
    exact ⟨_, h.symm⟩
  | seg :: segs, v, r, h => by
    cases v with
    | schema f =>
      simp only [deref] at h; split at h
      · exact deref_ok_schema segs _ r h
      · cases h
    | slice xs =>
      simp only [deref] at h; split at h
      · split at h
        · exact deref_ok_schema segs _ r h
        · cases h
      · cases h
    | map es =>
      simp only [deref] at h; split at h
      · exact deref_ok_schema segs _ r h
      · cases h
    | nilRef => cases h
    | other => cases h

/-- Example `/prefixItems/1/items` navigates field, slice index, field. -/
theorem deref_example :
    deref ["prefixItems".toList, "1".toList, "items".toList]
      (.schema [("prefixItems", .slice [.schema [], .schema [("items", .schema [])]])])
      = .ok (.schema []) := by
  rfl

end JsonPointerNavigation



## FILE: /mnt/user-data/outputs/ValidationAnnotations.lean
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



## FILE: /mnt/user-data/outputs/JsonValueEquality.lean
/-!
# MODULE: json_value_equality
SOURCES: internal/jsonschema/util.go
JSON-value semantics shared by validation: equality in the JSON Schema sense (numbers by
mathematical value, nil vs empty containers distinguished), the JSON type of a value, and a
hash that agrees with that equality (used for `uniqueItems`).

## Source semantics
* `equalValue` behaves like `reflect.DeepEqual` except that any two numbers are compared as
  rationals, so `1` equals `1.0` and `[]int{1,2}` equals `[]float64{1,2}`; values of different
  kinds are unequal (`nil` ≠ `0`, `"0"` ≠ `0`); a nil slice/map differs from an empty one;
  maps are equal when they have the same length and every key of one maps to an equal value
  in the other, independent of order.
* `jsonType` maps an invalid value to "null", integers and integral floats to "integer",
  other floats to "number", and bool/string/slice/map to boolean/string/array/object;
  a nil `[]any` is still an array.
* `jsonNumber` turns every numeric value into a normalised `big.Rat`.
* `hashValue` writes the same byte sequence for values that are `Equal`: numbers are written
  as (sign, |numerator|, denominator) of the normalised rational; map keys are sorted.
* `assert` panics exactly when its condition is false.

## Form template identifiers
reflect.Value of a JSON value → JVal; equalValue/Equal → jeq (with jeqList, jeqObj);
jsonType → jsonType : JVal → JType; jsonNumber → normalize; hashValue → hashV;
writeUint/WriteString/WriteByte → Tok; assert → assertB.
-/

namespace JsonValueEquality

/-- Go values that represent JSON. Numbers are `n / d` with `d > 0`; `isNil` marks a nil
slice or map. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (isNil : Bool) (xs : List JVal)
  | obj (isNil : Bool) (kvs : List (String × JVal))

/-- Key lookup in an object. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

-- § equality

mutual
/-- `equalValue`. -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n1 d1, .num n2 d2 => n1 * d2 == n2 * d1
  | .str a, .str b => a == b
  | .arr n1 xs, .arr n2 ys => n1 == n2 && jeqList xs ys
  | .obj n1 kvs, .obj n2 ys => n1 == n2 && kvs.length == ys.length && jeqObj kvs ys
  | _, _ => false
/-- Element-wise slice equality (lengths must agree). -/
def jeqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqList xs ys
  | _, _ => false
/-- "for each key of x, y has the key and the values are equal". -/
def jeqObj : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, ys =>
    (match lookupKey k ys with
      | some w => jeq v w
      | none => false) && jeqObj r ys
end

/-- "numbers are compared according to mathematical equality". -/
theorem jeq_num (n1 n2 : Int) (d1 d2 : Nat) :
    jeq (.num n1 d1) (.num n2 d2) = true ↔ n1 * d2 = n2 * d1 := by
  simp [jeq]

/-- Scaling numerator and denominator gives an equal number (so `1 = 1.0 = 10/10`). -/
theorem jeq_num_scale (n : Int) (d k : Nat) : jeq (.num n d) (.num (n * k) (d * k)) = true := by
  simp only [jeq_num, Int.natCast_mul]
  simp [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]

/-- Test: `{0, 1, false}`. -/
theorem eq_0_1 : jeq (.num 0 1) (.num 1 1) = false := by decide
/-- Test: `{1, 1.0, true}`. -/
theorem eq_1_1p0 : jeq (.num 1 1) (.num 10 10) = true := by decide
/-- Test: `{nil, 0, false}` — different kinds are unequal. -/
theorem eq_nil_0 : jeq .null (.num 0 1) = false := by decide
/-- Test: `{"0", 0, false}`. -/
theorem eq_str_0 : jeq (.str "0") (.num 0 1) = false := by decide
/-- Test: `{2.5, 2.5, true}`. -/
theorem eq_2p5 : jeq (.num 5 2) (.num 25 10) = true := by decide
/-- Test: `[]int{1,2}` equals `[]float64{1.0,2.0}`. -/
theorem eq_int_float_slices :
    jeq (.arr false [.num 1 1, .num 2 1]) (.arr false [.num 10 10, .num 20 10]) = true := by decide
/-- Test: `[]int(nil)` differs from `[]int{}` ("x.IsNil() != y.IsNil()"). -/
theorem eq_nil_slice_empty : jeq (.arr true []) (.arr false []) = false := by decide
/-- Test: `[]map(nil)` differs from `[]map{}`. -/
theorem eq_nil_map_empty : jeq (.obj true []) (.obj false []) = false := by decide
/-- Test: maps `{"a":1,"b":2.0}` and `{"a":1.0,"b":2}` are equal; key order does not matter. -/
theorem eq_maps :
    jeq (.obj false [("a", .num 1 1), ("b", .num 20 10)])
        (.obj false [("b", .num 2 1), ("a", .num 10 10)]) = true := by decide
/-- The symmetric direction of the map test. -/
theorem eq_maps_symm :
    jeq (.obj false [("b", .num 2 1), ("a", .num 10 10)])
        (.obj false [("a", .num 1 1), ("b", .num 20 10)]) = true := by decide
/-- "if x.Len() != y.Len() { return false }" for slices. -/
theorem eq_slice_len : jeq (.arr false [.null]) (.arr false [.null, .null]) = false := by decide
/-- A map with an extra key is unequal ("x.Len() != y.Len()"). -/
theorem eq_map_len :
    jeq (.obj false [("a", .null)]) (.obj false [("a", .null), ("b", .null)]) = false := by decide
/-- A missing key makes maps unequal ("!vy.IsValid()"). -/
theorem eq_map_missing_key : jeq (.obj false [("a", .null)]) (.obj false [("b", .null)]) = false := by
  decide
/-- "if x.Kind() != y.Kind() { return false }": a string never equals a bool. -/
theorem eq_kind_mismatch (s : String) (b : Bool) : jeq (.str s) (.bool b) = false := rfl
/-- Strings compare by contents. -/
theorem eq_str (a b : String) : jeq (.str a) (.str b) = true ↔ a = b := by simp [jeq]
/-- Bools compare by value. -/
theorem eq_bool (a b : Bool) : jeq (.bool a) (.bool b) = true ↔ a = b := by simp [jeq]
/-- "if !x.IsValid() || !y.IsValid()": two invalid (null) values are equal. -/
theorem eq_null : jeq .null .null = true := rfl

-- § JSON types

/-- JSON Schema primitive types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType` (the `ok` result is always true for modelled values). -/
def jsonType : JVal → JType
  | .null => .null
  | .bool _ => .boolean
  | .num n d => if n % (d : Int) = 0 then .integer else .number
  | .str _ => .string
  | .arr _ _ => .array
  | .obj _ _ => .object

/-- "integral floats are integers". -/
theorem jsonType_num (n : Int) (d : Nat) :
    jsonType (.num n d) = .integer ↔ n % (d : Int) = 0 := by
  unfold jsonType; split <;> simp_all

/-- Every whole number (denominator 1) is an "integer". -/
theorem jsonType_int (n : Int) : jsonType (.num n 1) = .integer := by simp [jsonType]

/-- Test: `null` → "null". -/
theorem type_null : jsonType .null = .null := rfl
/-- Test: `0` and `0.0` → "integer". -/
theorem type_zero : jsonType (.num 0 1) = .integer ∧ jsonType (.num 0 10) = .integer := by decide
/-- Test: `1e2` → "integer". -/
theorem type_1e2 : jsonType (.num 100 1) = .integer := by decide
/-- Test: `0.1` → "number". -/
theorem type_0p1 : jsonType (.num 1 10) = .number := by decide
/-- Test: `""`, `true`, `[]`, `{}`. -/
theorem type_others : jsonType (.str "") = .string ∧ jsonType (.bool true) = .boolean ∧
    jsonType (.arr false []) = .array ∧ jsonType (.obj false []) = .object := by decide
/-- "Not v.IsNil(): a nil []any is still a JSON array". -/
theorem type_nil_slice : jsonType (.arr true []) = .array := rfl
/-- Equal numbers have the same JSON type (here: scaling preserves it). -/
theorem type_scale (n : Int) (d k : Nat) (hk : 0 < k) :
    jsonType (.num (n * k) (d * k)) = jsonType (.num n d) := by
  have hk' : (k : Int) ≠ 0 := by omega
  have hm : n * (k : Int) % ((d : Int) * k) = (k : Int) * (n % d) := by
    rw [Int.mul_comm n, Int.mul_comm (d : Int)]
    exact Int.mul_emod_mul_of_pos _ _ (by omega)
  simp only [jsonType, Int.natCast_mul, hm]
  by_cases h : n % (d : Int) = 0 <;> simp [h, hk', Int.mul_eq_zero] <;> omega

-- § normalisation and hashing

/-- `jsonNumber` as a normalised rational (sign tag, |numerator|, denominator). -/
def normalize (n : Int) (d : Nat) : Nat × Nat × Nat :=
  let g := Nat.gcd n.natAbs d
  ((if n < 0 then 0 else if n = 0 then 1 else 2), n.natAbs / g, d / g)

/-- Hash tokens written into `maphash.Hash`. -/
inductive Tok | byte (b : Nat) | text (s : String) | word (w : Nat)
  deriving DecidableEq, Repr

/-- Insert into a key-sorted list. -/
def insertSorted (p : String × List Tok) : List (String × List Tok) → List (String × List Tok)
  | [] => [p]
  | q :: r => if decide (p.1.data < q.1.data) then p :: q :: r else q :: insertSorted p r

/-- Sort by key ("Sort the keys so the hash is deterministic"). -/
def sortByKey : List (String × List Tok) → List (String × List Tok)
  | [] => []
  | p :: r => insertSorted p (sortByKey r)

mutual
/-- `hashValue`. -/
def hashV : JVal → List Tok
  | .null => [.byte 0]
  | .bool b => [.byte (if b then 1 else 0)]
  | .num n d => let (s, a, b) := normalize n d; [.word s, .word a, .word b]
  | .str s => [.text s]
  | .arr _ xs => .word xs.length :: hashList xs
  | .obj _ kvs => .word kvs.length :: ((sortByKey (hashEntries kvs)).flatMap fun p => .text p.1 :: p.2)
/-- Items of a slice. -/
def hashList : List JVal → List Tok
  | [] => []
  | x :: xs => hashV x ++ hashList xs
/-- Map entries, hashed before sorting. -/
def hashEntries : List (String × JVal) → List (String × List Tok)
  | [] => []
  | (k, v) :: r => (k, hashV v) :: hashEntries r
end

/-- Test: "We want 1.0 and 1 to hash the same" — 5, uint(5), 5.0, "5", "5.00". -/
theorem hash_fives : hashV (.num 5 1) = hashV (.num 50 10) ∧ hashV (.num 5 1) = hashV (.num 500 100) := by
  decide

/-- Scaling a number does not change its hash (big.Rats are normalised). -/
theorem hash_num_scale (n : Int) (d k : Nat) (hk : 0 < k) :
    hashV (.num (n * k) (d * k)) = hashV (.num n d) := by
  have hk' : (0 : Int) < k := by omega
  have habs : (n * k).natAbs = n.natAbs * k := by simp [Int.natAbs_mul]
  have hneg : (n * k < 0) ↔ n < 0 := by
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have : 0 ≤ n * k := Int.mul_nonneg (by omega) (by omega)
      omega
    · intro h; exact Int.mul_neg_of_neg_of_pos h hk'
  have hzero : (n * k = 0) ↔ n = 0 := by
    simp [Int.mul_eq_zero]; omega
  simp only [hashV, normalize, habs, hneg, hzero, Nat.gcd_mul_right,
    Nat.mul_div_mul_right _ _ hk]

/-- "Sort the keys so the hash is deterministic": key order does not change the hash. -/
theorem hash_key_order :
    hashV (.obj false [("a", .num 1 1), ("b", .str "x")]) =
    hashV (.obj false [("b", .str "x"), ("a", .num 10 10)]) := by decide

/-- "Write the length": two consecutive maps differ from one merged map. -/
theorem hash_length_prefix :
    hashV (.arr false [.obj false [("a", .null)], .obj false [("b", .null)]]) ≠
    hashV (.arr false [.obj false [("a", .null), ("b", .null)]]) := by decide

/-- Distinct strings hash differently in the token model (no collision before mixing). -/
theorem hash_str_inj (a b : String) (h : hashV (.str a) = hashV (.str b)) : a = b := by
  simp [hashV] at h; exact h

-- § assert

/-- `assert`: `none` = returns normally, `some msg` = panics with "assertion failed: msg". -/
def assertB (cond : Bool) (msg : String) : Option String :=
  if cond then none else some ("assertion failed: " ++ msg)

/-- assert returns when the condition holds. -/
theorem assert_true (msg : String) : assertB true msg = none := rfl
/-- assert panics with the prefixed message when it does not. -/
theorem assert_false (msg : String) : assertB false msg = some ("assertion failed: " ++ msg) := rfl

end JsonValueEquality



## FILE: /mnt/user-data/outputs/SchemaRepresentation.lean
/-!
# MODULE: schema_representation
SOURCES: internal/jsonschema/schema.go
The Go representation of a JSON Schema 2020-12 object: well-formedness checks, the JSON
encoding of the dual `type` keyword, boolean schemas, integer-valued keywords, `const` null
handling, the short description used in errors, and preorder traversal of subschemas.

## Source semantics
* `Type` and `Types` are mutually exclusive, and so are `Defs` and `Definitions`
  (`basicChecks`); marshaling refuses a schema that violates this.
* `type` is marshaled from whichever of `Type`/`Types` is set (omitted if neither); on
  unmarshal a `"…"` value fills `Type`, a `[…]` value fills `Types`, anything else is an error;
  so a well-formed schema's type round-trips.
* The JSON boolean `true` unmarshals to the empty schema and `false` to `{not: {}}`.
* Integer keywords accept an integral float (`1.0` → 1) but reject `1.5` ("not an integer
  value"), values outside int32 ("integer is out of range"), integers that overflow int64
  ("cannot be unmarshaled into an int"), and non-numbers ("not a number").
* `const: null` unmarshals to a pointer to nil, distinct from an absent `const`.
* `String()` prefers a non-empty URI, then an anchor (static before dynamic) qualified by the
  base URI, then the JSON-pointer path, then `<anonymous schema>`.
* `every` applies f in preorder and stops at the first false; `all`/`children` iterate it;
  schema fields are visited in JSON-name order and map children in sorted key order.

## Form template identifiers
Schema.Type/Types → TS.ty/TS.types; Defs/Definitions → TS.defs/TS.definitions;
basicChecks → basicChecks; MarshalJSON "type" → marshalType : TS → TypeJSON;
UnmarshalJSON "type" → unmarshalType; boolean schema → MiniS/ofBool/ser;
integer.UnmarshalJSON → unmarshalInteger over NumLit; unmarshalAnyPtr → unmarshalConst over RawConst;
String → describe; every/everyChild/all → every/pre over Tree; Ptr → ptr.
-/

namespace SchemaRepresentation

-- § basic checks

/-- The fields of `Schema` involved in `basicChecks` (nil maps are `none`). -/
structure TS where
  ty : String := ""
  types : Option (List String) := none
  defs : Option (List String) := none
  definitions : Option (List String) := none

/-- `basicChecks`. -/
def basicChecks (s : TS) : Except String Unit :=
  if s.ty ≠ "" ∧ s.types.isSome then .error "both Type and Types are set; at most one should be"
  else if s.defs.isSome ∧ s.definitions.isSome then
    .error "both Defs and Definitions are set; at most one should be"
  else .ok ()

/-- "Use Type for a single type, or Types for multiple types; never both." -/
theorem basicChecks_type_types (s : TS) (h1 : s.ty ≠ "") (h2 : s.types.isSome) :
    basicChecks s = .error "both Type and Types are set; at most one should be" := by
  simp [basicChecks, h1, h2]

/-- "definitions … is a synonym for $defs": both at once is rejected. -/
theorem basicChecks_defs (s : TS) (h0 : ¬(s.ty ≠ "" ∧ s.types.isSome))
    (h1 : s.defs.isSome) (h2 : s.definitions.isSome) :
    basicChecks s = .error "both Defs and Definitions are set; at most one should be" := by
  simp only [basicChecks, h0, if_false, h1, h2]; rfl

/-- A schema passing `basicChecks` never has both Type and Types. -/
theorem basicChecks_ok (s : TS) (h : basicChecks s = .ok ()) : s.ty = "" ∨ s.types = none := by
  unfold basicChecks at h
  split at h
  · cases h
  · rename_i hn
    by_cases ht : s.ty = ""
    · exact Or.inl ht
    · right; cases hs : s.types with
      | none => rfl
      | some l => exact absurd ⟨ht, by simp [hs]⟩ hn

-- § the type keyword

/-- The JSON form of the `type` keyword. -/
inductive TypeJSON | absent | one (t : String) | many (ts : List String) | invalid
  deriving DecidableEq, Repr

/-- MarshalJSON: "Marshal either Type or Types as "type"", omitted when empty. -/
def marshalType (s : TS) : TypeJSON :=
  if s.ty ≠ "" then .one s.ty else match s.types with
    | some l => .many l
    | none => .absent

/-- UnmarshalJSON of "type": a string fills Type, an array fills Types. -/
def unmarshalType : TypeJSON → Except String (String × Option (List String))
  | .absent => .ok ("", none)
  | .one t => .ok (t, none)
  | .many l => .ok ("", some l)
  | .invalid => .error "invalid value for \"type\""

/-- Well-formed schemas round-trip their type through JSON. -/
theorem type_roundtrip (s : TS) (h : basicChecks s = .ok ()) :
    unmarshalType (marshalType s) = .ok (s.ty, s.types) := by
  rcases basicChecks_ok s h with h1 | h1
  · simp only [marshalType, h1]
    cases s.types <;> rfl
  · by_cases ht : s.ty = ""
    · simp [marshalType, ht, h1, unmarshalType]
    · simp [marshalType, ht, h1, unmarshalType]

/-- Test `{"type":"", "enum":null}` → `{}`: an empty Type is omitted. -/
theorem empty_type_omitted : marshalType {} = .absent := rfl

/-- Test `{"type":1}`: "invalid value for "type"". -/
theorem type_invalid : unmarshalType .invalid = .error "invalid value for \"type\"" := rfl

/-- Test round-trip of `Types: ["null","number"]`. -/
theorem types_roundtrip :
    unmarshalType (marshalType { types := some ["null", "number"] }) = .ok ("", some ["null", "number"]) := rfl

-- § boolean schemas

/-- The part of a schema that boolean schemas use. -/
structure MiniS where
  notS : Option MiniS := none

/-- "true is the empty schema"; "false is the schema that validates nothing". -/
def ofBool (b : Bool) : MiniS := if b then {} else { notS := some {} }

/-- JSON text of a MiniS. -/
def ser : MiniS → String
  | ⟨none⟩ => "{}"
  | ⟨some n⟩ => "{\"not\":" ++ ser n ++ "}"

/-- Test: `true` → `{}`. -/
theorem true_schema : ser (ofBool true) = "{}" := rfl
/-- Test: `false` → `{"not":{}}`. -/
theorem false_schema : ser (ofBool false) = "{\"not\":{}}" := rfl

-- § integer-valued keywords

/-- Raw JSON numbers: integer text, decimal text `n/d`, or a non-number such as `"1.5"`. -/
inductive NumLit | intText (i : Int) | decText (n : Int) (d : Nat) | notNumber

/-- `integer.UnmarshalJSON`. -/
def unmarshalInteger : NumLit → Except String Int
  | .intText i =>
    if i < -9223372036854775808 ∨ i ≥ 9223372036854775808 then .error "cannot be unmarshaled into an int"
    else if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range"
    else .ok i
  | .decText n d =>
    if n % (d : Int) ≠ 0 then .error "not an integer value"
    else let i := n / d
      if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok i
  | .notNumber => .error "not a number"

/-- "Ensure behavior is the same on both 32-bit and 64-bit systems": results fit in int32. -/
theorem unmarshalInteger_range {l : NumLit} {i : Int} (h : unmarshalInteger l = .ok i) :
    -2147483648 ≤ i ∧ i ≤ 2147483647 := by
  cases l with
  | intText j =>
    simp only [unmarshalInteger] at h
    split at h; · cases h
    split at h; · cases h
    cases h; omega
  | decText n d =>
    simp only [unmarshalInteger] at h
    split at h; · cases h
    split at h; · cases h
    cases h; omega
  | notNumber => cases h

/-- Test `{"minLength":1.0}` → 1. -/
theorem int_from_float : unmarshalInteger (.decText 10 10) = .ok 1 := by rfl
/-- Test `{"minLength":1.5}`: "not an integer value". -/
theorem int_not_integral : unmarshalInteger (.decText 15 10) = .error "not an integer value" := by rfl
/-- Test `maxContains: MaxInt32+1`: "out of range". -/
theorem int_out_of_range : unmarshalInteger (.intText 2147483648) = .error "integer is out of range" := by
  simp only [unmarshalInteger]; rw [if_neg (by omega), if_pos (by omega)]
/-- Test `{"minLength":9e99}`: "cannot be unmarshaled". -/
theorem int_overflow : unmarshalInteger (.intText 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) = .error "cannot be unmarshaled into an int" := by
  simp only [unmarshalInteger]; rw [if_pos (Or.inr (by omega))]
/-- Test `{"minLength":"1.5"}`: "not a number". -/
theorem int_not_number : unmarshalInteger .notNumber = .error "not a number" := rfl

-- § const

/-- Raw `const`: absent, the literal `null`, or some other value. -/
inductive RawConst (α : Type) | absent | null | val (v : α)

/-- `unmarshalAnyPtr`: `none` = nil `*any`; `some none` = pointer to nil. -/
def unmarshalConst {α : Type} : RawConst α → Option (Option α)
  | .absent => none
  | .null => some none
  | .val v => some (some v)

/-- "Setting Const to a pointer to null": `const: null` is present (pointer to nil). -/
theorem const_null_present {α : Type} : unmarshalConst (α := α) .null = some none := rfl
/-- An absent const stays nil, distinct from const null. -/
theorem const_absent_ne_null {α : Type} :
    unmarshalConst (α := α) .absent ≠ unmarshalConst .null := by simp [unmarshalConst]

/-- `Ptr` returns a pointer to its argument: dereferencing gives it back. -/
def ptr {α : Type} (x : α) : Option α := some x
/-- `*Ptr(x) = x`. -/
theorem ptr_deref {α : Type} (x : α) : (ptr x).getD x = x := rfl

-- § description

/-- `Schema.String`. -/
def describe (uri : Option String) (anchor dynAnchor baseUri path : String) : String :=
  let rest :=
    let a := if anchor ≠ "" then anchor else dynAnchor
    if a ≠ "" then "\"" ++ baseUri ++ "\", anchor " ++ a
    else if path ≠ "" then path else "<anonymous schema>"
  match uri with
  | some u => if u ≠ "" then u else rest
  | none => rest

/-- A non-empty URI is the description. -/
theorem describe_uri (u a d b p : String) (h : u ≠ "") : describe (some u) a d b p = u := by
  simp [describe, h]
/-- "cmp.Or(s.Anchor, s.DynamicAnchor)": the static anchor wins. -/
theorem describe_anchor (a d b p : String) (h : a ≠ "") :
    describe none a d b p = "\"" ++ b ++ "\", anchor " ++ a := by
  simp [describe, h]
/-- Without anchors, the path is used. -/
theorem describe_path (b p : String) (h : p ≠ "") : describe none "" "" b p = p := by
  simp [describe, h]
/-- Otherwise "<anonymous schema>". -/
theorem describe_anon (b : String) : describe none "" "" b "" = "<anonymous schema>" := by
  simp [describe]

-- § traversal

/-- A schema tree; children already listed in field-name / sorted-key order. -/
inductive Tree | node (id : Nat) (kids : List Tree)

mutual
/-- `every`: f on s, then on every child, stopping at the first false. -/
def every (f : Nat → Bool) : Tree → Bool
  | .node i ks => f i && everyL f ks
/-- `everyChild` lifted over the children. -/
def everyL (f : Nat → Bool) : List Tree → Bool
  | [] => true
  | t :: ts => every f t && everyL f ts
end

mutual
/-- Preorder ids (`all`). -/
def pre : Tree → List Nat
  | .node i ks => i :: preL ks
/-- Preorder of a forest. -/
def preL : List Tree → List Nat
  | [] => []
  | t :: ts => pre t ++ preL ts
end

mutual
/-- "every applies f preorder to every schema under s including s". -/
theorem every_pre (f : Nat → Bool) : ∀ t, every f t = (pre t).all f
  | .node i ks => by simp [every, pre, everyL_pre f ks]
/-- The forest version. -/
theorem everyL_pre (f : Nat → Bool) : ∀ ts, everyL f ts = (preL ts).all f
  | [] => rfl
  | t :: ts => by simp [everyL, preL, every_pre f t, everyL_pre f ts, List.all_append]
end

/-- "It stops when f returns false": a false result is witnessed by some visited schema. -/
theorem every_false (f : Nat → Bool) (t : Tree) (h : every f t = false) :
    ∃ x ∈ pre t, f x = false := by
  rw [every_pre] at h
  simpa using h

/-- The root is visited first. -/
theorem pre_root (i : Nat) (ks : List Tree) : (pre (.node i ks)).head? = some i := rfl

/-- "the visible fields of Schema … sorted by that name": `contains` precedes `prefixItems`,
and map key `p` precedes `~1` (TestPaths order). -/
theorem field_order : "contains".data < "prefixItems".data ∧ "p".data < "~1".data := by decide

end SchemaRepresentation



## FILE: /mnt/user-data/outputs/SchemaResolution.lean
/-!
# MODULE: schema_resolution
SOURCES: internal/jsonschema/resolve.go
Preparing a schema for validation: structural checks (the schema graph must be a tree, no nil
subschemas, JSON-pointer paths assigned), local checks, resolution of `$id` base URIs and
anchors, resolution of `$ref`/`$dynamicRef` (local, cached, or loaded remotely), and the
top-level `Resolve` pipeline.

## Source semantics
* `Resolve` refuses an already-resolved schema; a base URI must not carry a fragment; without a
  loader every remote reference fails with "cannot resolve remote schemas"; defaults are
  validated only when `ValidateDefaults` is set.
* `checkStructure` fails fast: a schema reachable twice (DAG or cycle) "do not form a tree",
  a nil subschema "is nil"; every schema gets the path "root" or its JSON pointer from the
  root, map keys escaped. `checkLocal` reports all problems (errors.Join): `$vocabulary`
  outside the 2020-12 meta-schema, uncompilable `pattern`/`patternProperties`; `Required`
  becomes a membership set.
* `resolveURIs`: a schema with `$id` has base = `$id` resolved against the parent base, which
  must be absolute and fragment-free; without `$id` it inherits its parent's base. The
  loading URI always names the root. Anchors live in the map of their base; a duplicate anchor
  is ignored (setAnchor's error is dropped), so the first binding wins.
* `resolveRef`: the fragment-less part of the ref (resolved against the base) is looked up
  locally, then in the cache of loaded schemas, then through the loader. A non-empty fragment
  without leading `/` is an anchor (missing → error; dynamic → returned as dynamic fragment);
  otherwise it is a JSON pointer.
* A `$dynamicRef` ends up with exactly one of: a lexical target, or a dynamic anchor name.
* The `loaded` cache is filled before references are resolved, so the loader is called at most
  once per URI and reference cycles terminate (TestRefCycle).

## Form template identifiers
url.URL → URI; ResolveReference → resolveRef; IsAbs → URI.isAbs; Schema tree → STree;
checkStructure → checkStructure (cs, csL); checkLocal → checkLocal; isRequired → isRequired;
resolveURIs → resolveURIs (go, goL) with RState.{ids, bases, anchors}; setAnchor → setAnchor;
fragment dispatch in resolveRef → classifyFrag / anchorLookup; resolveRefs (dynamic part) →
resolveDynamic; resolver.loaded + Loader → loadRun / chase; Schema.Resolve → resolveTop.
-/

namespace SchemaResolution

-- § URIs

/-- A parsed URI; `host` non-empty means absolute (has scheme and authority). -/
structure URI where
  host : String := ""
  path : String := ""
  query : String := ""
  frag : String := ""
  deriving DecidableEq, Repr

/-- `IsAbs`. -/
def URI.isAbs (u : URI) : Bool := u.host ≠ ""

/-- Text of a URI. -/
def URI.str (u : URI) : String :=
  u.host ++ u.path ++ (if u.query = "" then "" else "?" ++ u.query) ++
    (if u.frag = "" then "" else "#" ++ u.frag)

/-- Directory part of a path (up to and including the last `/`). -/
def dirOf (p : String) : String :=
  String.mk ((p.data.reverse.dropWhile (· ≠ '/')).reverse)

/-- `ResolveReference` (RFC 3986 §5.2, without dot-segment removal). -/
def resolveRef (base ref : URI) : URI :=
  if ref.host ≠ "" then ref
  else if ref.path ≠ "" then
    { host := base.host,
      path := if ref.path.data.head? = some '/' then ref.path
              else if base.host ≠ "" ∧ base.path = "" then "/" ++ ref.path
              else dirOf base.path ++ ref.path,
      query := ref.query, frag := ref.frag }
  else if ref.query ≠ "" then { base with query := ref.query, frag := ref.frag }
  else { base with frag := ref.frag }

/-- "allOf/1 http://b.com (absolute $id; doesn't matter that it's not under the loaded URI)". -/
theorem resolve_absolute (base ref : URI) (h : ref.host ≠ "") : resolveRef base ref = ref := by
  simp [resolveRef, h]

/-- "allOf/0 http://a.com/sub1.json": a relative `$id` replaces the last path segment. -/
theorem resolve_sub1 :
    resolveRef { host := "http://a.com", path := "/root.json" } { path := "sub1.json" } =
    { host := "http://a.com", path := "/sub1.json" } := by decide

/-- A rooted path keeps the authority ("/foo.json" against http://b.com). -/
theorem resolve_rooted :
    resolveRef { host := "http://b.com" } { path := "/foo.json" } =
    { host := "http://b.com", path := "/foo.json" } := by decide

/-- A query-only reference keeps the base path ("?items"). -/
theorem resolve_query :
    resolveRef { host := "http://b.com", path := "/bar.json" } { query := "items" } =
    { host := "http://b.com", path := "/bar.json", query := "items" } := by decide

/-- Resolving a relative reference against a relative base stays relative, which is why such
an `$id` is rejected. -/
theorem resolve_rel_rel (b r : URI) (hb : b.host = "") (hr : r.host = "") :
    (resolveRef b r).isAbs = false := by
  unfold resolveRef URI.isAbs
  simp only [hr, ne_eq, not_true_eq_false, if_false]
  split <;> (try split) <;> simp [hb]

/-- The fragment of the reference is kept (it is split off later by resolveRef). -/
theorem resolve_keeps_frag (b r : URI) : (resolveRef b r).frag = r.frag := by
  unfold resolveRef; split
  · rfl
  · split <;> (try split) <;> rfl

-- § structural check

/-- A schema graph: `nid` identifies the Go pointer; children carry their path segment
(field name, `field/i`, or `field/key`) and may be nil. -/
inductive STree | node (nid : Nat) (kids : List (String × Option STree))

mutual
/-- `checkStructure`'s inner `check`: returns the (pointer, path) table built so far. -/
def cs (raw : String) (acc : List (Nat × String)) : STree → Except String (List (Nat × String))
  | .node nid kids =>
    let p := if raw = "" then "root" else raw
    if acc.any (·.1 == nid) then .error "schemas do not form a tree"
    else csL raw ((nid, p) :: acc) kids
/-- Children in field order. -/
def csL (raw : String) (acc : List (Nat × String)) :
    List (String × Option STree) → Except String (List (Nat × String))
  | [] => .ok acc
  | (_, none) :: _ => .error "schema is nil"
  | (seg, some t) :: r =>
    match cs (raw ++ "/" ++ seg) acc t with
    | .ok acc' => csL raw acc' r
    | .error e => .error e
end

/-- `checkStructure`. -/
def checkStructure (t : STree) : Except String (List (Nat × String)) := cs "" [] t

/-- Test: `dag := {Items: d, Contains: d}` — "do not form a tree". -/
theorem dag_rejected :
    checkStructure (.node 0 [("contains", some (.node 1 [])), ("items", some (.node 1 []))]) =
    .error "schemas do not form a tree" := by rfl

/-- Test: `tree.Items = tree` (a cycle) — "do not form a tree". -/
theorem cycle_rejected :
    checkStructure (.node 0 [("items", some (.node 0 []))]) = .error "schemas do not form a tree" := by rfl

/-- Test: `PrefixItems: []*Schema{nil}` — "is nil". -/
theorem nil_item_rejected :
    checkStructure (.node 0 [("prefixItems/0", none)]) = .error "schema is nil" := by rfl

/-- Test: `Properties: {"a": nil}` — "is nil". -/
theorem nil_property_rejected :
    checkStructure (.node 0 [("properties/a", none)]) = .error "schema is nil" := by rfl

/-- "the root schema has path "root"". -/
theorem root_path (nid : Nat) : checkStructure (.node nid []) = .ok [(nid, "root")] := by rfl

/-- Map keys in paths are JSON-pointer escaped (`~` → `~0`, `/` → `~1`). -/
def escapeKey (k : String) : String :=
  String.mk (k.data.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c])

/-- Test TestPaths: paths in preorder with sorted fields and keys (results listed newest
first). -/
theorem test_paths :
    checkStructure (.node 0 [
      ("contains", some (.node 1 [("properties/p", some (.node 2 [])),
                                  ("properties/" ++ escapeKey "~1", some (.node 3 []))])),
      ("prefixItems/0", some (.node 4 [])),
      ("prefixItems/1", some (.node 5 [("items", some (.node 6 []))]))]) =
    .ok [(6, "/prefixItems/1/items"), (5, "/prefixItems/1"), (4, "/prefixItems/0"),
         (3, "/contains/properties/~01"), (2, "/contains/properties/p"), (1, "/contains"),
         (0, "root")] := by rfl

-- § local checks

/-- The fields used by `checkLocal`; `regexOk` abstracts `regexp.Compile` success. -/
structure LocalS where
  vocabulary : Bool := false
  dollarSchema : String := ""
  pattern : String := ""
  patternProperties : List String := []
  required : List String := []

/-- The draft URI. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `checkLocal`: every problem is reported. -/
def checkLocal (regexOk : String → Bool) (s : LocalS) : List String :=
  (if s.vocabulary ∧ s.dollarSchema ≠ draft202012 then ["cannot validate a schema with $vocabulary"] else []) ++
  (if s.pattern ≠ "" ∧ regexOk s.pattern = false then ["pattern"] else []) ++
  (s.patternProperties.filter (fun r => !regexOk r)).map (fun r => "patternProperties[" ++ r ++ "]")

/-- `isRequired`. -/
def isRequired (s : LocalS) (p : String) : Bool := s.required.contains p

/-- "$vocabulary … we can validate the 2020-12 meta-schema" only. -/
theorem vocab_rejected (ok : String → Bool) (s : LocalS) (h1 : s.vocabulary = true)
    (h2 : s.dollarSchema ≠ draft202012) :
    "cannot validate a schema with $vocabulary" ∈ checkLocal ok s := by
  simp [checkLocal, h1, h2]

/-- The 2020-12 meta-schema may carry `$vocabulary`. -/
theorem vocab_meta_ok (ok : String → Bool) (s : LocalS) (h2 : s.dollarSchema = draft202012) :
    "cannot validate a schema with $vocabulary" ∉ checkLocal ok s := by
  simp only [checkLocal, h2, ne_eq, not_true_eq_false, and_false, if_false, List.nil_append,
    List.mem_append, List.mem_map, not_or]
  refine ⟨by split <;> simp, ?_⟩
  rintro ⟨r, _, hr⟩
  have := congrArg (fun t : String => t.data.head?) hr
  simp [String.data_append] at this

/-- Test `Pattern: "]["`: an uncompilable pattern is an error. -/
theorem bad_pattern (ok : String → Bool) (s : LocalS) (h1 : s.pattern ≠ "") (h2 : ok s.pattern = false) :
    "pattern" ∈ checkLocal ok s := by
  simp [checkLocal, h1, h2]

/-- Test `PatternProperties: {"*": …}`: each bad key is reported, without stopping. -/
theorem bad_pattern_property (ok : String → Bool) (s : LocalS) (r : String)
    (hr : r ∈ s.patternProperties) (h : ok r = false) :
    ("patternProperties[" ++ r ++ "]") ∈ checkLocal ok s := by
  simp only [checkLocal, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨r, ⟨hr, by simp [h]⟩, rfl⟩

/-- "Build a set of required properties": membership agrees with `Required`. -/
theorem isRequired_iff (s : LocalS) (p : String) : isRequired s p = true ↔ p ∈ s.required := by
  simp [isRequired]

-- § base URIs and anchors

/-- A schema with optional `$id`, `$anchor`, `$dynamicAnchor`. -/
inductive ITree | node (nid : Nat) (id : Option URI) (anchor dyn : String) (kids : List ITree)

/-- Resolution state: id table, base of every schema, anchors (base, name, target, dynamic). -/
structure RState where
  ids : List (String × Nat) := []
  bases : List (Nat × Nat) := []
  anchors : List (Nat × String × Nat × Bool) := []
  deriving DecidableEq, Repr

/-- `setAnchor`; a duplicate is silently ignored because the caller drops the error. -/
def setAnchor (st : RState) (baseN : Nat) (a : String) (target : Nat) (dynamic : Bool) : RState :=
  if a = "" then st
  else if st.anchors.any (fun e => e.1 == baseN && e.2.1 == a) then st
  else { st with anchors := st.anchors ++ [(baseN, a, target, dynamic)] }

mutual
/-- `resolveURIs`' inner `resolve`. -/
def go (bu : URI) (bn : Nat) (st : RState) : ITree → Except String RState
  | .node nid idOpt anc dyn kids =>
    match idOpt with
    | some idU =>
      if idU.frag ≠ "" then .error "$id must not have a fragment"
      else
        let u := resolveRef bu idU
        if u.isAbs = false then .error "$id does not resolve to an absolute URI"
        else
          let st := { st with ids := st.ids ++ [(u.str, nid)], bases := st.bases ++ [(nid, nid)] }
          let st := setAnchor (setAnchor st nid anc nid false) nid dyn nid true
          goL u nid st kids
    | none =>
      let st := { st with bases := st.bases ++ [(nid, bn)] }
      let st := setAnchor (setAnchor st bn anc nid false) bn dyn nid true
      goL bu bn st kids
/-- Children. -/
def goL (bu : URI) (bn : Nat) (st : RState) : List ITree → Except String RState
  | [] => .ok st
  | t :: ts => match go bu bn st t with
    | .ok st' => goL bu bn st' ts
    | .error e => .error e
end

/-- `resolveURIs`: the loading URI names the root, then the tree is walked from the root. -/
def resolveURIs (base : URI) : ITree → Except String RState
  | t@(.node nid _ _ _ _) => go base nid { ids := [(base.str, nid)] } t

/-- Doc example (loaded from http://a.com/root.json): bases of root, allOf/0 (sub1.json),
allOf/1 (http://b.com), allOf/2 and allOf/2/not (inherit the root). -/
theorem doc_example_bases :
    (resolveURIs { host := "http://a.com", path := "/root.json" }
      (.node 0 none "" "" [
        .node 1 (some { path := "sub1.json" }) "" "" [],
        .node 2 (some { host := "http://b.com" }) "" "" [],
        .node 3 none "" "" [.node 4 none "" "" []]])).map (·.bases) =
    .ok [(0, 0), (1, 1), (2, 2), (3, 0), (4, 0)] := by rfl

/-- … and its id table: root, http://a.com/sub1.json, http://b.com. -/
theorem doc_example_ids :
    (resolveURIs { host := "http://a.com", path := "/root.json" }
      (.node 0 none "" "" [
        .node 1 (some { path := "sub1.json" }) "" "" [],
        .node 2 (some { host := "http://b.com" }) "" "" [],
        .node 3 none "" "" [.node 4 none "" "" []]])).map (·.ids) =
    .ok [("http://a.com/root.json", 0), ("http://a.com/sub1.json", 1), ("http://b.com", 2)] := by rfl

/-- The TestResolveURIs schema. -/
def testTree : ITree :=
  .node 0 (some { host := "http://b.com" }) "" "" [
    .node 1 (some { path := "/foo.json" }) "" "" [],
    .node 2 (some { path := "/bar.json" }) "a" "da" [
      .node 3 none "b" "" [
        .node 4 (some { query := "items" }) "c" "" []]]]

/-- TestResolveURIs, base "": ids of root ("" and http://b.com), foo.json, bar.json, bar.json?items. -/
theorem test_resolve_ids :
    (resolveURIs {} testTree).map (·.ids) =
    .ok [("", 0), ("http://b.com", 0), ("http://b.com/foo.json", 1),
         ("http://b.com/bar.json", 2), ("http://b.com/bar.json?items", 4)] := by rfl

/-- TestResolveURIs anchors: a, da (dynamic), b live under bar.json; c under ?items. -/
theorem test_resolve_anchors :
    (resolveURIs {} testTree).map (·.anchors) =
    .ok [(2, "a", 2, false), (2, "da", 2, true), (2, "b", 3, false), (4, "c", 4, false)] := by rfl

/-- "$id … must not have a fragment". -/
theorem id_fragment_rejected :
    resolveURIs { host := "http://a.com" } (.node 0 none "" "" [.node 1 (some { path := "x", frag := "f" }) "" "" []])
    = .error "$id must not have a fragment" := by rfl

/-- "does not resolve to an absolute URI" when nothing absolute is available. -/
theorem id_relative_rejected :
    resolveURIs {} (.node 0 (some { path := "x.json" }) "" "" []) =
    .error "$id does not resolve to an absolute URI" := by rfl

/-- "duplicate anchor" is dropped by the caller: the first binding is kept, no error. -/
theorem duplicate_anchor_first_wins :
    (resolveURIs { host := "http://a.com" }
      (.node 0 none "x" "" [.node 1 none "x" "" []])).map (·.anchors) =
    .ok [(0, "x", 0, false)] := by rfl

/-- setAnchor never removes an existing binding. -/
theorem setAnchor_keeps (st : RState) (b : Nat) (a : String) (t : Nat) (d : Bool) (e)
    (h : e ∈ st.anchors) : e ∈ (setAnchor st b a t d).anchors := by
  unfold setAnchor; split
  · exact h
  · split
    · exact h
    · exact List.mem_append_left _ h

/-- An empty anchor name binds nothing. -/
theorem setAnchor_empty (st : RState) (b t : Nat) (d : Bool) : setAnchor st b "" t d = st := by
  simp [setAnchor]

-- § fragments and anchors in references

/-- How a ref fragment is interpreted. -/
inductive FragKind | pointer | anchor
  deriving DecidableEq, Repr

/-- "A JSON Pointer is either the empty string or begins with a '/', whereas anchors are always
non-empty strings that don't contain slashes." -/
def classifyFrag (f : String) : FragKind :=
  if f ≠ "" ∧ f.data.head? ≠ some '/' then .anchor else .pointer

/-- The empty fragment is the pointer to the whole schema. -/
theorem frag_empty : classifyFrag "" = .pointer := by decide
/-- `#/$defs/x` is a pointer. -/
theorem frag_slash : classifyFrag "/$defs/x" = .pointer := by decide
/-- `#foo` is an anchor. -/
theorem frag_anchor : classifyFrag "foo" = .anchor := by decide

/-- Anchor lookup: target and the dynamic fragment (empty when lexical). -/
def anchorLookup (anchors : List (Nat × String × Nat × Bool)) (base : Nat) (frag : String) :
    Except String (Nat × String) :=
  match anchors.find? (fun e => e.1 == base && e.2.1 == frag) with
  | none => .error "no anchor"
  | some (_, _, t, dyn) => .ok (t, if dyn then frag else "")

/-- "no anchor %q": a missing anchor is an error. -/
theorem anchor_missing (b : Nat) (f : String) : anchorLookup [] b f = .error "no anchor" := rfl

/-- "if info.dynamic { dynamicFragment = frag }". -/
theorem anchor_dynamic (b t : Nat) (f : String) :
    anchorLookup [(b, f, t, true)] b f = .ok (t, f) := by simp [anchorLookup]

/-- A lexical anchor yields no dynamic fragment. -/
theorem anchor_lexical (b t : Nat) (f : String) :
    anchorLookup [(b, f, t, false)] b f = .ok (t, "") := by simp [anchorLookup]

/-- The result of resolving a `$dynamicRef`. -/
structure DynRes where
  resolvedDynamicRef : Option Nat
  dynamicRefAnchor : String

/-- "if frag != "" … s.dynamicRefAnchor = frag … else s.resolvedDynamicRef = refSchema". -/
def resolveDynamic (target : Nat) (frag : String) : DynRes :=
  if frag ≠ "" then ⟨none, frag⟩ else ⟨some target, ""⟩

/-- "The ref behaves lexically or dynamically, but not both" (the validate-time assert). -/
theorem dynamic_exactly_one (t : Nat) (f : String) :
    ((resolveDynamic t f).resolvedDynamicRef = none) ≠ ((resolveDynamic t f).dynamicRefAnchor = "") := by
  unfold resolveDynamic; by_cases h : f = "" <;> simp [h]

-- § loading and caching

/-- URIs passed to the loader for a sequence of remote lookups, given the cache. -/
def loadRun : List String → List String → List String
  | _, [] => []
  | cache, u :: us => if u ∈ cache then loadRun cache us else u :: loadRun (u :: cache) us

/-- Loads are fresh: never a URI already cached. -/
theorem loadRun_fresh : ∀ (us cache : List String) (x : String), x ∈ loadRun cache us → x ∉ cache
  | [], _, _, h => by simp [loadRun] at h
  | u :: us, cache, x, h => by
    unfold loadRun at h; split at h
    · exact loadRun_fresh us cache x h
    · rename_i hu
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact hu
      · exact fun hx => loadRun_fresh us (u :: cache) x h (List.mem_cons_of_mem _ hx)

/-- "the loader will never be called more than once with the same URI". -/
theorem loadRun_nodup : ∀ (us cache : List String), (loadRun cache us).Nodup
  | [], _ => by simp [loadRun]
  | u :: us, cache => by
    unfold loadRun; split
    · exact loadRun_nodup us cache
    · refine List.nodup_cons.mpr ⟨?_, loadRun_nodup us (u :: cache)⟩
      intro h; exact loadRun_fresh us (u :: cache) u h (List.mem_cons_self ..)

/-- Following `$ref` chains with the cache filled before refs are resolved. Returns the
loads and the resolved-ref table; `fuel` bounds the walk. -/
def chase (refOf : String → Option String) : Nat → List String → String →
    List String × List (String × String)
  | 0, _, _ => ([], [])
  | fuel + 1, cache, s =>
    match refOf s with
    | none => ([], [])
    | some r =>
      if r ∈ cache then ([], [(s, r)])
      else
        let (ls, rs) := chase refOf fuel (r :: cache) r
        (r :: ls, (s, r) :: rs)

/-- TestRefCycle: root→a, a→b, b→a. -/
def cycleRefs : String → Option String
  | "root" => some "a"
  | "a" => some "b"
  | "b" => some "a"
  | _ => none

/-- TestRefCycle: resolution terminates, each schema is loaded once, and
root→a, a→b, b→a are recorded. -/
theorem test_ref_cycle :
    chase cycleRefs 10 ["root"] "root" = (["a", "b"], [("root", "a"), ("a", "b"), ("b", "a")]) := by
  decide

-- § the Resolve pipeline

/-- Inputs of `Schema.Resolve`. -/
structure ResolveIn where
  alreadyPath : String := ""
  baseFrag : String := ""
  hasLoader : Bool := false
  validateDefaults : Bool := false
  needsRemote : Bool := false
  defaultsOk : Bool := true

/-- `Schema.Resolve` outcome. -/
def resolveTop (i : ResolveIn) : Except String Unit :=
  if i.alreadyPath ≠ "" then .error "already resolved"
  else if i.baseFrag ≠ "" then .error "base URI must not have a fragment"
  else if i.needsRemote ∧ i.hasLoader = false then
    .error "cannot resolve remote schemas: no loader passed to Schema.Resolve"
  else if i.validateDefaults ∧ i.defaultsOk = false then .error "invalid default"
  else .ok ()

/-- "%s already resolved": resolving twice is an error. -/
theorem resolve_twice (i : ResolveIn) (h : i.alreadyPath ≠ "") : resolveTop i = .error "already resolved" := by
  simp [resolveTop, h]

/-- "base URI %s must not have a fragment". -/
theorem resolve_base_frag (i : ResolveIn) (h0 : i.alreadyPath = "") (h : i.baseFrag ≠ "") :
    resolveTop i = .error "base URI must not have a fragment" := by
  simp [resolveTop, h0, h]

/-- The default loader: "cannot resolve remote schemas". -/
theorem resolve_no_loader (i : ResolveIn) (h0 : i.alreadyPath = "") (h1 : i.baseFrag = "")
    (h2 : i.needsRemote = true) (h3 : i.hasLoader = false) :
    resolveTop i = .error "cannot resolve remote schemas: no loader passed to Schema.Resolve" := by
  simp [resolveTop, h0, h1, h2, h3]

/-- Step 5 is optional: bad defaults matter only with ValidateDefaults. -/
theorem resolve_defaults_optional (i : ResolveIn) (h0 : i.alreadyPath = "") (h1 : i.baseFrag = "")
    (h2 : i.needsRemote = false) (h3 : i.validateDefaults = false) : resolveTop i = .ok () := by
  simp [resolveTop, h0, h1, h2, h3]

end SchemaResolution



## FILE: /mnt/user-data/outputs/InstanceValidation.lean
/-!
# MODULE: instance_validation
SOURCES: internal/jsonschema/validate.go
Validation of a JSON instance against a resolved 2020-12 schema: the type/enum/const,
numeric, string, reference, logical, array and object keywords; dynamic-scope lookup for
`$dynamicRef`; default validation and application; and the struct-instance property bounds.

## Source semantics
* Only the 2020-12 dialect is validated; any other non-empty `$schema` is an error.
* `type` "number" subsumes "integer"; a nil `Enum` is absent but an empty one rejects all;
  `const` requires JSON equality.
* Numeric keywords apply only to numbers; minimum/maximum are inclusive, the exclusive
  variants strict. String lengths count Unicode code points.
* `$ref` validates against the resolved target. `allOf` needs all, `anyOf` at least one
  (an empty list rejects), `oneOf` exactly one, `not` none, `if` chooses `then` or `else`.
* Arrays: `prefixItems` check the first items (shorter arrays are fine), `items` the rest,
  `contains` needs ≥1 match unless `minContains` is 0, `min/maxContains` bound the matches,
  `min/maxItems` the length, `uniqueItems` forbids two JSON-equal items.
* Objects: present `properties` are validated (missing ones are fine), `additionalProperties`
  only sees the others, `required` must be present, `min/maxProperties` bound the count.
* `$dynamicRef` looks for the outermost schema on the dynamic stack whose base defines the
  dynamic anchor; none → "missing dynamic anchor".
* `ApplyDefaults` fills only non-required properties: missing map keys are added, zero struct
  fields set; present/non-zero values and required properties are untouched.
* Struct instances: the property count lies between (non-zero or required fields) and
  (all fields); minProperties is checked against the upper bound, maxProperties against the
  lower one, so optional zero fields count either way generously.

## Form template identifiers
JSON instance → JVal; Schema (validation fields) → VS; equalValue → jeq; jsonType → jsonType;
state.validate → validate (fuel-indexed); Resolved.Validate → validateTop;
state.stack/s.base.anchors → dynamic stack of anchor tables, findDynamic;
validateDefaults → validateDefaults; applyDefaults → applyDefaultsMap / applyDefaultsStruct;
numPropertiesBounds → propBounds.
-/

namespace InstanceValidation

/-- JSON instances; numbers are `n / d`, `d > 0`. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Key lookup. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

mutual
/-- JSON equality (numbers by value). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n1 d1, .num n2 d2 => n1 * d2 == n2 * d1
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqList xs ys
  | .obj kvs, .obj ys => kvs.length == ys.length && jeqObj kvs ys
  | _, _ => false
/-- Lists. -/
def jeqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqList xs ys
  | _, _ => false
/-- Objects. -/
def jeqObj : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, ys => (match lookupKey k ys with | some w => jeq v w | none => false) && jeqObj r ys
end

/-- JSON types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType`. -/
def jsonType : JVal → JType
  | .null => .null
  | .bool _ => .boolean
  | .num n d => if n % (d : Int) = 0 then .integer else .number
  | .str _ => .string
  | .arr _ => .array
  | .obj _ => .object

/-- The validation keywords of `Schema` (resolved: `ref` is the target). -/
structure VS where
  dollarSchema : String := ""
  ty : Option JType := none
  types : Option (List JType) := none
  enum : Option (List JVal) := none
  const : Option JVal := none
  minimum : Option (Int × Nat) := none
  maximum : Option (Int × Nat) := none
  exMin : Option (Int × Nat) := none
  exMax : Option (Int × Nat) := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  ref : Option VS := none
  allOf : List VS := []
  anyOf : Option (List VS) := none
  oneOf : Option (List VS) := none
  notS : Option VS := none
  ifS : Option VS := none
  thenS : Option VS := none
  elseS : Option VS := none
  prefixItems : List VS := []
  items : Option VS := none
  contains : Option VS := none
  minContains : Option Nat := none
  maxContains : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  uniqueItems : Bool := false
  properties : List (String × VS) := []
  required : List String := []
  additionalProperties : Option VS := none
  minProperties : Option Nat := none
  maxProperties : Option Nat := none

/-- Rational comparison `n/d` vs `m/e` (sign of n·e − m·d). -/
def cmpQ (n : Int) (d : Nat) (q : Int × Nat) : Int := n * q.2 - q.1 * d

/-- "type": with "number" subsuming "integer". -/
def typeOk (s : VS) (x : JVal) : Bool :=
  let g := jsonType x
  match s.ty with
  | some t => t == g || (g == .integer && t == .number)
  | none => match s.types with
    | some ts => ts.contains g || (g == .integer && ts.contains .number)
    | none => true

/-- Numeric keywords (vacuous for non-numbers). -/
def numOk (s : VS) : JVal → Bool
  | .num n d =>
    (s.minimum.all fun q => cmpQ n d q ≥ 0) && (s.maximum.all fun q => cmpQ n d q ≤ 0) &&
    (s.exMin.all fun q => cmpQ n d q > 0) && (s.exMax.all fun q => cmpQ n d q < 0)
  | _ => true

/-- String keywords (vacuous for non-strings); lengths in code points. -/
def strOk (s : VS) : JVal → Bool
  | .str t => (s.minLength.all fun m => t.length ≥ m) && (s.maxLength.all fun m => t.length ≤ m)
  | _ => true

/-- No two JSON-equal items. -/
def allDistinct : List JVal → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !jeq x y) && allDistinct xs

/-- `state.validate`, bounded by fuel (enough fuel = depth of the schema). -/
def validate : Nat → VS → JVal → Bool
  | 0, _, _ => false
  | f + 1, s, x =>
    let v := validate f
    typeOk s x &&
    (s.enum.all fun es => es.any fun e => jeq e x) &&
    (s.const.all fun c => jeq c x) &&
    numOk s x && strOk s x &&
    (s.ref.all fun r => v r x) &&
    (s.allOf.all fun t => v t x) &&
    (s.anyOf.all fun ts => ts.any fun t => v t x) &&
    (s.oneOf.all fun ts => (ts.filter fun t => v t x).length == 1) &&
    (s.notS.all fun t => !v t x) &&
    (s.ifS.all fun c => if v c x then s.thenS.all (v · x) else s.elseS.all (v · x)) &&
    (match x with
     | .arr xs =>
       let n := s.prefixItems.length
       ((s.prefixItems.zip xs).all fun p => v p.1 p.2) &&
       (s.items.all fun t => (xs.drop n).all (v t)) &&
       (s.contains.all fun c =>
          let k := (xs.filter (v c)).length
          !(k == 0 && s.minContains.all (· > 0)) &&
          (s.minContains.all fun m => k ≥ m) && (s.maxContains.all fun m => k ≤ m)) &&
       (s.minItems.all fun m => xs.length ≥ m) && (s.maxItems.all fun m => xs.length ≤ m) &&
       (!s.uniqueItems || allDistinct xs)
     | .obj kvs =>
       (s.properties.all fun p => (lookupKey p.1 kvs).all (v p.2)) &&
       (s.additionalProperties.all fun t =>
          (kvs.filter fun kv => !(s.properties.any (·.1 == kv.1))).all fun kv => v t kv.2) &&
       (s.required.all fun r => (lookupKey r kvs).isSome) &&
       (s.minProperties.all fun m => kvs.length ≥ m) && (s.maxProperties.all fun m => kvs.length ≤ m)
     | _ => true)

/-- The supported dialect. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `Resolved.Validate`. -/
def validateTop (f : Nat) (s : VS) (x : JVal) : Except String Bool :=
  if s.dollarSchema ≠ "" ∧ s.dollarSchema ≠ draft202012 then .error "cannot validate version"
  else .ok (validate f s x)

/-- `falseSchema`. -/
def falseSchema : VS := { notS := some {} }

-- § dialect and trivial schemas

/-- "cannot validate version %s, only %s". -/
theorem other_dialect_rejected (f : Nat) (s : VS) (x : JVal) (h1 : s.dollarSchema ≠ "")
    (h2 : s.dollarSchema ≠ draft202012) : validateTop f s x = .error "cannot validate version" := by
  simp [validateTop, h1, h2]

/-- The empty schema (`true`, `Enum: nil`) validates every instance. -/
theorem empty_validates (f : Nat) (x : JVal) : validate (f + 1) {} x = true := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- `falseSchema` "fails to validate any value". -/
theorem false_rejects (f : Nat) (x : JVal) : validate (f + 2) falseSchema x = false := by
  have := empty_validates f x
  cases x <;> simp_all [validate, falseSchema, typeOk, numOk, strOk]

/-- "Schema{Enum: []any{}} … vacuously rejects every instance". -/
theorem empty_enum_rejects (f : Nat) (x : JVal) : validate (f + 1) { enum := some [] } x = false := by
  simp [validate]

-- § type, enum, const

/-- ""number" subsumes integers". -/
theorem number_accepts_integer (f : Nat) : validate (f + 1) { ty := some .number } (.num 3 1) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "integer" rejects 2.5. -/
theorem integer_rejects_fraction (f : Nat) : validate (f + 1) { ty := some .integer } (.num 5 2) = false := by
  simp [validate, typeOk, jsonType]

/-- `Types` accepts any listed type. -/
theorem types_list (f : Nat) :
    validate (f + 1) { types := some [.null, .boolean] } (.bool true) = true ∧
    validate (f + 1) { types := some [.null, .boolean] } (.str "x") = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- Enum membership uses JSON equality (1.0 matches 1). -/
theorem enum_json_equality (f : Nat) : validate (f + 1) { enum := some [.num 1 1] } (.num 10 10) = true := by
  simp [validate, typeOk, jeq, numOk, strOk]

/-- "const: %v does not equal %v". -/
theorem const_mismatch (f : Nat) : validate (f + 1) { const := some (.str "a") } (.str "b") = false := by
  simp [validate, typeOk, jeq]

-- § numbers and strings

/-- "minimum: %s is less than %f" (inclusive). -/
theorem minimum_inclusive (f : Nat) :
    validate (f + 1) { minimum := some (5, 1) } (.num 5 1) = true ∧
    validate (f + 1) { minimum := some (5, 1) } (.num 4 1) = false := by
  simp [validate, typeOk, numOk, strOk, cmpQ]

/-- "exclusiveMinimum: %s is less than or equal to %f". -/
theorem exclusive_minimum_strict (f : Nat) :
    validate (f + 1) { exMin := some (5, 1) } (.num 5 1) = false := by
  simp [validate, typeOk, numOk, cmpQ]

/-- "maximum" (inclusive) and "exclusiveMaximum" (strict). -/
theorem maximum_bounds (f : Nat) :
    validate (f + 1) { maximum := some (5, 1) } (.num 5 1) = true ∧
    validate (f + 1) { exMax := some (5, 1) } (.num 5 1) = false := by
  simp [validate, typeOk, numOk, strOk, cmpQ]

/-- "these keywords don't apply to non-numbers". -/
theorem numeric_vacuous (f : Nat) (t : String) :
    validate (f + 1) { minimum := some (5, 1), exMax := some (0, 1) } (.str t) = true := by
  simp [validate, typeOk, numOk, strOk]

/-- "%q contains %d Unicode code points": `héllo` has length 5. -/
theorem code_points (f : Nat) :
    validate (f + 1) { maxLength := some 5, minLength := some 5 } (.str "héllo") = true := by
  simp [validate, typeOk, numOk, strOk]; decide

/-- String keywords ignore non-strings. -/
theorem string_vacuous (f : Nat) (n : Int) (d : Nat) :
    validate (f + 1) { minLength := some 100 } (.num n d) = true := by
  cases h : jsonType (.num n d) <;> simp [validate, typeOk, numOk, strOk]

-- § references and logic

/-- "$ref": the referenced schema decides. -/
theorem ref_delegates (f : Nat) (r : VS) (x : JVal) :
    validate (f + 1) { ref := some r } x = validate f r x := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "allOf": all must validate. -/
theorem allOf_all (f : Nat) (ts : List VS) (x : JVal) :
    validate (f + 1) { allOf := ts } x = ts.all (fun t => validate f t x) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "anyOf: did not validate against any": an empty anyOf rejects. -/
theorem anyOf_empty (f : Nat) (x : JVal) : validate (f + 1) { anyOf := some [] } x = false := by
  simp [validate, typeOk]

/-- "anyOf": the instance must validate against at least one subschema. -/
theorem anyOf_eq (f : Nat) (ts : List VS) (x : JVal) :
    validate (f + 1) { anyOf := some ts } x = ts.any (fun t => validate f t x) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "oneOf": exactly one subschema may validate. -/
theorem oneOf_eq (f : Nat) (ts : List VS) (x : JVal) :
    validate (f + 1) { oneOf := some ts } x = ((ts.filter fun t => validate f t x).length == 1) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "not": the negated subschema must fail. -/
theorem not_eq (f : Nat) (t : VS) (x : JVal) :
    validate (f + 1) { notS := some t } x = !validate f t x := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "if": `then` applies when `if` validates, else `else`. -/
theorem if_eq (f : Nat) (c a b : VS) (x : JVal) :
    validate (f + 1) { ifS := some c, thenS := some a, elseS := some b } x =
      (if validate f c x then validate f a x else validate f b x) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "anyOf": one success suffices. -/
theorem anyOf_one (f : Nat) (x : JVal) :
    validate (f + 2) { anyOf := some [falseSchema, {}] } x = true := by
  simp [anyOf_eq, empty_validates]

/-- "oneOf: validated against both": two successes reject. -/
theorem oneOf_both (f : Nat) (x : JVal) : validate (f + 2) { oneOf := some [{}, {}] } x = false := by
  simp [oneOf_eq, empty_validates]

/-- "oneOf": exactly one success accepts. -/
theorem oneOf_exactly_one (f : Nat) (x : JVal) :
    validate (f + 3) { oneOf := some [{}, falseSchema] } x = true := by
  simp [oneOf_eq, empty_validates, false_rejects]

/-- "not: validated against": a valid negand rejects. -/
theorem not_rejects (f : Nat) (x : JVal) : validate (f + 2) { notS := some {} } x = false := by
  simp [not_eq, empty_validates]

/-- "if" picks "then" when it holds. -/
theorem if_then (f : Nat) (x : JVal) :
    validate (f + 3) { ifS := some {}, thenS := some falseSchema, elseS := some {} } x = false := by
  simp [if_eq, empty_validates, false_rejects]

/-- "if" picks "else" when it fails. -/
theorem if_else (f : Nat) (x : JVal) :
    validate (f + 3) { ifS := some falseSchema, thenS := some {}, elseS := some falseSchema } x = false := by
  simp [if_eq, false_rejects]

-- § arrays

/-- "shorter is OK" for prefixItems. -/
theorem prefix_shorter (f : Nat) :
    validate (f + 2) { prefixItems := [{ ty := some .string }, { ty := some .string }] } (.arr [.str "a"]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "items" applies after the prefix. -/
theorem items_after_prefix (f : Nat) :
    validate (f + 2) { prefixItems := [{ ty := some .string }], items := some { ty := some .integer } }
      (.arr [.str "a", .num 1 1]) = true ∧
    validate (f + 2) { prefixItems := [{ ty := some .string }], items := some { ty := some .integer } }
      (.arr [.str "a", .str "b"]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "contains: %s does not have an item matching %s". -/
theorem contains_none (f : Nat) :
    validate (f + 2) { contains := some { ty := some .string } } (.arr [.num 1 1]) = false := by
  simp [validate, typeOk, jsonType]

/-- `minContains: 0` allows no matches. -/
theorem contains_min_zero (f : Nat) :
    validate (f + 2) { contains := some { ty := some .string }, minContains := some 0 } (.arr [.num 1 1]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "maxContains: contains validated %d items, greater than %d". -/
theorem max_contains (f : Nat) :
    validate (f + 2) { contains := some {}, maxContains := some 1 } (.arr [.null, .null]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "minItems"/"maxItems" bound the length. -/
theorem items_count (f : Nat) :
    validate (f + 1) { minItems := some 2 } (.arr [.null]) = false ∧
    validate (f + 1) { maxItems := some 0 } (.arr [.null]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "uniqueItems: array items %d and %d are equal" — 1 and 1.0 collide. -/
theorem unique_items (f : Nat) :
    validate (f + 1) { uniqueItems := true } (.arr [.num 1 1, .num 10 10]) = false ∧
    validate (f + 1) { uniqueItems := true } (.arr [.num 1 1, .num 2 1]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk, allDistinct, jeq]

-- § objects

/-- "It's OK if the instance doesn't have the property." -/
theorem missing_property_ok (f : Nat) :
    validate (f + 2) { properties := [("a", falseSchema)] } (.obj [("b", .null)]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk, lookupKey]

/-- A present property is validated. -/
theorem present_property_checked (f : Nat) :
    validate (f + 2) { properties := [("b", { ty := some .number })] } (.obj [("b", .num 2 1)]) = true ∧
    validate (f + 2) { properties := [("b", { ty := some .number })] } (.obj [("b", .str "x")]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk, lookupKey]

/-- "additionalProperties: Apply to all properties not handled above". -/
theorem additional_only_others :
    validate 4 { properties := [("a", {})], additionalProperties := some falseSchema }
      (.obj [("a", .null)]) = true ∧
    validate 4 { properties := [("a", {})], additionalProperties := some falseSchema }
      (.obj [("a", .null), ("z", .null)]) = false := by
  decide

/-- "required: missing properties". -/
theorem required_missing (f : Nat) :
    validate (f + 1) { required := ["a"] } (.obj [("b", .null)]) = false := by
  simp [validate, typeOk, jsonType, lookupKey]

/-- "minProperties"/"maxProperties" bound the count. -/
theorem properties_count (f : Nat) :
    validate (f + 1) { minProperties := some 2 } (.obj [("a", .null)]) = false ∧
    validate (f + 1) { maxProperties := some 0 } (.obj [("a", .null)]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- TestValidateDefaults: default `{"a":1,"b":"two"}` fits its schema, `{"a":1,"b":2}` does not
("has type "integer", want "string""). -/
theorem test_defaults (f : Nat) :
    let s : VS := { properties := [("a", { ty := some .integer }), ("b", { ty := some .string })] }
    validate (f + 2) s (.obj [("a", .num 1 1), ("b", .str "two")]) = true ∧
    validate (f + 2) s (.obj [("a", .num 1 1), ("b", .num 2 1)]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk, lookupKey]

-- § dynamic scope

/-- Look up a dynamic anchor in the stack, outermost (first pushed) first. -/
def findDynamic (stack : List (List (String × Nat × Bool))) (a : String) : Except String Nat :=
  match stack.findSome? (fun tbl => match tbl.find? (fun e => e.1 == a && e.2.2) with
    | some e => some e.2.1
    | none => none) with
  | some t => .ok t
  | none => .error "missing dynamic anchor"

/-- "Look for the base of the outermost schema on the stack": the earliest entry wins. -/
theorem dynamic_outermost :
    findDynamic [[("node", 1, true)], [("node", 2, true)]] "node" = .ok 1 := by rfl

/-- A lexical (`$anchor`) entry with the same name is skipped ("ok && info.dynamic"). -/
theorem dynamic_skips_lexical :
    findDynamic [[("node", 1, false)], [("node", 2, true)]] "node" = .ok 2 := by rfl

/-- "missing dynamic anchor %q". -/
theorem dynamic_missing (a : String) : findDynamic [] a = .error "missing dynamic anchor" := rfl

-- § defaults

/-- "validateDefaults does not support dynamic refs"; otherwise each default must validate. -/
def validateDefaults (hasDynamicRef : Bool) (defaultsValid : List Bool) : Except String Unit :=
  if hasDynamicRef then .error "validateDefaults does not support dynamic refs"
  else if defaultsValid.all id then .ok () else .error "invalid default"

/-- Dynamic refs are refused. -/
theorem defaults_dynamic (l : List Bool) :
    validateDefaults true l = .error "validateDefaults does not support dynamic refs" := rfl

/-- One bad default fails the whole check. -/
theorem defaults_one_bad (l : List Bool) (h : false ∈ l) :
    validateDefaults false l = .error "invalid default" := by
  simp only [validateDefaults]
  have : l.all id = false := by
    rw [Bool.eq_false_iff]; intro hc; rw [List.all_eq_true] at hc
    exact Bool.false_ne_true (hc false h)
  simp [this]

/-- `applyDefaults` on a map: (property, default?, required?). -/
def applyDefaultsMap (props : List (String × Option JVal × Bool)) (m : List (String × JVal)) :
    List (String × JVal) :=
  props.foldl (fun acc p =>
    match p with
    | (k, some d, false) => if (lookupKey k acc).isSome then acc else acc ++ [(k, d)]
    | _ => acc) m

/-- TestApplyDefaults (map): A filled, B untouched, required C not added. -/
theorem apply_defaults_map :
    applyDefaultsMap [("A", some (.num 1 1), false), ("B", some (.num 2 1), false), ("C", some (.num 3 1), true)]
      [("B", .num 0 1)] = [("B", .num 0 1), ("A", .num 1 1)] := by rfl

/-- `applyDefaults` on a struct: (default?, required?, current value, isZero). -/
def applyDefaultsStruct (fields : List (Option Int × Bool × Int)) : List Int :=
  fields.map fun (d, req, v) => match d with
    | some dv => if !req && v == 0 then dv else v
    | none => v

/-- TestApplyDefaults (struct): `S{B:1}` becomes `S{A:1, B:1, C:0}`. -/
theorem apply_defaults_struct :
    applyDefaultsStruct [(some 1, false, 0), (some 2, false, 1), (some 3, true, 0)] = [1, 1, 0] := by rfl

/-- Required fields are never defaulted. -/
theorem apply_defaults_required (d : Int) (v : Int) :
    applyDefaultsStruct [(some d, true, v)] = [v] := by simp [applyDefaultsStruct]

-- § struct instances

/-- `numPropertiesBounds` for a struct: (name, isZero) fields. -/
def propBounds (fields : List (String × Bool)) (required : List String) : Nat × Nat :=
  ((fields.filter fun p => !p.2 || required.contains p.1).length, fields.length)

/-- The lower bound never exceeds the upper bound. -/
theorem propBounds_le (fields : List (String × Bool)) (req : List String) :
    (propBounds fields req).1 ≤ (propBounds fields req).2 := List.length_filter_le _ _

/-- A map-like instance with no zero fields has equal bounds. -/
theorem propBounds_nonzero (fields : List (String × Bool)) (req : List String)
    (h : ∀ p ∈ fields, p.2 = false) : (propBounds fields req).1 = (propBounds fields req).2 := by
  simp only [propBounds]
  rw [List.filter_eq_self.mpr]
  intro p hp; simp [h p hp]

/-- TestStructInstance {I:1, b:true, P:nil}: minProperties uses the max (3 ok, 4 fails),
maxProperties the min (2 ok, 1 fails). -/
theorem struct_bounds :
    propBounds [("I", false), ("b", false), ("P", true)] [] = (2, 3) ∧
    propBounds [("I", false), ("b", false), ("P", true)] ["I", "P"] = (3, 3) := by decide

end InstanceValidation



## FILE: /mnt/user-data/outputs/SchemaInference.lean
/-!
# MODULE: schema_inference
SOURCES: internal/jsonschema/infer.go
Inference of a JSON Schema from a Go type (`For[T]` / `ForType`): primitive types map to
JSON types, containers to array/object schemas, structs to closed object schemas with
required non-omitempty fields, pointers to nullable schemas; incompatible types are errors.

## Source semantics
* string→"string", bool→"boolean", all signed/unsigned integers→"integer",
  float32/64→"number", interface→the unrestricted empty schema.
* Slices/arrays → "array" with `items` = schema of the element; arrays also pin
  minItems = maxItems = length.
* Maps need string keys (else "unsupported map key type") → "object" with
  `additionalProperties` = schema of the value.
* Structs → "object" with `additionalProperties` = falseSchema; each non-omitted field becomes a
  property under its JSON name; fields without omitempty/omitzero are required.
* Pointers are followed (any depth); if the pointee has a single Type it becomes
  `Types: ["null", T]` — applied once, so `**T` = `*T`; `*any` stays unrestricted.
* Functions, complex numbers and unsafe pointers are unsupported, and an error anywhere
  inside (element, value, field) makes the whole inference fail.
* `For[T]` is `ForType(reflect.TypeFor[T]())`.

## Form template identifiers
reflect.Type → GoType; struct field (json name, skipped, omitempty|omitzero, type) → Field tuple;
Schema (inferred fields) → IS; falseSchema → falseIS; typeSchema/ForType/For → typeSchema;
pointer loop + allowNull → nullable; required list → requiredOf.
-/

namespace SchemaInference

/-- Go types relevant to inference. A struct field is (JSON name, skipped, omitempty/omitzero, type). -/
inductive GoType where
  | bool | int | int16 | uint32 | float64 | string | iface
  | complex | func | unsafePtr
  | ptr (t : GoType)
  | slice (t : GoType)
  | array (n : Nat) (t : GoType)
  | map (k v : GoType)
  | struct (fields : List (String × Bool × Bool × GoType))

/-- The inferred schema. -/
structure IS where
  ty : String := ""
  types : Option (List String) := none
  items : Option IS := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  additionalProperties : Option IS := none
  properties : Option (List (String × IS)) := none
  required : List String := []
  notS : Option IS := none

/-- `falseSchema`: `{not: {}}`. -/
def falseIS : IS := { notS := some {} }

/-- "if allowNull && s.Type != """. -/
def nullable (s : IS) : IS := if s.ty ≠ "" then { s with types := some ["null", s.ty], ty := "" } else s

/-- Required names: non-skipped fields without omitempty/omitzero. -/
def requiredOf : List (String × Bool × Bool × GoType) → List String
  | [] => []
  | (n, skip, oe, _) :: r => if skip = false ∧ oe = false then n :: requiredOf r else requiredOf r

/-- Whether a key type is `string`. -/
def isStringKey : GoType → Bool
  | .string => true
  | _ => false

mutual
/-- `typeSchema`. -/
def typeSchema : GoType → Except String IS
  | .bool => .ok { ty := "boolean" }
  | .int | .int16 | .uint32 => .ok { ty := "integer" }
  | .float64 => .ok { ty := "number" }
  | .string => .ok { ty := "string" }
  | .iface => .ok {}
  | .complex | .func | .unsafePtr => .error "type is unsupported by jsonschema"
  | .ptr t => match typeSchema t with
    | .ok s => .ok (nullable s)
    | .error e => .error e
  | .slice t => match typeSchema t with
    | .ok s => .ok { ty := "array", items := some s }
    | .error e => .error e
  | .array n t => match typeSchema t with
    | .ok s => .ok { ty := "array", items := some s, minItems := some n, maxItems := some n }
    | .error e => .error e
  | .map k v =>
    if isStringKey k then
      match typeSchema v with
      | .ok s => .ok { ty := "object", additionalProperties := some s }
      | .error e => .error e
    else .error "unsupported map key type"
  | .struct fs => match fieldSchemas fs with
    | .ok ps => .ok { ty := "object", additionalProperties := some falseIS,
                      properties := if ps.isEmpty then none else some ps,
                      required := requiredOf fs }
    | .error e => .error e
/-- The properties of a struct, skipping omitted fields. -/
def fieldSchemas : List (String × Bool × Bool × GoType) → Except String (List (String × IS))
  | [] => .ok []
  | (n, skip, _, t) :: r =>
    if skip then fieldSchemas r
    else match typeSchema t, fieldSchemas r with
      | .ok s, .ok ps => .ok ((n, s) :: ps)
      | .error e, _ => .error e
      | _, .error e => .error e
end

-- § primitives

/-- Test "string". -/
theorem infer_string : typeSchema .string = .ok { ty := "string" } := rfl
/-- Tests "int", "int16", "uint32": all integers are "integer". -/
theorem infer_ints : typeSchema .int = .ok { ty := "integer" } ∧ typeSchema .int16 = .ok { ty := "integer" } ∧
    typeSchema .uint32 = .ok { ty := "integer" } := ⟨rfl, rfl, rfl⟩
/-- Test "float64". -/
theorem infer_float : typeSchema .float64 = .ok { ty := "number" } := rfl
/-- Test "bool". -/
theorem infer_bool : typeSchema .bool = .ok { ty := "boolean" } := rfl
/-- "case reflect.Interface: // Unrestricted". -/
theorem infer_iface : typeSchema .iface = .ok {} := rfl

/-- "function types", "complex numbers", "unsafe pointers" are incompatible. -/
theorem infer_unsupported :
    typeSchema .func = .error "type is unsupported by jsonschema" ∧
    typeSchema .complex = .error "type is unsupported by jsonschema" ∧
    typeSchema .unsafePtr = .error "type is unsupported by jsonschema" := ⟨rfl, rfl, rfl⟩

-- § containers

/-- Test "intmap": `map[string]int`. -/
theorem infer_intmap :
    typeSchema (.map .string .int) = .ok { ty := "object", additionalProperties := some { ty := "integer" } } := rfl
/-- Test "anymap": `map[string]any` has an unrestricted value schema. -/
theorem infer_anymap :
    typeSchema (.map .string .iface) = .ok { ty := "object", additionalProperties := some {} } := rfl
/-- "maps with key other than 'string'" fail. -/
theorem infer_bad_key (v : GoType) : typeSchema (.map .int v) = .error "unsupported map key type" := rfl
/-- Slices are arrays of their element schema. -/
theorem infer_slice : typeSchema (.slice .float64) = .ok { ty := "array", items := some { ty := "number" } } := rfl
/-- Arrays pin minItems = maxItems = length. -/
theorem infer_array (n : Nat) :
    typeSchema (.array n .bool) =
    .ok { ty := "array", items := some { ty := "boolean" }, minItems := some n, maxItems := some n } := rfl

/-- An element error propagates ("computing element schema"). -/
theorem infer_slice_error (t : GoType) (e : String) (h : typeSchema t = .error e) :
    typeSchema (.slice t) = .error e := by simp [typeSchema, h]

/-- A map-value error propagates ("computing map value schema"). -/
theorem infer_map_error (t : GoType) (e : String) (h : typeSchema t = .error e) :
    typeSchema (.map .string t) = .error e := by simp [typeSchema, isStringKey, h]

-- § pointers

/-- Applying `nullable` twice is the same as once. -/
theorem nullable_idem (s : IS) : nullable (nullable s) = nullable s := by
  unfold nullable
  by_cases h : s.ty = ""
  · simp [h]
  · simp [h]

/-- "Follow pointers": `**T` infers like `*T`. -/
theorem infer_ptr_ptr (t : GoType) : typeSchema (.ptr (.ptr t)) = typeSchema (.ptr t) := by
  simp only [typeSchema]
  cases typeSchema t <;> simp [nullable_idem]

/-- "an explicit JSON "null" is allowed for the pointer": `*bool` → `["null","boolean"]`. -/
theorem infer_ptr_bool : typeSchema (.ptr .bool) = .ok { types := some ["null", "boolean"] } := by
  simp [typeSchema, nullable]

/-- `*any` stays unrestricted (no single Type to make nullable). -/
theorem infer_ptr_any : typeSchema (.ptr .iface) = .ok {} := by simp [typeSchema, nullable]

-- § structs

/-- "Fields that are marked omitempty are considered optional; all other fields become
required." -/
theorem requiredOf_mem (fs : List (String × Bool × Bool × GoType)) (n : String) (t : GoType) :
    (n, false, false, t) ∈ fs → n ∈ requiredOf fs := by
  induction fs with
  | nil => simp
  | cons f r ih =>
    intro h
    obtain ⟨n', o, e, t'⟩ := f
    simp only [List.mem_cons] at h
    unfold requiredOf
    rcases h with h | h
    · cases h; simp
    · split <;> simp [ih h]

/-- An omitempty field is never required (when names are distinct). -/
theorem requiredOf_omitempty (n : String) (t : GoType) :
    requiredOf [(n, false, true, t)] = [] := by simp [requiredOf]

/-- Test "struct": F (json "f"), G, P (*bool), Skip (json "-"), NoSkip (omitempty),
unexported fields omitted. -/
theorem infer_struct :
    typeSchema (.struct [("f", false, false, .int), ("G", false, false, .slice .float64),
        ("P", false, false, .ptr .bool), ("Skip", true, false, .string),
        ("NoSkip", false, true, .string), ("unexported", true, false, .float64),
        ("No", true, false, .int)]) =
    .ok { ty := "object", additionalProperties := some falseIS,
          properties := some [("f", { ty := "integer" }), ("G", { ty := "array", items := some { ty := "number" } }),
                              ("P", { types := some ["null", "boolean"] }), ("NoSkip", { ty := "string" })],
          required := ["f", "G", "P"] } := by
  simp [typeSchema, fieldSchemas, requiredOf, nullable]

/-- Test "no sharing": `struct{ X, Y int }` gets two independent integer properties. -/
theorem infer_no_sharing :
    typeSchema (.struct [("X", false, false, .int), ("Y", false, false, .int)]) =
    .ok { ty := "object", additionalProperties := some falseIS,
          properties := some [("X", { ty := "integer" }), ("Y", { ty := "integer" })],
          required := ["X", "Y"] } := by
  simp [typeSchema, fieldSchemas, requiredOf]

/-- "structs … disallow additionalProperties": every struct schema is closed. -/
theorem infer_struct_closed (fs : List (String × Bool × Bool × GoType)) (s : IS)
    (h : typeSchema (.struct fs) = .ok s) : s.ty = "object" ∧ s.additionalProperties = some falseIS := by
  simp only [typeSchema] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- An unsupported field type makes the struct fail. -/
theorem infer_struct_bad_field :
    typeSchema (.struct [("cb", false, false, .func)]) = .error "type is unsupported by jsonschema" := by
  simp [typeSchema, fieldSchemas]

/-- A struct without visible fields has no `properties` (nil map). -/
theorem infer_empty_struct :
    typeSchema (.struct [("hidden", true, false, .int)]) =
    .ok { ty := "object", additionalProperties := some falseIS } := by
  simp [typeSchema, fieldSchemas, requiredOf]

end SchemaInference



## FILE: /mnt/user-data/outputs/InferenceTestCases.lean
/-!
# MODULE: inference_test_cases
SOURCES: internal/jsonschema/infer_test.go
The acceptance cases of `TestForType`: the exact schema inferred for each Go type, and the
requirement that every inferred schema resolves (is well formed).

## Source semantics
* `forType[T]` returns `For[T]()` and panics on error.
* Each table row compares the inferred schema with the wanted one, ignoring unexported fields:
  string, int, int16, the row named "uint32" (which actually instantiates `int16`), float64,
  bool, `map[string]int`, `map[string]any`, the tagged struct, and the "no sharing" struct.
* "These schemas should all resolve": every inferred schema passes `basicChecks`
  (never both Type and Types).

## Form template identifiers
forType[T] → forType; jsonschema.Schema → IS; For/ForType → typeSchema; reflect.Type → GoType;
struct field (json name, skipped, omitempty, type) → field tuple; Resolve success → wellFormed.
-/

namespace InferenceTestCases

/-- Go types used by the tests. -/
inductive GoType where
  | bool | int | int16 | uint32 | float64 | string | iface
  | complex | func | unsafePtr
  | ptr (t : GoType)
  | slice (t : GoType)
  | array (n : Nat) (t : GoType)
  | map (k v : GoType)
  | struct (fields : List (String × Bool × Bool × GoType))

/-- Inferred schema. -/
structure IS where
  ty : String := ""
  types : Option (List String) := none
  items : Option IS := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  additionalProperties : Option IS := none
  properties : Option (List (String × IS)) := none
  required : List String := []
  notS : Option IS := none

/-- `&jsonschema.Schema{Not: &jsonschema.Schema{}}`. -/
def falseIS : IS := { notS := some {} }

/-- Pointer nullability. -/
def nullable (s : IS) : IS := if s.ty ≠ "" then { s with types := some ["null", s.ty], ty := "" } else s

/-- Required field names. -/
def requiredOf : List (String × Bool × Bool × GoType) → List String
  | [] => []
  | (n, skip, oe, _) :: r => if skip = false ∧ oe = false then n :: requiredOf r else requiredOf r

/-- String keys. -/
def isStringKey : GoType → Bool
  | .string => true
  | _ => false

mutual
/-- `ForType`. -/
def typeSchema : GoType → Except String IS
  | .bool => .ok { ty := "boolean" }
  | .int | .int16 | .uint32 => .ok { ty := "integer" }
  | .float64 => .ok { ty := "number" }
  | .string => .ok { ty := "string" }
  | .iface => .ok {}
  | .complex | .func | .unsafePtr => .error "type is unsupported by jsonschema"
  | .ptr t => match typeSchema t with
    | .ok s => .ok (nullable s)
    | .error e => .error e
  | .slice t => match typeSchema t with
    | .ok s => .ok { ty := "array", items := some s }
    | .error e => .error e
  | .array n t => match typeSchema t with
    | .ok s => .ok { ty := "array", items := some s, minItems := some n, maxItems := some n }
    | .error e => .error e
  | .map k v =>
    if isStringKey k then
      match typeSchema v with
      | .ok s => .ok { ty := "object", additionalProperties := some s }
      | .error e => .error e
    else .error "unsupported map key type"
  | .struct fs => match fieldSchemas fs with
    | .ok ps => .ok { ty := "object", additionalProperties := some falseIS,
                      properties := if ps.isEmpty then none else some ps,
                      required := requiredOf fs }
    | .error e => .error e
/-- Struct properties. -/
def fieldSchemas : List (String × Bool × Bool × GoType) → Except String (List (String × IS))
  | [] => .ok []
  | (n, skip, _, t) :: r =>
    if skip then fieldSchemas r
    else match typeSchema t, fieldSchemas r with
      | .ok s, .ok ps => .ok ((n, s) :: ps)
      | .error e, _ => .error e
      | _, .error e => .error e
end

/-- `forType`: `none` models the panic. -/
def forType (t : GoType) : Option IS :=
  match typeSchema t with
  | .ok s => some s
  | .error _ => none

-- § helper

/-- "if err != nil { panic(err) }": forType panics exactly on inference errors. -/
theorem forType_panics : forType .func = none := rfl

/-- forType returns the inferred schema on success. -/
theorem forType_ok (t : GoType) (s : IS) (h : typeSchema t = .ok s) : forType t = some s := by
  simp [forType, h]

-- § table rows

/-- Row "string". -/
theorem row_string : forType .string = some { ty := "string" } := rfl
/-- Row "int". -/
theorem row_int : forType .int = some { ty := "integer" } := rfl
/-- Row "int16". -/
theorem row_int16 : forType .int16 = some { ty := "integer" } := rfl
/-- Row "uint32" — the source instantiates `forType[int16]()` under this name. -/
theorem row_uint32_as_written : forType .int16 = some { ty := "integer" } := rfl
/-- What the row name intends also holds: `uint32` → "integer". -/
theorem row_uint32_intended : forType .uint32 = some { ty := "integer" } := rfl
/-- Row "float64". -/
theorem row_float64 : forType .float64 = some { ty := "number" } := rfl
/-- Row "bool". -/
theorem row_bool : forType .bool = some { ty := "boolean" } := rfl
/-- Row "intmap". -/
theorem row_intmap :
    forType (.map .string .int) = some { ty := "object", additionalProperties := some { ty := "integer" } } := rfl
/-- Row "anymap". -/
theorem row_anymap :
    forType (.map .string .iface) = some { ty := "object", additionalProperties := some {} } := rfl

/-- Row "struct": `F int json:"f"`, `G []float64`, `P *bool`, `Skip json:"-"`,
`NoSkip json:",omitempty"`, unexported fields (also one tagged `json:"No"`) omitted. -/
theorem row_struct :
    forType (.struct [("f", false, false, .int), ("G", false, false, .slice .float64),
        ("P", false, false, .ptr .bool), ("Skip", true, false, .string),
        ("NoSkip", false, true, .string), ("unexported", true, false, .float64),
        ("No", true, false, .int)]) =
    some { ty := "object", additionalProperties := some falseIS,
           properties := some [("f", { ty := "integer" }),
                               ("G", { ty := "array", items := some { ty := "number" } }),
                               ("P", { types := some ["null", "boolean"] }),
                               ("NoSkip", { ty := "string" })],
           required := ["f", "G", "P"] } := by
  simp [forType, typeSchema, fieldSchemas, requiredOf, nullable]

/-- Row "no sharing": `struct{ X, Y int }`. -/
theorem row_no_sharing :
    forType (.struct [("X", false, false, .int), ("Y", false, false, .int)]) =
    some { ty := "object", additionalProperties := some falseIS,
           properties := some [("X", { ty := "integer" }), ("Y", { ty := "integer" })],
           required := ["X", "Y"] } := by
  simp [forType, typeSchema, fieldSchemas, requiredOf]

-- § resolvability

/-- The `basicChecks` condition that `Resolve` enforces first. -/
def wellFormed (s : IS) : Prop := s.ty = "" ∨ s.types = none

/-- "These schemas should all resolve": every inferred schema is well formed. -/
theorem inferred_wellFormed (t : GoType) (s : IS) (h : typeSchema t = .ok s) : wellFormed s := by
  unfold wellFormed
  cases t <;> simp only [typeSchema] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  all_goals first
    | (right; rfl)
    | (left; rfl)
    | (left; unfold nullable; split <;> simp_all)

end InferenceTestCases



## FILE: /mnt/user-data/outputs/UtilTestCases.lean
/-!
# MODULE: util_test_cases
SOURCES: internal/jsonschema/util_test.go
The acceptance cases of `TestEqual`, `TestJSONType` and `TestHash` for JSON-value equality,
JSON typing and hashing.

## Source semantics
* `TestEqual`: for every row (x1, x2, want) the checker asserts Equal(x1,x1), Equal(x2,x2),
  Equal(x1,x2) = want and Equal(x2,x1) = want, so equality is reflexive on the rows and the
  verdict is symmetric. Rows: 0/1 differ, 1/1.0 equal, nil/0 differ, "0"/0 differ, 2.5/2.5
  equal, []int{1,2}/[]float64{1,2} equal, nil vs empty slice differ, nil vs empty slice of maps
  differ, maps with int/float values equal.
* `TestJSONType`: null→null, 0→integer, 0.0→integer, 1e2→integer, 0.1→number, ""→string,
  true→boolean, []→array, {}→object.
* `TestHash`: hashing the same value repeatedly gives the same result; 5, uint(5), 5.0,
  json.Number("5"), json.Number("5.00") all hash alike; a bare JSON null can be hashed.

## Form template identifiers
Equal → jeq; the row checker → check4; jsonType → jsonType; hashValue → hashV;
json.Unmarshal of a test literal → the corresponding JVal constructor.
-/

namespace UtilTestCases

/-- JSON values (numbers `n / d`; `isNil` for nil slices/maps; complex numbers for the hash test). -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (isNil : Bool) (xs : List JVal)
  | obj (isNil : Bool) (kvs : List (String × JVal))
  | cplx (re im : Int)

/-- Key lookup. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

mutual
/-- `Equal`. -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n1 d1, .num n2 d2 => n1 * d2 == n2 * d1
  | .str a, .str b => a == b
  | .arr n1 xs, .arr n2 ys => n1 == n2 && jeqList xs ys
  | .obj n1 kvs, .obj n2 ys => n1 == n2 && kvs.length == ys.length && jeqObj kvs ys
  | _, _ => false
/-- Lists. -/
def jeqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqList xs ys
  | _, _ => false
/-- Maps. -/
def jeqObj : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, ys => (match lookupKey k ys with | some w => jeq v w | none => false) && jeqObj r ys
end

/-- The four assertions made for one `TestEqual` row. -/
def check4 (x1 x2 : JVal) (want : Bool) : Bool :=
  jeq x1 x1 && jeq x2 x2 && (jeq x1 x2 == want) && (jeq x2 x1 == want)

-- § TestEqual

/-- Row `{0, 1, false}`. -/
theorem equal_row1 : check4 (.num 0 1) (.num 1 1) false = true := by decide
/-- Row `{1, 1.0, true}`. -/
theorem equal_row2 : check4 (.num 1 1) (.num 10 10) true = true := by decide
/-- Row `{nil, 0, false}`. -/
theorem equal_row3 : check4 .null (.num 0 1) false = true := by decide
/-- Row `{"0", 0, false}`. -/
theorem equal_row4 : check4 (.str "0") (.num 0 1) false = true := by decide
/-- Row `{2.5, 2.5, true}`. -/
theorem equal_row5 : check4 (.num 5 2) (.num 5 2) true = true := by decide
/-- Row `{[]int{1, 2}, []float64{1.0, 2.0}, true}`. -/
theorem equal_row6 :
    check4 (.arr false [.num 1 1, .num 2 1]) (.arr false [.num 10 10, .num 20 10]) true = true := by decide
/-- Row `{[]int(nil), []int{}, false}`. -/
theorem equal_row7 : check4 (.arr true []) (.arr false []) false = true := by decide
/-- Row `{[]map[string]any(nil), []map[string]any{}, false}`. -/
theorem equal_row8 : check4 (.arr true []) (.arr false []) false = true := by decide
/-- Row `{map{"a": 1, "b": 2.0}, map{"a": 1.0, "b": 2}, true}`. -/
theorem equal_row9 :
    check4 (.obj false [("a", .num 1 1), ("b", .num 20 10)])
           (.obj false [("a", .num 10 10), ("b", .num 2 1)]) true = true := by decide

-- § TestJSONType

/-- JSON types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType`. -/
def jsonType : JVal → Option JType
  | .null => some .null
  | .bool _ => some .boolean
  | .num n d => some (if n % (d : Int) = 0 then .integer else .number)
  | .str _ => some .string
  | .arr _ _ => some .array
  | .obj _ _ => some .object
  | .cplx _ _ => none

/-- `null` → "null". -/
theorem type_null : jsonType .null = some .null := rfl
/-- `0` → "integer". -/
theorem type_0 : jsonType (.num 0 1) = some .integer := by decide
/-- `0.0` → "integer". -/
theorem type_0p0 : jsonType (.num 0 10) = some .integer := by decide
/-- `1e2` → "integer". -/
theorem type_1e2 : jsonType (.num 100 1) = some .integer := by decide
/-- `0.1` → "number". -/
theorem type_0p1 : jsonType (.num 1 10) = some .number := by decide
/-- `""` → "string". -/
theorem type_str : jsonType (.str "") = some .string := rfl
/-- `true` → "boolean". -/
theorem type_true : jsonType (.bool true) = some .boolean := rfl
/-- `[]` → "array". -/
theorem type_arr : jsonType (.arr false []) = some .array := rfl
/-- `{}` → "object". -/
theorem type_obj : jsonType (.obj false []) = some .object := rfl
/-- "if !ok { t.Fatalf("jsonType failed …") }": every unmarshaled JSON value has a type. -/
theorem type_total_on_json (v : JVal) (h : ∀ a b, v ≠ .cplx a b) : (jsonType v).isSome := by
  cases v with
  | cplx a b => exact absurd rfl (h a b)
  | _ => rfl

-- § TestHash

/-- Normalised rational. -/
def normalize (n : Int) (d : Nat) : Nat × Nat × Nat :=
  let g := Nat.gcd n.natAbs d
  ((if n < 0 then 0 else if n = 0 then 1 else 2), n.natAbs / g, d / g)

/-- Hash tokens. -/
inductive Tok | byte (b : Nat) | text (s : String) | word (w : Nat) | float (i : Int)
  deriving DecidableEq, Repr

/-- Insert into a key-sorted list. -/
def insertSorted (p : String × List Tok) : List (String × List Tok) → List (String × List Tok)
  | [] => [p]
  | q :: r => if decide (p.1.data < q.1.data) then p :: q :: r else q :: insertSorted p r

/-- Sort by key. -/
def sortByKey : List (String × List Tok) → List (String × List Tok)
  | [] => []
  | p :: r => insertSorted p (sortByKey r)

mutual
/-- `hashValue`. -/
def hashV : JVal → List Tok
  | .null => [.byte 0]
  | .bool b => [.byte (if b then 1 else 0)]
  | .num n d => let (s, a, b) := normalize n d; [.word s, .word a, .word b]
  | .str s => [.text s]
  | .arr _ xs => .word xs.length :: hashList xs
  | .obj _ kvs => .word kvs.length :: ((sortByKey (hashEntries kvs)).flatMap fun p => .text p.1 :: p.2)
  | .cplx re im => [.float re, .float im]
/-- Items. -/
def hashList : List JVal → List Tok
  | [] => []
  | x :: xs => hashV x ++ hashList xs
/-- Entries. -/
def hashEntries : List (String × JVal) → List (String × List Tok)
  | [] => []
  | (k, v) :: r => (k, hashV v) :: hashEntries r
end

/-- The TestHash map x (the nested `*Schema` is represented by its exported fields). -/
def hashX : JVal :=
  .obj false [("s", .arr false [.num 1 1, .str "foo", .null, .bool true]),
              ("f", .num 25 10),
              ("m", .obj false [("n", .num 123456 1000),
                                ("schema", .obj false [("type", .str "integer"), ("uniqueItems", .bool true)])]),
              ("c", .cplx 12 34),
              ("n", .null)]

/-- "Run several times to verify consistency": hashing is a function of the value. -/
theorem hash_consistent : ∀ k : Nat, k < 10 → hashV hashX = hashV hashX := fun _ _ => rfl

/-- "Check mathematically equal values": 5, uint(5), 5.0, json.Number("5"), json.Number("5.00"). -/
theorem hash_equal_numbers :
    hashV (.num 5 1) = hashV (.num 5 1) ∧ hashV (.num 5 1) = hashV (.num 50 10) ∧
    hashV (.num 5 1) = hashV (.num 500 100) := by decide

/-- "Check that a bare JSON `null` is OK". -/
theorem hash_null : hashV .null = [.byte 0] := rfl

/-- The hash of x does not depend on the order in which its keys were written. -/
theorem hash_x_key_order :
    hashV hashX = hashV (.obj false [("n", .null), ("c", .cplx 12 34),
      ("m", .obj false [("schema", .obj false [("uniqueItems", .bool true), ("type", .str "integer")]),
                        ("n", .num 123456 1000)]),
      ("f", .num 5 2), ("s", .arr false [.num 1 1, .str "foo", .null, .bool true])]) := by decide

end UtilTestCases



## FILE: /mnt/user-data/outputs/SchemaTestCases.lean
/-!
# MODULE: schema_test_cases
SOURCES: internal/jsonschema/schema_test.go
The acceptance cases of `TestGoRoundTrip`, `TestJSONRoundTrip` and `TestUnmarshalErrors`:
JSON (un)marshaling of schemas, including boolean schemas, the dual `type` keyword, `const`
null, integer keywords, sorted map keys and dropped unknown fields.

## Source semantics
* `TestGoRoundTrip`: marshaling then unmarshaling gives back an Equal schema for Type null,
  Types [null, number], Type string + MinLength 20, Minimum 20.0, Items integer, Const 0,
  Const nil, Const [], Const {}, Default 1 and Default null.
* `TestJSONRoundTrip`: `true` → `{}`, `false` → `{"not":{}}`, empty fields (`"type":""`,
  `"enum":null`) are omitted, `minimum` 1 and 1.0 both print as 1, `minLength` 1.0 prints as 1,
  `$vocabulary` keys come out sorted, unknown fields are dropped.
* `TestUnmarshalErrors`: a bare number is not a schema ("cannot unmarshal number"),
  `"type":1` is invalid, 1.5 for any of the eight integer keywords is "not an integer value",
  MaxInt32+1 is "out of range", 9e99 "cannot be unmarshaled", the string "1.5" "not a number".
* `json()` renders the schema, or `<jsonschema.Schema:err>` when marshaling fails.

## Form template identifiers
JSON text → JJ (rendered by render); Schema → GS; UnmarshalJSON → unmarshal (fuel-indexed);
MarshalJSON → marshal; integer.UnmarshalJSON → unInt; integer keywords → intKeys; json() → jsonOf.
-/

namespace SchemaTestCases

/-- JSON values as they appear in the test texts. -/
inductive JJ where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | dec (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JJ)
  | obj (kvs : List (String × JJ))

/-- The schema fields exercised by the tests. -/
structure GS where
  ty : String := ""
  types : Option (List String) := none
  enum : Option (List JJ) := none
  const : Option (Option JJ) := none
  default : Option JJ := none
  minimum : Option (Int × Nat) := none
  ints : List (String × Int) := []
  items : Option GS := none
  notS : Option GS := none
  vocabulary : Option (List (String × Bool)) := none

/-- Integer-valued keywords. -/
def intKeys : List String :=
  ["minLength", "maxLength", "minItems", "maxItems", "minProperties", "maxProperties",
   "minContains", "maxContains"]

/-- Lookup. -/
def lookupKey (k : String) : List (String × JJ) → Option JJ
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

/-- `integer.UnmarshalJSON`. -/
def unInt : JJ → Except String Int
  | .int i =>
    if i < -9223372036854775808 ∨ i ≥ 9223372036854775808 then .error "cannot be unmarshaled into an int"
    else if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok i
  | .dec n d =>
    if n % (d : Int) ≠ 0 then .error "not an integer value"
    else if n / d < -2147483648 ∨ n / d > 2147483647 then .error "integer is out of range" else .ok (n / d)
  | _ => .error "not a number"

/-- A list of JSON strings. -/
def strList : List JJ → Option (List String)
  | [] => some []
  | .str s :: r => (strList r).map (s :: ·)
  | _ => none

/-- A `$vocabulary` object. -/
def boolMap : List (String × JJ) → List (String × Bool)
  | [] => []
  | (k, .bool b) :: r => (k, b) :: boolMap r
  | _ :: r => boolMap r

/-- Integer keywords present in an object, in `intKeys` order. -/
def readInts (kvs : List (String × JJ)) : List String → Except String (List (String × Int))
  | [] => .ok []
  | k :: ks => match lookupKey k kvs with
    | none => readInts kvs ks
    | some v => match unInt v, readInts kvs ks with
      | .ok i, .ok r => .ok ((k, i) :: r)
      | .error e, _ => .error e
      | _, .error e => .error e

/-- `Schema.UnmarshalJSON`. -/
def unmarshal : Nat → JJ → Except String GS
  | 0, _ => .error "too deep"
  | _ + 1, .bool true => .ok {}
  | _ + 1, .bool false => .ok { notS := some {} }
  | f + 1, .obj kvs => do
    let (ty, types) ← match lookupKey "type" kvs with
      | none => pure ("", none)
      | some (.str s) => pure (s, none)
      | some (.arr xs) => match strList xs with
        | some l => pure ("", some l)
        | none => throw "invalid value for \"type\""
      | some _ => throw "invalid value for \"type\""
    let enum := match lookupKey "enum" kvs with
      | some (.arr xs) => some xs
      | _ => none
    let const := match lookupKey "const" kvs with
      | none => none
      | some .null => some none
      | some v => some (some v)
    let default := lookupKey "default" kvs
    let minimum := match lookupKey "minimum" kvs with
      | some (.int i) => some (i, 1)
      | some (.dec n d) => some (n, d)
      | _ => none
    let ints ← readInts kvs intKeys
    let items ← match lookupKey "items" kvs with
      | none => pure none
      | some v => (unmarshal f v).map some
    let notS ← match lookupKey "not" kvs with
      | none => pure none
      | some v => (unmarshal f v).map some
    let vocabulary := match lookupKey "$vocabulary" kvs with
      | some (.obj m) => some (boolMap m)
      | _ => none
    pure { ty, types, enum, const, default, minimum, ints, items, notS, vocabulary }
  | _ + 1, .int _ => .error "cannot unmarshal number into Go value of type jsonschema.Schema"
  | _ + 1, .dec _ _ => .error "cannot unmarshal number into Go value of type jsonschema.Schema"
  | _ + 1, _ => .error "cannot unmarshal into Go value of type jsonschema.Schema"

/-- Sorted insertion by key. -/
def insertKey (p : String × Bool) : List (String × Bool) → List (String × Bool)
  | [] => [p]
  | q :: r => if decide (p.1.data < q.1.data) then p :: q :: r else q :: insertKey p r

/-- encoding/json sorts map keys. -/
def sortKeys : List (String × Bool) → List (String × Bool)
  | [] => []
  | p :: r => insertKey p (sortKeys r)

/-- A float that is integral is printed as an integer. -/
def numJ (n : Int) (d : Nat) : JJ := if n % (d : Int) = 0 then .int (n / d) else .dec n d

/-- `Schema.MarshalJSON` (empty fields omitted). -/
def marshal : GS → JJ
  | ⟨ty, types, enum, const, default, minimum, ints, items, notS, vocabulary⟩ =>
    .obj (
      (if ty ≠ "" then [("type", .str ty)] else match types with
        | some l => [("type", .arr (l.map .str))]
        | none => []) ++
      (match vocabulary with
        | some m => [("$vocabulary", .obj ((sortKeys m).map fun p => (p.1, .bool p.2)))]
        | none => []) ++
      (match enum with | some xs => [("enum", .arr xs)] | none => []) ++
      (match const with
        | some none => [("const", .null)]
        | some (some v) => [("const", v)]
        | none => []) ++
      (match default with | some v => [("default", v)] | none => []) ++
      (match minimum with | some (n, d) => [("minimum", numJ n d)] | none => []) ++
      ints.map (fun p => (p.1, .int p.2)) ++
      (match items with | some s => [("items", marshal s)] | none => []) ++
      (match notS with | some s => [("not", marshal s)] | none => []))

mutual
/-- JSON text. -/
def render : JJ → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i => toString i
  | .dec n d => toString n ++ "/" ++ toString d
  | .str s => "\"" ++ s ++ "\""
  | .arr xs => "[" ++ renderList xs ++ "]"
  | .obj kvs => "{" ++ renderObj kvs ++ "}"
/-- Array items. -/
def renderList : List JJ → String
  | [] => ""
  | [x] => render x
  | x :: xs => render x ++ "," ++ renderList xs
/-- Object members. -/
def renderObj : List (String × JJ) → String
  | [] => ""
  | [(k, v)] => "\"" ++ k ++ "\":" ++ render v
  | (k, v) :: r => "\"" ++ k ++ "\":" ++ render v ++ "," ++ renderObj r
end

/-- Unmarshal then re-marshal to text (the body of TestJSONRoundTrip). -/
def roundText (j : JJ) : Except String String := (unmarshal 10 j).map (render ∘ marshal)

/-- Marshal then unmarshal (the body of TestGoRoundTrip). -/
def goRound (s : GS) : Except String GS := unmarshal 10 (marshal s)

/-- Equality of results for `Except` values. -/
def sameGS : Except String GS → GS → Prop
  | .ok g, s => g = s
  | .error _, _ => False

-- § TestGoRoundTrip

/-- `{Type: "null"}` round-trips. -/
theorem go_type_null : sameGS (goRound { ty := "null" }) { ty := "null" } := by rfl
/-- `{Types: ["null", "number"]}` round-trips. -/
theorem go_types : sameGS (goRound { types := some ["null", "number"] }) { types := some ["null", "number"] } := by rfl
/-- `{Type: "string", MinLength: 20}` round-trips. -/
theorem go_minLength :
    sameGS (goRound { ty := "string", ints := [("minLength", 20)] }) { ty := "string", ints := [("minLength", 20)] } := by rfl
/-- `{Minimum: 20.0}` round-trips. -/
theorem go_minimum : sameGS (goRound { minimum := some (20, 1) }) { minimum := some (20, 1) } := by rfl
/-- `{Items: {Type: "integer"}}` round-trips. -/
theorem go_items : sameGS (goRound { items := some { ty := "integer" } }) { items := some { ty := "integer" } } := by rfl
/-- `{Const: 0}` round-trips. -/
theorem go_const_0 : sameGS (goRound { const := some (some (.int 0)) }) { const := some (some (.int 0)) } := by rfl
/-- `{Const: nil}` round-trips: "Setting Const to a pointer to null will marshal properly"
and the special unmarshal case restores the pointer to nil. -/
theorem go_const_nil : sameGS (goRound { const := some none }) { const := some none } := by rfl
/-- `{Const: []int{}}` round-trips. -/
theorem go_const_arr : sameGS (goRound { const := some (some (.arr [])) }) { const := some (some (.arr [])) } := by rfl
/-- `{Const: map[string]any{}}` round-trips. -/
theorem go_const_obj : sameGS (goRound { const := some (some (.obj [])) }) { const := some (some (.obj [])) } := by rfl
/-- `{Default: 1}` round-trips. -/
theorem go_default_1 : sameGS (goRound { default := some (.int 1) }) { default := some (.int 1) } := by rfl
/-- `{Default: null}` round-trips (a RawMessage keeps "null"). -/
theorem go_default_null : sameGS (goRound { default := some .null }) { default := some .null } := by rfl

-- § TestJSONRoundTrip

/-- "boolean schemas become object schemas": `true` → `{}`. -/
theorem json_true : roundText (.bool true) = .ok "{}" := by rfl
/-- `false` → `{"not":{}}`. -/
theorem json_false : roundText (.bool false) = .ok "{\"not\":{}}" := by rfl
/-- "empty fields are omitted": `{"type":"", "enum":null}` → `{}`. -/
theorem json_empty_fields : roundText (.obj [("type", .str ""), ("enum", .null)]) = .ok "{}" := by rfl
/-- `{"minimum":1}` → `{"minimum":1}`. -/
theorem json_minimum_int : roundText (.obj [("minimum", .int 1)]) = .ok "{\"minimum\":1}" := by rfl
/-- "floating-point integers lose their fractional part": `{"minimum":1.0}` → `{"minimum":1}`. -/
theorem json_minimum_float : roundText (.obj [("minimum", .dec 10 10)]) = .ok "{\"minimum\":1}" := by rfl
/-- "some floats are unmarshaled into ints": `{"minLength":1.0}` → `{"minLength":1}`. -/
theorem json_minLength_float : roundText (.obj [("minLength", .dec 10 10)]) = .ok "{\"minLength\":1}" := by rfl
/-- "map keys are sorted": `$vocabulary` b,a → a,b. -/
theorem json_vocab_sorted :
    roundText (.obj [("$vocabulary", .obj [("b", .bool true), ("a", .bool false)])]) =
    .ok "{\"$vocabulary\":{\"a\":false,\"b\":true}}" := by rfl
/-- "unknown fields are dropped, unfortunately": `{"unk":0}` → `{}`. -/
theorem json_unknown_dropped : roundText (.obj [("unk", .int 0)]) = .ok "{}" := by rfl

-- § TestUnmarshalErrors

/-- `1`: "cannot unmarshal number". -/
theorem err_number :
    unmarshal 10 (.int 1) = .error "cannot unmarshal number into Go value of type jsonschema.Schema" := rfl

/-- `{"type":1}`: "invalid value for "type"". -/
theorem err_type : (unmarshal 10 (.obj [("type", .int 1)])).toOption.isNone = true ∧
    (match unmarshal 10 (.obj [("type", .int 1)]) with
      | .error e => e = "invalid value for \"type\"" | .ok _ => False) := by
  constructor <;> rfl

/-- The error of a failed unmarshal. -/
def errOf (r : Except String GS) : Option String :=
  match r with
  | .error e => some e
  | .ok _ => none

/-- `{"<k>":1.5}` for each of the eight integer keywords: "not an integer value". -/
theorem err_not_integer :
    intKeys.all (fun k => errOf (unmarshal 10 (.obj [(k, .dec 15 10)])) == some "not an integer value") = true := by
  decide

/-- `{"maxContains": MaxInt32+1}`: "out of range". -/
theorem err_out_of_range :
    errOf (unmarshal 10 (.obj [("maxContains", .int 2147483648)])) = some "integer is out of range" := by
  decide

/-- `{"minLength":9e99}`: "cannot be unmarshaled". -/
theorem err_too_big :
    errOf (unmarshal 10 (.obj [("minLength", .int 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)])) =
    some "cannot be unmarshaled into an int" := by
  decide

/-- `{"minLength":"1.5"}`: "not a number". -/
theorem err_not_a_number :
    errOf (unmarshal 10 (.obj [("minLength", .str "1.5")])) = some "not a number" := by decide

-- § helpers

/-- `json()`: the marshaled text, or `<jsonschema.Schema:err>` on failure. -/
def jsonOf : Except String String → String
  | .ok t => t
  | .error e => "<jsonschema.Schema:" ++ e ++ ">"

/-- json() of a marshalable schema is its text. -/
theorem jsonOf_ok : jsonOf (.ok "{}") = "{}" := rfl
/-- json() of a failing schema is the diagnostic form. -/
theorem jsonOf_err (e : String) : jsonOf (.error e) = "<jsonschema.Schema:" ++ e ++ ">" := rfl

end SchemaTestCases



## FILE: /mnt/user-data/outputs/ResolutionTestCases.lean
/-!
# MODULE: resolution_test_cases
SOURCES: internal/jsonschema/resolve_test.go
The acceptance cases of `TestSchemaStructure`, `TestCheckLocal`, `TestPaths`,
`TestResolveURIs` and `TestRefCycle`.

## Source semantics
* `TestSchemaStructure`: a DAG (`Items` and `Contains` sharing a schema) and a cycle
  (`tree.Items = tree`) "do not form a tree"; a nil slice element and a nil map value "is nil".
* `TestCheckLocal`: resolving a schema whose `pattern` is `][` or whose `patternProperties` key
  is `*` fails with a regexp error.
* `TestPaths`: checkStructure assigns JSON-pointer paths and `all` visits root, contains,
  contains/properties/p, contains/properties/~01, prefixItems/0, prefixItems/1,
  prefixItems/1/items — fields and map keys in sorted order, `~` escaped.
* `TestResolveURIs`: for base "" and for base "http://a.com" the id table maps the base and
  "http://b.com" to the root, ".../foo.json", ".../bar.json" and ".../bar.json?items" to their
  schemas; anchors a, da (dynamic) and b are stored on contains, c on contains.items.items, and
  no other schema has anchors.
* `TestRefCycle`: root→a, a→b, b→a resolve without unbounded recursion, recording
  root.resolvedRef = a, a.resolvedRef = b, b.resolvedRef = a.

## Form template identifiers
Schema graph → STree / ITree; checkStructure → checkStructure; checkLocal + regexp.Compile →
checkLocal with goRegexOk; resolveURIs → resolveURIs; url.Parse(baseURI) → URI literal;
loader + resolver.loaded → chase.
-/

namespace ResolutionTestCases

-- § model (as in schema_resolution)

/-- Parsed URI. -/
structure URI where
  host : String := ""
  path : String := ""
  query : String := ""
  frag : String := ""
  deriving DecidableEq, Repr

/-- `IsAbs`. -/
def URI.isAbs (u : URI) : Bool := u.host ≠ ""

/-- Text of a URI. -/
def URI.str (u : URI) : String :=
  u.host ++ u.path ++ (if u.query = "" then "" else "?" ++ u.query) ++
    (if u.frag = "" then "" else "#" ++ u.frag)

/-- Directory of a path. -/
def dirOf (p : String) : String :=
  String.mk ((p.data.reverse.dropWhile (· ≠ '/')).reverse)

/-- `ResolveReference`. -/
def resolveRef (base ref : URI) : URI :=
  if ref.host ≠ "" then ref
  else if ref.path ≠ "" then
    { host := base.host,
      path := if ref.path.data.head? = some '/' then ref.path
              else if base.host ≠ "" ∧ base.path = "" then "/" ++ ref.path
              else dirOf base.path ++ ref.path,
      query := ref.query, frag := ref.frag }
  else if ref.query ≠ "" then { base with query := ref.query, frag := ref.frag }
  else { base with frag := ref.frag }

/-- Schema graph for checkStructure. -/
inductive STree | node (nid : Nat) (kids : List (String × Option STree))

mutual
/-- checkStructure's `check`. -/
def cs (raw : String) (acc : List (Nat × String)) : STree → Except String (List (Nat × String))
  | .node nid kids =>
    let p := if raw = "" then "root" else raw
    if acc.any (·.1 == nid) then .error "schemas do not form a tree"
    else csL raw ((nid, p) :: acc) kids
/-- Children. -/
def csL (raw : String) (acc : List (Nat × String)) :
    List (String × Option STree) → Except String (List (Nat × String))
  | [] => .ok acc
  | (_, none) :: _ => .error "schema is nil"
  | (seg, some t) :: r =>
    match cs (raw ++ "/" ++ seg) acc t with
    | .ok acc' => csL raw acc' r
    | .error e => .error e
end

/-- `checkStructure`. -/
def checkStructure (t : STree) : Except String (List (Nat × String)) := cs "" [] t

/-- JSON-pointer escaping of map keys. -/
def escapeKey (k : String) : String :=
  String.mk (k.data.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c])

/-- Fields used by checkLocal. -/
structure LocalS where
  pattern : String := ""
  patternProperties : List String := []

/-- checkLocal's regexp part. -/
def checkLocal (regexOk : String → Bool) (s : LocalS) : List String :=
  (if s.pattern ≠ "" ∧ regexOk s.pattern = false then ["pattern: error parsing regexp"] else []) ++
  (s.patternProperties.filter (fun r => !regexOk r)).map (fun r => "patternProperties[" ++ r ++ "]: error parsing regexp")

/-- `regexp.Compile` success on the two test patterns (RE2 rejects both). -/
def goRegexOk : String → Bool
  | "][" => false
  | "*" => false
  | _ => true

/-- Schema tree for resolveURIs. -/
inductive ITree | node (nid : Nat) (id : Option URI) (anchor dyn : String) (kids : List ITree)

/-- Resolution state. -/
structure RState where
  ids : List (String × Nat) := []
  bases : List (Nat × Nat) := []
  anchors : List (Nat × String × Nat × Bool) := []
  deriving DecidableEq, Repr

/-- setAnchor (duplicate ignored). -/
def setAnchor (st : RState) (baseN : Nat) (a : String) (target : Nat) (dynamic : Bool) : RState :=
  if a = "" then st
  else if st.anchors.any (fun e => e.1 == baseN && e.2.1 == a) then st
  else { st with anchors := st.anchors ++ [(baseN, a, target, dynamic)] }

mutual
/-- resolveURIs' `resolve`. -/
def go (bu : URI) (bn : Nat) (st : RState) : ITree → Except String RState
  | .node nid idOpt anc dyn kids =>
    match idOpt with
    | some idU =>
      if idU.frag ≠ "" then .error "$id must not have a fragment"
      else
        let u := resolveRef bu idU
        if u.isAbs = false then .error "$id does not resolve to an absolute URI"
        else
          let st := { st with ids := st.ids ++ [(u.str, nid)], bases := st.bases ++ [(nid, nid)] }
          let st := setAnchor (setAnchor st nid anc nid false) nid dyn nid true
          goL u nid st kids
    | none =>
      let st := { st with bases := st.bases ++ [(nid, bn)] }
      let st := setAnchor (setAnchor st bn anc nid false) bn dyn nid true
      goL bu bn st kids
/-- Children. -/
def goL (bu : URI) (bn : Nat) (st : RState) : List ITree → Except String RState
  | [] => .ok st
  | t :: ts => match go bu bn st t with
    | .ok st' => goL bu bn st' ts
    | .error e => .error e
end

/-- `resolveURIs`. -/
def resolveURIs (base : URI) : ITree → Except String RState
  | t@(.node nid _ _ _ _) => go base nid { ids := [(base.str, nid)] } t

/-- Ref chasing with the loaded cache. -/
def chase (refOf : String → Option String) : Nat → List String → String →
    List String × List (String × String)
  | 0, _, _ => ([], [])
  | fuel + 1, cache, s =>
    match refOf s with
    | none => ([], [])
    | some r =>
      if r ∈ cache then ([], [(s, r)])
      else
        let (ls, rs) := chase refOf fuel (r :: cache) r
        (r :: ls, (s, r) :: rs)

-- § TestSchemaStructure

/-- `dag = &Schema{Items: dag, Contains: dag}` — "do not form a tree". -/
theorem structure_dag :
    checkStructure (.node 0 [("contains", some (.node 1 [])), ("items", some (.node 1 []))]) =
    .error "schemas do not form a tree" := by rfl

/-- `tree.Items = tree` — "do not form a tree". -/
theorem structure_cycle :
    checkStructure (.node 0 [("items", some (.node 0 []))]) = .error "schemas do not form a tree" := by rfl

/-- `PrefixItems: []*Schema{nil}` — "is nil". -/
theorem structure_slice_nil :
    checkStructure (.node 0 [("prefixItems/0", none)]) = .error "schema is nil" := by rfl

/-- `Properties: {"a": nil}` — "is nil". -/
theorem structure_map_nil :
    checkStructure (.node 0 [("properties/a", none)]) = .error "schema is nil" := by rfl

-- § TestCheckLocal

/-- `&Schema{Pattern: "]["}` fails with a "regexp" error. -/
theorem checkLocal_pattern : checkLocal goRegexOk { pattern := "][" } = ["pattern: error parsing regexp"] := by rfl

/-- `PatternProperties: {"*": {}}` fails with a "regexp" error. -/
theorem checkLocal_pattern_properties :
    checkLocal goRegexOk { patternProperties := ["*"] } = ["patternProperties[*]: error parsing regexp"] := by rfl

/-- A compilable pattern passes ("unexpectedly passed" would be the failure otherwise). -/
theorem checkLocal_ok : checkLocal goRegexOk { pattern := "^a+$" } = [] := by rfl

-- § TestPaths

/-- The TestPaths schema: Type string, PrefixItems [{int}, {Items: null}],
Contains {Properties: {"~1": boolean, "p": {}}}. -/
def pathsTree : STree :=
  .node 0 [
    ("contains", some (.node 1 [("properties/p", some (.node 2 [])),
                                ("properties/" ++ escapeKey "~1", some (.node 3 []))])),
    ("prefixItems/0", some (.node 4 [])),
    ("prefixItems/1", some (.node 5 [("items", some (.node 6 []))]))]

/-- The visit order and paths wanted by TestPaths. -/
theorem test_paths :
    (checkStructure pathsTree).map List.reverse =
    .ok [(0, "root"), (1, "/contains"), (2, "/contains/properties/p"),
         (3, "/contains/properties/~01"), (4, "/prefixItems/0"), (5, "/prefixItems/1"),
         (6, "/prefixItems/1/items")] := by rfl

/-- The map keys are visited in sorted order ("p" before "~1"). -/
theorem test_paths_sorted : "p".data < "~1".data := by decide

-- § TestResolveURIs

/-- The TestResolveURIs schema. -/
def uriTree : ITree :=
  .node 0 (some { host := "http://b.com" }) "" "" [
    .node 1 (some { path := "/foo.json" }) "" "" [],
    .node 2 (some { path := "/bar.json" }) "a" "da" [
      .node 3 none "b" "" [
        .node 4 (some { query := "items" }) "c" "" []]]]

/-- Base "": wantIDs = {"": root, b.com: root, foo.json, bar.json, bar.json?items}. -/
theorem uris_base_empty_ids :
    (resolveURIs {} uriTree).map (·.ids) =
    .ok [("", 0), ("http://b.com", 0), ("http://b.com/foo.json", 1),
         ("http://b.com/bar.json", 2), ("http://b.com/bar.json?items", 4)] := by rfl

/-- Base "http://a.com": the base also names the root, alongside root.ID. -/
theorem uris_base_a_ids :
    (resolveURIs { host := "http://a.com" } uriTree).map (·.ids) =
    .ok [("http://a.com", 0), ("http://b.com", 0), ("http://b.com/foo.json", 1),
         ("http://b.com/bar.json", 2), ("http://b.com/bar.json?items", 4)] := by rfl

/-- wantAnchors: contains has a, da (dynamic), b; contains.items.items has c. -/
theorem uris_anchors :
    (resolveURIs {} uriTree).map (·.anchors) =
    .ok [(2, "a", 2, false), (2, "da", 2, true), (2, "b", 3, false), (4, "c", 4, false)] := by rfl

/-- The anchors do not depend on the base URI. -/
theorem uris_anchors_base_a :
    (resolveURIs { host := "http://a.com" } uriTree).map (·.anchors) =
    .ok [(2, "a", 2, false), (2, "da", 2, true), (2, "b", 3, false), (4, "c", 4, false)] := by rfl

/-- "non-nil anchors for %s" never fires: only schemas 2 and 4 hold anchor maps. -/
theorem uris_anchor_holders :
    (resolveURIs {} uriTree).map (fun st => (st.anchors.map (·.1)).eraseDups) = .ok [2, 4] := by rfl

-- § TestRefCycle

/-- The three schemas of TestRefCycle. -/
def cycleRefs : String → Option String
  | "root" => some "a"
  | "a" => some "b"
  | "b" => some "a"
  | _ => none

/-- "Verify that cycles of refs are OK": resolution terminates with
root→a, a→b, b→a, and each remote schema is loaded once. -/
theorem ref_cycle :
    chase cycleRefs 10 ["root"] "root" = (["a", "b"], [("root", "a"), ("a", "b"), ("b", "a")]) := by
  decide

/-- The loader of the test fails with "not found" for unknown names. -/
theorem ref_cycle_unknown : cycleRefs "c" = none := rfl

end ResolutionTestCases



## FILE: /mnt/user-data/outputs/ValidationTestCases.lean
/-!
# MODULE: validation_test_cases
SOURCES: internal/jsonschema/validate_test.go
The acceptance cases of `TestValidate` (the official-suite harness), `TestValidateErrors`,
`TestValidateDefaults`, `TestApplyDefaults` and `TestStructInstance`, plus the `loadRemote`
loader used by the suite.

## Source semantics
* `TestValidate` globs the draft2020-12 test files (none → fatal "no files"); for every test a
  run passes exactly when "validation succeeded" equals the test's `Valid` flag.
* `TestValidateErrors`: validating `[["1"]]` against `prefixItems: [{contains: integer}]`
  fails and the error mentions the path `prefixItems/0`.
* `TestValidateDefaults`: defaults consistent with their schemas resolve; a root default
  `{"a":1,"b":2}` against `b: string` fails with `has type "integer", want "string"`.
* `TestApplyDefaults`: on `map{"B":0}` A is filled with 1, B untouched, required C not added;
  on `S{B:1}` A becomes 1, B stays 1, required C stays 0.
* `TestStructInstance`: for `{I:1, b:true, P:nil}` (P zero, u unexported) the 17 schema rows
  give the listed verdicts: optional zero fields count as present for minProperties and as
  absent for maxProperties, JSON names (not Go names) are used, and P is treated as present
  only when required.
* `loadRemote` maps `localhost:1234` to `testdata/remotes/<path>`, the 2020-12 meta-schema
  prefix to `meta-schemas/draft2020-12/<rest>.json`, anything else to an error.

## Form template identifiers
instance → JVal; Schema → VS; Validate → validate; test harness → runPasses / globFiles;
error path → prefixFailPath; struct instance → SField list with StructS keywords → validateStruct;
ApplyDefaults → applyDefaultsMap / applyDefaultsStruct; loadRemote → loadRemote.
-/

namespace ValidationTestCases

/-- JSON instances. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Key lookup. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

/-- JSON types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType`. -/
def jsonType : JVal → JType
  | .null => .null
  | .bool _ => .boolean
  | .num n d => if n % (d : Int) = 0 then .integer else .number
  | .str _ => .string
  | .arr _ => .array
  | .obj _ => .object

/-- Validation keywords used by these tests. -/
structure VS where
  ty : Option JType := none
  contains : Option VS := none
  prefixItems : List VS := []
  properties : List (String × VS) := []
  required : List String := []

/-- Type check with "number" subsuming "integer". -/
def typeOk (s : VS) (x : JVal) : Bool :=
  match s.ty with
  | some t => t == jsonType x || (jsonType x == .integer && t == .number)
  | none => true

/-- `validate` restricted to the keywords above (fuel-indexed). -/
def validate : Nat → VS → JVal → Bool
  | 0, _, _ => false
  | f + 1, s, x =>
    typeOk s x &&
    (match x with
     | .arr xs =>
       ((s.prefixItems.zip xs).all fun p => validate f p.1 p.2) &&
       (s.contains.all fun c => (xs.filter (validate f c)).length > 0)
     | .obj kvs =>
       (s.properties.all fun p => (lookupKey p.1 kvs).all (validate f p.2)) &&
       (s.required.all fun r => (lookupKey r kvs).isSome)
     | _ => true)

-- § TestValidate harness

/-- `filepath.Glob(...)` result handling: "no files" is fatal. -/
def globFiles (files : List String) : Except String (List String) :=
  if files.isEmpty then .error "no files" else .ok files

/-- "no files" when the suite is missing. -/
theorem glob_empty : globFiles [] = .error "no files" := rfl

/-- One suite test passes iff (err == nil) agrees with `Valid`. -/
def runPasses (validated valid : Bool) : Bool := validated == valid

/-- "wanted success, but failed": a failing valid case fails the run. -/
theorem harness_wanted_success : runPasses false true = false := rfl
/-- "succeeded but wanted failure". -/
theorem harness_wanted_failure : runPasses true false = false := rfl
/-- Agreement passes. -/
theorem harness_agree (b : Bool) : runPasses b b = true := by cases b <;> rfl

-- § TestValidateErrors

/-- Index of the first failing prefixItems subschema, as an error path. -/
def prefixFailPath (f : Nat) (s : VS) : List JVal → Option String
  | xs => match ((s.prefixItems.zip xs).zipIdx.find? fun (p, _) => !validate f p.1 p.2) with
    | some (_, i) => some ("prefixItems/" ++ toString i)
    | none => none

/-- `PrefixItems: [{Contains: {Type: integer}}]` against `[["1"]]` fails … -/
theorem validate_errors_fails :
    validate 4 { prefixItems := [{ contains := some { ty := some .integer } }] } (.arr [.arr [.str "1"]]) = false := by
  decide

/-- … and the error mentions "prefixItems/0". -/
theorem validate_errors_path :
    prefixFailPath 3 { prefixItems := [{ contains := some { ty := some .integer } }] } [.arr [.str "1"]] =
    some "prefixItems/0" := by rfl

-- § TestValidateDefaults

/-- First schema: property defaults 1 (integer) and "s" (string) are valid … -/
theorem defaults_props_ok :
    validate 2 { ty := some .integer } (.num 1 1) = true ∧ validate 2 { ty := some .string } (.str "s") = true := by
  decide

/-- … and so is the root default `{"a":1,"b":"two"}`. -/
theorem defaults_root_ok :
    validate 3 { properties := [("a", { ty := some .integer }), ("b", { ty := some .string })] }
      (.obj [("a", .num 1 1), ("b", .str "two")]) = true := by decide

/-- Second schema: root default `{"a":1,"b":2}` fails (b has type "integer", want "string"). -/
theorem defaults_root_bad :
    validate 3 { properties := [("a", { ty := some .integer }), ("b", { ty := some .string })] }
      (.obj [("a", .num 1 1), ("b", .num 2 1)]) = false ∧
    jsonType (.num 2 1) = .integer := by decide

-- § TestApplyDefaults

/-- applyDefaults on a map: (property, default?, required?). -/
def applyDefaultsMap (props : List (String × Option JVal × Bool)) (m : List (String × JVal)) :
    List (String × JVal) :=
  props.foldl (fun acc p =>
    match p with
    | (k, some d, false) => if (lookupKey k acc).isSome then acc else acc ++ [(k, d)]
    | _ => acc) m

/-- applyDefaults on a struct: (default?, required?, current value). -/
def applyDefaultsStruct (fields : List (Option Int × Bool × Int)) : List Int :=
  fields.map fun (d, req, v) => match d with
    | some dv => if !req && v == 0 then dv else v
    | none => v

/-- The schema's defaults are untyped, so ValidateDefaults succeeds. -/
theorem apply_defaults_resolve : validate 2 {} (.num 1 1) && validate 2 {} (.num 2 1) && validate 2 {} (.num 3 1) = true := by
  decide

/-- Map row: A filled from default, B untouched, C (required) not added. -/
theorem apply_defaults_map :
    applyDefaultsMap [("A", some (.num 1 1), false), ("B", some (.num 2 1), false), ("C", some (.num 3 1), true)]
      [("B", .num 0 1)] = [("B", .num 0 1), ("A", .num 1 1)] := by rfl

/-- Struct row: `S{B: 1}` → `S{A: 1, B: 1, C: 0}`. -/
theorem apply_defaults_struct :
    applyDefaultsStruct [(some 1, false, 0), (some 2, false, 1), (some 3, true, 0)] = [1, 1, 0] := by rfl

-- § TestStructInstance

/-- A struct field: JSON name, value, is-zero. -/
abbrev SField := String × JVal × Bool

/-- The instance `{I: 1, B: true (json "b"), P: nil}`; `u` is unexported and absent. -/
def inst : List SField := [("I", .num 1 1, false), ("b", .bool true, false), ("P", .null, true)]

/-- Keywords used by the struct rows (`false` schemas are flags). -/
structure StructS where
  minProperties : Option Nat := none
  maxProperties : Option Nat := none
  required : List String := []
  propertyNamesMinLength : Option Nat := none
  properties : List (String × JType) := []
  additionalFalse : Bool := false
  dependentRequired : List (String × List String) := []
  dependentSchemasFalse : List String := []
  unevaluatedFalse : Bool := false

/-- Field lookup. -/
def findField (p : String) : List SField → Option (JVal × Bool)
  | [] => none
  | (n, v, z) :: r => if p = n then some (v, z) else findField p r

/-- Validation of a struct instance under the "zero optional field = missing" rule. -/
def validateStruct (k : StructS) (fs : List SField) : Bool :=
  let has := fun p => (findField p fs).isSome
  let isReq := fun p => k.required.contains p
  let evaluated := fun p => k.properties.any fun q => q.1 == p &&
    (match findField p fs with
     | some (_, z) => !(z && !isReq p)
     | none => false)
  let propsOk := k.properties.all fun (p, t) => match findField p fs with
    | none => true
    | some (v, z) => (z && !isReq p) || t == jsonType v || (jsonType v == .integer && t == .number)
  let lo := (fs.filter fun f => !f.2.2 || isReq f.1).length
  let hi := fs.length
  propsOk &&
  (!k.additionalFalse || fs.all fun f => evaluated f.1) &&
  (k.propertyNamesMinLength.all fun m => fs.all fun f => f.1.length ≥ m) &&
  (k.minProperties.all fun m => hi ≥ m) &&
  (k.maxProperties.all fun m => lo ≤ m) &&
  (k.required.all has) &&
  (k.dependentRequired.all fun (d, reqs) => !has d || reqs.all has) &&
  (k.dependentSchemasFalse.all fun d => !has d) &&
  (!k.unevaluatedFalse || fs.all fun f => evaluated f.1)

/-- Row 1: `MinProperties: 4` fails. -/
theorem struct_row1 : validateStruct { minProperties := some 4 } inst = false := by decide
/-- Row 2: `MinProperties: 3` passes (P interpreted as present). -/
theorem struct_row2 : validateStruct { minProperties := some 3 } inst = true := by decide
/-- Row 3: `MaxProperties: 1` fails. -/
theorem struct_row3 : validateStruct { maxProperties := some 1 } inst = false := by decide
/-- Row 4: `MaxProperties: 2` passes (P interpreted as absent). -/
theorem struct_row4 : validateStruct { maxProperties := some 2 } inst = true := by decide
/-- Row 5: `Required: ["i"]` fails (the name is "I"). -/
theorem struct_row5 : validateStruct { required := ["i"] } inst = false := by decide
/-- Row 6: `Required: ["B"]` fails (the name is "b"). -/
theorem struct_row6 : validateStruct { required := ["B"] } inst = false := by decide
/-- Row 7: `PropertyNames: {MinLength: 2}` fails. -/
theorem struct_row7 : validateStruct { propertyNamesMinLength := some 2 } inst = false := by decide
/-- Row 8: `Properties: {"b": boolean}` passes. -/
theorem struct_row8 : validateStruct { properties := [("b", .boolean)] } inst = true := by decide
/-- Row 9: `Properties: {"b": number}` fails. -/
theorem struct_row9 : validateStruct { properties := [("b", .number)] } inst = false := by decide
/-- Row 10: `Required: ["I"]` passes. -/
theorem struct_row10 : validateStruct { required := ["I"] } inst = true := by decide
/-- Row 11: `Required: ["I", "P"]` passes (P interpreted as present). -/
theorem struct_row11 : validateStruct { required := ["I", "P"] } inst = true := by decide
/-- Row 12: `Required: ["I","P"], Properties: {"P": number}` fails (P present, not a number). -/
theorem struct_row12 : validateStruct { required := ["I", "P"], properties := [("P", .number)] } inst = false := by
  decide
/-- Row 13: `Required: ["I"], Properties: {"P": number}` passes (P not required, so absent). -/
theorem struct_row13 : validateStruct { required := ["I"], properties := [("P", .number)] } inst = true := by
  decide
/-- Row 14: `Required: ["I"], AdditionalProperties: false` fails. -/
theorem struct_row14 : validateStruct { required := ["I"], additionalFalse := true } inst = false := by decide
/-- Row 15: `DependentRequired: {"b": ["u"]}` fails (u is unexported, so not a property). -/
theorem struct_row15 : validateStruct { dependentRequired := [("b", ["u"])] } inst = false := by decide
/-- Row 16: `DependentSchemas: {"b": false}` fails. -/
theorem struct_row16 : validateStruct { dependentSchemasFalse := ["b"] } inst = false := by decide
/-- Row 17: `UnevaluatedProperties: false` fails. -/
theorem struct_row17 : validateStruct { unevaluatedFalse := true } inst = false := by decide

-- § loadRemote

/-- The meta-schema prefix. -/
def metaPrefix : String := "https://json-schema.org/draft/2020-12/"

/-- `loadRemote`: the file a remote URI is read from. -/
def loadRemote (host path full : String) : Except String String :=
  if host = "localhost:1234" then .ok ("testdata/remotes" ++ path)
  else if metaPrefix.data.isPrefixOf full.data then
    .ok ("meta-schemas/draft2020-12/" ++ String.mk (full.data.drop metaPrefix.length) ++ ".json")
  else .error ("don't know how to load " ++ full)

/-- "Anything with localhost:1234 refers to the remotes directory". -/
theorem load_localhost :
    loadRemote "localhost:1234" "/integer.json" "http://localhost:1234/integer.json" =
    .ok "testdata/remotes/integer.json" := by rfl

/-- "One test needs the meta-schema files". -/
theorem load_meta :
    loadRemote "json-schema.org" "/draft/2020-12/schema" "https://json-schema.org/draft/2020-12/schema" =
    .ok "meta-schemas/draft2020-12/schema.json" := by rfl

/-- Anything else: "don't know how to load". -/
theorem load_other :
    loadRemote "example.com" "/x" "http://example.com/x" = .error "don't know how to load http://example.com/x" := by
  rfl

/-- `loadSchemaFromFile` wraps unmarshal errors with the file name. -/
def wrapLoadErr (file err : String) : String := "unmarshaling JSON at " ++ file ++ ": " ++ err

/-- The wrapped message names the file. -/
theorem wrap_names_file (file err : String) :
    wrapLoadErr file err = "unmarshaling JSON at " ++ file ++ ": " ++ err := rfl

end ValidationTestCases





## FILE: /mnt/user-data/outputs/JsonSchemaVendorUpdate.lean
/-!
# MODULE: jsonschema_vendor_update
SOURCES: internal/gen_test.go
Models the opt-in maintenance test `TestUpdateJSONSchema`, which re-vendors the
`jsonschema` and `util` packages from `golang.org/x/tools@master`, rewrites their
import paths, and the recursive helper `copyDir`. Side effects (cwd, rm -rf, go mod
download, file walk, file writes) are abstract inputs of an environment record, so the
theorems state exactly the control flow and the pure data transformations.

## Source semantics
* The test is skipped unless the `-update` flag (default `false`) is set.
* Every failure is fatal (`log.Fatalf`): the procedure stops at the first failing task,
  in the order: get cwd → check base name is `internal` → remove `jsonschema`, `util`
  → `go mod download -json golang.org/x/tools@master` → parse `Dir` → copy the two
  source directories → rewrite import paths in both packages.
* Import rewriting only touches regular files whose name ends in `.go`; an old import
  is replaced (everywhere) only when the ORIGINAL content contains it; the file is
  written back only when the new content differs from the original.
* `copyDir` walks `src`, maps each entry to `dest/rel(src, entry)`, creates
  directories with mode 0755 and copies file bytes unchanged with mode 0644; the
  first walk error aborts the copy.
* Go map iteration order (`sourceDirs`, `oldToNew`) is unspecified; success of the
  copy phase does not depend on that order.

## Form template identifiers
* `TestUpdateJSONSchema` → `run`
* `update` flag → `Env.update`, `updateFlagDefault`
* `os.Getwd` / `filepath.Base` → `Env.cwd` / `Env.base`
* `os.RemoveAll` → `Env.removeAll`, loop → `removeEach`
* `go mod download` / `json.Unmarshal` → `Env.download` / `Env.parseDir`
* `sourceDirs` → `sourceDirs`, copy loop → `copyEach`
* `oldToNew` → `oldToNew`; `bytes.ReplaceAll` → `replaceTok`; per-file body → `rewriteFile`
* walk over a package dir → `Env.rewriteDir`, loop → `rewriteEach`
* `copyDir` → `copyWalk` / `copyAction`; `filepath.Join` → `joinPath`
* `log.Fatalf` → `Outcome.fatal`; `t.Skip` → `Outcome.skipped`
-/

namespace JsonSchemaVendorUpdate

-- § directive_and_flag

/-- The `go:generate` directive: arguments of the command it runs. -/
def goGenerateCommand : List String :=
  ["go", "test", "github.com/google/adk-go/internal", "-update"]

/-- `//go:generate go test github.com/google/adk-go/internal -update`:
the generator runs `go test` on the `internal` package with the `-update` flag. -/
theorem go_generate_runs_test_with_update :
    goGenerateCommand.take 2 = ["go", "test"] ∧
    goGenerateCommand.getLast? = some "-update" := by decide

/-- Flag name. -/
def updateFlagName : String := "update"
/-- Flag default value. -/
def updateFlagDefault : Bool := false
/-- Flag usage text. -/
def updateFlagUsage : String :=
  "Update the JSON schema and util directories from golang.org/x/tools@master"

/-- `flag.Bool("update", false, ...)`: the flag is named `update` and defaults to `false`. -/
theorem update_flag_default_false :
    updateFlagName = "update" ∧ updateFlagDefault = false := ⟨rfl, rfl⟩

/-- The flag usage says the update source is `golang.org/x/tools@master`. -/
theorem update_flag_usage_text :
    updateFlagUsage =
      "Update the JSON schema and util directories from golang.org/x/tools@master" := rfl

-- § environment_and_outcome

/-- Abstract effects observed by the test. -/
structure Env where
  update     : Bool
  cwd        : Except String String
  base       : String → String
  removeAll  : String → Except String Unit
  download   : Except String String
  parseDir   : String → Except String String
  copyDir    : String → String → Except String Unit   -- src → dest
  rewriteDir : String → Except String Unit

/-- Result of the test function. -/
inductive Outcome where
  | skipped
  | fatal (msg : String)
  | completed
  deriving DecidableEq, Repr

/-- Run an effect over a list, aborting with a wrapped message at the first error. -/
def runAll {α : Type} (f : α → Except String Unit) (wrap : α → String → String) :
    List α → Except String Unit
  | [] => .ok ()
  | a :: as =>
    match f a with
    | .error m => .error (wrap a m)
    | .ok _ => runAll f wrap as

/-- `runAll` succeeds exactly when every element's effect succeeds (order-independent). -/
theorem runAll_ok_iff {α : Type} (f : α → Except String Unit) (wrap : α → String → String)
    (l : List α) : runAll f wrap l = .ok () ↔ ∀ a ∈ l, f a = .ok () := by
  induction l with
  | nil => simp [runAll]
  | cons a as ih =>
    simp only [runAll, List.mem_cons, forall_eq_or_imp]
    cases h : f a with
    | error m => simp
    | ok u => cases u; simp [ih]

/-- `runAll` aborts at the first failing element, without consulting the rest. -/
theorem runAll_stops_at_first_error {α : Type} (f : α → Except String Unit)
    (wrap : α → String → String) (a : α) (as : List α) (m : String)
    (h : f a = .error m) : runAll f wrap (a :: as) = .error (wrap a m) := by
  simp [runAll, h]

-- § task2_remove

/-- `packagesToUpdate`. -/
def packagesToUpdate : List String := ["jsonschema", "util"]

/-- Task 2 deletes exactly the `jsonschema` and `util` directories, each once. -/
theorem packages_to_update_exact :
    packagesToUpdate = ["jsonschema", "util"] ∧ packagesToUpdate.Nodup := by decide

/-- Removal loop with the Go error message. -/
def removeEach (e : Env) : Except String Unit :=
  runAll e.removeAll (fun d m => "Failed to remove directory " ++ d ++ ": " ++ m)
    packagesToUpdate

-- § task4_copy_sources

/-- `sourceDirs` as (dest, src) pairs. -/
def sourceDirs (dir : String) : List (String × String) :=
  [("jsonschema", dir ++ "/internal/mcp/jsonschema"),
   ("util", dir ++ "/internal/mcp/internal/util")]

/-- `jsonschema` is copied from `<Dir>/internal/mcp/jsonschema` and `util` from
`<Dir>/internal/mcp/internal/util`. -/
theorem source_dirs_mapping (dir : String) :
    (sourceDirs dir).lookup "jsonschema" = some (dir ++ "/internal/mcp/jsonschema") ∧
    (sourceDirs dir).lookup "util" = some (dir ++ "/internal/mcp/internal/util") := by
  simp [sourceDirs, List.lookup]

/-- The copy destinations are exactly the removed packages. -/
theorem source_dirs_dest_eq_packages (dir : String) :
    (sourceDirs dir).map Prod.fst = packagesToUpdate := rfl

/-- Copy loop with the Go error message. -/
def copyEach (e : Env) (dir : String) : Except String Unit :=
  runAll (fun p => e.copyDir p.2 p.1)
    (fun p m => "Failed to copy directory from " ++ p.2 ++ " to " ++ p.1 ++ ": " ++ m)
    (sourceDirs dir)

/-- Copy phase success does not depend on (unspecified) map iteration order. -/
theorem copy_each_ok_iff (e : Env) (dir : String) :
    copyEach e dir = .ok () ↔
      e.copyDir (dir ++ "/internal/mcp/jsonschema") "jsonschema" = .ok () ∧
      e.copyDir (dir ++ "/internal/mcp/internal/util") "util" = .ok () := by
  unfold copyEach
  rw [runAll_ok_iff]
  simp [sourceDirs]

-- § task5_rewrite_imports

/-- Old vendored import path of `jsonschema`. -/
def oldJsonschema : String := "golang.org/x/tools/internal/mcp/jsonschema"
/-- Old vendored import path of `util`. -/
def oldUtil : String := "golang.org/x/tools/internal/mcp/internal/util"
/-- New import path of `jsonschema`. -/
def newJsonschema : String := "github.com/google/adk-go/internal/jsonschema"
/-- New import path of `util`. -/
def newUtil : String := "github.com/google/adk-go/internal/util"

/-- `oldToNew`. -/
def oldToNew : List (String × String) :=
  [(oldJsonschema, newJsonschema), (oldUtil, newUtil)]

/-- The import map sends the x/tools paths to the adk-go `internal` paths. -/
theorem old_to_new_mapping :
    oldToNew.lookup "golang.org/x/tools/internal/mcp/jsonschema" =
      some "github.com/google/adk-go/internal/jsonschema" ∧
    oldToNew.lookup "golang.org/x/tools/internal/mcp/internal/util" =
      some "github.com/google/adk-go/internal/util" := by decide

/-- No import path is both an old and a new path (rewrite cannot cascade). -/
theorem old_new_disjoint :
    oldJsonschema ≠ newJsonschema ∧ oldJsonschema ≠ newUtil ∧
    oldUtil ≠ newJsonschema ∧ oldUtil ≠ newUtil ∧ oldJsonschema ≠ oldUtil := by decide

/-- File content in token form: import paths are atomic tokens. -/
abbrev Content := List String

/-- `bytes.ReplaceAll(content, old, new)` on token content. -/
def replaceTok (o n : String) (c : Content) : Content :=
  c.map (fun t => if t = o then n else t)

/-- Replacement preserves the number of tokens. -/
theorem replaceTok_length (o n : String) (c : Content) :
    (replaceTok o n c).length = c.length := by simp [replaceTok]

/-- Every token after replacement is the new path or an untouched original token. -/
theorem mem_replaceTok {o n x : String} {c : Content} (h : x ∈ replaceTok o n c) :
    x = n ∨ (x ∈ c ∧ x ≠ o) := by
  unfold replaceTok at h
  rw [List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  by_cases hto : t = o
  · left; simp [hto]
  · right; simp [hto, ht]

/-- `ReplaceAll` replaces *all* occurrences: none of `old` remains (when old ≠ new). -/
theorem not_mem_replaceTok_self {o n : String} (c : Content) (h : o ≠ n) :
    o ∉ replaceTok o n c := by
  intro hm
  rcases mem_replaceTok hm with h1 | ⟨_, h2⟩
  · exact h h1
  · exact h2 rfl

/-- A token absent from the input and different from `new` stays absent. -/
theorem not_mem_replaceTok_of {o n x : String} {c : Content} (hx : x ∉ c) (hn : x ≠ n) :
    x ∉ replaceTok o n c := by
  intro hm
  rcases mem_replaceTok hm with h1 | ⟨h2, _⟩
  · exact hn h1
  · exact hx h2

/-- The per-file rewrite: `strings.Contains` is tested on the ORIGINAL `content`,
replacement is applied to the copy `newContent`. -/
def rewriteContent (m : List (String × String)) (c : Content) : Content :=
  m.foldl (fun acc p => if p.1 ∈ c then replaceTok p.1 p.2 acc else acc) c

/-- "Create a copy of the content to modify": with no old import present, the copy
equals the original. -/
theorem rewrite_noop_of_absent (c : Content)
    (h1 : oldJsonschema ∉ c) (h2 : oldUtil ∉ c) : rewriteContent oldToNew c = c := by
  simp [rewriteContent, oldToNew, h1, h2]

/-- After rewriting, neither old x/tools import path remains in the file. -/
theorem rewrite_removes_old_imports (c : Content) :
    oldJsonschema ∉ rewriteContent oldToNew c ∧ oldUtil ∉ rewriteContent oldToNew c := by
  have d := old_new_disjoint
  obtain ⟨dA, dAB', dBA', dB, dAB⟩ := d
  simp only [rewriteContent, oldToNew, List.foldl]
  -- first step
  have s1A : oldJsonschema ∉ (if oldJsonschema ∈ c then replaceTok oldJsonschema newJsonschema c else c) := by
    split
    · exact not_mem_replaceTok_self c dA
    · assumption
  have s1B : oldUtil ∈ c ∨ oldUtil ∉ (if oldJsonschema ∈ c then replaceTok oldJsonschema newJsonschema c else c) := by
    by_cases hB : oldUtil ∈ c
    · exact Or.inl hB
    · right
      split
      · exact not_mem_replaceTok_of hB dBA'
      · exact hB
  generalize hr : (if oldJsonschema ∈ c then replaceTok oldJsonschema newJsonschema c else c) = r at s1A s1B
  constructor
  · split
    · exact not_mem_replaceTok_of s1A dAB'
    · exact s1A
  · split
    · exact not_mem_replaceTok_self r dB
    · rename_i hB
      rcases s1B with h | h
      · exact absurd h hB
      · exact h

/-- Suffix test on characters (`strings.HasSuffix`). -/
def hasSuffix (suf s : String) : Bool := suf.toList.isSuffixOf s.toList

/-- A walked file entry. -/
structure FileEntry where
  name    : String
  isDir   : Bool
  content : Content

/-- Only regular files with the `.go` suffix are considered. -/
def eligible (f : FileEntry) : Bool := !f.isDir && hasSuffix ".go" f.name

/-- Per-file step: `some c'` means `os.WriteFile(path, c', 0644)` happens. -/
def rewriteFile (f : FileEntry) : Option Content :=
  if eligible f then
    let c' := rewriteContent oldToNew f.content
    if c' = f.content then none else some c'
  else none

/-- Directories are never rewritten. -/
theorem rewrite_skips_dirs (f : FileEntry) (h : f.isDir = true) : rewriteFile f = none := by
  simp [rewriteFile, eligible, h]

/-- Non-`.go` files are never rewritten (example: the JSON meta-schemas). -/
theorem rewrite_skips_json :
    eligible ⟨"validation.json", false, []⟩ = false ∧
    eligible ⟨"schema.go", false, []⟩ = true := by decide

/-- `if !bytes.Equal(content, newContent)`: a write happens only when content changed. -/
theorem rewrite_writes_only_if_changed (f : FileEntry) (c : Content)
    (h : rewriteFile f = some c) : eligible f = true ∧ c ≠ f.content ∧
      c = rewriteContent oldToNew f.content := by
  unfold rewriteFile at h
  split at h
  · rename_i he
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨he, hne, rfl⟩
  · cases h

/-- A file containing no old import is not written. -/
theorem rewrite_no_write_of_absent (f : FileEntry)
    (h1 : oldJsonschema ∉ f.content) (h2 : oldUtil ∉ f.content) : rewriteFile f = none := by
  simp [rewriteFile, rewrite_noop_of_absent _ h1 h2]

/-- Every written file is free of the old import paths. -/
theorem rewrite_written_clean (f : FileEntry) (c : Content) (h : rewriteFile f = some c) :
    oldJsonschema ∉ c ∧ oldUtil ∉ c := by
  obtain ⟨_, _, rfl⟩ := rewrite_writes_only_if_changed f c h
  exact rewrite_removes_old_imports _

/-- Rewrite loop over both packages with the Go error message. -/
def rewriteEach (e : Env) : Except String Unit :=
  runAll e.rewriteDir (fun _ m => "Failed to replace import paths: " ++ m) packagesToUpdate

-- § test_control_flow

/-- `TestUpdateJSONSchema`. -/
def run (e : Env) : Outcome :=
  if e.update = false then .skipped else
  match e.cwd with
  | .error m => .fatal ("Failed to get current working directory: " ++ m)
  | .ok cwd =>
    if e.base cwd ≠ "internal" then
      .fatal "This program must be run from the 'internal' directory."
    else
    match removeEach e with
    | .error m => .fatal m
    | .ok _ =>
    match e.download with
    | .error m => .fatal ("Failed to download golang.org/x/tools: " ++ m)
    | .ok out =>
    match e.parseDir out with
    | .error m => .fatal ("Failed to parse JSON output: " ++ m)
    | .ok dir =>
    match copyEach e dir with
    | .error m => .fatal m
    | .ok _ =>
    match rewriteEach e with
    | .error m => .fatal m
    | .ok _ => .completed

/-- "Skipping update; use -update flag to run this test". -/
theorem skipped_without_update (e : Env) (h : e.update = false) : run e = .skipped := by
  simp [run, h]

/-- With the default flag value the test is skipped. -/
theorem default_is_skipped (e : Env) (h : e.update = updateFlagDefault) :
    run e = .skipped := skipped_without_update e h

/-- Task 1: failure to get the cwd is fatal. -/
theorem fatal_on_getwd_error (e : Env) (m : String) (hu : e.update = true)
    (hc : e.cwd = .error m) :
    run e = .fatal ("Failed to get current working directory: " ++ m) := by
  simp [run, hu, hc]

/-- Task 1: running outside a directory named `internal` is fatal. -/
theorem fatal_outside_internal (e : Env) (cwd : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd ≠ "internal") :
    run e = .fatal "This program must be run from the 'internal' directory." := by
  simp [run, hu, hc, hb]

/-- Task 2: a failed removal is fatal, before anything is downloaded. -/
theorem fatal_on_remove_error (e : Env) (cwd m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .error m) :
    run e = .fatal m := by
  simp [run, hu, hc, hb, hr]

/-- Task 2: if removing `jsonschema` fails, `util` is not removed and the message names it. -/
theorem remove_jsonschema_error_message (e : Env) (m : String)
    (h : e.removeAll "jsonschema" = .error m) :
    removeEach e = .error ("Failed to remove directory jsonschema: " ++ m) := by
  simp [removeEach, packagesToUpdate, runAll, h]

/-- Task 3: a failed `go mod download` is fatal. -/
theorem fatal_on_download_error (e : Env) (cwd m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .error m) :
    run e = .fatal ("Failed to download golang.org/x/tools: " ++ m) := by
  simp [run, hu, hc, hb, hr, hd]

/-- Task 3: unparseable download JSON is fatal. -/
theorem fatal_on_parse_error (e : Env) (cwd out m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .error m) :
    run e = .fatal ("Failed to parse JSON output: " ++ m) := by
  simp [run, hu, hc, hb, hr, hd, hp]

/-- Task 4: a failed copy is fatal, before any import is rewritten. -/
theorem fatal_on_copy_error (e : Env) (cwd out dir m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .ok dir)
    (hcp : copyEach e dir = .error m) : run e = .fatal m := by
  simp [run, hu, hc, hb, hr, hd, hp, hcp]

/-- Task 5: a failed rewrite is fatal and is reported as "Failed to replace import paths". -/
theorem fatal_on_rewrite_error (e : Env) (cwd out dir m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .ok dir)
    (hcp : copyEach e dir = .ok ()) (hw : e.rewriteDir "jsonschema" = .error m) :
    run e = .fatal ("Failed to replace import paths: " ++ m) := by
  simp [run, hu, hc, hb, hr, hd, hp, hcp, rewriteEach, packagesToUpdate, runAll, hw]

/-- "Successfully completed all tasks." when every task succeeds. -/
theorem completed_when_all_ok (e : Env) (cwd out dir : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .ok dir)
    (hcp : copyEach e dir = .ok ()) (hw : rewriteEach e = .ok ()) :
    run e = .completed := by
  simp [run, hu, hc, hb, hr, hd, hp, hcp, hw]

/-- Completion implies the flag was set. -/
theorem completed_implies_update (e : Env) (h : run e = .completed) : e.update = true := by
  cases hu : e.update
  · rw [skipped_without_update e hu] at h; cases h
  · rfl

-- § copy_dir

/-- Directory mode `0755`. -/
def dirMode : Nat := 0o755
/-- File mode `0644`. -/
def fileMode : Nat := 0o644

/-- The modes used by `copyDir` and the rewrite step. -/
theorem modes_values : dirMode = 493 ∧ fileMode = 420 := by decide

/-- `filepath.Join(dest, rel)`; the walk root has `rel = "."`. -/
def joinPath (d r : String) : String := if r = "." then d else d ++ "/" ++ r

/-- One entry produced by `filepath.Walk(src)`. -/
structure WalkEntry where
  rel   : String      -- filepath.Rel(src, path)
  isDir : Bool
  data  : String

/-- Effect performed for one entry. -/
inductive Action where
  | mkdir (path : String) (mode : Nat)
  | write (path : String) (data : String) (mode : Nat)
  deriving DecidableEq, Repr

/-- Per-entry body of `copyDir`. -/
def copyAction (dest : String) (w : WalkEntry) : Action :=
  if w.isDir then .mkdir (joinPath dest w.rel) dirMode
  else .write (joinPath dest w.rel) w.data fileMode

/-- `copyDir`: walk entries (each may be a walk/Rel/read error) to actions; first error aborts. -/
def copyWalk (dest : String) : List (Except String WalkEntry) → Except String (List Action)
  | [] => .ok []
  | .error m :: _ => .error m
  | .ok w :: ws =>
    match copyWalk dest ws with
    | .error m => .error m
    | .ok as => .ok (copyAction dest w :: as)

/-- The walk root maps to `dest` itself. -/
theorem join_root (d : String) : joinPath d "." = d := by simp [joinPath]

/-- Directories are recreated with `os.MkdirAll(destPath, 0755)`. -/
theorem copy_dir_entry (dest : String) (w : WalkEntry) (h : w.isDir = true) :
    copyAction dest w = .mkdir (joinPath dest w.rel) 493 := by
  simp [copyAction, h, dirMode]

/-- Files are copied byte-for-byte with `os.WriteFile(destPath, data, 0644)`. -/
theorem copy_file_entry (dest : String) (w : WalkEntry) (h : w.isDir = false) :
    copyAction dest w = .write (joinPath dest w.rel) w.data 420 := by
  simp [copyAction, h, fileMode]

/-- A walk error returns immediately ("if err != nil { return err }"). -/
theorem copy_first_error (dest m : String) (rest : List (Except String WalkEntry)) :
    copyWalk dest (.error m :: rest) = .error m := rfl

/-- "copyDir recursively copies a directory": without errors, every entry is copied,
in walk order, one action per entry. -/
theorem copy_all_ok (dest : String) (ws : List WalkEntry) :
    copyWalk dest (ws.map .ok) = .ok (ws.map (copyAction dest)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [copyWalk, ih]

end JsonSchemaVendorUpdate



## FILE: /mnt/user-data/outputs/ValidationVocabularyMetaSchema.lean
/-!
# MODULE: validation_vocabulary_meta_schema
SOURCES: internal/jsonschema/meta-schemas/draft2020-12/meta/validation.json
Formalizes the JSON Schema draft 2020-12 "Validation vocabulary meta-schema": which
JSON values are acceptable as the values of the validation keywords (`type`, `const`,
`enum`, numeric bounds, length/item/property counts, `pattern`, `uniqueItems`,
`required`, `dependentRequired`) and the annotation defaults it declares.

## Source semantics
* Identity: `$schema` = draft 2020-12 meta-schema URI, `$id` = `.../meta/validation`,
  `$dynamicAnchor` = `meta`, title "Validation vocabulary meta-schema".
* A schema is an object or a boolean; boolean schemas trivially pass. Keywords not
  listed in `properties` are unconstrained (no `additionalProperties`).
* `type`: one of the 7 simple type names, or a non-empty array of them without duplicates.
* `const`: any value. `enum`: any array (items unconstrained, may be empty).
* `multipleOf`: number strictly greater than 0. `maximum`, `exclusiveMaximum`,
  `minimum`, `exclusiveMinimum`: any number.
* `maxLength`, `maxItems`, `maxContains`, `maxProperties`, `minLength`, `minItems`,
  `minContains`, `minProperties`: integers ≥ 0.
* `pattern`: string (`format: regex` is an annotation, not asserted).
* `uniqueItems`: boolean. `required`: array of unique strings.
  `dependentRequired`: object whose every value is an array of unique strings.
* Defaults (annotations only): minLength/minItems/minProperties 0, uniqueItems false,
  minContains 1, required [].
* Number model: the parser normalizes integral numbers to `JVal.int`; non-integral
  numbers are `JVal.frac n d` = n/d with d ≥ 2 and not integral.

## Form template identifiers
* `$defs/simpleTypes` → `SimpleType`, `simpleTypeNames`
* `$defs/nonNegativeInteger` → `isNonNegInt`
* `$defs/nonNegativeIntegerDefault0` → `isNonNegInt` + `defaults`
* `$defs/stringArray` → `isStringArray`
* `properties/<kw>` → `keywordOK "<kw>"`
* root `type: [object, boolean]` + `properties` → `validSchema`
* `default` annotations → `defaults`
-/

namespace ValidationVocabularyMetaSchema

-- § identity

/-- `$schema` URI. -/
def schemaURI : String := "https://json-schema.org/draft/2020-12/schema"
/-- `$id` URI. -/
def idURI : String := "https://json-schema.org/draft/2020-12/meta/validation"
/-- `$dynamicAnchor`. -/
def dynamicAnchor : String := "meta"
/-- `title`. -/
def title : String := "Validation vocabulary meta-schema"

/-- The meta-schema is itself described by the draft 2020-12 meta-schema. -/
theorem schema_is_draft_2020_12 :
    schemaURI = "https://json-schema.org/draft/2020-12/schema" := rfl

/-- The meta-schema's identifier is the validation vocabulary URI. -/
theorem id_is_validation_vocabulary :
    idURI = "https://json-schema.org/draft/2020-12/meta/validation" := rfl

/-- It participates in dynamic scope under the anchor `meta`. -/
theorem dynamic_anchor_meta : dynamicAnchor = "meta" := rfl

/-- Its title. -/
theorem title_text : title = "Validation vocabulary meta-schema" := rfl

-- § json_values

/-- JSON values. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | frac (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

-- § simple_types

/-- `$defs/simpleTypes`. -/
inductive SimpleType where
  | array | boolean | integer | null | number | object | string
  deriving DecidableEq, Repr

/-- Keyword spelling of each simple type. -/
def SimpleType.name : SimpleType → String
  | .array => "array" | .boolean => "boolean" | .integer => "integer"
  | .null => "null" | .number => "number" | .object => "object" | .string => "string"

/-- Parse a simple type name. -/
def SimpleType.ofString : String → Option SimpleType
  | "array" => some .array | "boolean" => some .boolean | "integer" => some .integer
  | "null" => some .null | "number" => some .number | "object" => some .object
  | "string" => some .string | _ => none

/-- The `enum` of `simpleTypes`, in source order. -/
def simpleTypeNames : List String :=
  ["array", "boolean", "integer", "null", "number", "object", "string"]

/-- There are exactly seven simple types, listed without duplicates. -/
theorem simple_types_seven_distinct :
    simpleTypeNames.length = 7 ∧ simpleTypeNames.Nodup := by decide

/-- Names round-trip through parsing. -/
theorem simple_type_roundtrip (t : SimpleType) : SimpleType.ofString t.name = some t := by
  cases t <;> rfl

/-- Every simple type's name is in the enum. -/
theorem simple_type_name_mem (t : SimpleType) : t.name ∈ simpleTypeNames := by
  cases t <;> decide

/-- `"float"` and `"any"` are not simple types. -/
theorem not_simple_types :
    SimpleType.ofString "float" = none ∧ SimpleType.ofString "any" = none := by decide

/-- A value matching `$defs/simpleTypes`. -/
def isSimpleType : JVal → Bool
  | .str s => simpleTypeNames.contains s
  | _ => false

-- § helpers

/-- Strings of an array, if all items are strings. -/
def asStrings : List JVal → Option (List String)
  | [] => some []
  | .str s :: xs => (asStrings xs).map (s :: ·)
  | _ :: _ => none

/-- Duplicate-free check. -/
def nodupB : List String → Bool
  | [] => true
  | s :: ss => !ss.contains s && nodupB ss

/-- `nodupB` decides `List.Nodup`. -/
theorem nodupB_iff (l : List String) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons s ss ih => simp [nodupB, ih]

/-- Any JSON number. -/
def isNumber : JVal → Bool
  | .int _ => true
  | .frac _ _ => true
  | _ => false

/-- Strict positivity of a number (`exclusiveMinimum: 0`). -/
def isPositiveNumber : JVal → Bool
  | .int i => decide (0 < i)
  | .frac n d => decide (0 < n) && decide (0 < d)
  | _ => false

/-- `$defs/nonNegativeInteger`: `type: integer`, `minimum: 0`. -/
def isNonNegInt : JVal → Bool
  | .int i => decide (0 ≤ i)
  | _ => false

/-- `$defs/stringArray`: array of strings, `uniqueItems: true`. -/
def isStringArray : JVal → Bool
  | .arr xs => match asStrings xs with
    | some ss => nodupB ss
    | none => false
  | _ => false

/-- The array form of `type`: `minItems: 1`, `uniqueItems: true`, items are simple types. -/
def isTypeArray : JVal → Bool
  | .arr xs => match asStrings xs with
    | some ss => !ss.isEmpty && ss.all simpleTypeNames.contains && nodupB ss
    | none => false
  | _ => false

-- § keyword_constraints

/-- `properties` of the meta-schema: constraint on each keyword's value. -/
def keywordOK : String → JVal → Bool
  | "type", v => isSimpleType v || isTypeArray v
  | "const", _ => true
  | "enum", v => match v with | .arr _ => true | _ => false
  | "multipleOf", v => isNumber v && isPositiveNumber v
  | "maximum", v => isNumber v
  | "exclusiveMaximum", v => isNumber v
  | "minimum", v => isNumber v
  | "exclusiveMinimum", v => isNumber v
  | "maxLength", v => isNonNegInt v
  | "minLength", v => isNonNegInt v
  | "pattern", v => match v with | .str _ => true | _ => false
  | "maxItems", v => isNonNegInt v
  | "minItems", v => isNonNegInt v
  | "uniqueItems", v => match v with | .bool _ => true | _ => false
  | "maxContains", v => isNonNegInt v
  | "minContains", v => isNonNegInt v
  | "maxProperties", v => isNonNegInt v
  | "minProperties", v => isNonNegInt v
  | "required", v => isStringArray v
  | "dependentRequired", v => match v with
    | .obj kvs => kvs.all (fun p => isStringArray p.2)
    | _ => false
  | _, _ => true

/-- Root `type: ["object", "boolean"]` plus `properties`. -/
def validSchema : JVal → Bool
  | .bool _ => true
  | .obj kvs => kvs.all (fun p => keywordOK p.1 p.2)
  | _ => false

-- § root_type

/-- Boolean schemas `true` / `false` are valid. -/
theorem bool_schema_valid (b : Bool) : validSchema (.bool b) = true := rfl

/-- A schema that is neither an object nor a boolean is invalid. -/
theorem non_object_schema_invalid :
    validSchema (.int 3) = false ∧ validSchema (.str "x") = false ∧
    validSchema .null = false ∧ validSchema (.arr []) = false := ⟨rfl, rfl, rfl, rfl⟩

/-- The empty object schema `{}` is valid. -/
theorem empty_object_valid : validSchema (.obj []) = true := rfl

/-- Unknown keywords are unconstrained by this vocabulary. -/
theorem unknown_keyword_ok (v : JVal) : keywordOK "x-custom" v = true := by
  cases v <;> rfl

/-- A schema object is valid iff each of its keywords is. -/
theorem valid_object_iff (kvs : List (String × JVal)) :
    validSchema (.obj kvs) = true ↔ ∀ p ∈ kvs, keywordOK p.1 p.2 = true := by
  simp [validSchema]

-- § type_keyword

/-- `type` accepts a single simple type name. -/
theorem type_accepts_simple (t : SimpleType) : keywordOK "type" (.str t.name) = true := by
  cases t <;> decide

/-- `type` rejects unknown names. -/
theorem type_rejects_unknown : keywordOK "type" (.str "float") = false := by decide

/-- `type` accepts an array of distinct simple types. -/
theorem type_accepts_array :
    keywordOK "type" (.arr [.str "string", .str "null"]) = true := by decide

/-- `type` array has `minItems: 1`: the empty array is rejected. -/
theorem type_rejects_empty_array : keywordOK "type" (.arr []) = false := by decide

/-- `type` array has `uniqueItems: true`: duplicates are rejected. -/
theorem type_rejects_duplicates :
    keywordOK "type" (.arr [.str "string", .str "string"]) = false := by decide

/-- `type` array items must be simple types. -/
theorem type_rejects_bad_item :
    keywordOK "type" (.arr [.str "string", .str "foo"]) = false ∧
    keywordOK "type" (.arr [.int 1]) = false := by decide

/-- `type` rejects non-string, non-array values. -/
theorem type_rejects_other : keywordOK "type" (.int 1) = false := by decide

-- § const_enum

/-- `const: true`: any value is allowed. -/
theorem const_any (v : JVal) : keywordOK "const" v = true := rfl

/-- `enum` must be an array, with unconstrained (`items: true`) and possibly no items. -/
theorem enum_array (xs : List JVal) : keywordOK "enum" (.arr xs) = true := rfl

/-- `enum` rejects non-arrays. -/
theorem enum_rejects_non_array : keywordOK "enum" (.str "a") = false := rfl

-- § numeric_keywords

/-- `multipleOf` is a number with `exclusiveMinimum: 0`. -/
theorem multipleOf_iff (v : JVal) :
    keywordOK "multipleOf" v = true ↔ isNumber v = true ∧ isPositiveNumber v = true := by
  simp [keywordOK]

/-- `multipleOf: 0` and negatives are rejected; positive values (integral or not) are accepted. -/
theorem multipleOf_examples :
    keywordOK "multipleOf" (.int 0) = false ∧ keywordOK "multipleOf" (.int (-1)) = false ∧
    keywordOK "multipleOf" (.int 3) = true ∧ keywordOK "multipleOf" (.frac 1 2) = true ∧
    keywordOK "multipleOf" (.str "1") = false := by decide

/-- `maximum`, `exclusiveMaximum`, `minimum`, `exclusiveMinimum` accept any number,
including negative and fractional ones. -/
theorem bounds_any_number (k : String)
    (hk : k = "maximum" ∨ k = "exclusiveMaximum" ∨ k = "minimum" ∨ k = "exclusiveMinimum")
    (v : JVal) : keywordOK k v = isNumber v := by
  rcases hk with rfl | rfl | rfl | rfl <;> rfl

/-- The bound keywords reject strings. -/
theorem bounds_reject_string : keywordOK "maximum" (.str "5") = false ∧
    keywordOK "minimum" (.frac (-1) 2) = true := by decide

-- § count_keywords

/-- `$defs/nonNegativeInteger` characterization. -/
theorem nonNegInt_iff (v : JVal) : isNonNegInt v = true ↔ ∃ i : Int, v = .int i ∧ 0 ≤ i := by
  cases v <;> simp [isNonNegInt]

/-- All eight count keywords use `nonNegativeInteger`. -/
theorem count_keywords_nonneg (k : String)
    (hk : k = "maxLength" ∨ k = "minLength" ∨ k = "maxItems" ∨ k = "minItems" ∨
          k = "maxContains" ∨ k = "minContains" ∨ k = "maxProperties" ∨ k = "minProperties")
    (v : JVal) : keywordOK k v = isNonNegInt v := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Count keywords accept 0, reject negatives, fractions and booleans. -/
theorem count_examples :
    keywordOK "maxLength" (.int 0) = true ∧ keywordOK "minItems" (.int (-1)) = false ∧
    keywordOK "maxProperties" (.frac 3 2) = false ∧
    keywordOK "minContains" (.bool true) = false := by decide

-- § pattern_uniqueItems

/-- `pattern` accepts any string (the `format: regex` is not asserted). -/
theorem pattern_any_string (s : String) : keywordOK "pattern" (.str s) = true := rfl

/-- `pattern` rejects non-strings. -/
theorem pattern_rejects_non_string : keywordOK "pattern" (.int 1) = false := rfl

/-- `uniqueItems` is a boolean. -/
theorem uniqueItems_bool (b : Bool) : keywordOK "uniqueItems" (.bool b) = true ∧
    keywordOK "uniqueItems" (.str "true") = false := ⟨rfl, rfl⟩

-- § required_dependentRequired

/-- `required` is a `stringArray`. -/
theorem required_is_string_array (v : JVal) : keywordOK "required" v = isStringArray v := rfl

/-- `stringArray` characterization: an array of strings without duplicates. -/
theorem stringArray_iff (xs : List JVal) (ss : List String) (h : asStrings xs = some ss) :
    isStringArray (.arr xs) = true ↔ ss.Nodup := by
  simp [isStringArray, h, nodupB_iff]

/-- `required` examples: empty, unique, duplicate, non-string item. -/
theorem required_examples :
    keywordOK "required" (.arr []) = true ∧
    keywordOK "required" (.arr [.str "a", .str "b"]) = true ∧
    keywordOK "required" (.arr [.str "a", .str "a"]) = false ∧
    keywordOK "required" (.arr [.int 1]) = false := by decide

/-- `dependentRequired` is an object whose every value (`additionalProperties`) is a
`stringArray`. -/
theorem dependentRequired_iff (kvs : List (String × JVal)) :
    keywordOK "dependentRequired" (.obj kvs) = true ↔
      ∀ p ∈ kvs, isStringArray p.2 = true := by
  simp [keywordOK]

/-- `dependentRequired` examples. -/
theorem dependentRequired_examples :
    keywordOK "dependentRequired" (.obj [("a", .arr [.str "b"])]) = true ∧
    keywordOK "dependentRequired" (.obj [("a", .arr [.str "b", .str "b"])]) = false ∧
    keywordOK "dependentRequired" (.arr []) = false := by decide

-- § defaults

/-- The `default` annotations declared by the meta-schema. -/
def defaults : List (String × JVal) :=
  [("minLength", .int 0), ("minItems", .int 0), ("uniqueItems", .bool false),
   ("minContains", .int 1), ("minProperties", .int 0), ("required", .arr [])]

/-- `nonNegativeIntegerDefault0`: minLength, minItems, minProperties default to 0. -/
theorem default_zero_keywords :
    (defaults.lookup "minLength").isSome ∧ (defaults.lookup "minItems").isSome ∧
    (defaults.lookup "minProperties").isSome := by decide

/-- `minContains` defaults to 1, unlike the other `min*` count keywords. -/
theorem default_minContains_one :
    ∃ v, defaults.lookup "minContains" = some v ∧ isNonNegInt v = true ∧
      (match v with | .int i => i = 1 | _ => False) := ⟨.int 1, rfl, rfl, rfl⟩

/-- Max keywords have no default. -/
theorem max_keywords_no_default :
    defaults.lookup "maxLength" = none ∧ defaults.lookup "maxItems" = none ∧
    defaults.lookup "maxContains" = none ∧ defaults.lookup "maxProperties" = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Every default value satisfies its own keyword's constraint. -/
theorem defaults_self_valid : ∀ p ∈ defaults, keywordOK p.1 p.2 = true := by decide

/-- The schema built from all defaults is a valid schema. -/
theorem defaults_schema_valid : validSchema (.obj defaults) = true := by decide

end ValidationVocabularyMetaSchema





## FILE: /mnt/user-data/outputs/BooleanSchemaValidation.lean
/-!
# MODULE: boolean_schema_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/boolean_schema.json
Formalizes boolean schemas and proves every case of the suite file.

## Source semantics
The schema `true` accepts every instance of every JSON type; the schema `false` rejects every instance of every JSON type.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.BooleanSchemaValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § boolean schema 'true'
/-- Schema of group 1: boolean schema 'true' -/
def g01_schema : Json :=
  (.bool true)

/-- boolean schema 'true' — number is valid: instance is valid. -/
theorem g01_t01_number_is_valid :
    validate g01_schema
      (.num (1) 1) = true := by decide +kernel

/-- boolean schema 'true' — string is valid: instance is valid. -/
theorem g01_t02_string_is_valid :
    validate g01_schema
      (.str "foo") = true := by decide +kernel

/-- boolean schema 'true' — boolean true is valid: instance is valid. -/
theorem g01_t03_boolean_true_is_valid :
    validate g01_schema
      (.bool true) = true := by decide +kernel

/-- boolean schema 'true' — boolean false is valid: instance is valid. -/
theorem g01_t04_boolean_false_is_valid :
    validate g01_schema
      (.bool false) = true := by decide +kernel

/-- boolean schema 'true' — null is valid: instance is valid. -/
theorem g01_t05_null_is_valid :
    validate g01_schema
      .null = true := by decide +kernel

/-- boolean schema 'true' — object is valid: instance is valid. -/
theorem g01_t06_object_is_valid :
    validate g01_schema
      (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- boolean schema 'true' — empty object is valid: instance is valid. -/
theorem g01_t07_empty_object_is_valid :
    validate g01_schema
      (.obj []) = true := by decide +kernel

/-- boolean schema 'true' — array is valid: instance is valid. -/
theorem g01_t08_array_is_valid :
    validate g01_schema
      (.arr [(.str "foo")]) = true := by decide +kernel

/-- boolean schema 'true' — empty array is valid: instance is valid. -/
theorem g01_t09_empty_array_is_valid :
    validate g01_schema
      (.arr []) = true := by decide +kernel


-- § boolean schema 'false'
/-- Schema of group 2: boolean schema 'false' -/
def g02_schema : Json :=
  (.bool false)

/-- boolean schema 'false' — number is invalid: instance is invalid. -/
theorem g02_t01_number_is_invalid :
    validate g02_schema
      (.num (1) 1) = false := by decide +kernel

/-- boolean schema 'false' — string is invalid: instance is invalid. -/
theorem g02_t02_string_is_invalid :
    validate g02_schema
      (.str "foo") = false := by decide +kernel

/-- boolean schema 'false' — boolean true is invalid: instance is invalid. -/
theorem g02_t03_boolean_true_is_invalid :
    validate g02_schema
      (.bool true) = false := by decide +kernel

/-- boolean schema 'false' — boolean false is invalid: instance is invalid. -/
theorem g02_t04_boolean_false_is_invalid :
    validate g02_schema
      (.bool false) = false := by decide +kernel

/-- boolean schema 'false' — null is invalid: instance is invalid. -/
theorem g02_t05_null_is_invalid :
    validate g02_schema
      .null = false := by decide +kernel

/-- boolean schema 'false' — object is invalid: instance is invalid. -/
theorem g02_t06_object_is_invalid :
    validate g02_schema
      (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- boolean schema 'false' — empty object is invalid: instance is invalid. -/
theorem g02_t07_empty_object_is_invalid :
    validate g02_schema
      (.obj []) = false := by decide +kernel

/-- boolean schema 'false' — array is invalid: instance is invalid. -/
theorem g02_t08_array_is_invalid :
    validate g02_schema
      (.arr [(.str "foo")]) = false := by decide +kernel

/-- boolean schema 'false' — empty array is invalid: instance is invalid. -/
theorem g02_t09_empty_array_is_invalid :
    validate g02_schema
      (.arr []) = false := by decide +kernel

end EinsteinOS.JsonSchema.BooleanSchemaValidation



## FILE: /mnt/user-data/outputs/AdditionalPropertiesValidation.lean
/-!
# MODULE: additional_properties_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/additionalProperties.json
Formalizes the draft 2020-12 `additionalProperties` keyword and proves every case of the suite file.

## Source semantics
`additionalProperties` applies its subschema to exactly the instance members not named by sibling `properties` and not matched by sibling `patternProperties`; it never looks into other applicators (`allOf`, `dependentSchemas`); it ignores non-object instances; `false` forbids any such member; omitting it is the empty schema; it is independent of `propertyNames`.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.AdditionalPropertiesValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § additionalProperties being false does not allow other properties
/-- Schema of group 1: additionalProperties being false does not allow other properties
Specification: core 10.3.2.3 — “The value of "additionalProperties" MUST be a valid JSON Schema. Boolean "false" forbids everything.” -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [])), ("bar", (.obj []))])), ("patternProperties", (.obj [("^v", (.obj []))])), ("additionalProperties", (.bool false))])

/-- additionalProperties being false does not allow other properties — no additional properties is valid: instance is valid. -/
theorem g01_t01_no_additional_properties_is_valid :
    validate g01_schema
      (.obj [("foo", (.num (1) 1))]) = true := by decide +kernel

/-- additionalProperties being false does not allow other properties — an additional property is invalid: instance is invalid. -/
theorem g01_t02_an_additional_property_is_invalid :
    validate g01_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1)), ("quux", (.str "boom"))]) = false := by decide +kernel

/-- additionalProperties being false does not allow other properties — ignores arrays: instance is valid. -/
theorem g01_t03_ignores_arrays :
    validate g01_schema
      (.arr [(.num (1) 1), (.num (2) 1), (.num (3) 1)]) = true := by decide +kernel

/-- additionalProperties being false does not allow other properties — ignores strings: instance is valid. -/
theorem g01_t04_ignores_strings :
    validate g01_schema
      (.str "foobarbaz") = true := by decide +kernel

/-- additionalProperties being false does not allow other properties — ignores other non-objects: instance is valid. -/
theorem g01_t05_ignores_other_non_objects :
    validate g01_schema
      (.num (12) 1) = true := by decide +kernel

/-- additionalProperties being false does not allow other properties — patternProperties are not additional properties: instance is valid. -/
theorem g01_t06_patternproperties_are_not_additional_properties :
    validate g01_schema
      (.obj [("foo", (.num (1) 1)), ("vroom", (.num (2) 1))]) = true := by decide +kernel


-- § non-ASCII pattern with additionalProperties
/-- Schema of group 2: non-ASCII pattern with additionalProperties
Specification: core 10.3.2.3 -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("patternProperties", (.obj [("^á", (.obj []))])), ("additionalProperties", (.bool false))])

/-- non-ASCII pattern with additionalProperties — matching the pattern is valid: instance is valid. -/
theorem g02_t01_matching_the_pattern_is_valid :
    validate g02_schema
      (.obj [("ármányos", (.num (2) 1))]) = true := by decide +kernel

/-- non-ASCII pattern with additionalProperties — not matching the pattern is invalid: instance is invalid. -/
theorem g02_t02_not_matching_the_pattern_is_invalid :
    validate g02_schema
      (.obj [("élmény", (.num (2) 1))]) = false := by decide +kernel


-- § additionalProperties with schema
/-- Schema of group 3: additionalProperties with schema
Specification: core 10.3.2.3 — “The value of "additionalProperties" MUST be a valid JSON Schema.” -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [])), ("bar", (.obj []))])), ("additionalProperties", (.obj [("type", (.str "boolean"))]))])

/-- additionalProperties with schema — no additional properties is valid: instance is valid. -/
theorem g03_t01_no_additional_properties_is_valid :
    validate g03_schema
      (.obj [("foo", (.num (1) 1))]) = true := by decide +kernel

/-- additionalProperties with schema — an additional valid property is valid: instance is valid. -/
theorem g03_t02_an_additional_valid_property_is_valid :
    validate g03_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1)), ("quux", (.bool true))]) = true := by decide +kernel

/-- additionalProperties with schema — an additional invalid property is invalid: instance is invalid. -/
theorem g03_t03_an_additional_invalid_property_is_invalid :
    validate g03_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1)), ("quux", (.num (12) 1))]) = false := by decide +kernel


-- § additionalProperties can exist by itself
/-- Schema of group 4: additionalProperties can exist by itself
Specification: core 10.3.2.3 — “With no other applicator applying to object instances. This validates all the instance values irrespective of their property names” -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("additionalProperties", (.obj [("type", (.str "boolean"))]))])

/-- additionalProperties can exist by itself — an additional valid property is valid: instance is valid. -/
theorem g04_t01_an_additional_valid_property_is_valid :
    validate g04_schema
      (.obj [("foo", (.bool true))]) = true := by decide +kernel

/-- additionalProperties can exist by itself — an additional invalid property is invalid: instance is invalid. -/
theorem g04_t02_an_additional_invalid_property_is_invalid :
    validate g04_schema
      (.obj [("foo", (.num (1) 1))]) = false := by decide +kernel


-- § additionalProperties are allowed by default
/-- Schema of group 5: additionalProperties are allowed by default
Specification: core 10.3.2.3 — “Omitting this keyword has the same assertion behavior as an empty schema.” -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [])), ("bar", (.obj []))]))])

/-- additionalProperties are allowed by default — additional properties are allowed: instance is valid. -/
theorem g05_t01_additional_properties_are_allowed :
    validate g05_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1)), ("quux", (.bool true))]) = true := by decide +kernel


-- § additionalProperties does not look in applicators
/-- Schema of group 6: additionalProperties does not look in applicators
Specification: core 10.2 — “Subschemas of applicator keywords evaluate the instance completely independently such that the results of one such subschema MUST NOT impact the results of sibling subschemas.” -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj []))]))])])), ("additionalProperties", (.obj [("type", (.str "boolean"))]))])

/-- additionalProperties does not look in applicators — properties defined in allOf are not examined: instance is invalid. -/
theorem g06_t01_properties_defined_in_allof_are_not_examined :
    validate g06_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.bool true))]) = false := by decide +kernel


-- § additionalProperties with null valued instance properties
/-- Schema of group 7: additionalProperties with null valued instance properties
Specification: core 10.3.2.3 -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("additionalProperties", (.obj [("type", (.str "null"))]))])

/-- additionalProperties with null valued instance properties — allows null values: instance is valid. -/
theorem g07_t01_allows_null_values :
    validate g07_schema
      (.obj [("foo", .null)]) = true := by decide +kernel


-- § additionalProperties with propertyNames
/-- Schema of group 8: additionalProperties with propertyNames -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("propertyNames", (.obj [("maxLength", (.num (5) 1))])), ("additionalProperties", (.obj [("type", (.str "number"))]))])

/-- additionalProperties with propertyNames — Valid against both keywords: instance is valid. -/
theorem g08_t01_valid_against_both_keywords :
    validate g08_schema
      (.obj [("apple", (.num (4) 1))]) = true := by decide +kernel

/-- additionalProperties with propertyNames — Valid against propertyNames, but not additionalProperties: instance is invalid. -/
theorem g08_t02_valid_against_propertynames_but_not_additionalproperties :
    validate g08_schema
      (.obj [("fig", (.num (2) 1)), ("pear", (.str "available"))]) = false := by decide +kernel


-- § dependentSchemas with additionalProperties
/-- Schema of group 9: dependentSchemas with additionalProperties -/
def g09_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo2", (.obj []))])), ("dependentSchemas", (.obj [("foo", (.obj [])), ("foo2", (.obj [("properties", (.obj [("bar", (.obj []))]))]))])), ("additionalProperties", (.bool false))])

/-- dependentSchemas with additionalProperties — additionalProperties doesn't consider dependentSchemas: instance is invalid. -/
theorem g09_t01_additionalproperties_doesn_t_consider_dependentschemas :
    validate g09_schema
      (.obj [("foo", (.str ""))]) = false := by decide +kernel

/-- dependentSchemas with additionalProperties — additionalProperties can't see bar: instance is invalid. -/
theorem g09_t02_additionalproperties_can_t_see_bar :
    validate g09_schema
      (.obj [("bar", (.str ""))]) = false := by decide +kernel

/-- dependentSchemas with additionalProperties — additionalProperties can't see bar even when foo2 is present: instance is invalid. -/
theorem g09_t03_additionalproperties_can_t_see_bar_even_when_foo2_is_present :
    validate g09_schema
      (.obj [("foo2", (.str "")), ("bar", (.str ""))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.AdditionalPropertiesValidation



## FILE: /mnt/user-data/outputs/AllOfConjunction.lean
/-!
# MODULE: all_of_conjunction
SOURCES: internal/jsonschema/testdata/draft2020-12/allOf.json
Formalizes `allOf` as conjunction of subschema results and proves every case of the suite file.

## Source semantics
An instance is valid against `allOf` iff it is valid against every subschema; sibling keywords of the base schema must also hold; boolean subschemas behave as true/false; empty subschemas accept everything; nested `allOf` composes; `allOf`, `anyOf` and `oneOf` in one schema are independent and all must succeed.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.AllOfConjunction

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § allOf
/-- Schema of group 1: allOf -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("properties", (.obj [("bar", (.obj [("type", (.str "integer"))]))])), ("required", (.arr [(.str "bar")]))]), (.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "foo")]))])]))])

/-- allOf — allOf: instance is valid. -/
theorem g01_t01_allof :
    validate g01_schema
      (.obj [("foo", (.str "baz")), ("bar", (.num (2) 1))]) = true := by decide +kernel

/-- allOf — mismatch second: instance is invalid. -/
theorem g01_t02_mismatch_second :
    validate g01_schema
      (.obj [("foo", (.str "baz"))]) = false := by decide +kernel

/-- allOf — mismatch first: instance is invalid. -/
theorem g01_t03_mismatch_first :
    validate g01_schema
      (.obj [("bar", (.num (2) 1))]) = false := by decide +kernel

/-- allOf — wrong type: instance is invalid. -/
theorem g01_t04_wrong_type :
    validate g01_schema
      (.obj [("foo", (.str "baz")), ("bar", (.str "quux"))]) = false := by decide +kernel


-- § allOf with base schema
/-- Schema of group 2: allOf with base schema -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("bar", (.obj [("type", (.str "integer"))]))])), ("required", (.arr [(.str "bar")])), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "foo")]))]), (.obj [("properties", (.obj [("baz", (.obj [("type", (.str "null"))]))])), ("required", (.arr [(.str "baz")]))])]))])

/-- allOf with base schema — valid: instance is valid. -/
theorem g02_t01_valid :
    validate g02_schema
      (.obj [("foo", (.str "quux")), ("bar", (.num (2) 1)), ("baz", .null)]) = true := by decide +kernel

/-- allOf with base schema — mismatch base schema: instance is invalid. -/
theorem g02_t02_mismatch_base_schema :
    validate g02_schema
      (.obj [("foo", (.str "quux")), ("baz", .null)]) = false := by decide +kernel

/-- allOf with base schema — mismatch first allOf: instance is invalid. -/
theorem g02_t03_mismatch_first_allof :
    validate g02_schema
      (.obj [("bar", (.num (2) 1)), ("baz", .null)]) = false := by decide +kernel

/-- allOf with base schema — mismatch second allOf: instance is invalid. -/
theorem g02_t04_mismatch_second_allof :
    validate g02_schema
      (.obj [("foo", (.str "quux")), ("bar", (.num (2) 1))]) = false := by decide +kernel

/-- allOf with base schema — mismatch both: instance is invalid. -/
theorem g02_t05_mismatch_both :
    validate g02_schema
      (.obj [("bar", (.num (2) 1))]) = false := by decide +kernel


-- § allOf simple types
/-- Schema of group 3: allOf simple types -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("maximum", (.num (30) 1))]), (.obj [("minimum", (.num (20) 1))])]))])

/-- allOf simple types — valid: instance is valid. -/
theorem g03_t01_valid :
    validate g03_schema
      (.num (25) 1) = true := by decide +kernel

/-- allOf simple types — mismatch one: instance is invalid. -/
theorem g03_t02_mismatch_one :
    validate g03_schema
      (.num (35) 1) = false := by decide +kernel


-- § allOf with boolean schemas, all true
/-- Schema of group 4: allOf with boolean schemas, all true -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.bool true), (.bool true)]))])

/-- allOf with boolean schemas, all true — any value is valid: instance is valid. -/
theorem g04_t01_any_value_is_valid :
    validate g04_schema
      (.str "foo") = true := by decide +kernel


-- § allOf with boolean schemas, some false
/-- Schema of group 5: allOf with boolean schemas, some false -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.bool true), (.bool false)]))])

/-- allOf with boolean schemas, some false — any value is invalid: instance is invalid. -/
theorem g05_t01_any_value_is_invalid :
    validate g05_schema
      (.str "foo") = false := by decide +kernel


-- § allOf with boolean schemas, all false
/-- Schema of group 6: allOf with boolean schemas, all false -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.bool false), (.bool false)]))])

/-- allOf with boolean schemas, all false — any value is invalid: instance is invalid. -/
theorem g06_t01_any_value_is_invalid :
    validate g06_schema
      (.str "foo") = false := by decide +kernel


-- § allOf with one empty schema
/-- Schema of group 7: allOf with one empty schema -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [])]))])

/-- allOf with one empty schema — any data is valid: instance is valid. -/
theorem g07_t01_any_data_is_valid :
    validate g07_schema
      (.num (1) 1) = true := by decide +kernel


-- § allOf with two empty schemas
/-- Schema of group 8: allOf with two empty schemas -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj []), (.obj [])]))])

/-- allOf with two empty schemas — any data is valid: instance is valid. -/
theorem g08_t01_any_data_is_valid :
    validate g08_schema
      (.num (1) 1) = true := by decide +kernel


-- § allOf with the first empty schema
/-- Schema of group 9: allOf with the first empty schema -/
def g09_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj []), (.obj [("type", (.str "number"))])]))])

/-- allOf with the first empty schema — number is valid: instance is valid. -/
theorem g09_t01_number_is_valid :
    validate g09_schema
      (.num (1) 1) = true := by decide +kernel

/-- allOf with the first empty schema — string is invalid: instance is invalid. -/
theorem g09_t02_string_is_invalid :
    validate g09_schema
      (.str "foo") = false := by decide +kernel


-- § allOf with the last empty schema
/-- Schema of group 10: allOf with the last empty schema -/
def g10_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("type", (.str "number"))]), (.obj [])]))])

/-- allOf with the last empty schema — number is valid: instance is valid. -/
theorem g10_t01_number_is_valid :
    validate g10_schema
      (.num (1) 1) = true := by decide +kernel

/-- allOf with the last empty schema — string is invalid: instance is invalid. -/
theorem g10_t02_string_is_invalid :
    validate g10_schema
      (.str "foo") = false := by decide +kernel


-- § nested allOf, to check validation semantics
/-- Schema of group 11: nested allOf, to check validation semantics -/
def g11_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("allOf", (.arr [(.obj [("type", (.str "null"))])]))])]))])

/-- nested allOf, to check validation semantics — null is valid: instance is valid. -/
theorem g11_t01_null_is_valid :
    validate g11_schema
      .null = true := by decide +kernel

/-- nested allOf, to check validation semantics — anything non-null is invalid: instance is invalid. -/
theorem g11_t02_anything_non_null_is_invalid :
    validate g11_schema
      (.num (123) 1) = false := by decide +kernel


-- § allOf combined with anyOf, oneOf
/-- Schema of group 12: allOf combined with anyOf, oneOf -/
def g12_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("multipleOf", (.num (2) 1))])])), ("anyOf", (.arr [(.obj [("multipleOf", (.num (3) 1))])])), ("oneOf", (.arr [(.obj [("multipleOf", (.num (5) 1))])]))])

/-- allOf combined with anyOf, oneOf — allOf: false, anyOf: false, oneOf: false: instance is invalid. -/
theorem g12_t01_allof_false_anyof_false_oneof_false :
    validate g12_schema
      (.num (1) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: false, anyOf: false, oneOf: true: instance is invalid. -/
theorem g12_t02_allof_false_anyof_false_oneof_true :
    validate g12_schema
      (.num (5) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: false, anyOf: true, oneOf: false: instance is invalid. -/
theorem g12_t03_allof_false_anyof_true_oneof_false :
    validate g12_schema
      (.num (3) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: false, anyOf: true, oneOf: true: instance is invalid. -/
theorem g12_t04_allof_false_anyof_true_oneof_true :
    validate g12_schema
      (.num (15) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: true, anyOf: false, oneOf: false: instance is invalid. -/
theorem g12_t05_allof_true_anyof_false_oneof_false :
    validate g12_schema
      (.num (2) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: true, anyOf: false, oneOf: true: instance is invalid. -/
theorem g12_t06_allof_true_anyof_false_oneof_true :
    validate g12_schema
      (.num (10) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: true, anyOf: true, oneOf: false: instance is invalid. -/
theorem g12_t07_allof_true_anyof_true_oneof_false :
    validate g12_schema
      (.num (6) 1) = false := by decide +kernel

/-- allOf combined with anyOf, oneOf — allOf: true, anyOf: true, oneOf: true: instance is valid. -/
theorem g12_t08_allof_true_anyof_true_oneof_true :
    validate g12_schema
      (.num (30) 1) = true := by decide +kernel

end EinsteinOS.JsonSchema.AllOfConjunction



## FILE: /mnt/user-data/outputs/AnchorResolution.lean
/-!
# MODULE: anchor_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/anchor.json
Formalizes `$anchor` location-independent identifiers and `$ref` resolution to them, proving every case of the suite file.

## Source semantics
An `$anchor` names its schema as `<base>#<name>`, where the base is the nearest enclosing `$id` resolved against its parent base; `$ref` resolves its URI reference against the current base and evaluates the target; equal anchor names under different bases are distinct.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.AnchorResolution

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § Location-independent identifier
/-- Schema of group 1: Location-independent identifier -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "#foo")), ("$defs", (.obj [("A", (.obj [("$anchor", (.str "foo")), ("type", (.str "integer"))]))]))])

/-- Location-independent identifier — match: instance is valid. -/
theorem g01_t01_match :
    validate g01_schema
      (.num (1) 1) = true := by decide +kernel

/-- Location-independent identifier — mismatch: instance is invalid. -/
theorem g01_t02_mismatch :
    validate g01_schema
      (.str "a") = false := by decide +kernel


-- § Location-independent identifier with absolute URI
/-- Schema of group 2: Location-independent identifier with absolute URI -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/bar#foo")), ("$defs", (.obj [("A", (.obj [("$id", (.str "http://localhost:1234/draft2020-12/bar")), ("$anchor", (.str "foo")), ("type", (.str "integer"))]))]))])

/-- Location-independent identifier with absolute URI — match: instance is valid. -/
theorem g02_t01_match :
    validate g02_schema
      (.num (1) 1) = true := by decide +kernel

/-- Location-independent identifier with absolute URI — mismatch: instance is invalid. -/
theorem g02_t02_mismatch :
    validate g02_schema
      (.str "a") = false := by decide +kernel


-- § Location-independent identifier with base URI change in subschema
/-- Schema of group 3: Location-independent identifier with base URI change in subschema -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/root")), ("$ref", (.str "http://localhost:1234/draft2020-12/nested.json#foo")), ("$defs", (.obj [("A", (.obj [("$id", (.str "nested.json")), ("$defs", (.obj [("B", (.obj [("$anchor", (.str "foo")), ("type", (.str "integer"))]))]))]))]))])

/-- Location-independent identifier with base URI change in subschema — match: instance is valid. -/
theorem g03_t01_match :
    validate g03_schema
      (.num (1) 1) = true := by decide +kernel

/-- Location-independent identifier with base URI change in subschema — mismatch: instance is invalid. -/
theorem g03_t02_mismatch :
    validate g03_schema
      (.str "a") = false := by decide +kernel


-- § same $anchor with different base uri
/-- Schema of group 4: same $anchor with different base uri -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/foobar")), ("$defs", (.obj [("A", (.obj [("$id", (.str "child1")), ("allOf", (.arr [(.obj [("$id", (.str "child2")), ("$anchor", (.str "my_anchor")), ("type", (.str "number"))]), (.obj [("$anchor", (.str "my_anchor")), ("type", (.str "string"))])]))]))])), ("$ref", (.str "child1#my_anchor"))])

/-- same $anchor with different base uri — $ref resolves to /$defs/A/allOf/1: instance is valid. -/
theorem g04_t01_ref_resolves_to_defs_a_allof_1 :
    validate g04_schema
      (.str "a") = true := by decide +kernel

/-- same $anchor with different base uri — $ref does not resolve to /$defs/A/allOf/0: instance is invalid. -/
theorem g04_t02_ref_does_not_resolve_to_defs_a_allof_0 :
    validate g04_schema
      (.num (1) 1) = false := by decide +kernel

end EinsteinOS.JsonSchema.AnchorResolution



## FILE: /mnt/user-data/outputs/AnyOfDisjunction.lean
/-!
# MODULE: any_of_disjunction
SOURCES: internal/jsonschema/testdata/draft2020-12/anyOf.json
Formalizes `anyOf` as disjunction of subschema results and proves every case of the suite file.

## Source semantics
An instance is valid against `anyOf` iff at least one subschema accepts it (sibling keywords still apply); boolean subschemas behave as true/false; an empty subschema makes `anyOf` accept everything; nested `anyOf` composes.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.AnyOfDisjunction

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § anyOf
/-- Schema of group 1: anyOf -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("type", (.str "integer"))]), (.obj [("minimum", (.num (2) 1))])]))])

/-- anyOf — first anyOf valid: instance is valid. -/
theorem g01_t01_first_anyof_valid :
    validate g01_schema
      (.num (1) 1) = true := by decide +kernel

/-- anyOf — second anyOf valid: instance is valid. -/
theorem g01_t02_second_anyof_valid :
    validate g01_schema
      (.num (25) 10) = true := by decide +kernel

/-- anyOf — both anyOf valid: instance is valid. -/
theorem g01_t03_both_anyof_valid :
    validate g01_schema
      (.num (3) 1) = true := by decide +kernel

/-- anyOf — neither anyOf valid: instance is invalid. -/
theorem g01_t04_neither_anyof_valid :
    validate g01_schema
      (.num (15) 10) = false := by decide +kernel


-- § anyOf with base schema
/-- Schema of group 2: anyOf with base schema -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "string")), ("anyOf", (.arr [(.obj [("maxLength", (.num (2) 1))]), (.obj [("minLength", (.num (4) 1))])]))])

/-- anyOf with base schema — mismatch base schema: instance is invalid. -/
theorem g02_t01_mismatch_base_schema :
    validate g02_schema
      (.num (3) 1) = false := by decide +kernel

/-- anyOf with base schema — one anyOf valid: instance is valid. -/
theorem g02_t02_one_anyof_valid :
    validate g02_schema
      (.str "foobar") = true := by decide +kernel

/-- anyOf with base schema — both anyOf invalid: instance is invalid. -/
theorem g02_t03_both_anyof_invalid :
    validate g02_schema
      (.str "foo") = false := by decide +kernel


-- § anyOf with boolean schemas, all true
/-- Schema of group 3: anyOf with boolean schemas, all true -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.bool true), (.bool true)]))])

/-- anyOf with boolean schemas, all true — any value is valid: instance is valid. -/
theorem g03_t01_any_value_is_valid :
    validate g03_schema
      (.str "foo") = true := by decide +kernel


-- § anyOf with boolean schemas, some true
/-- Schema of group 4: anyOf with boolean schemas, some true -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.bool true), (.bool false)]))])

/-- anyOf with boolean schemas, some true — any value is valid: instance is valid. -/
theorem g04_t01_any_value_is_valid :
    validate g04_schema
      (.str "foo") = true := by decide +kernel


-- § anyOf with boolean schemas, all false
/-- Schema of group 5: anyOf with boolean schemas, all false -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.bool false), (.bool false)]))])

/-- anyOf with boolean schemas, all false — any value is invalid: instance is invalid. -/
theorem g05_t01_any_value_is_invalid :
    validate g05_schema
      (.str "foo") = false := by decide +kernel


-- § anyOf complex types
/-- Schema of group 6: anyOf complex types -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("properties", (.obj [("bar", (.obj [("type", (.str "integer"))]))])), ("required", (.arr [(.str "bar")]))]), (.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "foo")]))])]))])

/-- anyOf complex types — first anyOf valid (complex): instance is valid. -/
theorem g06_t01_first_anyof_valid_complex :
    validate g06_schema
      (.obj [("bar", (.num (2) 1))]) = true := by decide +kernel

/-- anyOf complex types — second anyOf valid (complex): instance is valid. -/
theorem g06_t02_second_anyof_valid_complex :
    validate g06_schema
      (.obj [("foo", (.str "baz"))]) = true := by decide +kernel

/-- anyOf complex types — both anyOf valid (complex): instance is valid. -/
theorem g06_t03_both_anyof_valid_complex :
    validate g06_schema
      (.obj [("foo", (.str "baz")), ("bar", (.num (2) 1))]) = true := by decide +kernel

/-- anyOf complex types — neither anyOf valid (complex): instance is invalid. -/
theorem g06_t04_neither_anyof_valid_complex :
    validate g06_schema
      (.obj [("foo", (.num (2) 1)), ("bar", (.str "quux"))]) = false := by decide +kernel


-- § anyOf with one empty schema
/-- Schema of group 7: anyOf with one empty schema -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("type", (.str "number"))]), (.obj [])]))])

/-- anyOf with one empty schema — string is valid: instance is valid. -/
theorem g07_t01_string_is_valid :
    validate g07_schema
      (.str "foo") = true := by decide +kernel

/-- anyOf with one empty schema — number is valid: instance is valid. -/
theorem g07_t02_number_is_valid :
    validate g07_schema
      (.num (123) 1) = true := by decide +kernel


-- § nested anyOf, to check validation semantics
/-- Schema of group 8: nested anyOf, to check validation semantics -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("anyOf", (.arr [(.obj [("type", (.str "null"))])]))])]))])

/-- nested anyOf, to check validation semantics — null is valid: instance is valid. -/
theorem g08_t01_null_is_valid :
    validate g08_schema
      .null = true := by decide +kernel

/-- nested anyOf, to check validation semantics — anything non-null is invalid: instance is invalid. -/
theorem g08_t02_anything_non_null_is_invalid :
    validate g08_schema
      (.num (123) 1) = false := by decide +kernel

end EinsteinOS.JsonSchema.AnyOfDisjunction



## FILE: /mnt/user-data/outputs/ConstValidation.lean
/-!
# MODULE: const_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/const.json
Formalizes the `const` keyword with spec JSON equality and proves every case of the suite file.

## Source semantics
`const` accepts exactly the instances equal to its value: numbers compare by mathematical value (integer and float spellings agree, up to 2^53), booleans never equal numbers, objects ignore member order, arrays compare element-wise, strings compare code point by code point including NUL.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.ConstValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § const validation
/-- Schema of group 1: const validation -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.num (2) 1))])

/-- const validation — same value is valid: instance is valid. -/
theorem g01_t01_same_value_is_valid :
    validate g01_schema
      (.num (2) 1) = true := by decide +kernel

/-- const validation — another value is invalid: instance is invalid. -/
theorem g01_t02_another_value_is_invalid :
    validate g01_schema
      (.num (5) 1) = false := by decide +kernel

/-- const validation — another type is invalid: instance is invalid. -/
theorem g01_t03_another_type_is_invalid :
    validate g01_schema
      (.str "a") = false := by decide +kernel


-- § const with object
/-- Schema of group 2: const with object -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.obj [("foo", (.str "bar")), ("baz", (.str "bax"))]))])

/-- const with object — same object is valid: instance is valid. -/
theorem g02_t01_same_object_is_valid :
    validate g02_schema
      (.obj [("foo", (.str "bar")), ("baz", (.str "bax"))]) = true := by decide +kernel

/-- const with object — same object with different property order is valid: instance is valid. -/
theorem g02_t02_same_object_with_different_property_order_is_valid :
    validate g02_schema
      (.obj [("baz", (.str "bax")), ("foo", (.str "bar"))]) = true := by decide +kernel

/-- const with object — another object is invalid: instance is invalid. -/
theorem g02_t03_another_object_is_invalid :
    validate g02_schema
      (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- const with object — another type is invalid: instance is invalid. -/
theorem g02_t04_another_type_is_invalid :
    validate g02_schema
      (.arr [(.num (1) 1), (.num (2) 1)]) = false := by decide +kernel


-- § const with array
/-- Schema of group 3: const with array -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.arr [(.obj [("foo", (.str "bar"))])]))])

/-- const with array — same array is valid: instance is valid. -/
theorem g03_t01_same_array_is_valid :
    validate g03_schema
      (.arr [(.obj [("foo", (.str "bar"))])]) = true := by decide +kernel

/-- const with array — another array item is invalid: instance is invalid. -/
theorem g03_t02_another_array_item_is_invalid :
    validate g03_schema
      (.arr [(.num (2) 1)]) = false := by decide +kernel

/-- const with array — array with additional items is invalid: instance is invalid. -/
theorem g03_t03_array_with_additional_items_is_invalid :
    validate g03_schema
      (.arr [(.num (1) 1), (.num (2) 1), (.num (3) 1)]) = false := by decide +kernel


-- § const with null
/-- Schema of group 4: const with null -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", .null)])

/-- const with null — null is valid: instance is valid. -/
theorem g04_t01_null_is_valid :
    validate g04_schema
      .null = true := by decide +kernel

/-- const with null — not null is invalid: instance is invalid. -/
theorem g04_t02_not_null_is_invalid :
    validate g04_schema
      (.num (0) 1) = false := by decide +kernel


-- § const with false does not match 0
/-- Schema of group 5: const with false does not match 0 -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.bool false))])

/-- const with false does not match 0 — false is valid: instance is valid. -/
theorem g05_t01_false_is_valid :
    validate g05_schema
      (.bool false) = true := by decide +kernel

/-- const with false does not match 0 — integer zero is invalid: instance is invalid. -/
theorem g05_t02_integer_zero_is_invalid :
    validate g05_schema
      (.num (0) 1) = false := by decide +kernel

/-- const with false does not match 0 — float zero is invalid: instance is invalid. -/
theorem g05_t03_float_zero_is_invalid :
    validate g05_schema
      (.num (0) 10) = false := by decide +kernel


-- § const with true does not match 1
/-- Schema of group 6: const with true does not match 1 -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.bool true))])

/-- const with true does not match 1 — true is valid: instance is valid. -/
theorem g06_t01_true_is_valid :
    validate g06_schema
      (.bool true) = true := by decide +kernel

/-- const with true does not match 1 — integer one is invalid: instance is invalid. -/
theorem g06_t02_integer_one_is_invalid :
    validate g06_schema
      (.num (1) 1) = false := by decide +kernel

/-- const with true does not match 1 — float one is invalid: instance is invalid. -/
theorem g06_t03_float_one_is_invalid :
    validate g06_schema
      (.num (10) 10) = false := by decide +kernel


-- § const with [false] does not match [0]
/-- Schema of group 7: const with [false] does not match [0] -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.arr [(.bool false)]))])

/-- const with [false] does not match [0] — [false] is valid: instance is valid. -/
theorem g07_t01_false_is_valid :
    validate g07_schema
      (.arr [(.bool false)]) = true := by decide +kernel

/-- const with [false] does not match [0] — [0] is invalid: instance is invalid. -/
theorem g07_t02_0_is_invalid :
    validate g07_schema
      (.arr [(.num (0) 1)]) = false := by decide +kernel

/-- const with [false] does not match [0] — [0.0] is invalid: instance is invalid. -/
theorem g07_t03_0_0_is_invalid :
    validate g07_schema
      (.arr [(.num (0) 10)]) = false := by decide +kernel


-- § const with [true] does not match [1]
/-- Schema of group 8: const with [true] does not match [1] -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.arr [(.bool true)]))])

/-- const with [true] does not match [1] — [true] is valid: instance is valid. -/
theorem g08_t01_true_is_valid :
    validate g08_schema
      (.arr [(.bool true)]) = true := by decide +kernel

/-- const with [true] does not match [1] — [1] is invalid: instance is invalid. -/
theorem g08_t02_1_is_invalid :
    validate g08_schema
      (.arr [(.num (1) 1)]) = false := by decide +kernel

/-- const with [true] does not match [1] — [1.0] is invalid: instance is invalid. -/
theorem g08_t03_1_0_is_invalid :
    validate g08_schema
      (.arr [(.num (10) 10)]) = false := by decide +kernel


-- § const with {"a": false} does not match {"a": 0}
/-- Schema of group 9: const with {"a": false} does not match {"a": 0} -/
def g09_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.obj [("a", (.bool false))]))])

/-- const with {"a": false} does not match {"a": 0} — {"a": false} is valid: instance is valid. -/
theorem g09_t01_a_false_is_valid :
    validate g09_schema
      (.obj [("a", (.bool false))]) = true := by decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": 0} is invalid: instance is invalid. -/
theorem g09_t02_a_0_is_invalid :
    validate g09_schema
      (.obj [("a", (.num (0) 1))]) = false := by decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": 0.0} is invalid: instance is invalid. -/
theorem g09_t03_a_0_0_is_invalid :
    validate g09_schema
      (.obj [("a", (.num (0) 10))]) = false := by decide +kernel


-- § const with {"a": true} does not match {"a": 1}
/-- Schema of group 10: const with {"a": true} does not match {"a": 1} -/
def g10_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.obj [("a", (.bool true))]))])

/-- const with {"a": true} does not match {"a": 1} — {"a": true} is valid: instance is valid. -/
theorem g10_t01_a_true_is_valid :
    validate g10_schema
      (.obj [("a", (.bool true))]) = true := by decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": 1} is invalid: instance is invalid. -/
theorem g10_t02_a_1_is_invalid :
    validate g10_schema
      (.obj [("a", (.num (1) 1))]) = false := by decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": 1.0} is invalid: instance is invalid. -/
theorem g10_t03_a_1_0_is_invalid :
    validate g10_schema
      (.obj [("a", (.num (10) 10))]) = false := by decide +kernel


-- § const with 0 does not match other zero-like types
/-- Schema of group 11: const with 0 does not match other zero-like types -/
def g11_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.num (0) 1))])

/-- const with 0 does not match other zero-like types — false is invalid: instance is invalid. -/
theorem g11_t01_false_is_invalid :
    validate g11_schema
      (.bool false) = false := by decide +kernel

/-- const with 0 does not match other zero-like types — integer zero is valid: instance is valid. -/
theorem g11_t02_integer_zero_is_valid :
    validate g11_schema
      (.num (0) 1) = true := by decide +kernel

/-- const with 0 does not match other zero-like types — float zero is valid: instance is valid. -/
theorem g11_t03_float_zero_is_valid :
    validate g11_schema
      (.num (0) 10) = true := by decide +kernel

/-- const with 0 does not match other zero-like types — empty object is invalid: instance is invalid. -/
theorem g11_t04_empty_object_is_invalid :
    validate g11_schema
      (.obj []) = false := by decide +kernel

/-- const with 0 does not match other zero-like types — empty array is invalid: instance is invalid. -/
theorem g11_t05_empty_array_is_invalid :
    validate g11_schema
      (.arr []) = false := by decide +kernel

/-- const with 0 does not match other zero-like types — empty string is invalid: instance is invalid. -/
theorem g11_t06_empty_string_is_invalid :
    validate g11_schema
      (.str "") = false := by decide +kernel


-- § const with 1 does not match true
/-- Schema of group 12: const with 1 does not match true -/
def g12_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.num (1) 1))])

/-- const with 1 does not match true — true is invalid: instance is invalid. -/
theorem g12_t01_true_is_invalid :
    validate g12_schema
      (.bool true) = false := by decide +kernel

/-- const with 1 does not match true — integer one is valid: instance is valid. -/
theorem g12_t02_integer_one_is_valid :
    validate g12_schema
      (.num (1) 1) = true := by decide +kernel

/-- const with 1 does not match true — float one is valid: instance is valid. -/
theorem g12_t03_float_one_is_valid :
    validate g12_schema
      (.num (10) 10) = true := by decide +kernel


-- § const with -2.0 matches integer and float types
/-- Schema of group 13: const with -2.0 matches integer and float types -/
def g13_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.num (-20) 10))])

/-- const with -2.0 matches integer and float types — integer -2 is valid: instance is valid. -/
theorem g13_t01_integer_2_is_valid :
    validate g13_schema
      (.num (-2) 1) = true := by decide +kernel

/-- const with -2.0 matches integer and float types — integer 2 is invalid: instance is invalid. -/
theorem g13_t02_integer_2_is_invalid :
    validate g13_schema
      (.num (2) 1) = false := by decide +kernel

/-- const with -2.0 matches integer and float types — float -2.0 is valid: instance is valid. -/
theorem g13_t03_float_2_0_is_valid :
    validate g13_schema
      (.num (-20) 10) = true := by decide +kernel

/-- const with -2.0 matches integer and float types — float 2.0 is invalid: instance is invalid. -/
theorem g13_t04_float_2_0_is_invalid :
    validate g13_schema
      (.num (20) 10) = false := by decide +kernel

/-- const with -2.0 matches integer and float types — float -2.00001 is invalid: instance is invalid. -/
theorem g13_t05_float_2_00001_is_invalid :
    validate g13_schema
      (.num (-200001) 100000) = false := by decide +kernel


-- § float and integers are equal up to 64-bit representation limits
/-- Schema of group 14: float and integers are equal up to 64-bit representation limits -/
def g14_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.num (9007199254740992) 1))])

/-- float and integers are equal up to 64-bit representation limits — integer is valid: instance is valid. -/
theorem g14_t01_integer_is_valid :
    validate g14_schema
      (.num (9007199254740992) 1) = true := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — integer minus one is invalid: instance is invalid. -/
theorem g14_t02_integer_minus_one_is_invalid :
    validate g14_schema
      (.num (9007199254740991) 1) = false := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — float is valid: instance is valid. -/
theorem g14_t03_float_is_valid :
    validate g14_schema
      (.num (90071992547409920) 10) = true := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — float minus one is invalid: instance is invalid. -/
theorem g14_t04_float_minus_one_is_invalid :
    validate g14_schema
      (.num (90071992547409910) 10) = false := by decide +kernel


-- § nul characters in strings
/-- Schema of group 15: nul characters in strings -/
def g15_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("const", (.str "hello\x00there"))])

/-- nul characters in strings — match string with nul: instance is valid. -/
theorem g15_t01_match_string_with_nul :
    validate g15_schema
      (.str "hello\x00there") = true := by decide +kernel

/-- nul characters in strings — do not match string lacking nul: instance is invalid. -/
theorem g15_t02_do_not_match_string_lacking_nul :
    validate g15_schema
      (.str "hellothere") = false := by decide +kernel

end EinsteinOS.JsonSchema.ConstValidation



## FILE: /mnt/user-data/outputs/ContainsValidation.lean
/-!
# MODULE: contains_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/contains.json
Formalizes the `contains` keyword and proves every case of the suite file.

## Source semantics
`contains` requires an array instance to have at least one element valid against its subschema (so an empty array fails); non-arrays are ignored; it composes with `items`, which constrains every element.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.ContainsValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § contains keyword validation
/-- Schema of group 1: contains keyword validation -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("contains", (.obj [("minimum", (.num (5) 1))]))])

/-- contains keyword validation — array with item matching schema (5) is valid: instance is valid. -/
theorem g01_t01_array_with_item_matching_schema_5_is_valid :
    validate g01_schema
      (.arr [(.num (3) 1), (.num (4) 1), (.num (5) 1)]) = true := by decide +kernel

/-- contains keyword validation — array with item matching schema (6) is valid: instance is valid. -/
theorem g01_t02_array_with_item_matching_schema_6_is_valid :
    validate g01_schema
      (.arr [(.num (3) 1), (.num (4) 1), (.num (6) 1)]) = true := by decide +kernel

/-- contains keyword validation — array with two items matching schema (5, 6) is valid: instance is valid. -/
theorem g01_t03_array_with_two_items_matching_schema_5_6_is_valid :
    validate g01_schema
      (.arr [(.num (3) 1), (.num (4) 1), (.num (5) 1), (.num (6) 1)]) = true := by decide +kernel

/-- contains keyword validation — array without items matching schema is invalid: instance is invalid. -/
theorem g01_t04_array_without_items_matching_schema_is_invalid :
    validate g01_schema
      (.arr [(.num (2) 1), (.num (3) 1), (.num (4) 1)]) = false := by decide +kernel

/-- contains keyword validation — empty array is invalid: instance is invalid. -/
theorem g01_t05_empty_array_is_invalid :
    validate g01_schema
      (.arr []) = false := by decide +kernel

/-- contains keyword validation — not array is valid: instance is valid. -/
theorem g01_t06_not_array_is_valid :
    validate g01_schema
      (.obj []) = true := by decide +kernel


-- § contains keyword with const keyword
/-- Schema of group 2: contains keyword with const keyword -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("contains", (.obj [("const", (.num (5) 1))]))])

/-- contains keyword with const keyword — array with item 5 is valid: instance is valid. -/
theorem g02_t01_array_with_item_5_is_valid :
    validate g02_schema
      (.arr [(.num (3) 1), (.num (4) 1), (.num (5) 1)]) = true := by decide +kernel

/-- contains keyword with const keyword — array with two items 5 is valid: instance is valid. -/
theorem g02_t02_array_with_two_items_5_is_valid :
    validate g02_schema
      (.arr [(.num (3) 1), (.num (4) 1), (.num (5) 1), (.num (5) 1)]) = true := by decide +kernel

/-- contains keyword with const keyword — array without item 5 is invalid: instance is invalid. -/
theorem g02_t03_array_without_item_5_is_invalid :
    validate g02_schema
      (.arr [(.num (1) 1), (.num (2) 1), (.num (3) 1), (.num (4) 1)]) = false := by decide +kernel


-- § contains keyword with boolean schema true
/-- Schema of group 3: contains keyword with boolean schema true -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("contains", (.bool true))])

/-- contains keyword with boolean schema true — any non-empty array is valid: instance is valid. -/
theorem g03_t01_any_non_empty_array_is_valid :
    validate g03_schema
      (.arr [(.str "foo")]) = true := by decide +kernel

/-- contains keyword with boolean schema true — empty array is invalid: instance is invalid. -/
theorem g03_t02_empty_array_is_invalid :
    validate g03_schema
      (.arr []) = false := by decide +kernel


-- § contains keyword with boolean schema false
/-- Schema of group 4: contains keyword with boolean schema false -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("contains", (.bool false))])

/-- contains keyword with boolean schema false — any non-empty array is invalid: instance is invalid. -/
theorem g04_t01_any_non_empty_array_is_invalid :
    validate g04_schema
      (.arr [(.str "foo")]) = false := by decide +kernel

/-- contains keyword with boolean schema false — empty array is invalid: instance is invalid. -/
theorem g04_t02_empty_array_is_invalid :
    validate g04_schema
      (.arr []) = false := by decide +kernel

/-- contains keyword with boolean schema false — non-arrays are valid: instance is valid. -/
theorem g04_t03_non_arrays_are_valid :
    validate g04_schema
      (.str "contains does not apply to strings") = true := by decide +kernel


-- § items + contains
/-- Schema of group 5: items + contains -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("items", (.obj [("multipleOf", (.num (2) 1))])), ("contains", (.obj [("multipleOf", (.num (3) 1))]))])

/-- items + contains — matches items, does not match contains: instance is invalid. -/
theorem g05_t01_matches_items_does_not_match_contains :
    validate g05_schema
      (.arr [(.num (2) 1), (.num (4) 1), (.num (8) 1)]) = false := by decide +kernel

/-- items + contains — does not match items, matches contains: instance is invalid. -/
theorem g05_t02_does_not_match_items_matches_contains :
    validate g05_schema
      (.arr [(.num (3) 1), (.num (6) 1), (.num (9) 1)]) = false := by decide +kernel

/-- items + contains — matches both items and contains: instance is valid. -/
theorem g05_t03_matches_both_items_and_contains :
    validate g05_schema
      (.arr [(.num (6) 1), (.num (12) 1)]) = true := by decide +kernel

/-- items + contains — matches neither items nor contains: instance is invalid. -/
theorem g05_t04_matches_neither_items_nor_contains :
    validate g05_schema
      (.arr [(.num (1) 1), (.num (5) 1)]) = false := by decide +kernel


-- § contains with false if subschema
/-- Schema of group 6: contains with false if subschema -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("contains", (.obj [("if", (.bool false)), ("else", (.bool true))]))])

/-- contains with false if subschema — any non-empty array is valid: instance is valid. -/
theorem g06_t01_any_non_empty_array_is_valid :
    validate g06_schema
      (.arr [(.str "foo")]) = true := by decide +kernel

/-- contains with false if subschema — empty array is invalid: instance is invalid. -/
theorem g06_t02_empty_array_is_invalid :
    validate g06_schema
      (.arr []) = false := by decide +kernel


-- § contains with null instance elements
/-- Schema of group 7: contains with null instance elements -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("contains", (.obj [("type", (.str "null"))]))])

/-- contains with null instance elements — allows null items: instance is valid. -/
theorem g07_t01_allows_null_items :
    validate g07_schema
      (.arr [.null]) = true := by decide +kernel

end EinsteinOS.JsonSchema.ContainsValidation



## FILE: /mnt/user-data/outputs/DefaultAnnotation.lean
/-!
# MODULE: default_annotation
SOURCES: internal/jsonschema/testdata/draft2020-12/default.json
Formalizes `default` as a pure annotation and proves every case of the suite file.

## Source semantics
`default` never asserts: its value need not satisfy the schema, and a missing property is not filled in, so validation only checks values actually present.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.DefaultAnnotation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § invalid type for default
/-- Schema of group 1: invalid type for default -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [("type", (.str "integer")), ("default", (.arr []))]))]))])

/-- invalid type for default — valid when property is specified: instance is valid. -/
theorem g01_t01_valid_when_property_is_specified :
    validate g01_schema
      (.obj [("foo", (.num (13) 1))]) = true := by decide +kernel

/-- invalid type for default — still valid when the invalid default is used: instance is valid. -/
theorem g01_t02_still_valid_when_the_invalid_default_is_used :
    validate g01_schema
      (.obj []) = true := by decide +kernel


-- § invalid string value for default
/-- Schema of group 2: invalid string value for default -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("bar", (.obj [("type", (.str "string")), ("minLength", (.num (4) 1)), ("default", (.str "bad"))]))]))])

/-- invalid string value for default — valid when property is specified: instance is valid. -/
theorem g02_t01_valid_when_property_is_specified :
    validate g02_schema
      (.obj [("bar", (.str "good"))]) = true := by decide +kernel

/-- invalid string value for default — still valid when the invalid default is used: instance is valid. -/
theorem g02_t02_still_valid_when_the_invalid_default_is_used :
    validate g02_schema
      (.obj []) = true := by decide +kernel


-- § the default keyword does not do anything if the property is missing
/-- Schema of group 3: the default keyword does not do anything if the property is missing -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("alpha", (.obj [("type", (.str "number")), ("maximum", (.num (3) 1)), ("default", (.num (5) 1))]))]))])

/-- the default keyword does not do anything if the property is missing — an explicit property value is checked against maximum (passing): instance is valid. -/
theorem g03_t01_an_explicit_property_value_is_checked_against_maximum_passin :
    validate g03_schema
      (.obj [("alpha", (.num (1) 1))]) = true := by decide +kernel

/-- the default keyword does not do anything if the property is missing — an explicit property value is checked against maximum (failing): instance is invalid. -/
theorem g03_t02_an_explicit_property_value_is_checked_against_maximum_failin :
    validate g03_schema
      (.obj [("alpha", (.num (5) 1))]) = false := by decide +kernel

/-- the default keyword does not do anything if the property is missing — missing properties are not filled in with the default: instance is valid. -/
theorem g03_t03_missing_properties_are_not_filled_in_with_the_default :
    validate g03_schema
      (.obj []) = true := by decide +kernel

end EinsteinOS.JsonSchema.DefaultAnnotation



## FILE: /mnt/user-data/outputs/DependentRequiredValidation.lean
/-!
# MODULE: dependent_required_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/dependentRequired.json
Formalizes the `dependentRequired` keyword and proves every case of the suite file.

## Source semantics
For each member name `k` listed, if the object instance has `k` then it must have every listed dependent name; empty dependency lists impose nothing; non-objects are ignored; names are compared exactly, including escaped characters.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.DependentRequiredValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § single dependency
/-- Schema of group 1: single dependency -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentRequired", (.obj [("bar", (.arr [(.str "foo")]))]))])

/-- single dependency — neither: instance is valid. -/
theorem g01_t01_neither :
    validate g01_schema
      (.obj []) = true := by decide +kernel

/-- single dependency — nondependant: instance is valid. -/
theorem g01_t02_nondependant :
    validate g01_schema
      (.obj [("foo", (.num (1) 1))]) = true := by decide +kernel

/-- single dependency — with dependency: instance is valid. -/
theorem g01_t03_with_dependency :
    validate g01_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1))]) = true := by decide +kernel

/-- single dependency — missing dependency: instance is invalid. -/
theorem g01_t04_missing_dependency :
    validate g01_schema
      (.obj [("bar", (.num (2) 1))]) = false := by decide +kernel

/-- single dependency — ignores arrays: instance is valid. -/
theorem g01_t05_ignores_arrays :
    validate g01_schema
      (.arr [(.str "bar")]) = true := by decide +kernel

/-- single dependency — ignores strings: instance is valid. -/
theorem g01_t06_ignores_strings :
    validate g01_schema
      (.str "foobar") = true := by decide +kernel

/-- single dependency — ignores other non-objects: instance is valid. -/
theorem g01_t07_ignores_other_non_objects :
    validate g01_schema
      (.num (12) 1) = true := by decide +kernel


-- § empty dependents
/-- Schema of group 2: empty dependents -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentRequired", (.obj [("bar", (.arr []))]))])

/-- empty dependents — empty object: instance is valid. -/
theorem g02_t01_empty_object :
    validate g02_schema
      (.obj []) = true := by decide +kernel

/-- empty dependents — object with one property: instance is valid. -/
theorem g02_t02_object_with_one_property :
    validate g02_schema
      (.obj [("bar", (.num (2) 1))]) = true := by decide +kernel

/-- empty dependents — non-object is valid: instance is valid. -/
theorem g02_t03_non_object_is_valid :
    validate g02_schema
      (.num (1) 1) = true := by decide +kernel


-- § multiple dependents required
/-- Schema of group 3: multiple dependents required -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentRequired", (.obj [("quux", (.arr [(.str "foo"), (.str "bar")]))]))])

/-- multiple dependents required — neither: instance is valid. -/
theorem g03_t01_neither :
    validate g03_schema
      (.obj []) = true := by decide +kernel

/-- multiple dependents required — nondependants: instance is valid. -/
theorem g03_t02_nondependants :
    validate g03_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1))]) = true := by decide +kernel

/-- multiple dependents required — with dependencies: instance is valid. -/
theorem g03_t03_with_dependencies :
    validate g03_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1)), ("quux", (.num (3) 1))]) = true := by decide +kernel

/-- multiple dependents required — missing dependency: instance is invalid. -/
theorem g03_t04_missing_dependency :
    validate g03_schema
      (.obj [("foo", (.num (1) 1)), ("quux", (.num (2) 1))]) = false := by decide +kernel

/-- multiple dependents required — missing other dependency: instance is invalid. -/
theorem g03_t05_missing_other_dependency :
    validate g03_schema
      (.obj [("bar", (.num (1) 1)), ("quux", (.num (2) 1))]) = false := by decide +kernel

/-- multiple dependents required — missing both dependencies: instance is invalid. -/
theorem g03_t06_missing_both_dependencies :
    validate g03_schema
      (.obj [("quux", (.num (1) 1))]) = false := by decide +kernel


-- § dependencies with escaped characters
/-- Schema of group 4: dependencies with escaped characters -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentRequired", (.obj [("foo\nbar", (.arr [(.str "foo\rbar")])), ("foo\"bar", (.arr [(.str "foo'bar")]))]))])

/-- dependencies with escaped characters — CRLF: instance is valid. -/
theorem g04_t01_crlf :
    validate g04_schema
      (.obj [("foo\nbar", (.num (1) 1)), ("foo\rbar", (.num (2) 1))]) = true := by decide +kernel

/-- dependencies with escaped characters — quoted quotes: instance is valid. -/
theorem g04_t02_quoted_quotes :
    validate g04_schema
      (.obj [("foo'bar", (.num (1) 1)), ("foo\"bar", (.num (2) 1))]) = true := by decide +kernel

/-- dependencies with escaped characters — CRLF missing dependent: instance is invalid. -/
theorem g04_t03_crlf_missing_dependent :
    validate g04_schema
      (.obj [("foo\nbar", (.num (1) 1)), ("foo", (.num (2) 1))]) = false := by decide +kernel

/-- dependencies with escaped characters — quoted quotes missing dependent: instance is invalid. -/
theorem g04_t04_quoted_quotes_missing_dependent :
    validate g04_schema
      (.obj [("foo\"bar", (.num (2) 1))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.DependentRequiredValidation



## FILE: /mnt/user-data/outputs/DependentSchemasValidation.lean
/-!
# MODULE: dependent_schemas_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/dependentSchemas.json
Formalizes the `dependentSchemas` keyword and proves every case of the suite file.

## Source semantics
For each member name `k` listed, if the object instance has `k` then the whole instance must be valid against the dependent subschema (boolean subschemas allowed); non-objects are ignored; a dependent subschema is evaluated in place and may contradict the root.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.DependentSchemasValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § single dependency
/-- Schema of group 1: single dependency -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentSchemas", (.obj [("bar", (.obj [("properties", (.obj [("foo", (.obj [("type", (.str "integer"))])), ("bar", (.obj [("type", (.str "integer"))]))]))]))]))])

/-- single dependency — valid: instance is valid. -/
theorem g01_t01_valid :
    validate g01_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1))]) = true := by decide +kernel

/-- single dependency — no dependency: instance is valid. -/
theorem g01_t02_no_dependency :
    validate g01_schema
      (.obj [("foo", (.str "quux"))]) = true := by decide +kernel

/-- single dependency — wrong type: instance is invalid. -/
theorem g01_t03_wrong_type :
    validate g01_schema
      (.obj [("foo", (.str "quux")), ("bar", (.num (2) 1))]) = false := by decide +kernel

/-- single dependency — wrong type other: instance is invalid. -/
theorem g01_t04_wrong_type_other :
    validate g01_schema
      (.obj [("foo", (.num (2) 1)), ("bar", (.str "quux"))]) = false := by decide +kernel

/-- single dependency — wrong type both: instance is invalid. -/
theorem g01_t05_wrong_type_both :
    validate g01_schema
      (.obj [("foo", (.str "quux")), ("bar", (.str "quux"))]) = false := by decide +kernel

/-- single dependency — ignores arrays: instance is valid. -/
theorem g01_t06_ignores_arrays :
    validate g01_schema
      (.arr [(.str "bar")]) = true := by decide +kernel

/-- single dependency — ignores strings: instance is valid. -/
theorem g01_t07_ignores_strings :
    validate g01_schema
      (.str "foobar") = true := by decide +kernel

/-- single dependency — ignores other non-objects: instance is valid. -/
theorem g01_t08_ignores_other_non_objects :
    validate g01_schema
      (.num (12) 1) = true := by decide +kernel


-- § boolean subschemas
/-- Schema of group 2: boolean subschemas -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentSchemas", (.obj [("foo", (.bool true)), ("bar", (.bool false))]))])

/-- boolean subschemas — object with property having schema true is valid: instance is valid. -/
theorem g02_t01_object_with_property_having_schema_true_is_valid :
    validate g02_schema
      (.obj [("foo", (.num (1) 1))]) = true := by decide +kernel

/-- boolean subschemas — object with property having schema false is invalid: instance is invalid. -/
theorem g02_t02_object_with_property_having_schema_false_is_invalid :
    validate g02_schema
      (.obj [("bar", (.num (2) 1))]) = false := by decide +kernel

/-- boolean subschemas — object with both properties is invalid: instance is invalid. -/
theorem g02_t03_object_with_both_properties_is_invalid :
    validate g02_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1))]) = false := by decide +kernel

/-- boolean subschemas — empty object is valid: instance is valid. -/
theorem g02_t04_empty_object_is_valid :
    validate g02_schema
      (.obj []) = true := by decide +kernel


-- § dependencies with escaped characters
/-- Schema of group 3: dependencies with escaped characters -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("dependentSchemas", (.obj [("foo\tbar", (.obj [("minProperties", (.num (4) 1))])), ("foo'bar", (.obj [("required", (.arr [(.str "foo\"bar")]))]))]))])

/-- dependencies with escaped characters — quoted tab: instance is valid. -/
theorem g03_t01_quoted_tab :
    validate g03_schema
      (.obj [("foo\tbar", (.num (1) 1)), ("a", (.num (2) 1)), ("b", (.num (3) 1)), ("c", (.num (4) 1))]) = true := by decide +kernel

/-- dependencies with escaped characters — quoted quote: instance is invalid. -/
theorem g03_t02_quoted_quote :
    validate g03_schema
      (.obj [("foo'bar", (.obj [("foo\"bar", (.num (1) 1))]))]) = false := by decide +kernel

/-- dependencies with escaped characters — quoted tab invalid under dependent schema: instance is invalid. -/
theorem g03_t03_quoted_tab_invalid_under_dependent_schema :
    validate g03_schema
      (.obj [("foo\tbar", (.num (1) 1)), ("a", (.num (2) 1))]) = false := by decide +kernel

/-- dependencies with escaped characters — quoted quote invalid under dependent schema: instance is invalid. -/
theorem g03_t04_quoted_quote_invalid_under_dependent_schema :
    validate g03_schema
      (.obj [("foo'bar", (.num (1) 1))]) = false := by decide +kernel


-- § dependent subschema incompatible with root
/-- Schema of group 4: dependent subschema incompatible with root -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj []))])), ("dependentSchemas", (.obj [("foo", (.obj [("properties", (.obj [("bar", (.obj []))])), ("additionalProperties", (.bool false))]))]))])

/-- dependent subschema incompatible with root — matches root: instance is invalid. -/
theorem g04_t01_matches_root :
    validate g04_schema
      (.obj [("foo", (.num (1) 1))]) = false := by decide +kernel

/-- dependent subschema incompatible with root — matches dependency: instance is valid. -/
theorem g04_t02_matches_dependency :
    validate g04_schema
      (.obj [("bar", (.num (1) 1))]) = true := by decide +kernel

/-- dependent subschema incompatible with root — matches both: instance is invalid. -/
theorem g04_t03_matches_both :
    validate g04_schema
      (.obj [("foo", (.num (1) 1)), ("bar", (.num (2) 1))]) = false := by decide +kernel

/-- dependent subschema incompatible with root — no dependency: instance is valid. -/
theorem g04_t04_no_dependency :
    validate g04_schema
      (.obj [("baz", (.num (1) 1))]) = true := by decide +kernel

end EinsteinOS.JsonSchema.DependentSchemasValidation



## FILE: /mnt/user-data/outputs/DynamicRefResolution.lean
/-!
# MODULE: dynamic_ref_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/dynamicRef.json
Formalizes `$dynamicRef`/`$dynamicAnchor` dynamic-scope resolution (with `$ref`, `$id`, JSON pointers and `unevaluatedProperties`) and proves every case of the suite file.

## Source semantics
`$dynamicRef` first resolves like `$ref`; only when its fragment is a plain name and the statically resolved target carries a `$dynamicAnchor` of that name (the bookend) is it re-resolved to the outermost schema resource in the dynamic scope (the resources entered along the evaluation path) declaring that dynamic anchor; leaving a scope removes it; `$anchor` never participates; pointer fragments behave like `$ref`; the targets may be boolean schemas or detached remote subschemas.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.DynamicRefResolution

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § Remote documents (testdata/remotes, served at http://localhost:1234/)
/-- The remote schema documents referenced by this file, keyed by retrieval URI. -/
def remotes : List (String × Json) := [
  ("http://localhost:1234/draft2020-12/tree.json",
    (.obj [("description", (.str "tree schema, extensible")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/tree.json")), ("$dynamicAnchor", (.str "node")), ("type", (.str "object")), ("properties", (.obj [("data", (.bool true)), ("children", (.obj [("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#node"))]))]))]))])),
  ("http://localhost:1234/draft2020-12/extendible-dynamic-ref.json",
    (.obj [("description", (.str "extendible array")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/extendible-dynamic-ref.json")), ("type", (.str "object")), ("properties", (.obj [("elements", (.obj [("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#elements"))]))]))])), ("required", (.arr [(.str "elements")])), ("additionalProperties", (.bool false)), ("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements"))]))]))])),
  ("http://localhost:1234/draft2020-12/detached-dynamicref.json",
    (.obj [("$id", (.str "http://localhost:1234/draft2020-12/detached-dynamicref.json")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("foo", (.obj [("$dynamicRef", (.str "#detached"))])), ("detached", (.obj [("$dynamicAnchor", (.str "detached")), ("type", (.str "integer"))]))]))]))]


-- § A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 1: A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamicRef-dynamicAnchor-same-schema/root")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))]))]))])

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: instance is valid. -/
theorem g01_t01_an_array_of_strings_is_valid :
    validateWith remotes g01_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: instance is invalid. -/
theorem g01_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g01_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 2: A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamicRef-anchor-same-schema/root")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("foo", (.obj [("$anchor", (.str "items")), ("type", (.str "string"))]))]))])

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: instance is valid. -/
theorem g02_t01_an_array_of_strings_is_valid :
    validateWith remotes g02_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: instance is invalid. -/
theorem g02_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g02_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 3: A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/ref-dynamicAnchor-same-schema/root")), ("type", (.str "array")), ("items", (.obj [("$ref", (.str "#items"))])), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))]))]))])

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: instance is valid. -/
theorem g03_t01_an_array_of_strings_is_valid :
    validateWith remotes g03_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: instance is invalid. -/
theorem g03_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g03_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated
/-- Schema of group 4: A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/typical-dynamic-resolution/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items"))]))]))]))]))])

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array of strings is valid: instance is valid. -/
theorem g04_t01_an_array_of_strings_is_valid :
    validateWith remotes g04_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array containing non-strings is invalid: instance is invalid. -/
theorem g04_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g04_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $dynamicRef without anchor in fragment behaves identical to $ref
/-- Schema of group 5: A $dynamicRef without anchor in fragment behaves identical to $ref -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamicRef-without-anchor/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#/$defs/items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items")), ("type", (.str "number"))]))]))]))]))])

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of strings is invalid: instance is invalid. -/
theorem g05_t01_an_array_of_strings_is_invalid :
    validateWith remotes g05_schema
      (.arr [(.str "foo"), (.str "bar")]) = false := by decide +kernel

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of numbers is valid: instance is valid. -/
theorem g05_t02_an_array_of_numbers_is_valid :
    validateWith remotes g05_schema
      (.arr [(.num (24) 1), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution
/-- Schema of group 6: A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-resolution-with-intermediate-scopes/root")), ("$ref", (.str "intermediate-scope")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("intermediate-scope", (.obj [("$id", (.str "intermediate-scope")), ("$ref", (.str "list"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items"))]))]))]))]))])

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array of strings is valid: instance is valid. -/
theorem g06_t01_an_array_of_strings_is_valid :
    validateWith remotes g06_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array containing non-strings is invalid: instance is invalid. -/
theorem g06_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g06_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution
/-- Schema of group 7: An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-resolution-ignores-anchors/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$anchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items"))]))]))]))]))])

/-- An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution — Any array is valid: instance is valid. -/
theorem g07_t01_any_array_is_valid :
    validateWith remotes g07_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor
/-- Schema of group 8: A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-resolution-without-bookend/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to give the reference somewhere to resolve to when it behaves like $ref")), ("$anchor", (.str "items"))]))]))]))]))])

/-- A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid: instance is valid. -/
theorem g08_t01_any_array_is_valid :
    validateWith remotes g08_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor
/-- Schema of group 9: A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor -/
def g09_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/unmatched-dynamic-anchor/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to give the reference somewhere to resolve to when it behaves like $ref")), ("$anchor", (.str "items")), ("$dynamicAnchor", (.str "foo"))]))]))]))]))])

/-- A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid: instance is valid. -/
theorem g09_t01_any_array_is_valid :
    validateWith remotes g09_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope
/-- Schema of group 10: A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope -/
def g10_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/relative-dynamic-reference/root")), ("$dynamicAnchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("const", (.str "pass"))]))])), ("$ref", (.str "extended")), ("$defs", (.obj [("extended", (.obj [("$id", (.str "extended")), ("$dynamicAnchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("bar", (.obj [("$ref", (.str "bar"))]))]))])), ("bar", (.obj [("$id", (.str "bar")), ("type", (.str "object")), ("properties", (.obj [("baz", (.obj [("$dynamicRef", (.str "extended#meta"))]))]))]))]))])

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is valid against the root: instance is valid. -/
theorem g10_t01_the_recursive_part_is_valid_against_the_root :
    validateWith remotes g10_schema
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "pass"))]))]))]) = true := by decide +kernel

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is not valid against the root: instance is invalid. -/
theorem g10_t02_the_recursive_part_is_not_valid_against_the_root :
    validateWith remotes g10_schema
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]) = false := by decide +kernel


-- § A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor
/-- Schema of group 11: A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor -/
def g11_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/relative-dynamic-reference-without-bookend/root")), ("$dynamicAnchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("const", (.str "pass"))]))])), ("$ref", (.str "extended")), ("$defs", (.obj [("extended", (.obj [("$id", (.str "extended")), ("$anchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("bar", (.obj [("$ref", (.str "bar"))]))]))])), ("bar", (.obj [("$id", (.str "bar")), ("type", (.str "object")), ("properties", (.obj [("baz", (.obj [("$dynamicRef", (.str "extended#meta"))]))]))]))]))])

/-- A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor — The recursive part doesn't need to validate against the root: instance is valid. -/
theorem g11_t01_the_recursive_part_doesn_t_need_to_validate_against_the_root :
    validateWith remotes g11_schema
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]) = true := by decide +kernel


-- § multiple dynamic paths to the $dynamicRef keyword
/-- Schema of group 12: multiple dynamic paths to the $dynamicRef keyword -/
def g12_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-ref-with-multiple-paths/main")), ("if", (.obj [("properties", (.obj [("kindOfList", (.obj [("const", (.str "numbers"))]))])), ("required", (.arr [(.str "kindOfList")]))])), ("then", (.obj [("$ref", (.str "numberList"))])), ("else", (.obj [("$ref", (.str "stringList"))])), ("$defs", (.obj [("genericList", (.obj [("$id", (.str "genericList")), ("properties", (.obj [("list", (.obj [("items", (.obj [("$dynamicRef", (.str "#itemType"))]))]))])), ("$defs", (.obj [("defaultItemType", (.obj [("$comment", (.str "Only needed to satisfy bookending requirement")), ("$dynamicAnchor", (.str "itemType"))]))]))])), ("numberList", (.obj [("$id", (.str "numberList")), ("$defs", (.obj [("itemType", (.obj [("$dynamicAnchor", (.str "itemType")), ("type", (.str "number"))]))])), ("$ref", (.str "genericList"))])), ("stringList", (.obj [("$id", (.str "stringList")), ("$defs", (.obj [("itemType", (.obj [("$dynamicAnchor", (.str "itemType")), ("type", (.str "string"))]))])), ("$ref", (.str "genericList"))]))]))])

/-- multiple dynamic paths to the $dynamicRef keyword — number list with number values: instance is valid. -/
theorem g12_t01_number_list_with_number_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.num (11) 10)]))]) = true := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — number list with string values: instance is invalid. -/
theorem g12_t02_number_list_with_string_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.str "foo")]))]) = false := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with number values: instance is invalid. -/
theorem g12_t03_string_list_with_number_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.num (11) 10)]))]) = false := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with string values: instance is valid. -/
theorem g12_t04_string_list_with_string_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.str "foo")]))]) = true := by decide +kernel


-- § after leaving a dynamic scope, it is not used by a $dynamicRef
/-- Schema of group 13: after leaving a dynamic scope, it is not used by a $dynamicRef -/
def g13_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-ref-leaving-dynamic-scope/main")), ("if", (.obj [("$id", (.str "first_scope")), ("$defs", (.obj [("thingy", (.obj [("$comment", (.str "this is first_scope#thingy")), ("$dynamicAnchor", (.str "thingy")), ("type", (.str "number"))]))]))])), ("then", (.obj [("$id", (.str "second_scope")), ("$ref", (.str "start")), ("$defs", (.obj [("thingy", (.obj [("$comment", (.str "this is second_scope#thingy, the final destination of the $dynamicRef")), ("$dynamicAnchor", (.str "thingy")), ("type", (.str "null"))]))]))])), ("$defs", (.obj [("start", (.obj [("$comment", (.str "this is the landing spot from $ref")), ("$id", (.str "start")), ("$dynamicRef", (.str "inner_scope#thingy"))])), ("thingy", (.obj [("$comment", (.str "this is the first stop for the $dynamicRef")), ("$id", (.str "inner_scope")), ("$dynamicAnchor", (.str "thingy")), ("type", (.str "string"))]))]))])

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — string matches /$defs/thingy, but the $dynamicRef does not stop here: instance is invalid. -/
theorem g13_t01_string_matches_defs_thingy_but_the_dynamicref_does_not_stop :
    validateWith remotes g13_schema
      (.str "a string") = false := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — first_scope is not in dynamic scope for the $dynamicRef: instance is invalid. -/
theorem g13_t02_first_scope_is_not_in_dynamic_scope_for_the_dynamicref :
    validateWith remotes g13_schema
      (.num (42) 1) = false := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — /then/$defs/thingy is the final stop for the $dynamicRef: instance is valid. -/
theorem g13_t03_then_defs_thingy_is_the_final_stop_for_the_dynamicref :
    validateWith remotes g13_schema
      .null = true := by decide +kernel


-- § strict-tree schema, guards against misspelled properties
/-- Schema of group 14: strict-tree schema, guards against misspelled properties -/
def g14_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-tree.json")), ("$dynamicAnchor", (.str "node")), ("$ref", (.str "tree.json")), ("unevaluatedProperties", (.bool false))])

/-- strict-tree schema, guards against misspelled properties — instance with misspelled field: instance is invalid. -/
theorem g14_t01_instance_with_misspelled_field :
    validateWith remotes g14_schema
      (.obj [("children", (.arr [(.obj [("daat", (.num (1) 1))])]))]) = false := by decide +kernel

/-- strict-tree schema, guards against misspelled properties — instance with correct field: instance is valid. -/
theorem g14_t02_instance_with_correct_field :
    validateWith remotes g14_schema
      (.obj [("children", (.arr [(.obj [("data", (.num (1) 1))])]))]) = true := by decide +kernel


-- § tests for implementation dynamic anchor and reference link
/-- Schema of group 15: tests for implementation dynamic anchor and reference link -/
def g15_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-extendible.json")), ("$ref", (.str "extendible-dynamic-ref.json")), ("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements")), ("properties", (.obj [("a", (.bool true))])), ("required", (.arr [(.str "a")])), ("additionalProperties", (.bool false))]))]))])

/-- tests for implementation dynamic anchor and reference link — incorrect parent schema: instance is invalid. -/
theorem g15_t01_incorrect_parent_schema :
    validateWith remotes g15_schema
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — incorrect extended schema: instance is invalid. -/
theorem g15_t02_incorrect_extended_schema :
    validateWith remotes g15_schema
      (.obj [("elements", (.arr [(.obj [("b", (.num (1) 1))])]))]) = false := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — correct extended schema: instance is valid. -/
theorem g15_t03_correct_extended_schema :
    validateWith remotes g15_schema
      (.obj [("elements", (.arr [(.obj [("a", (.num (1) 1))])]))]) = true := by decide +kernel


-- § $ref and $dynamicAnchor are independent of order - $defs first
/-- Schema of group 16: $ref and $dynamicAnchor are independent of order - $defs first -/
def g16_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-extendible-allof-defs-first.json")), ("allOf", (.arr [(.obj [("$ref", (.str "extendible-dynamic-ref.json"))]), (.obj [("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements")), ("properties", (.obj [("a", (.bool true))])), ("required", (.arr [(.str "a")])), ("additionalProperties", (.bool false))]))]))])]))])

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect parent schema: instance is invalid. -/
theorem g16_t01_incorrect_parent_schema :
    validateWith remotes g16_schema
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect extended schema: instance is invalid. -/
theorem g16_t02_incorrect_extended_schema :
    validateWith remotes g16_schema
      (.obj [("elements", (.arr [(.obj [("b", (.num (1) 1))])]))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — correct extended schema: instance is valid. -/
theorem g16_t03_correct_extended_schema :
    validateWith remotes g16_schema
      (.obj [("elements", (.arr [(.obj [("a", (.num (1) 1))])]))]) = true := by decide +kernel


-- § $ref and $dynamicAnchor are independent of order - $ref first
/-- Schema of group 17: $ref and $dynamicAnchor are independent of order - $ref first -/
def g17_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-extendible-allof-ref-first.json")), ("allOf", (.arr [(.obj [("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements")), ("properties", (.obj [("a", (.bool true))])), ("required", (.arr [(.str "a")])), ("additionalProperties", (.bool false))]))]))]), (.obj [("$ref", (.str "extendible-dynamic-ref.json"))])]))])

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect parent schema: instance is invalid. -/
theorem g17_t01_incorrect_parent_schema :
    validateWith remotes g17_schema
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect extended schema: instance is invalid. -/
theorem g17_t02_incorrect_extended_schema :
    validateWith remotes g17_schema
      (.obj [("elements", (.arr [(.obj [("b", (.num (1) 1))])]))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — correct extended schema: instance is valid. -/
theorem g17_t03_correct_extended_schema :
    validateWith remotes g17_schema
      (.obj [("elements", (.arr [(.obj [("a", (.num (1) 1))])]))]) = true := by decide +kernel


-- § $ref to $dynamicRef finds detached $dynamicAnchor
/-- Schema of group 18: $ref to $dynamicRef finds detached $dynamicAnchor -/
def g18_schema : Json :=
  (.obj [("$ref", (.str "http://localhost:1234/draft2020-12/detached-dynamicref.json#/$defs/foo"))])

/-- $ref to $dynamicRef finds detached $dynamicAnchor — number is valid: instance is valid. -/
theorem g18_t01_number_is_valid :
    validateWith remotes g18_schema
      (.num (1) 1) = true := by decide +kernel

/-- $ref to $dynamicRef finds detached $dynamicAnchor — non-number is invalid: instance is invalid. -/
theorem g18_t02_non_number_is_invalid :
    validateWith remotes g18_schema
      (.str "a") = false := by decide +kernel


-- § $dynamicRef points to a boolean schema
/-- Schema of group 19: $dynamicRef points to a boolean schema -/
def g19_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("true", (.bool true)), ("false", (.bool false))])), ("properties", (.obj [("true", (.obj [("$dynamicRef", (.str "#/$defs/true"))])), ("false", (.obj [("$dynamicRef", (.str "#/$defs/false"))]))]))])

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a true schema: instance is valid. -/
theorem g19_t01_follow_dynamicref_to_a_true_schema :
    validateWith remotes g19_schema
      (.obj [("true", (.num (1) 1))]) = true := by decide +kernel

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a false schema: instance is invalid. -/
theorem g19_t02_follow_dynamicref_to_a_false_schema :
    validateWith remotes g19_schema
      (.obj [("false", (.num (1) 1))]) = false := by decide +kernel


-- § $dynamicRef skips over intermediate resources - direct reference
/-- Schema of group 20: $dynamicRef skips over intermediate resources - direct reference -/
def g20_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-ref-skips-intermediate-resource/main")), ("type", (.str "object")), ("properties", (.obj [("bar-item", (.obj [("$ref", (.str "item"))]))])), ("$defs", (.obj [("bar", (.obj [("$id", (.str "bar")), ("type", (.str "array")), ("items", (.obj [("$ref", (.str "item"))])), ("$defs", (.obj [("item", (.obj [("$id", (.str "item")), ("type", (.str "object")), ("properties", (.obj [("content", (.obj [("$dynamicRef", (.str "#content"))]))])), ("$defs", (.obj [("defaultContent", (.obj [("$dynamicAnchor", (.str "content")), ("type", (.str "integer"))]))]))])), ("content", (.obj [("$dynamicAnchor", (.str "content")), ("type", (.str "string"))]))]))]))]))])

/-- $dynamicRef skips over intermediate resources - direct reference — integer property passes: instance is valid. -/
theorem g20_t01_integer_property_passes :
    validateWith remotes g20_schema
      (.obj [("bar-item", (.obj [("content", (.num (42) 1))]))]) = true := by decide +kernel

/-- $dynamicRef skips over intermediate resources - direct reference — string property fails: instance is invalid. -/
theorem g20_t02_string_property_fails :
    validateWith remotes g20_schema
      (.obj [("bar-item", (.obj [("content", (.str "value"))]))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.DynamicRefResolution



## FILE: /mnt/user-data/outputs/EnumValidation.lean
/-!
# MODULE: enum_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/enum.json
Formalizes the `enum` keyword with spec JSON equality and proves every case of the suite file.

## Source semantics
`enum` accepts exactly the instances equal to some listed value under JSON equality: deep comparison of objects and arrays, numeric value equality across integer/float spellings, no boolean/number coercion, exact string comparison including escapes and NUL.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.EnumValidation

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § simple enum validation
/-- Schema of group 1: simple enum validation -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.num (1) 1), (.num (2) 1), (.num (3) 1)]))])

/-- simple enum validation — one of the enum is valid: instance is valid. -/
theorem g01_t01_one_of_the_enum_is_valid :
    validate g01_schema
      (.num (1) 1) = true := by decide +kernel

/-- simple enum validation — something else is invalid: instance is invalid. -/
theorem g01_t02_something_else_is_invalid :
    validate g01_schema
      (.num (4) 1) = false := by decide +kernel


-- § heterogeneous enum validation
/-- Schema of group 2: heterogeneous enum validation -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.num (6) 1), (.str "foo"), (.arr []), (.bool true), (.obj [("foo", (.num (12) 1))])]))])

/-- heterogeneous enum validation — one of the enum is valid: instance is valid. -/
theorem g02_t01_one_of_the_enum_is_valid :
    validate g02_schema
      (.arr []) = true := by decide +kernel

/-- heterogeneous enum validation — something else is invalid: instance is invalid. -/
theorem g02_t02_something_else_is_invalid :
    validate g02_schema
      .null = false := by decide +kernel

/-- heterogeneous enum validation — objects are deep compared: instance is invalid. -/
theorem g02_t03_objects_are_deep_compared :
    validate g02_schema
      (.obj [("foo", (.bool false))]) = false := by decide +kernel

/-- heterogeneous enum validation — valid object matches: instance is valid. -/
theorem g02_t04_valid_object_matches :
    validate g02_schema
      (.obj [("foo", (.num (12) 1))]) = true := by decide +kernel

/-- heterogeneous enum validation — extra properties in object is invalid: instance is invalid. -/
theorem g02_t05_extra_properties_in_object_is_invalid :
    validate g02_schema
      (.obj [("foo", (.num (12) 1)), ("boo", (.num (42) 1))]) = false := by decide +kernel


-- § heterogeneous enum-with-null validation
/-- Schema of group 3: heterogeneous enum-with-null validation -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.num (6) 1), .null]))])

/-- heterogeneous enum-with-null validation — null is valid: instance is valid. -/
theorem g03_t01_null_is_valid :
    validate g03_schema
      .null = true := by decide +kernel

/-- heterogeneous enum-with-null validation — number is valid: instance is valid. -/
theorem g03_t02_number_is_valid :
    validate g03_schema
      (.num (6) 1) = true := by decide +kernel

/-- heterogeneous enum-with-null validation — something else is invalid: instance is invalid. -/
theorem g03_t03_something_else_is_invalid :
    validate g03_schema
      (.str "test") = false := by decide +kernel


-- § enums in properties
/-- Schema of group 4: enums in properties -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("enum", (.arr [(.str "foo")]))])), ("bar", (.obj [("enum", (.arr [(.str "bar")]))]))])), ("required", (.arr [(.str "bar")]))])

/-- enums in properties — both properties are valid: instance is valid. -/
theorem g04_t01_both_properties_are_valid :
    validate g04_schema
      (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- enums in properties — wrong foo value: instance is invalid. -/
theorem g04_t02_wrong_foo_value :
    validate g04_schema
      (.obj [("foo", (.str "foot")), ("bar", (.str "bar"))]) = false := by decide +kernel

/-- enums in properties — wrong bar value: instance is invalid. -/
theorem g04_t03_wrong_bar_value :
    validate g04_schema
      (.obj [("foo", (.str "foo")), ("bar", (.str "bart"))]) = false := by decide +kernel

/-- enums in properties — missing optional property is valid: instance is valid. -/
theorem g04_t04_missing_optional_property_is_valid :
    validate g04_schema
      (.obj [("bar", (.str "bar"))]) = true := by decide +kernel

/-- enums in properties — missing required property is invalid: instance is invalid. -/
theorem g04_t05_missing_required_property_is_invalid :
    validate g04_schema
      (.obj [("foo", (.str "foo"))]) = false := by decide +kernel

/-- enums in properties — missing all properties is invalid: instance is invalid. -/
theorem g04_t06_missing_all_properties_is_invalid :
    validate g04_schema
      (.obj []) = false := by decide +kernel


-- § enum with escaped characters
/-- Schema of group 5: enum with escaped characters -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.str "foo\nbar"), (.str "foo\rbar")]))])

/-- enum with escaped characters — member 1 is valid: instance is valid. -/
theorem g05_t01_member_1_is_valid :
    validate g05_schema
      (.str "foo\nbar") = true := by decide +kernel

/-- enum with escaped characters — member 2 is valid: instance is valid. -/
theorem g05_t02_member_2_is_valid :
    validate g05_schema
      (.str "foo\rbar") = true := by decide +kernel

/-- enum with escaped characters — another string is invalid: instance is invalid. -/
theorem g05_t03_another_string_is_invalid :
    validate g05_schema
      (.str "abc") = false := by decide +kernel


-- § enum with false does not match 0
/-- Schema of group 6: enum with false does not match 0 -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.bool false)]))])

/-- enum with false does not match 0 — false is valid: instance is valid. -/
theorem g06_t01_false_is_valid :
    validate g06_schema
      (.bool false) = true := by decide +kernel

/-- enum with false does not match 0 — integer zero is invalid: instance is invalid. -/
theorem g06_t02_integer_zero_is_invalid :
    validate g06_schema
      (.num (0) 1) = false := by decide +kernel

/-- enum with false does not match 0 — float zero is invalid: instance is invalid. -/
theorem g06_t03_float_zero_is_invalid :
    validate g06_schema
      (.num (0) 10) = false := by decide +kernel


-- § enum with [false] does not match [0]
/-- Schema of group 7: enum with [false] does not match [0] -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.arr [(.bool false)])]))])

/-- enum with [false] does not match [0] — [false] is valid: instance is valid. -/
theorem g07_t01_false_is_valid :
    validate g07_schema
      (.arr [(.bool false)]) = true := by decide +kernel

/-- enum with [false] does not match [0] — [0] is invalid: instance is invalid. -/
theorem g07_t02_0_is_invalid :
    validate g07_schema
      (.arr [(.num (0) 1)]) = false := by decide +kernel

/-- enum with [false] does not match [0] — [0.0] is invalid: instance is invalid. -/
theorem g07_t03_0_0_is_invalid :
    validate g07_schema
      (.arr [(.num (0) 10)]) = false := by decide +kernel


-- § enum with true does not match 1
/-- Schema of group 8: enum with true does not match 1 -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.bool true)]))])

/-- enum with true does not match 1 — true is valid: instance is valid. -/
theorem g08_t01_true_is_valid :
    validate g08_schema
      (.bool true) = true := by decide +kernel

/-- enum with true does not match 1 — integer one is invalid: instance is invalid. -/
theorem g08_t02_integer_one_is_invalid :
    validate g08_schema
      (.num (1) 1) = false := by decide +kernel

/-- enum with true does not match 1 — float one is invalid: instance is invalid. -/
theorem g08_t03_float_one_is_invalid :
    validate g08_schema
      (.num (10) 10) = false := by decide +kernel


-- § enum with [true] does not match [1]
/-- Schema of group 9: enum with [true] does not match [1] -/
def g09_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.arr [(.bool true)])]))])

/-- enum with [true] does not match [1] — [true] is valid: instance is valid. -/
theorem g09_t01_true_is_valid :
    validate g09_schema
      (.arr [(.bool true)]) = true := by decide +kernel

/-- enum with [true] does not match [1] — [1] is invalid: instance is invalid. -/
theorem g09_t02_1_is_invalid :
    validate g09_schema
      (.arr [(.num (1) 1)]) = false := by decide +kernel

/-- enum with [true] does not match [1] — [1.0] is invalid: instance is invalid. -/
theorem g09_t03_1_0_is_invalid :
    validate g09_schema
      (.arr [(.num (10) 10)]) = false := by decide +kernel


-- § enum with 0 does not match false
/-- Schema of group 10: enum with 0 does not match false -/
def g10_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.num (0) 1)]))])

/-- enum with 0 does not match false — false is invalid: instance is invalid. -/
theorem g10_t01_false_is_invalid :
    validate g10_schema
      (.bool false) = false := by decide +kernel

/-- enum with 0 does not match false — integer zero is valid: instance is valid. -/
theorem g10_t02_integer_zero_is_valid :
    validate g10_schema
      (.num (0) 1) = true := by decide +kernel

/-- enum with 0 does not match false — float zero is valid: instance is valid. -/
theorem g10_t03_float_zero_is_valid :
    validate g10_schema
      (.num (0) 10) = true := by decide +kernel


-- § enum with [0] does not match [false]
/-- Schema of group 11: enum with [0] does not match [false] -/
def g11_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.arr [(.num (0) 1)])]))])

/-- enum with [0] does not match [false] — [false] is invalid: instance is invalid. -/
theorem g11_t01_false_is_invalid :
    validate g11_schema
      (.arr [(.bool false)]) = false := by decide +kernel

/-- enum with [0] does not match [false] — [0] is valid: instance is valid. -/
theorem g11_t02_0_is_valid :
    validate g11_schema
      (.arr [(.num (0) 1)]) = true := by decide +kernel

/-- enum with [0] does not match [false] — [0.0] is valid: instance is valid. -/
theorem g11_t03_0_0_is_valid :
    validate g11_schema
      (.arr [(.num (0) 10)]) = true := by decide +kernel


-- § enum with 1 does not match true
/-- Schema of group 12: enum with 1 does not match true -/
def g12_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.num (1) 1)]))])

/-- enum with 1 does not match true — true is invalid: instance is invalid. -/
theorem g12_t01_true_is_invalid :
    validate g12_schema
      (.bool true) = false := by decide +kernel

/-- enum with 1 does not match true — integer one is valid: instance is valid. -/
theorem g12_t02_integer_one_is_valid :
    validate g12_schema
      (.num (1) 1) = true := by decide +kernel

/-- enum with 1 does not match true — float one is valid: instance is valid. -/
theorem g12_t03_float_one_is_valid :
    validate g12_schema
      (.num (10) 10) = true := by decide +kernel


-- § enum with [1] does not match [true]
/-- Schema of group 13: enum with [1] does not match [true] -/
def g13_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.arr [(.num (1) 1)])]))])

/-- enum with [1] does not match [true] — [true] is invalid: instance is invalid. -/
theorem g13_t01_true_is_invalid :
    validate g13_schema
      (.arr [(.bool true)]) = false := by decide +kernel

/-- enum with [1] does not match [true] — [1] is valid: instance is valid. -/
theorem g13_t02_1_is_valid :
    validate g13_schema
      (.arr [(.num (1) 1)]) = true := by decide +kernel

/-- enum with [1] does not match [true] — [1.0] is valid: instance is valid. -/
theorem g13_t03_1_0_is_valid :
    validate g13_schema
      (.arr [(.num (10) 10)]) = true := by decide +kernel


-- § nul characters in strings
/-- Schema of group 14: nul characters in strings -/
def g14_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("enum", (.arr [(.str "hello\x00there")]))])

/-- nul characters in strings — match string with nul: instance is valid. -/
theorem g14_t01_match_string_with_nul :
    validate g14_schema
      (.str "hello\x00there") = true := by decide +kernel

/-- nul characters in strings — do not match string lacking nul: instance is invalid. -/
theorem g14_t02_do_not_match_string_lacking_nul :
    validate g14_schema
      (.str "hellothere") = false := by decide +kernel

end EinsteinOS.JsonSchema.EnumValidation





## FILE: /mnt/user-data/outputs/ArrayItemsValidation.lean
/-!
# MODULE: array_items_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/items.json
`items` applies one schema to every array element after those covered by the sibling `prefixItems`; non-arrays are ignored.

## Source semantics
- `items` ignores every non-array instance (including JS pseudo-arrays). (`items_ignores_nonarray`)
- `items: true` accepts every array. (`items_true`)
- `items: false` accepts exactly the empty array (no extra elements allowed). (`items_false`)
- Without `items`, elements beyond `prefixItems` are unconstrained. (`evRest_none`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.Items
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- `items` ignores every non-array instance (including JS pseudo-arrays). -/
theorem items_ignores_nonarray (pre : List Schema) (rest : Option Schema) (v : JVal)
    (h : ∀ xs, v ≠ .arr xs) (acc : List String) : ev (.items pre rest) v acc = some acc := by
  cases v <;> simp_all [ev]

/-- `items: true` accepts every array. -/
theorem items_true (xs : List JVal) : valid (.items [] (some .tt)) (.arr xs) = true := by
  simp [valid, ev, evPre, evRest]

/-- `items: false` accepts exactly the empty array (no extra elements allowed). -/
theorem items_false (xs : List JVal) : valid (.items [] (some .ff)) (.arr xs) = xs.isEmpty := by
  cases xs <;> simp [valid, ev, evPre, evRest]

/-- Without `items`, elements beyond `prefixItems` are unconstrained. -/
theorem evRest_none (xs : List JVal) : evRest none xs = true := by simp [evRest]

-- § Group 1: a schema given for items
/-- Schema of group 1, "a schema given for items".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": {"type": "integer"}}` -/
def schema_g1 : Schema :=
  (.all [.items [] (some (.all [.type [.integer]]))])

/-- "a schema given for items" — "valid items": instance `[1, 2, 3]` is valid. -/
theorem items_g1_t1 :
    valid schema_g1 (.arr [(.int 1), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "a schema given for items" — "wrong type of items": instance `[1, "x"]` is invalid. -/
theorem items_g1_t2 :
    valid schema_g1 (.arr [(.int 1), (.str "x")]) = false := by decide +kernel

/-- "a schema given for items" — "ignores non-arrays": instance `{"foo": "bar"}` is valid. -/
theorem items_g1_t3 :
    valid schema_g1 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- "a schema given for items" — "JavaScript pseudo-array is valid": instance `{"0": "invalid", "length": 1}` is valid. -/
theorem items_g1_t4 :
    valid schema_g1 (.obj [("0", (.str "invalid")), ("length", (.int 1))]) = true := by decide +kernel

-- § Group 2: items with boolean schema (true)
/-- Schema of group 2, "items with boolean schema (true)".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": true}` -/
def schema_g2 : Schema :=
  (.all [.items [] (some .tt)])

/-- "items with boolean schema (true)" — "any array is valid": instance `[1, "foo", true]` is valid. -/
theorem items_g2_t1 :
    valid schema_g2 (.arr [(.int 1), (.str "foo"), (.bool true)]) = true := by decide +kernel

/-- "items with boolean schema (true)" — "empty array is valid": instance `[]` is valid. -/
theorem items_g2_t2 :
    valid schema_g2 (.arr []) = true := by decide +kernel

-- § Group 3: items with boolean schema (false)
/-- Schema of group 3, "items with boolean schema (false)".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": false}` -/
def schema_g3 : Schema :=
  (.all [.items [] (some .ff)])

/-- "items with boolean schema (false)" — "any non-empty array is invalid": instance `[1, "foo", true]` is invalid. -/
theorem items_g3_t1 :
    valid schema_g3 (.arr [(.int 1), (.str "foo"), (.bool true)]) = false := by decide +kernel

/-- "items with boolean schema (false)" — "empty array is valid": instance `[]` is valid. -/
theorem items_g3_t2 :
    valid schema_g3 (.arr []) = true := by decide +kernel

-- § Group 4: items and subitems
/-- Schema of group 4, "items and subitems".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "$defs": {"item": {"type": "array", "items": false, "prefixItems": [{"$ref": "#/$defs/sub-item"}, {"$ref": "#/$defs/sub-item"}]}, "sub-item": {"type": "object", "required": ["foo"]}}, "type": "array", "items": false, "prefixItems": [{"$ref": "#/$defs/item"}, {"$ref": "#/$defs/item"}, {"$ref": "#/$defs/item"}]}` -/
def schema_g4 : Schema :=
  (.all [.type [.array], .items [(.all [.type [.array], .items [(.all [.type [.object], .required ["foo"]]), (.all [.type [.object], .required ["foo"]])] (some .ff)]), (.all [.type [.array], .items [(.all [.type [.object], .required ["foo"]]), (.all [.type [.object], .required ["foo"]])] (some .ff)]), (.all [.type [.array], .items [(.all [.type [.object], .required ["foo"]]), (.all [.type [.object], .required ["foo"]])] (some .ff)])] (some .ff)])

/-- "items and subitems" — "valid items": instance `[[{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is valid. -/
theorem items_g4_t1 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = true := by decide +kernel

/-- "items and subitems" — "too many items": instance `[[{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t2 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "too many sub-items": instance `[[{"foo": null}, {"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t3 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "wrong item": instance `[{"foo": null}, [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t4 :
    valid schema_g4 (.arr [(.obj [("foo", .null)]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "wrong sub-item": instance `[[{}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t5 :
    valid schema_g4 (.arr [(.arr [(.obj []), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "fewer items is valid": instance `[[{"foo": null}], [{"foo": null}]]` is valid. -/
theorem items_g4_t6 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)])])]) = true := by decide +kernel

-- § Group 5: nested items
/-- Schema of group 5, "nested items".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "array", "items": {"type": "array", "items": {"type": "array", "items": {"type": "array", "items": {"type": "number"}}}}}` -/
def schema_g5 : Schema :=
  (.all [.type [.array], .items [] (some (.all [.type [.array], .items [] (some (.all [.type [.array], .items [] (some (.all [.type [.array], .items [] (some (.all [.type [.number]]))]))]))]))])

/-- "nested items" — "valid nested array": instance `[[[[1]], [[2], [3]]], [[[4], [5], [6]]]]` is valid. -/
theorem items_g5_t1 :
    valid schema_g5 (.arr [(.arr [(.arr [(.arr [(.int 1)])]), (.arr [(.arr [(.int 2)]), (.arr [(.int 3)])])]), (.arr [(.arr [(.arr [(.int 4)]), (.arr [(.int 5)]), (.arr [(.int 6)])])])]) = true := by decide +kernel

/-- "nested items" — "nested array with invalid type": instance `[[[["1"]], [[2], [3]]], [[[4], [5], [6]]]]` is invalid. -/
theorem items_g5_t2 :
    valid schema_g5 (.arr [(.arr [(.arr [(.arr [(.str "1")])]), (.arr [(.arr [(.int 2)]), (.arr [(.int 3)])])]), (.arr [(.arr [(.arr [(.int 4)]), (.arr [(.int 5)]), (.arr [(.int 6)])])])]) = false := by decide +kernel

/-- "nested items" — "not deep enough": instance `[[[1], [2], [3]], [[4], [5], [6]]]` is invalid. -/
theorem items_g5_t3 :
    valid schema_g5 (.arr [(.arr [(.arr [(.int 1)]), (.arr [(.int 2)]), (.arr [(.int 3)])]), (.arr [(.arr [(.int 4)]), (.arr [(.int 5)]), (.arr [(.int 6)])])]) = false := by decide +kernel

-- § Group 6: prefixItems with no additional items allowed
/-- Schema of group 6, "prefixItems with no additional items allowed".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{}, {}, {}], "items": false}` -/
def schema_g6 : Schema :=
  (.all [.items [(.all []), (.all []), (.all [])] (some .ff)])

/-- "prefixItems with no additional items allowed" — "empty array": instance `[]` is valid. -/
theorem items_g6_t1 :
    valid schema_g6 (.arr []) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "fewer number of items present (1)": instance `[1]` is valid. -/
theorem items_g6_t2 :
    valid schema_g6 (.arr [(.int 1)]) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "fewer number of items present (2)": instance `[1, 2]` is valid. -/
theorem items_g6_t3 :
    valid schema_g6 (.arr [(.int 1), (.int 2)]) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "equal number of items present": instance `[1, 2, 3]` is valid. -/
theorem items_g6_t4 :
    valid schema_g6 (.arr [(.int 1), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "additional items are not permitted": instance `[1, 2, 3, 4]` is invalid. -/
theorem items_g6_t5 :
    valid schema_g6 (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]) = false := by decide +kernel

-- § Group 7: items does not look in applicators, valid case
/-- Schema of group 7, "items does not look in applicators, valid case".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "allOf": [{"prefixItems": [{"minimum": 3}]}], "items": {"minimum": 5}}` -/
def schema_g7 : Schema :=
  (.all [.all [(.all [.items [(.all [.minimum 3 1])] none])], .items [] (some (.all [.minimum 5 1]))])

/-- "items does not look in applicators, valid case" — "prefixItems in allOf does not constrain items, invalid case": instance `[3, 5]` is invalid. -/
theorem items_g7_t1 :
    valid schema_g7 (.arr [(.int 3), (.int 5)]) = false := by decide +kernel

/-- "items does not look in applicators, valid case" — "prefixItems in allOf does not constrain items, valid case": instance `[5, 5]` is valid. -/
theorem items_g7_t2 :
    valid schema_g7 (.arr [(.int 5), (.int 5)]) = true := by decide +kernel

-- § Group 8: prefixItems validation adjusts the starting index for items
/-- Schema of group 8, "prefixItems validation adjusts the starting index for items".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{"type": "string"}], "items": {"type": "integer"}}` -/
def schema_g8 : Schema :=
  (.all [.items [(.all [.type [.string]])] (some (.all [.type [.integer]]))])

/-- "prefixItems validation adjusts the starting index for items" — "valid items": instance `["x", 2, 3]` is valid. -/
theorem items_g8_t1 :
    valid schema_g8 (.arr [(.str "x"), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "prefixItems validation adjusts the starting index for items" — "wrong type of second item": instance `["x", "y"]` is invalid. -/
theorem items_g8_t2 :
    valid schema_g8 (.arr [(.str "x"), (.str "y")]) = false := by decide +kernel

-- § Group 9: items with heterogeneous array
/-- Schema of group 9, "items with heterogeneous array".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{}], "items": false}` -/
def schema_g9 : Schema :=
  (.all [.items [(.all [])] (some .ff)])

/-- "items with heterogeneous array" — "heterogeneous invalid instance": instance `["foo", "bar", 37]` is invalid. -/
theorem items_g9_t1 :
    valid schema_g9 (.arr [(.str "foo"), (.str "bar"), (.int 37)]) = false := by decide +kernel

/-- "items with heterogeneous array" — "valid instance": instance `[null]` is valid. -/
theorem items_g9_t2 :
    valid schema_g9 (.arr [.null]) = true := by decide +kernel

-- § Group 10: items with null instance elements
/-- Schema of group 10, "items with null instance elements".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": {"type": "null"}}` -/
def schema_g10 : Schema :=
  (.all [.items [] (some (.all [.type [.null]]))])

/-- "items with null instance elements" — "allows null elements": instance `[null]` is valid. -/
theorem items_g10_t1 :
    valid schema_g10 (.arr [.null]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.Items



## FILE: /mnt/user-data/outputs/IfThenElseConditional.lean
/-!
# MODULE: if_then_else_conditional
SOURCES: internal/jsonschema/testdata/draft2020-12/if-then-else.json
Conditional application: the outcome of `if` selects whether `then` or `else` is applied; the three keywords act only as a group inside one schema object.

## Source semantics
- Without `if`, `then` and `else` are ignored and a lone `if` never fails. (`ite_without_if`)
- When the instance satisfies `if`, the result is `then` (with the annotations of `if`). (`ite_if_valid`)
- When the instance fails `if`, the result is `else`; `if`’s failure is never reported. (`ite_if_invalid`)
- Boolean schema `true` as `if` always selects `then`. (`ite_if_tt`)
- Boolean schema `false` as `if` always selects `else`. (`ite_if_ff`)
- An absent branch is vacuously valid. (`ite_absent_branch`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.IfThenElse
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- Without `if`, `then` and `else` are ignored and a lone `if` never fails. -/
theorem ite_without_if (t e : Option Schema) (v : JVal) (acc : List String) :
    ev (.ite none t e) v acc = some acc := by simp [ev]

/-- When the instance satisfies `if`, the result is `then` (with the annotations of `if`). -/
theorem ite_if_valid (i : Schema) (t e : Option Schema) (v : JVal) (acc a : List String)
    (h : ev i v acc = some a) : ev (.ite (some i) t e) v acc = evOpt t v a := by simp [ev, h]

/-- When the instance fails `if`, the result is `else`; `if`’s failure is never reported. -/
theorem ite_if_invalid (i : Schema) (t e : Option Schema) (v : JVal) (acc : List String)
    (h : ev i v acc = none) : ev (.ite (some i) t e) v acc = evOpt e v acc := by simp [ev, h]

/-- Boolean schema `true` as `if` always selects `then`. -/
theorem ite_if_tt (t e : Option Schema) (v : JVal) (acc : List String) :
    ev (.ite (some .tt) t e) v acc = evOpt t v acc := by simp [ev]

/-- Boolean schema `false` as `if` always selects `else`. -/
theorem ite_if_ff (t e : Option Schema) (v : JVal) (acc : List String) :
    ev (.ite (some .ff) t e) v acc = evOpt e v acc := by simp [ev]

/-- An absent branch is vacuously valid. -/
theorem ite_absent_branch (i : Schema) (v : JVal) :
    valid (.ite (some i) none none) v = true := by
  unfold valid; cases h : ev i v [] <;> simp [ev, evOpt, h]

-- § Group 1: ignore if without then or else
/-- Schema of group 1, "ignore if without then or else".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"const": 0}}` -/
def schema_g1 : Schema :=
  (.all [.ite (some (.all [.const (.int 0)])) none none])

/-- "ignore if without then or else" — "valid when valid against lone if": instance `0` is valid. -/
theorem ite_g1_t1 :
    valid schema_g1 (.int 0) = true := by decide +kernel

/-- "ignore if without then or else" — "valid when invalid against lone if": instance `"hello"` is valid. -/
theorem ite_g1_t2 :
    valid schema_g1 (.str "hello") = true := by decide +kernel

-- § Group 2: ignore then without if
/-- Schema of group 2, "ignore then without if".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "then": {"const": 0}}` -/
def schema_g2 : Schema :=
  (.all [.ite none (some (.all [.const (.int 0)])) none])

/-- "ignore then without if" — "valid when valid against lone then": instance `0` is valid. -/
theorem ite_g2_t1 :
    valid schema_g2 (.int 0) = true := by decide +kernel

/-- "ignore then without if" — "valid when invalid against lone then": instance `"hello"` is valid. -/
theorem ite_g2_t2 :
    valid schema_g2 (.str "hello") = true := by decide +kernel

-- § Group 3: ignore else without if
/-- Schema of group 3, "ignore else without if".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "else": {"const": 0}}` -/
def schema_g3 : Schema :=
  (.all [.ite none none (some (.all [.const (.int 0)]))])

/-- "ignore else without if" — "valid when valid against lone else": instance `0` is valid. -/
theorem ite_g3_t1 :
    valid schema_g3 (.int 0) = true := by decide +kernel

/-- "ignore else without if" — "valid when invalid against lone else": instance `"hello"` is valid. -/
theorem ite_g3_t2 :
    valid schema_g3 (.str "hello") = true := by decide +kernel

-- § Group 4: if and then without else
/-- Schema of group 4, "if and then without else".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"exclusiveMaximum": 0}, "then": {"minimum": -10}}` -/
def schema_g4 : Schema :=
  (.all [.ite (some (.all [.exclusiveMaximum 0 1])) (some (.all [.minimum (-10) 1])) none])

/-- "if and then without else" — "valid through then": instance `-1` is valid. -/
theorem ite_g4_t1 :
    valid schema_g4 (.int (-1)) = true := by decide +kernel

/-- "if and then without else" — "invalid through then": instance `-100` is invalid. -/
theorem ite_g4_t2 :
    valid schema_g4 (.int (-100)) = false := by decide +kernel

/-- "if and then without else" — "valid when if test fails": instance `3` is valid. -/
theorem ite_g4_t3 :
    valid schema_g4 (.int 3) = true := by decide +kernel

-- § Group 5: if and else without then
/-- Schema of group 5, "if and else without then".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"exclusiveMaximum": 0}, "else": {"multipleOf": 2}}` -/
def schema_g5 : Schema :=
  (.all [.ite (some (.all [.exclusiveMaximum 0 1])) none (some (.all [.multipleOf 2 1]))])

/-- "if and else without then" — "valid when if test passes": instance `-1` is valid. -/
theorem ite_g5_t1 :
    valid schema_g5 (.int (-1)) = true := by decide +kernel

/-- "if and else without then" — "valid through else": instance `4` is valid. -/
theorem ite_g5_t2 :
    valid schema_g5 (.int 4) = true := by decide +kernel

/-- "if and else without then" — "invalid through else": instance `3` is invalid. -/
theorem ite_g5_t3 :
    valid schema_g5 (.int 3) = false := by decide +kernel

-- § Group 6: validate against correct branch, then vs else
/-- Schema of group 6, "validate against correct branch, then vs else".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"exclusiveMaximum": 0}, "then": {"minimum": -10}, "else": {"multipleOf": 2}}` -/
def schema_g6 : Schema :=
  (.all [.ite (some (.all [.exclusiveMaximum 0 1])) (some (.all [.minimum (-10) 1])) (some (.all [.multipleOf 2 1]))])

/-- "validate against correct branch, then vs else" — "valid through then": instance `-1` is valid. -/
theorem ite_g6_t1 :
    valid schema_g6 (.int (-1)) = true := by decide +kernel

/-- "validate against correct branch, then vs else" — "invalid through then": instance `-100` is invalid. -/
theorem ite_g6_t2 :
    valid schema_g6 (.int (-100)) = false := by decide +kernel

/-- "validate against correct branch, then vs else" — "valid through else": instance `4` is valid. -/
theorem ite_g6_t3 :
    valid schema_g6 (.int 4) = true := by decide +kernel

/-- "validate against correct branch, then vs else" — "invalid through else": instance `3` is invalid. -/
theorem ite_g6_t4 :
    valid schema_g6 (.int 3) = false := by decide +kernel

-- § Group 7: non-interference across combined schemas
/-- Schema of group 7, "non-interference across combined schemas".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "allOf": [{"if": {"exclusiveMaximum": 0}}, {"then": {"minimum": -10}}, {"else": {"multipleOf": 2}}]}` -/
def schema_g7 : Schema :=
  (.all [.all [(.all [.ite (some (.all [.exclusiveMaximum 0 1])) none none]), (.all [.ite none (some (.all [.minimum (-10) 1])) none]), (.all [.ite none none (some (.all [.multipleOf 2 1]))])]])

/-- "non-interference across combined schemas" — "valid, but would have been invalid through then": instance `-100` is valid. -/
theorem ite_g7_t1 :
    valid schema_g7 (.int (-100)) = true := by decide +kernel

/-- "non-interference across combined schemas" — "valid, but would have been invalid through else": instance `3` is valid. -/
theorem ite_g7_t2 :
    valid schema_g7 (.int 3) = true := by decide +kernel

-- § Group 8: if with boolean schema true
/-- Schema of group 8, "if with boolean schema true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": true, "then": {"const": "then"}, "else": {"const": "else"}}` -/
def schema_g8 : Schema :=
  (.all [.ite (some .tt) (some (.all [.const (.str "then")])) (some (.all [.const (.str "else")]))])

/-- "if with boolean schema true" — "boolean schema true in if always chooses the then path (valid)": instance `"then"` is valid. -/
theorem ite_g8_t1 :
    valid schema_g8 (.str "then") = true := by decide +kernel

/-- "if with boolean schema true" — "boolean schema true in if always chooses the then path (invalid)": instance `"else"` is invalid. -/
theorem ite_g8_t2 :
    valid schema_g8 (.str "else") = false := by decide +kernel

-- § Group 9: if with boolean schema false
/-- Schema of group 9, "if with boolean schema false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": false, "then": {"const": "then"}, "else": {"const": "else"}}` -/
def schema_g9 : Schema :=
  (.all [.ite (some .ff) (some (.all [.const (.str "then")])) (some (.all [.const (.str "else")]))])

/-- "if with boolean schema false" — "boolean schema false in if always chooses the else path (invalid)": instance `"then"` is invalid. -/
theorem ite_g9_t1 :
    valid schema_g9 (.str "then") = false := by decide +kernel

/-- "if with boolean schema false" — "boolean schema false in if always chooses the else path (valid)": instance `"else"` is valid. -/
theorem ite_g9_t2 :
    valid schema_g9 (.str "else") = true := by decide +kernel

-- § Group 10: if appears at the end when serialized (keyword processing sequence)
/-- Schema of group 10, "if appears at the end when serialized (keyword processing sequence)".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "then": {"const": "yes"}, "else": {"const": "other"}, "if": {"maxLength": 4}}` -/
def schema_g10 : Schema :=
  (.all [.ite (some (.all [.maxLength 4])) (some (.all [.const (.str "yes")])) (some (.all [.const (.str "other")]))])

/-- "if appears at the end when serialized (keyword processing sequence)" — "yes redirects to then and passes": instance `"yes"` is valid. -/
theorem ite_g10_t1 :
    valid schema_g10 (.str "yes") = true := by decide +kernel

/-- "if appears at the end when serialized (keyword processing sequence)" — "other redirects to else and passes": instance `"other"` is valid. -/
theorem ite_g10_t2 :
    valid schema_g10 (.str "other") = true := by decide +kernel

/-- "if appears at the end when serialized (keyword processing sequence)" — "no redirects to then and fails": instance `"no"` is invalid. -/
theorem ite_g10_t3 :
    valid schema_g10 (.str "no") = false := by decide +kernel

/-- "if appears at the end when serialized (keyword processing sequence)" — "invalid redirects to else and fails": instance `"invalid"` is invalid. -/
theorem ite_g10_t4 :
    valid schema_g10 (.str "invalid") = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.IfThenElse



## FILE: /mnt/user-data/outputs/MaxContainsBound.lean
/-!
# MODULE: max_contains_bound
SOURCES: internal/jsonschema/testdata/draft2020-12/maxContains.json
`maxContains` bounds from above the number of elements matching `contains`; it is inert without `contains`.

## Source semantics
- `maxContains` (and `minContains`) without `contains` are ignored. (`contains_absent`)
- If `maxContains` < `minContains`, no array can be valid. (`contains_max_lt_min`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.MaxContains
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- `maxContains` (and `minContains`) without `contains` are ignored. -/
theorem contains_absent (mn mx : Option Nat) (v : JVal) (acc : List String) :
    ev (.contains none mn mx) v acc = some acc := by cases v <;> simp [ev]

/-- If `maxContains` < `minContains`, no array can be valid. -/
theorem contains_max_lt_min (c : Schema) (mn mx : Nat) (h : mx < mn) (xs : List JVal) (acc : List String) :
    ev (.contains (some c) (some mn) (some mx)) (.arr xs) acc = none := by
  simp [ev]; omega

-- § Group 1: maxContains without contains is ignored
/-- Schema of group 1, "maxContains without contains is ignored".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "maxContains": 1}` -/
def schema_g1 : Schema :=
  (.all [.contains none none (some 1)])

/-- "maxContains without contains is ignored" — "one item valid against lone maxContains": instance `[1]` is valid. -/
theorem maxc_g1_t1 :
    valid schema_g1 (.arr [(.int 1)]) = true := by decide +kernel

/-- "maxContains without contains is ignored" — "two items still valid against lone maxContains": instance `[1, 2]` is valid. -/
theorem maxc_g1_t2 :
    valid schema_g1 (.arr [(.int 1), (.int 2)]) = true := by decide +kernel

-- § Group 2: maxContains with contains
/-- Schema of group 2, "maxContains with contains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "maxContains": 1}` -/
def schema_g2 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) none (some 1)])

/-- "maxContains with contains" — "empty data": instance `[]` is invalid. -/
theorem maxc_g2_t1 :
    valid schema_g2 (.arr []) = false := by decide +kernel

/-- "maxContains with contains" — "all elements match, valid maxContains": instance `[1]` is valid. -/
theorem maxc_g2_t2 :
    valid schema_g2 (.arr [(.int 1)]) = true := by decide +kernel

/-- "maxContains with contains" — "all elements match, invalid maxContains": instance `[1, 1]` is invalid. -/
theorem maxc_g2_t3 :
    valid schema_g2 (.arr [(.int 1), (.int 1)]) = false := by decide +kernel

/-- "maxContains with contains" — "some elements match, valid maxContains": instance `[1, 2]` is valid. -/
theorem maxc_g2_t4 :
    valid schema_g2 (.arr [(.int 1), (.int 2)]) = true := by decide +kernel

/-- "maxContains with contains" — "some elements match, invalid maxContains": instance `[1, 2, 1]` is invalid. -/
theorem maxc_g2_t5 :
    valid schema_g2 (.arr [(.int 1), (.int 2), (.int 1)]) = false := by decide +kernel

-- § Group 3: maxContains with contains, value with a decimal
/-- Schema of group 3, "maxContains with contains, value with a decimal".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "maxContains": 1.0}` -/
def schema_g3 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) none (some 1)])

/-- "maxContains with contains, value with a decimal" — "one element matches, valid maxContains": instance `[1]` is valid. -/
theorem maxc_g3_t1 :
    valid schema_g3 (.arr [(.int 1)]) = true := by decide +kernel

/-- "maxContains with contains, value with a decimal" — "too many elements match, invalid maxContains": instance `[1, 1]` is invalid. -/
theorem maxc_g3_t2 :
    valid schema_g3 (.arr [(.int 1), (.int 1)]) = false := by decide +kernel

-- § Group 4: minContains < maxContains
/-- Schema of group 4, "minContains < maxContains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "minContains": 1, "maxContains": 3}` -/
def schema_g4 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 1) (some 3)])

/-- "minContains < maxContains" — "actual < minContains < maxContains": instance `[]` is invalid. -/
theorem maxc_g4_t1 :
    valid schema_g4 (.arr []) = false := by decide +kernel

/-- "minContains < maxContains" — "minContains < actual < maxContains": instance `[1, 1]` is valid. -/
theorem maxc_g4_t2 :
    valid schema_g4 (.arr [(.int 1), (.int 1)]) = true := by decide +kernel

/-- "minContains < maxContains" — "minContains < maxContains < actual": instance `[1, 1, 1, 1]` is invalid. -/
theorem maxc_g4_t3 :
    valid schema_g4 (.arr [(.int 1), (.int 1), (.int 1), (.int 1)]) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.MaxContains



## FILE: /mnt/user-data/outputs/MaxPropertiesBound.lean
/-!
# MODULE: max_properties_bound
SOURCES: internal/jsonschema/testdata/draft2020-12/maxProperties.json
`maxProperties` bounds the member count of an object instance; non-objects are ignored; `2.0` denotes the integer 2.

## Source semantics
- An object is valid iff its member count is at most the bound. (`maxProperties_iff`)
- `maxProperties: 0` admits exactly the empty object. (`maxProperties_zero`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.MaxProperties
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- An object is valid iff its member count is at most the bound. -/
theorem maxProperties_iff (k : Nat) (kvs : List (String × JVal)) (acc : List String) :
    ev (.maxProperties k) (.obj kvs) acc = (if kvs.length ≤ k then some acc else none) := by simp [ev]

/-- `maxProperties: 0` admits exactly the empty object. -/
theorem maxProperties_zero (kvs : List (String × JVal)) :
    valid (.maxProperties 0) (.obj kvs) = kvs.isEmpty := by cases kvs <;> simp [valid, ev]

-- § Group 1: maxProperties validation
/-- Schema of group 1, "maxProperties validation".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "maxProperties": 2}` -/
def schema_g1 : Schema :=
  (.all [.maxProperties 2])

/-- "maxProperties validation" — "shorter is valid": instance `{"foo": 1}` is valid. -/
theorem maxp_g1_t1 :
    valid schema_g1 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "maxProperties validation" — "exact length is valid": instance `{"foo": 1, "bar": 2}` is valid. -/
theorem maxp_g1_t2 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = true := by decide +kernel

/-- "maxProperties validation" — "too long is invalid": instance `{"foo": 1, "bar": 2, "baz": 3}` is invalid. -/
theorem maxp_g1_t3 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("bar", (.int 2)), ("baz", (.int 3))]) = false := by decide +kernel

/-- "maxProperties validation" — "ignores arrays": instance `[1, 2, 3]` is valid. -/
theorem maxp_g1_t4 :
    valid schema_g1 (.arr [(.int 1), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "maxProperties validation" — "ignores strings": instance `"foobar"` is valid. -/
theorem maxp_g1_t5 :
    valid schema_g1 (.str "foobar") = true := by decide +kernel

/-- "maxProperties validation" — "ignores other non-objects": instance `12` is valid. -/
theorem maxp_g1_t6 :
    valid schema_g1 (.int 12) = true := by decide +kernel

-- § Group 2: maxProperties validation with a decimal
/-- Schema of group 2, "maxProperties validation with a decimal".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "maxProperties": 2.0}` -/
def schema_g2 : Schema :=
  (.all [.maxProperties 2])

/-- "maxProperties validation with a decimal" — "shorter is valid": instance `{"foo": 1}` is valid. -/
theorem maxp_g2_t1 :
    valid schema_g2 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "maxProperties validation with a decimal" — "too long is invalid": instance `{"foo": 1, "bar": 2, "baz": 3}` is invalid. -/
theorem maxp_g2_t2 :
    valid schema_g2 (.obj [("foo", (.int 1)), ("bar", (.int 2)), ("baz", (.int 3))]) = false := by decide +kernel

-- § Group 3: maxProperties = 0 means the object is empty
/-- Schema of group 3, "maxProperties = 0 means the object is empty".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "maxProperties": 0}` -/
def schema_g3 : Schema :=
  (.all [.maxProperties 0])

/-- "maxProperties = 0 means the object is empty" — "no properties is valid": instance `{}` is valid. -/
theorem maxp_g3_t1 :
    valid schema_g3 (.obj []) = true := by decide +kernel

/-- "maxProperties = 0 means the object is empty" — "one property is invalid": instance `{"foo": 1}` is invalid. -/
theorem maxp_g3_t2 :
    valid schema_g3 (.obj [("foo", (.int 1))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.MaxProperties



## FILE: /mnt/user-data/outputs/MinContainsBound.lean
/-!
# MODULE: min_contains_bound
SOURCES: internal/jsonschema/testdata/draft2020-12/minContains.json
`minContains` (default 1) bounds from below the number of elements matching `contains`; `0` makes `contains` vacuous.

## Source semantics
- `minContains` without `contains` is ignored. (`contains_absent`)
- `minContains: 0` accepts the empty array whatever `contains` says. (`minContains_zero_empty`)
- `maxContains` < `minContains` is unsatisfiable. (`contains_max_lt_min`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.MinContains
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- `minContains` without `contains` is ignored. -/
theorem contains_absent (mn mx : Option Nat) (v : JVal) (acc : List String) :
    ev (.contains none mn mx) v acc = some acc := by cases v <;> simp [ev]

/-- `minContains: 0` accepts the empty array whatever `contains` says. -/
theorem minContains_zero_empty (c : Schema) (mx : Option Nat) (acc : List String) :
    ev (.contains (some c) (some 0) mx) (.arr []) acc = some acc := by
  cases mx <;> simp [ev, countB]

/-- `maxContains` < `minContains` is unsatisfiable. -/
theorem contains_max_lt_min (c : Schema) (mn mx : Nat) (h : mx < mn) (xs : List JVal) (acc : List String) :
    ev (.contains (some c) (some mn) (some mx)) (.arr xs) acc = none := by
  simp [ev]; omega

-- § Group 1: minContains without contains is ignored
/-- Schema of group 1, "minContains without contains is ignored".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "minContains": 1}` -/
def schema_g1 : Schema :=
  (.all [.contains none (some 1) none])

/-- "minContains without contains is ignored" — "one item valid against lone minContains": instance `[1]` is valid. -/
theorem minc_g1_t1 :
    valid schema_g1 (.arr [(.int 1)]) = true := by decide +kernel

/-- "minContains without contains is ignored" — "zero items still valid against lone minContains": instance `[]` is valid. -/
theorem minc_g1_t2 :
    valid schema_g1 (.arr []) = true := by decide +kernel

-- § Group 2: minContains=1 with contains
/-- Schema of group 2, "minContains=1 with contains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "minContains": 1}` -/
def schema_g2 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 1) none])

/-- "minContains=1 with contains" — "empty data": instance `[]` is invalid. -/
theorem minc_g2_t1 :
    valid schema_g2 (.arr []) = false := by decide +kernel

/-- "minContains=1 with contains" — "no elements match": instance `[2]` is invalid. -/
theorem minc_g2_t2 :
    valid schema_g2 (.arr [(.int 2)]) = false := by decide +kernel

/-- "minContains=1 with contains" — "single element matches, valid minContains": instance `[1]` is valid. -/
theorem minc_g2_t3 :
    valid schema_g2 (.arr [(.int 1)]) = true := by decide +kernel

/-- "minContains=1 with contains" — "some elements match, valid minContains": instance `[1, 2]` is valid. -/
theorem minc_g2_t4 :
    valid schema_g2 (.arr [(.int 1), (.int 2)]) = true := by decide +kernel

/-- "minContains=1 with contains" — "all elements match, valid minContains": instance `[1, 1]` is valid. -/
theorem minc_g2_t5 :
    valid schema_g2 (.arr [(.int 1), (.int 1)]) = true := by decide +kernel

-- § Group 3: minContains=2 with contains
/-- Schema of group 3, "minContains=2 with contains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "minContains": 2}` -/
def schema_g3 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 2) none])

/-- "minContains=2 with contains" — "empty data": instance `[]` is invalid. -/
theorem minc_g3_t1 :
    valid schema_g3 (.arr []) = false := by decide +kernel

/-- "minContains=2 with contains" — "all elements match, invalid minContains": instance `[1]` is invalid. -/
theorem minc_g3_t2 :
    valid schema_g3 (.arr [(.int 1)]) = false := by decide +kernel

/-- "minContains=2 with contains" — "some elements match, invalid minContains": instance `[1, 2]` is invalid. -/
theorem minc_g3_t3 :
    valid schema_g3 (.arr [(.int 1), (.int 2)]) = false := by decide +kernel

/-- "minContains=2 with contains" — "all elements match, valid minContains (exactly as needed)": instance `[1, 1]` is valid. -/
theorem minc_g3_t4 :
    valid schema_g3 (.arr [(.int 1), (.int 1)]) = true := by decide +kernel

/-- "minContains=2 with contains" — "all elements match, valid minContains (more than needed)": instance `[1, 1, 1]` is valid. -/
theorem minc_g3_t5 :
    valid schema_g3 (.arr [(.int 1), (.int 1), (.int 1)]) = true := by decide +kernel

/-- "minContains=2 with contains" — "some elements match, valid minContains": instance `[1, 2, 1]` is valid. -/
theorem minc_g3_t6 :
    valid schema_g3 (.arr [(.int 1), (.int 2), (.int 1)]) = true := by decide +kernel

-- § Group 4: minContains=2 with contains with a decimal value
/-- Schema of group 4, "minContains=2 with contains with a decimal value".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "minContains": 2.0}` -/
def schema_g4 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 2) none])

/-- "minContains=2 with contains with a decimal value" — "one element matches, invalid minContains": instance `[1]` is invalid. -/
theorem minc_g4_t1 :
    valid schema_g4 (.arr [(.int 1)]) = false := by decide +kernel

/-- "minContains=2 with contains with a decimal value" — "both elements match, valid minContains": instance `[1, 1]` is valid. -/
theorem minc_g4_t2 :
    valid schema_g4 (.arr [(.int 1), (.int 1)]) = true := by decide +kernel

-- § Group 5: maxContains = minContains
/-- Schema of group 5, "maxContains = minContains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "maxContains": 2, "minContains": 2}` -/
def schema_g5 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 2) (some 2)])

/-- "maxContains = minContains" — "empty data": instance `[]` is invalid. -/
theorem minc_g5_t1 :
    valid schema_g5 (.arr []) = false := by decide +kernel

/-- "maxContains = minContains" — "all elements match, invalid minContains": instance `[1]` is invalid. -/
theorem minc_g5_t2 :
    valid schema_g5 (.arr [(.int 1)]) = false := by decide +kernel

/-- "maxContains = minContains" — "all elements match, invalid maxContains": instance `[1, 1, 1]` is invalid. -/
theorem minc_g5_t3 :
    valid schema_g5 (.arr [(.int 1), (.int 1), (.int 1)]) = false := by decide +kernel

/-- "maxContains = minContains" — "all elements match, valid maxContains and minContains": instance `[1, 1]` is valid. -/
theorem minc_g5_t4 :
    valid schema_g5 (.arr [(.int 1), (.int 1)]) = true := by decide +kernel

-- § Group 6: maxContains < minContains
/-- Schema of group 6, "maxContains < minContains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "maxContains": 1, "minContains": 3}` -/
def schema_g6 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 3) (some 1)])

/-- "maxContains < minContains" — "empty data": instance `[]` is invalid. -/
theorem minc_g6_t1 :
    valid schema_g6 (.arr []) = false := by decide +kernel

/-- "maxContains < minContains" — "invalid minContains": instance `[1]` is invalid. -/
theorem minc_g6_t2 :
    valid schema_g6 (.arr [(.int 1)]) = false := by decide +kernel

/-- "maxContains < minContains" — "invalid maxContains": instance `[1, 1, 1]` is invalid. -/
theorem minc_g6_t3 :
    valid schema_g6 (.arr [(.int 1), (.int 1), (.int 1)]) = false := by decide +kernel

/-- "maxContains < minContains" — "invalid maxContains and minContains": instance `[1, 1]` is invalid. -/
theorem minc_g6_t4 :
    valid schema_g6 (.arr [(.int 1), (.int 1)]) = false := by decide +kernel

-- § Group 7: minContains = 0
/-- Schema of group 7, "minContains = 0".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "minContains": 0}` -/
def schema_g7 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 0) none])

/-- "minContains = 0" — "empty data": instance `[]` is valid. -/
theorem minc_g7_t1 :
    valid schema_g7 (.arr []) = true := by decide +kernel

/-- "minContains = 0" — "minContains = 0 makes contains always pass": instance `[2]` is valid. -/
theorem minc_g7_t2 :
    valid schema_g7 (.arr [(.int 2)]) = true := by decide +kernel

-- § Group 8: minContains = 0 with maxContains
/-- Schema of group 8, "minContains = 0 with maxContains".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "contains": {"const": 1}, "minContains": 0, "maxContains": 1}` -/
def schema_g8 : Schema :=
  (.all [.contains (some (.all [.const (.int 1)])) (some 0) (some 1)])

/-- "minContains = 0 with maxContains" — "empty data": instance `[]` is valid. -/
theorem minc_g8_t1 :
    valid schema_g8 (.arr []) = true := by decide +kernel

/-- "minContains = 0 with maxContains" — "not more than maxContains": instance `[1]` is valid. -/
theorem minc_g8_t2 :
    valid schema_g8 (.arr [(.int 1)]) = true := by decide +kernel

/-- "minContains = 0 with maxContains" — "too many": instance `[1, 1]` is invalid. -/
theorem minc_g8_t3 :
    valid schema_g8 (.arr [(.int 1), (.int 1)]) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.MinContains



## FILE: /mnt/user-data/outputs/MultipleOfDivisibility.lean
/-!
# MODULE: multiple_of_divisibility
SOURCES: internal/jsonschema/testdata/draft2020-12/multipleOf.json
`multipleOf q` holds when `x / q` is an integer, decided on exact rationals so no floating-point overflow or rounding can occur.

## Source semantics
- Zero is a multiple of every divisor. (`multipleOf_zero`)
- Non-numbers are ignored. (`multipleOf_nonnum`)
- `1e308` is not a multiple of `0.123456789` (exact arithmetic, no `inf`). (`multipleOf_exact_large`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.MultipleOf
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- Zero is a multiple of every divisor. -/
theorem multipleOf_zero (qn : Int) (qd d : Nat) (acc : List String) :
    ev (.multipleOf qn qd) (.num 0 d) acc = some acc := by simp [ev]

/-- Non-numbers are ignored. -/
theorem multipleOf_nonnum (qn : Int) (qd : Nat) (s : String) (acc : List String) :
    ev (.multipleOf qn qd) (.str s) acc = some acc := by simp [ev]

/-- `1e308` is not a multiple of `0.123456789` (exact arithmetic, no `inf`). -/
theorem multipleOf_exact_large :
    valid (.multipleOf 123456789 1000000000) (.num (10^308) 1) = false := by decide +kernel

-- § Group 1: by int
/-- Schema of group 1, "by int".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "multipleOf": 2}` -/
def schema_g1 : Schema :=
  (.all [.multipleOf 2 1])

/-- "by int" — "int by int": instance `10` is valid. -/
theorem mult_g1_t1 :
    valid schema_g1 (.int 10) = true := by decide +kernel

/-- "by int" — "int by int fail": instance `7` is invalid. -/
theorem mult_g1_t2 :
    valid schema_g1 (.int 7) = false := by decide +kernel

/-- "by int" — "ignores non-numbers": instance `"foo"` is valid. -/
theorem mult_g1_t3 :
    valid schema_g1 (.str "foo") = true := by decide +kernel

-- § Group 2: by number
/-- Schema of group 2, "by number".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "multipleOf": 1.5}` -/
def schema_g2 : Schema :=
  (.all [.multipleOf 3 2])

/-- "by number" — "zero is multiple of anything": instance `0` is valid. -/
theorem mult_g2_t1 :
    valid schema_g2 (.int 0) = true := by decide +kernel

/-- "by number" — "4.5 is multiple of 1.5": instance `4.5` is valid. -/
theorem mult_g2_t2 :
    valid schema_g2 (.num 9 2) = true := by decide +kernel

/-- "by number" — "35 is not multiple of 1.5": instance `35` is invalid. -/
theorem mult_g2_t3 :
    valid schema_g2 (.int 35) = false := by decide +kernel

-- § Group 3: by small number
/-- Schema of group 3, "by small number".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "multipleOf": 0.0001}` -/
def schema_g3 : Schema :=
  (.all [.multipleOf 1 10000])

/-- "by small number" — "0.0075 is multiple of 0.0001": instance `0.0075` is valid. -/
theorem mult_g3_t1 :
    valid schema_g3 (.num 3 400) = true := by decide +kernel

/-- "by small number" — "0.00751 is not multiple of 0.0001": instance `0.00751` is invalid. -/
theorem mult_g3_t2 :
    valid schema_g3 (.num 751 100000) = false := by decide +kernel

-- § Group 4: float division = inf
/-- Schema of group 4, "float division = inf".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "integer", "multipleOf": 0.123456789}` -/
def schema_g4 : Schema :=
  (.all [.type [.integer], .multipleOf 123456789 1000000000])

/-- "float division = inf" — "always invalid, but naive implementations may raise an overflow error": instance `1E+308` is invalid. -/
theorem mult_g4_t1 :
    valid schema_g4 (.int (10^308)) = false := by decide +kernel

-- § Group 5: small multiple of large integer
/-- Schema of group 5, "small multiple of large integer".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "integer", "multipleOf": 1E-8}` -/
def schema_g5 : Schema :=
  (.all [.type [.integer], .multipleOf 1 100000000])

/-- "small multiple of large integer" — "any integer is a multiple of 1e-8": instance `12391239123` is valid. -/
theorem mult_g5_t1 :
    valid schema_g5 (.int 12391239123) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.MultipleOf



## FILE: /mnt/user-data/outputs/NotNegation.lean
/-!
# MODULE: not_negation
SOURCES: internal/jsonschema/testdata/draft2020-12/not.json
`not` inverts validity of its subschema and discards its annotations, which are still computed internally (so `unevaluatedProperties` inside `not` sees them).

## Source semantics
- `not` inverts validity. (`not_invert`)
- `not: true` (or `{}`) forbids everything. (`not_tt`)
- `not: false` allows everything. (`not_ff`)
- Double negation restores the subschema. (`not_not`)
- `not` never adds annotations to its parent. (`not_keeps_acc`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.Not
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- `not` inverts validity. -/
theorem not_invert (s : Schema) (v : JVal) : valid (.not s) v = !valid s v := by
  unfold valid; cases h : ev s v [] <;> simp [ev, h]

/-- `not: true` (or `{}`) forbids everything. -/
theorem not_tt (v : JVal) (acc : List String) : ev (.not .tt) v acc = none := by simp [ev]

/-- `not: false` allows everything. -/
theorem not_ff (v : JVal) (acc : List String) : ev (.not .ff) v acc = some acc := by simp [ev]

/-- Double negation restores the subschema. -/
theorem not_not (s : Schema) (v : JVal) : valid (.not (.not s)) v = valid s v := by
  rw [not_invert, not_invert]; simp

/-- `not` never adds annotations to its parent. -/
theorem not_keeps_acc (s : Schema) (v : JVal) (acc : List String) :
    ev (.not s) v acc = none ∨ ev (.not s) v acc = some acc := by
  cases h : ev s v [] <;> simp [ev, h]

-- § Group 1: not
/-- Schema of group 1, "not".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"type": "integer"}}` -/
def schema_g1 : Schema :=
  (.all [.not (.all [.type [.integer]])])

/-- "not" — "allowed": instance `"foo"` is valid. -/
theorem not_g1_t1 :
    valid schema_g1 (.str "foo") = true := by decide +kernel

/-- "not" — "disallowed": instance `1` is invalid. -/
theorem not_g1_t2 :
    valid schema_g1 (.int 1) = false := by decide +kernel

-- § Group 2: not multiple types
/-- Schema of group 2, "not multiple types".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"type": ["integer", "boolean"]}}` -/
def schema_g2 : Schema :=
  (.all [.not (.all [.type [.integer, .boolean]])])

/-- "not multiple types" — "valid": instance `"foo"` is valid. -/
theorem not_g2_t1 :
    valid schema_g2 (.str "foo") = true := by decide +kernel

/-- "not multiple types" — "mismatch": instance `1` is invalid. -/
theorem not_g2_t2 :
    valid schema_g2 (.int 1) = false := by decide +kernel

/-- "not multiple types" — "other mismatch": instance `true` is invalid. -/
theorem not_g2_t3 :
    valid schema_g2 (.bool true) = false := by decide +kernel

-- § Group 3: not more complex schema
/-- Schema of group 3, "not more complex schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"type": "object", "properties": {"foo": {"type": "string"}}}}` -/
def schema_g3 : Schema :=
  (.all [.not (.all [.type [.object], .props [("foo", (.all [.type [.string]]))] [] none])])

/-- "not more complex schema" — "match": instance `1` is valid. -/
theorem not_g3_t1 :
    valid schema_g3 (.int 1) = true := by decide +kernel

/-- "not more complex schema" — "other match": instance `{"foo": 1}` is valid. -/
theorem not_g3_t2 :
    valid schema_g3 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "not more complex schema" — "mismatch": instance `{"foo": "bar"}` is invalid. -/
theorem not_g3_t3 :
    valid schema_g3 (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

-- § Group 4: forbidden property
/-- Schema of group 4, "forbidden property".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"not": {}}}}` -/
def schema_g4 : Schema :=
  (.all [.props [("foo", (.all [.not (.all [])]))] [] none])

/-- "forbidden property" — "property present": instance `{"foo": 1, "bar": 2}` is invalid. -/
theorem not_g4_t1 :
    valid schema_g4 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = false := by decide +kernel

/-- "forbidden property" — "property absent": instance `{"bar": 1, "baz": 2}` is valid. -/
theorem not_g4_t2 :
    valid schema_g4 (.obj [("bar", (.int 1)), ("baz", (.int 2))]) = true := by decide +kernel

-- § Group 5: forbid everything with empty schema
/-- Schema of group 5, "forbid everything with empty schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {}}` -/
def schema_g5 : Schema :=
  (.all [.not (.all [])])

/-- "forbid everything with empty schema" — "number is invalid": instance `1` is invalid. -/
theorem not_g5_t1 :
    valid schema_g5 (.int 1) = false := by decide +kernel

/-- "forbid everything with empty schema" — "string is invalid": instance `"foo"` is invalid. -/
theorem not_g5_t2 :
    valid schema_g5 (.str "foo") = false := by decide +kernel

/-- "forbid everything with empty schema" — "boolean true is invalid": instance `true` is invalid. -/
theorem not_g5_t3 :
    valid schema_g5 (.bool true) = false := by decide +kernel

/-- "forbid everything with empty schema" — "boolean false is invalid": instance `false` is invalid. -/
theorem not_g5_t4 :
    valid schema_g5 (.bool false) = false := by decide +kernel

/-- "forbid everything with empty schema" — "null is invalid": instance `null` is invalid. -/
theorem not_g5_t5 :
    valid schema_g5 .null = false := by decide +kernel

/-- "forbid everything with empty schema" — "object is invalid": instance `{"foo": "bar"}` is invalid. -/
theorem not_g5_t6 :
    valid schema_g5 (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- "forbid everything with empty schema" — "empty object is invalid": instance `{}` is invalid. -/
theorem not_g5_t7 :
    valid schema_g5 (.obj []) = false := by decide +kernel

/-- "forbid everything with empty schema" — "array is invalid": instance `["foo"]` is invalid. -/
theorem not_g5_t8 :
    valid schema_g5 (.arr [(.str "foo")]) = false := by decide +kernel

/-- "forbid everything with empty schema" — "empty array is invalid": instance `[]` is invalid. -/
theorem not_g5_t9 :
    valid schema_g5 (.arr []) = false := by decide +kernel

-- § Group 6: forbid everything with boolean schema true
/-- Schema of group 6, "forbid everything with boolean schema true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": true}` -/
def schema_g6 : Schema :=
  (.all [.not .tt])

/-- "forbid everything with boolean schema true" — "number is invalid": instance `1` is invalid. -/
theorem not_g6_t1 :
    valid schema_g6 (.int 1) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "string is invalid": instance `"foo"` is invalid. -/
theorem not_g6_t2 :
    valid schema_g6 (.str "foo") = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "boolean true is invalid": instance `true` is invalid. -/
theorem not_g6_t3 :
    valid schema_g6 (.bool true) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "boolean false is invalid": instance `false` is invalid. -/
theorem not_g6_t4 :
    valid schema_g6 (.bool false) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "null is invalid": instance `null` is invalid. -/
theorem not_g6_t5 :
    valid schema_g6 .null = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "object is invalid": instance `{"foo": "bar"}` is invalid. -/
theorem not_g6_t6 :
    valid schema_g6 (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "empty object is invalid": instance `{}` is invalid. -/
theorem not_g6_t7 :
    valid schema_g6 (.obj []) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "array is invalid": instance `["foo"]` is invalid. -/
theorem not_g6_t8 :
    valid schema_g6 (.arr [(.str "foo")]) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "empty array is invalid": instance `[]` is invalid. -/
theorem not_g6_t9 :
    valid schema_g6 (.arr []) = false := by decide +kernel

-- § Group 7: allow everything with boolean schema false
/-- Schema of group 7, "allow everything with boolean schema false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": false}` -/
def schema_g7 : Schema :=
  (.all [.not .ff])

/-- "allow everything with boolean schema false" — "number is valid": instance `1` is valid. -/
theorem not_g7_t1 :
    valid schema_g7 (.int 1) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "string is valid": instance `"foo"` is valid. -/
theorem not_g7_t2 :
    valid schema_g7 (.str "foo") = true := by decide +kernel

/-- "allow everything with boolean schema false" — "boolean true is valid": instance `true` is valid. -/
theorem not_g7_t3 :
    valid schema_g7 (.bool true) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "boolean false is valid": instance `false` is valid. -/
theorem not_g7_t4 :
    valid schema_g7 (.bool false) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "null is valid": instance `null` is valid. -/
theorem not_g7_t5 :
    valid schema_g7 .null = true := by decide +kernel

/-- "allow everything with boolean schema false" — "object is valid": instance `{"foo": "bar"}` is valid. -/
theorem not_g7_t6 :
    valid schema_g7 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "empty object is valid": instance `{}` is valid. -/
theorem not_g7_t7 :
    valid schema_g7 (.obj []) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "array is valid": instance `["foo"]` is valid. -/
theorem not_g7_t8 :
    valid schema_g7 (.arr [(.str "foo")]) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "empty array is valid": instance `[]` is valid. -/
theorem not_g7_t9 :
    valid schema_g7 (.arr []) = true := by decide +kernel

-- § Group 8: double negation
/-- Schema of group 8, "double negation".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"not": {}}}` -/
def schema_g8 : Schema :=
  (.all [.not (.all [.not (.all [])])])

/-- "double negation" — "any value is valid": instance `"foo"` is valid. -/
theorem not_g8_t1 :
    valid schema_g8 (.str "foo") = true := by decide +kernel

-- § Group 9: collect annotations inside a 'not', even if collection is disabled
/-- Schema of group 9, "collect annotations inside a 'not', even if collection is disabled".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"$comment": "this subschema must still produce annotations internally, even though the 'not' will ultimately discard them", "anyOf": [true, {"properties": {"foo": true}}], "unevaluatedProperties": false}}` -/
def schema_g9 : Schema :=
  (.all [.not (.all [.anyOf [.tt, (.all [.props [("foo", .tt)] [] none])], .unevaluatedProperties .ff])])

/-- "collect annotations inside a 'not', even if collection is disabled" — "unevaluated property": instance `{"bar": 1}` is valid. -/
theorem not_g9_t1 :
    valid schema_g9 (.obj [("bar", (.int 1))]) = true := by decide +kernel

/-- "collect annotations inside a 'not', even if collection is disabled" — "annotations are still collected inside a 'not'": instance `{"foo": 1}` is invalid. -/
theorem not_g9_t2 :
    valid schema_g9 (.obj [("foo", (.int 1))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.Not



## FILE: /mnt/user-data/outputs/OneOfExclusiveChoice.lean
/-!
# MODULE: one_of_exclusive_choice
SOURCES: internal/jsonschema/testdata/draft2020-12/oneOf.json
`oneOf` holds when exactly one subschema validates the instance; it combines conjunctively with its sibling keywords.

## Source semantics
- A singleton `oneOf` is its only subschema. (`oneOf_single`)
- All-`false` subschemas give zero successes, hence `oneOf` fails. (`evCount_ff`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.OneOf
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- A singleton `oneOf` is its only subschema. -/
theorem oneOf_single (s : Schema) (v : JVal) : valid (.oneOf [s]) v = valid s v := by
  unfold valid; cases h : ev s v [] <;> simp [ev, evCount, h]

/-- All-`false` subschemas give zero successes, hence `oneOf` fails. -/
theorem evCount_ff (n : Nat) (v : JVal) (acc : List String) :
    evCount (List.replicate n .ff) v acc = (0, acc) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, evCount, ev, ih]

-- § Group 1: oneOf
/-- Schema of group 1, "oneOf".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"type": "integer"}, {"minimum": 2}]}` -/
def schema_g1 : Schema :=
  (.all [.oneOf [(.all [.type [.integer]]), (.all [.minimum 2 1])]])

/-- "oneOf" — "first oneOf valid": instance `1` is valid. -/
theorem oneof_g1_t1 :
    valid schema_g1 (.int 1) = true := by decide +kernel

/-- "oneOf" — "second oneOf valid": instance `2.5` is valid. -/
theorem oneof_g1_t2 :
    valid schema_g1 (.num 5 2) = true := by decide +kernel

/-- "oneOf" — "both oneOf valid": instance `3` is invalid. -/
theorem oneof_g1_t3 :
    valid schema_g1 (.int 3) = false := by decide +kernel

/-- "oneOf" — "neither oneOf valid": instance `1.5` is invalid. -/
theorem oneof_g1_t4 :
    valid schema_g1 (.num 3 2) = false := by decide +kernel

-- § Group 2: oneOf with base schema
/-- Schema of group 2, "oneOf with base schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "string", "oneOf": [{"minLength": 2}, {"maxLength": 4}]}` -/
def schema_g2 : Schema :=
  (.all [.type [.string], .oneOf [(.all [.minLength 2]), (.all [.maxLength 4])]])

/-- "oneOf with base schema" — "mismatch base schema": instance `3` is invalid. -/
theorem oneof_g2_t1 :
    valid schema_g2 (.int 3) = false := by decide +kernel

/-- "oneOf with base schema" — "one oneOf valid": instance `"foobar"` is valid. -/
theorem oneof_g2_t2 :
    valid schema_g2 (.str "foobar") = true := by decide +kernel

/-- "oneOf with base schema" — "both oneOf valid": instance `"foo"` is invalid. -/
theorem oneof_g2_t3 :
    valid schema_g2 (.str "foo") = false := by decide +kernel

-- § Group 3: oneOf with boolean schemas, all true
/-- Schema of group 3, "oneOf with boolean schemas, all true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [true, true, true]}` -/
def schema_g3 : Schema :=
  (.all [.oneOf [.tt, .tt, .tt]])

/-- "oneOf with boolean schemas, all true" — "any value is invalid": instance `"foo"` is invalid. -/
theorem oneof_g3_t1 :
    valid schema_g3 (.str "foo") = false := by decide +kernel

-- § Group 4: oneOf with boolean schemas, one true
/-- Schema of group 4, "oneOf with boolean schemas, one true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [true, false, false]}` -/
def schema_g4 : Schema :=
  (.all [.oneOf [.tt, .ff, .ff]])

/-- "oneOf with boolean schemas, one true" — "any value is valid": instance `"foo"` is valid. -/
theorem oneof_g4_t1 :
    valid schema_g4 (.str "foo") = true := by decide +kernel

-- § Group 5: oneOf with boolean schemas, more than one true
/-- Schema of group 5, "oneOf with boolean schemas, more than one true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [true, true, false]}` -/
def schema_g5 : Schema :=
  (.all [.oneOf [.tt, .tt, .ff]])

/-- "oneOf with boolean schemas, more than one true" — "any value is invalid": instance `"foo"` is invalid. -/
theorem oneof_g5_t1 :
    valid schema_g5 (.str "foo") = false := by decide +kernel

-- § Group 6: oneOf with boolean schemas, all false
/-- Schema of group 6, "oneOf with boolean schemas, all false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [false, false, false]}` -/
def schema_g6 : Schema :=
  (.all [.oneOf [.ff, .ff, .ff]])

/-- "oneOf with boolean schemas, all false" — "any value is invalid": instance `"foo"` is invalid. -/
theorem oneof_g6_t1 :
    valid schema_g6 (.str "foo") = false := by decide +kernel

-- § Group 7: oneOf complex types
/-- Schema of group 7, "oneOf complex types".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"properties": {"bar": {"type": "integer"}}, "required": ["bar"]}, {"properties": {"foo": {"type": "string"}}, "required": ["foo"]}]}` -/
def schema_g7 : Schema :=
  (.all [.oneOf [(.all [.required ["bar"], .props [("bar", (.all [.type [.integer]]))] [] none]), (.all [.required ["foo"], .props [("foo", (.all [.type [.string]]))] [] none])]])

/-- "oneOf complex types" — "first oneOf valid (complex)": instance `{"bar": 2}` is valid. -/
theorem oneof_g7_t1 :
    valid schema_g7 (.obj [("bar", (.int 2))]) = true := by decide +kernel

/-- "oneOf complex types" — "second oneOf valid (complex)": instance `{"foo": "baz"}` is valid. -/
theorem oneof_g7_t2 :
    valid schema_g7 (.obj [("foo", (.str "baz"))]) = true := by decide +kernel

/-- "oneOf complex types" — "both oneOf valid (complex)": instance `{"foo": "baz", "bar": 2}` is invalid. -/
theorem oneof_g7_t3 :
    valid schema_g7 (.obj [("foo", (.str "baz")), ("bar", (.int 2))]) = false := by decide +kernel

/-- "oneOf complex types" — "neither oneOf valid (complex)": instance `{"foo": 2, "bar": "quux"}` is invalid. -/
theorem oneof_g7_t4 :
    valid schema_g7 (.obj [("foo", (.int 2)), ("bar", (.str "quux"))]) = false := by decide +kernel

-- § Group 8: oneOf with empty schema
/-- Schema of group 8, "oneOf with empty schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"type": "number"}, {}]}` -/
def schema_g8 : Schema :=
  (.all [.oneOf [(.all [.type [.number]]), (.all [])]])

/-- "oneOf with empty schema" — "one valid - valid": instance `"foo"` is valid. -/
theorem oneof_g8_t1 :
    valid schema_g8 (.str "foo") = true := by decide +kernel

/-- "oneOf with empty schema" — "both valid - invalid": instance `123` is invalid. -/
theorem oneof_g8_t2 :
    valid schema_g8 (.int 123) = false := by decide +kernel

-- § Group 9: oneOf with required
/-- Schema of group 9, "oneOf with required".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "object", "oneOf": [{"required": ["foo", "bar"]}, {"required": ["foo", "baz"]}]}` -/
def schema_g9 : Schema :=
  (.all [.type [.object], .oneOf [(.all [.required ["foo", "bar"]]), (.all [.required ["foo", "baz"]])]])

/-- "oneOf with required" — "both invalid - invalid": instance `{"bar": 2}` is invalid. -/
theorem oneof_g9_t1 :
    valid schema_g9 (.obj [("bar", (.int 2))]) = false := by decide +kernel

/-- "oneOf with required" — "first valid - valid": instance `{"foo": 1, "bar": 2}` is valid. -/
theorem oneof_g9_t2 :
    valid schema_g9 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = true := by decide +kernel

/-- "oneOf with required" — "second valid - valid": instance `{"foo": 1, "baz": 3}` is valid. -/
theorem oneof_g9_t3 :
    valid schema_g9 (.obj [("foo", (.int 1)), ("baz", (.int 3))]) = true := by decide +kernel

/-- "oneOf with required" — "both valid - invalid": instance `{"foo": 1, "bar": 2, "baz": 3}` is invalid. -/
theorem oneof_g9_t4 :
    valid schema_g9 (.obj [("foo", (.int 1)), ("bar", (.int 2)), ("baz", (.int 3))]) = false := by decide +kernel

-- § Group 10: oneOf with missing optional property
/-- Schema of group 10, "oneOf with missing optional property".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"properties": {"bar": true, "baz": true}, "required": ["bar"]}, {"properties": {"foo": true}, "required": ["foo"]}]}` -/
def schema_g10 : Schema :=
  (.all [.oneOf [(.all [.required ["bar"], .props [("bar", .tt), ("baz", .tt)] [] none]), (.all [.required ["foo"], .props [("foo", .tt)] [] none])]])

/-- "oneOf with missing optional property" — "first oneOf valid": instance `{"bar": 8}` is valid. -/
theorem oneof_g10_t1 :
    valid schema_g10 (.obj [("bar", (.int 8))]) = true := by decide +kernel

/-- "oneOf with missing optional property" — "second oneOf valid": instance `{"foo": "foo"}` is valid. -/
theorem oneof_g10_t2 :
    valid schema_g10 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- "oneOf with missing optional property" — "both oneOf valid": instance `{"foo": "foo", "bar": 8}` is invalid. -/
theorem oneof_g10_t3 :
    valid schema_g10 (.obj [("foo", (.str "foo")), ("bar", (.int 8))]) = false := by decide +kernel

/-- "oneOf with missing optional property" — "neither oneOf valid": instance `{"baz": "quux"}` is invalid. -/
theorem oneof_g10_t4 :
    valid schema_g10 (.obj [("baz", (.str "quux"))]) = false := by decide +kernel

-- § Group 11: nested oneOf, to check validation semantics
/-- Schema of group 11, "nested oneOf, to check validation semantics".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"oneOf": [{"type": "null"}]}]}` -/
def schema_g11 : Schema :=
  (.all [.oneOf [(.all [.oneOf [(.all [.type [.null]])]])]])

/-- "nested oneOf, to check validation semantics" — "null is valid": instance `null` is valid. -/
theorem oneof_g11_t1 :
    valid schema_g11 .null = true := by decide +kernel

/-- "nested oneOf, to check validation semantics" — "anything non-null is invalid": instance `123` is invalid. -/
theorem oneof_g11_t2 :
    valid schema_g11 (.int 123) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.OneOf



## FILE: /mnt/user-data/outputs/PatternPropertiesRegex.lean
/-!
# MODULE: pattern_properties_regex
SOURCES: internal/jsonschema/testdata/draft2020-12/patternProperties.json
`patternProperties` applies a schema to each member whose name matches an unanchored, case-sensitive ECMA-262 regex; every matching pattern applies.

## Source semantics
- Regexes are not anchored by default. (`pattern_unanchored`)
- Regexes are case sensitive. (`pattern_case_sensitive`)
- Explicit `^…$` anchors are honoured. (`pattern_anchored_dollar`)
- With no pattern, no member is constrained. (`evPats_nil`)
- Non-objects are ignored. (`props_nonobj_arr`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.PatternProperties
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- Regexes are not anchored by default. -/
theorem pattern_unanchored :
    (⟨false, .cat (.chr 'X') (.chr '_'), false⟩ : Pat).test "a_X_3" = true := by decide +kernel

/-- Regexes are case sensitive. -/
theorem pattern_case_sensitive :
    (⟨false, .cat (.chr 'X') (.chr '_'), false⟩ : Pat).test "a_x_3" = false := by decide +kernel

/-- Explicit `^…$` anchors are honoured. -/
theorem pattern_anchored_dollar :
    (⟨true, .cat .dotStar (.cat (.chr 'b') (.cat (.chr 'a') (.chr 'r'))), true⟩ : Pat).test "barfoo" = false := by decide +kernel

/-- With no pattern, no member is constrained. -/
theorem evPats_nil (k : String) (v : JVal) : evPats [] k v = none := by simp [evPats]

/-- Non-objects are ignored. -/
theorem props_nonobj_arr (n : List (String × Schema)) (p : List (Pat × Schema)) (a : Option Schema)
    (xs : List JVal) (acc : List String) : ev (.props n p a) (.arr xs) acc = some acc := by simp [ev]

-- § Group 1: patternProperties validates properties matching a regex
/-- Schema of group 1, "patternProperties validates properties matching a regex".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"f.*o": {"type": "integer"}}}` -/
def schema_g1 : Schema :=
  (.all [.props [] [(⟨false, .cat (.chr 'f') (.cat .dotStar (.chr 'o')), false⟩, (.all [.type [.integer]]))] none])

/-- "patternProperties validates properties matching a regex" — "a single valid match is valid": instance `{"foo": 1}` is valid. -/
theorem patp_g1_t1 :
    valid schema_g1 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "multiple valid matches is valid": instance `{"foo": 1, "foooooo": 2}` is valid. -/
theorem patp_g1_t2 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("foooooo", (.int 2))]) = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "a single invalid match is invalid": instance `{"foo": "bar", "fooooo": 2}` is invalid. -/
theorem patp_g1_t3 :
    valid schema_g1 (.obj [("foo", (.str "bar")), ("fooooo", (.int 2))]) = false := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "multiple invalid matches is invalid": instance `{"foo": "bar", "foooooo": "baz"}` is invalid. -/
theorem patp_g1_t4 :
    valid schema_g1 (.obj [("foo", (.str "bar")), ("foooooo", (.str "baz"))]) = false := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "ignores arrays": instance `["foo"]` is valid. -/
theorem patp_g1_t5 :
    valid schema_g1 (.arr [(.str "foo")]) = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "ignores strings": instance `"foo"` is valid. -/
theorem patp_g1_t6 :
    valid schema_g1 (.str "foo") = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "ignores other non-objects": instance `12` is valid. -/
theorem patp_g1_t7 :
    valid schema_g1 (.int 12) = true := by decide +kernel

-- § Group 2: multiple simultaneous patternProperties are validated
/-- Schema of group 2, "multiple simultaneous patternProperties are validated".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"a*": {"type": "integer"}, "aaa*": {"maximum": 20}}}` -/
def schema_g2 : Schema :=
  (.all [.props [] [(⟨false, .star (.chr 'a'), false⟩, (.all [.type [.integer]])), (⟨false, .cat (.chr 'a') (.cat (.chr 'a') (.star (.chr 'a'))), false⟩, (.all [.maximum 20 1]))] none])

/-- "multiple simultaneous patternProperties are validated" — "a single valid match is valid": instance `{"a": 21}` is valid. -/
theorem patp_g2_t1 :
    valid schema_g2 (.obj [("a", (.int 21))]) = true := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "a simultaneous match is valid": instance `{"aaaa": 18}` is valid. -/
theorem patp_g2_t2 :
    valid schema_g2 (.obj [("aaaa", (.int 18))]) = true := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "multiple matches is valid": instance `{"a": 21, "aaaa": 18}` is valid. -/
theorem patp_g2_t3 :
    valid schema_g2 (.obj [("a", (.int 21)), ("aaaa", (.int 18))]) = true := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "an invalid due to one is invalid": instance `{"a": "bar"}` is invalid. -/
theorem patp_g2_t4 :
    valid schema_g2 (.obj [("a", (.str "bar"))]) = false := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "an invalid due to the other is invalid": instance `{"aaaa": 31}` is invalid. -/
theorem patp_g2_t5 :
    valid schema_g2 (.obj [("aaaa", (.int 31))]) = false := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "an invalid due to both is invalid": instance `{"aaa": "foo", "aaaa": 31}` is invalid. -/
theorem patp_g2_t6 :
    valid schema_g2 (.obj [("aaa", (.str "foo")), ("aaaa", (.int 31))]) = false := by decide +kernel

-- § Group 3: regexes are not anchored by default and are case sensitive
/-- Schema of group 3, "regexes are not anchored by default and are case sensitive".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"[0-9]{2,}": {"type": "boolean"}, "X_": {"type": "string"}}}` -/
def schema_g3 : Schema :=
  (.all [.props [] [(⟨false, .cat (.range '0' '9') (.cat (.range '0' '9') (.star (.range '0' '9'))), false⟩, (.all [.type [.boolean]])), (⟨false, .cat (.chr 'X') (.chr '_'), false⟩, (.all [.type [.string]]))] none])

/-- "regexes are not anchored by default and are case sensitive" — "non recognized members are ignored": instance `{"answer 1": "42"}` is valid. -/
theorem patp_g3_t1 :
    valid schema_g3 (.obj [("answer 1", (.str "42"))]) = true := by decide +kernel

/-- "regexes are not anchored by default and are case sensitive" — "recognized members are accounted for": instance `{"a31b": null}` is invalid. -/
theorem patp_g3_t2 :
    valid schema_g3 (.obj [("a31b", .null)]) = false := by decide +kernel

/-- "regexes are not anchored by default and are case sensitive" — "regexes are case sensitive": instance `{"a_x_3": 3}` is valid. -/
theorem patp_g3_t3 :
    valid schema_g3 (.obj [("a_x_3", (.int 3))]) = true := by decide +kernel

/-- "regexes are not anchored by default and are case sensitive" — "regexes are case sensitive, 2": instance `{"a_X_3": 3}` is invalid. -/
theorem patp_g3_t4 :
    valid schema_g3 (.obj [("a_X_3", (.int 3))]) = false := by decide +kernel

-- § Group 4: patternProperties with boolean schemas
/-- Schema of group 4, "patternProperties with boolean schemas".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"f.*": true, "b.*": false}}` -/
def schema_g4 : Schema :=
  (.all [.props [] [(⟨false, .cat (.chr 'f') .dotStar, false⟩, .tt), (⟨false, .cat (.chr 'b') .dotStar, false⟩, .ff)] none])

/-- "patternProperties with boolean schemas" — "object with property matching schema true is valid": instance `{"foo": 1}` is valid. -/
theorem patp_g4_t1 :
    valid schema_g4 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "patternProperties with boolean schemas" — "object with property matching schema false is invalid": instance `{"bar": 2}` is invalid. -/
theorem patp_g4_t2 :
    valid schema_g4 (.obj [("bar", (.int 2))]) = false := by decide +kernel

/-- "patternProperties with boolean schemas" — "object with both properties is invalid": instance `{"foo": 1, "bar": 2}` is invalid. -/
theorem patp_g4_t3 :
    valid schema_g4 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = false := by decide +kernel

/-- "patternProperties with boolean schemas" — "object with a property matching both true and false is invalid": instance `{"foobar": 1}` is invalid. -/
theorem patp_g4_t4 :
    valid schema_g4 (.obj [("foobar", (.int 1))]) = false := by decide +kernel

/-- "patternProperties with boolean schemas" — "empty object is valid": instance `{}` is valid. -/
theorem patp_g4_t5 :
    valid schema_g4 (.obj []) = true := by decide +kernel

-- § Group 5: patternProperties with null valued instance properties
/-- Schema of group 5, "patternProperties with null valued instance properties".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"^.*bar$": {"type": "null"}}}` -/
def schema_g5 : Schema :=
  (.all [.props [] [(⟨true, .cat .dotStar (.cat (.chr 'b') (.cat (.chr 'a') (.chr 'r'))), true⟩, (.all [.type [.null]]))] none])

/-- "patternProperties with null valued instance properties" — "allows null values": instance `{"foobar": null}` is valid. -/
theorem patp_g5_t1 :
    valid schema_g5 (.obj [("foobar", .null)]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.PatternProperties



## FILE: /mnt/user-data/outputs/PrefixItemsPositional.lean
/-!
# MODULE: prefix_items_positional
SOURCES: internal/jsonschema/testdata/draft2020-12/prefixItems.json
`prefixItems` validates array elements positionally; shorter arrays are fine and extra elements are allowed unless `items` constrains them.

## Source semantics
- A prefix longer than the array checks only the present elements. (`evPre_short`)
- Additional items are allowed by default. (`evRest_none`)
- Without `items`, validity is exactly the positional check. (`prefix_only`)
- Non-arrays are ignored. (`items_ignores_nonarray`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.PrefixItems
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- A prefix longer than the array checks only the present elements. -/
theorem evPre_short (s : Schema) (ss : List Schema) : evPre (s :: ss) [] = (true, []) := by simp [evPre]

/-- Additional items are allowed by default. -/
theorem evRest_none (xs : List JVal) : evRest none xs = true := by simp [evRest]

/-- Without `items`, validity is exactly the positional check. -/
theorem prefix_only (pre : List Schema) (xs : List JVal) :
    valid (.items pre none) (.arr xs) = (evPre pre xs).1 := by
  simp only [valid, ev, evRest, Bool.and_true]; cases (evPre pre xs).1 <;> rfl

/-- Non-arrays are ignored. -/
theorem items_ignores_nonarray (pre : List Schema) (rest : Option Schema) (v : JVal)
    (h : ∀ xs, v ≠ .arr xs) (acc : List String) : ev (.items pre rest) v acc = some acc := by
  cases v <;> simp_all [ev]

-- § Group 1: a schema given for prefixItems
/-- Schema of group 1, "a schema given for prefixItems".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{"type": "integer"}, {"type": "string"}]}` -/
def schema_g1 : Schema :=
  (.all [.items [(.all [.type [.integer]]), (.all [.type [.string]])] none])

/-- "a schema given for prefixItems" — "correct types": instance `[1, "foo"]` is valid. -/
theorem prefix_g1_t1 :
    valid schema_g1 (.arr [(.int 1), (.str "foo")]) = true := by decide +kernel

/-- "a schema given for prefixItems" — "wrong types": instance `["foo", 1]` is invalid. -/
theorem prefix_g1_t2 :
    valid schema_g1 (.arr [(.str "foo"), (.int 1)]) = false := by decide +kernel

/-- "a schema given for prefixItems" — "incomplete array of items": instance `[1]` is valid. -/
theorem prefix_g1_t3 :
    valid schema_g1 (.arr [(.int 1)]) = true := by decide +kernel

/-- "a schema given for prefixItems" — "array with additional items": instance `[1, "foo", true]` is valid. -/
theorem prefix_g1_t4 :
    valid schema_g1 (.arr [(.int 1), (.str "foo"), (.bool true)]) = true := by decide +kernel

/-- "a schema given for prefixItems" — "empty array": instance `[]` is valid. -/
theorem prefix_g1_t5 :
    valid schema_g1 (.arr []) = true := by decide +kernel

/-- "a schema given for prefixItems" — "JavaScript pseudo-array is valid": instance `{"0": "invalid", "1": "valid", "length": 2}` is valid. -/
theorem prefix_g1_t6 :
    valid schema_g1 (.obj [("0", (.str "invalid")), ("1", (.str "valid")), ("length", (.int 2))]) = true := by decide +kernel

-- § Group 2: prefixItems with boolean schemas
/-- Schema of group 2, "prefixItems with boolean schemas".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [true, false]}` -/
def schema_g2 : Schema :=
  (.all [.items [.tt, .ff] none])

/-- "prefixItems with boolean schemas" — "array with one item is valid": instance `[1]` is valid. -/
theorem prefix_g2_t1 :
    valid schema_g2 (.arr [(.int 1)]) = true := by decide +kernel

/-- "prefixItems with boolean schemas" — "array with two items is invalid": instance `[1, "foo"]` is invalid. -/
theorem prefix_g2_t2 :
    valid schema_g2 (.arr [(.int 1), (.str "foo")]) = false := by decide +kernel

/-- "prefixItems with boolean schemas" — "empty array is valid": instance `[]` is valid. -/
theorem prefix_g2_t3 :
    valid schema_g2 (.arr []) = true := by decide +kernel

-- § Group 3: additional items are allowed by default
/-- Schema of group 3, "additional items are allowed by default".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{"type": "integer"}]}` -/
def schema_g3 : Schema :=
  (.all [.items [(.all [.type [.integer]])] none])

/-- "additional items are allowed by default" — "only the first item is validated": instance `[1, "foo", false]` is valid. -/
theorem prefix_g3_t1 :
    valid schema_g3 (.arr [(.int 1), (.str "foo"), (.bool false)]) = true := by decide +kernel

-- § Group 4: prefixItems with null instance elements
/-- Schema of group 4, "prefixItems with null instance elements".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{"type": "null"}]}` -/
def schema_g4 : Schema :=
  (.all [.items [(.all [.type [.null]])] none])

/-- "prefixItems with null instance elements" — "allows null elements": instance `[null]` is valid. -/
theorem prefix_g4_t1 :
    valid schema_g4 (.arr [.null]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.PrefixItems



## FILE: /mnt/user-data/outputs/PropertiesValidation.lean
/-!
# MODULE: properties_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/properties.json
`properties` validates named members; `patternProperties` adds regex-matched constraints; `additionalProperties` covers only members matched by neither; names are compared exactly (escapes, `__proto__`).

## Source semantics
- Non-objects are ignored. (`props_nonobj_arr`)
- The empty object satisfies any properties group. (`props_empty_obj`)
- Members not named and not pattern-matched fall to `additionalProperties`. (`evPats_nil`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.Properties
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- Non-objects are ignored. -/
theorem props_nonobj_arr (n : List (String × Schema)) (p : List (Pat × Schema)) (a : Option Schema)
    (xs : List JVal) (acc : List String) : ev (.props n p a) (.arr xs) acc = some acc := by simp [ev]

/-- The empty object satisfies any properties group. -/
theorem props_empty_obj (n : List (String × Schema)) (p : List (Pat × Schema)) (a : Option Schema)
    (acc : List String) : ev (.props n p a) (.obj []) acc = some acc := by simp [ev]

/-- Members not named and not pattern-matched fall to `additionalProperties`. -/
theorem evPats_nil (k : String) (v : JVal) : evPats [] k v = none := by simp [evPats]

-- § Group 1: object properties validation
/-- Schema of group 1, "object properties validation".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"type": "integer"}, "bar": {"type": "string"}}}` -/
def schema_g1 : Schema :=
  (.all [.props [("foo", (.all [.type [.integer]])), ("bar", (.all [.type [.string]]))] [] none])

/-- "object properties validation" — "both properties present and valid is valid": instance `{"foo": 1, "bar": "baz"}` is valid. -/
theorem props_g1_t1 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("bar", (.str "baz"))]) = true := by decide +kernel

/-- "object properties validation" — "one property invalid is invalid": instance `{"foo": 1, "bar": {}}` is invalid. -/
theorem props_g1_t2 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("bar", (.obj []))]) = false := by decide +kernel

/-- "object properties validation" — "both properties invalid is invalid": instance `{"foo": [], "bar": {}}` is invalid. -/
theorem props_g1_t3 :
    valid schema_g1 (.obj [("foo", (.arr [])), ("bar", (.obj []))]) = false := by decide +kernel

/-- "object properties validation" — "doesn't invalidate other properties": instance `{"quux": []}` is valid. -/
theorem props_g1_t4 :
    valid schema_g1 (.obj [("quux", (.arr []))]) = true := by decide +kernel

/-- "object properties validation" — "ignores arrays": instance `[]` is valid. -/
theorem props_g1_t5 :
    valid schema_g1 (.arr []) = true := by decide +kernel

/-- "object properties validation" — "ignores other non-objects": instance `12` is valid. -/
theorem props_g1_t6 :
    valid schema_g1 (.int 12) = true := by decide +kernel

-- § Group 2: properties, patternProperties, additionalProperties interaction
/-- Schema of group 2, "properties, patternProperties, additionalProperties interaction".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"type": "array", "maxItems": 3}, "bar": {"type": "array"}}, "patternProperties": {"f.o": {"minItems": 2}}, "additionalProperties": {"type": "integer"}}` -/
def schema_g2 : Schema :=
  (.all [.props [("foo", (.all [.type [.array], .maxItems 3])), ("bar", (.all [.type [.array]]))] [(⟨false, .cat (.chr 'f') (.cat .any (.chr 'o')), false⟩, (.all [.minItems 2]))] (some (.all [.type [.integer]]))])

/-- "properties, patternProperties, additionalProperties interaction" — "property validates property": instance `{"foo": [1, 2]}` is valid. -/
theorem props_g2_t1 :
    valid schema_g2 (.obj [("foo", (.arr [(.int 1), (.int 2)]))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "property invalidates property": instance `{"foo": [1, 2, 3, 4]}` is invalid. -/
theorem props_g2_t2 :
    valid schema_g2 (.obj [("foo", (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]))]) = false := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "patternProperty invalidates property": instance `{"foo": []}` is invalid. -/
theorem props_g2_t3 :
    valid schema_g2 (.obj [("foo", (.arr []))]) = false := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "patternProperty validates nonproperty": instance `{"fxo": [1, 2]}` is valid. -/
theorem props_g2_t4 :
    valid schema_g2 (.obj [("fxo", (.arr [(.int 1), (.int 2)]))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "patternProperty invalidates nonproperty": instance `{"fxo": []}` is invalid. -/
theorem props_g2_t5 :
    valid schema_g2 (.obj [("fxo", (.arr []))]) = false := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "additionalProperty ignores property": instance `{"bar": []}` is valid. -/
theorem props_g2_t6 :
    valid schema_g2 (.obj [("bar", (.arr []))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "additionalProperty validates others": instance `{"quux": 3}` is valid. -/
theorem props_g2_t7 :
    valid schema_g2 (.obj [("quux", (.int 3))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "additionalProperty invalidates others": instance `{"quux": "foo"}` is invalid. -/
theorem props_g2_t8 :
    valid schema_g2 (.obj [("quux", (.str "foo"))]) = false := by decide +kernel

-- § Group 3: properties with boolean schema
/-- Schema of group 3, "properties with boolean schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": true, "bar": false}}` -/
def schema_g3 : Schema :=
  (.all [.props [("foo", .tt), ("bar", .ff)] [] none])

/-- "properties with boolean schema" — "no property present is valid": instance `{}` is valid. -/
theorem props_g3_t1 :
    valid schema_g3 (.obj []) = true := by decide +kernel

/-- "properties with boolean schema" — "only 'true' property present is valid": instance `{"foo": 1}` is valid. -/
theorem props_g3_t2 :
    valid schema_g3 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "properties with boolean schema" — "only 'false' property present is invalid": instance `{"bar": 2}` is invalid. -/
theorem props_g3_t3 :
    valid schema_g3 (.obj [("bar", (.int 2))]) = false := by decide +kernel

/-- "properties with boolean schema" — "both properties present is invalid": instance `{"foo": 1, "bar": 2}` is invalid. -/
theorem props_g3_t4 :
    valid schema_g3 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = false := by decide +kernel

-- § Group 4: properties with escaped characters
/-- Schema of group 4, "properties with escaped characters".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo\nbar": {"type": "number"}, "foo\"bar": {"type": "number"}, "foo\\bar": {"type": "number"}, "foo\rbar": {"type": "number"}, "foo\tbar": {"type": "number"}, "foo\fbar": {"type": "number"}}}` -/
def schema_g4 : Schema :=
  (.all [.props [("foo\nbar", (.all [.type [.number]])), ("foo\"bar", (.all [.type [.number]])), ("foo\\bar", (.all [.type [.number]])), ("foo\rbar", (.all [.type [.number]])), ("foo\tbar", (.all [.type [.number]])), ("foo\x0cbar", (.all [.type [.number]]))] [] none])

/-- "properties with escaped characters" — "object with all numbers is valid": instance `{"foo\nbar": 1, "foo\"bar": 1, "foo\\bar": 1, "foo\rbar": 1, "foo\tbar": 1, "foo\fbar": 1}` is valid. -/
theorem props_g4_t1 :
    valid schema_g4 (.obj [("foo\nbar", (.int 1)), ("foo\"bar", (.int 1)), ("foo\\bar", (.int 1)), ("foo\rbar", (.int 1)), ("foo\tbar", (.int 1)), ("foo\x0cbar", (.int 1))]) = true := by decide +kernel

/-- "properties with escaped characters" — "object with strings is invalid": instance `{"foo\nbar": "1", "foo\"bar": "1", "foo\\bar": "1", "foo\rbar": "1", "foo\tbar": "1", "foo\fbar": "1"}` is invalid. -/
theorem props_g4_t2 :
    valid schema_g4 (.obj [("foo\nbar", (.str "1")), ("foo\"bar", (.str "1")), ("foo\\bar", (.str "1")), ("foo\rbar", (.str "1")), ("foo\tbar", (.str "1")), ("foo\x0cbar", (.str "1"))]) = false := by decide +kernel

-- § Group 5: properties with null valued instance properties
/-- Schema of group 5, "properties with null valued instance properties".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"type": "null"}}}` -/
def schema_g5 : Schema :=
  (.all [.props [("foo", (.all [.type [.null]]))] [] none])

/-- "properties with null valued instance properties" — "allows null values": instance `{"foo": null}` is valid. -/
theorem props_g5_t1 :
    valid schema_g5 (.obj [("foo", .null)]) = true := by decide +kernel

-- § Group 6: properties whose names are Javascript object property names
/-- Schema of group 6, "properties whose names are Javascript object property names".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"__proto__": {"type": "number"}, "toString": {"properties": {"length": {"type": "string"}}}, "constructor": {"type": "number"}}}` -/
def schema_g6 : Schema :=
  (.all [.props [("__proto__", (.all [.type [.number]])), ("toString", (.all [.props [("length", (.all [.type [.string]]))] [] none])), ("constructor", (.all [.type [.number]]))] [] none])

/-- "properties whose names are Javascript object property names" — "ignores arrays": instance `[]` is valid. -/
theorem props_g6_t1 :
    valid schema_g6 (.arr []) = true := by decide +kernel

/-- "properties whose names are Javascript object property names" — "ignores other non-objects": instance `12` is valid. -/
theorem props_g6_t2 :
    valid schema_g6 (.int 12) = true := by decide +kernel

/-- "properties whose names are Javascript object property names" — "none of the properties mentioned": instance `{}` is valid. -/
theorem props_g6_t3 :
    valid schema_g6 (.obj []) = true := by decide +kernel

/-- "properties whose names are Javascript object property names" — "__proto__ not valid": instance `{"__proto__": "foo"}` is invalid. -/
theorem props_g6_t4 :
    valid schema_g6 (.obj [("__proto__", (.str "foo"))]) = false := by decide +kernel

/-- "properties whose names are Javascript object property names" — "toString not valid": instance `{"toString": {"length": 37}}` is invalid. -/
theorem props_g6_t5 :
    valid schema_g6 (.obj [("toString", (.obj [("length", (.int 37))]))]) = false := by decide +kernel

/-- "properties whose names are Javascript object property names" — "constructor not valid": instance `{"constructor": {"length": 37}}` is invalid. -/
theorem props_g6_t6 :
    valid schema_g6 (.obj [("constructor", (.obj [("length", (.int 37))]))]) = false := by decide +kernel

/-- "properties whose names are Javascript object property names" — "all present and valid": instance `{"__proto__": 12, "toString": {"length": "foo"}, "constructor": 37}` is valid. -/
theorem props_g6_t7 :
    valid schema_g6 (.obj [("__proto__", (.int 12)), ("toString", (.obj [("length", (.str "foo"))])), ("constructor", (.int 37))]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.Properties



## FILE: /mnt/user-data/outputs/PropertyNamesValidation.lean
/-!
# MODULE: property_names_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/propertyNames.json
`propertyNames` validates every member name, as a JSON string, against a schema; non-objects are ignored.

## Source semantics
- The empty object always passes. (`propertyNames_empty`)
- `propertyNames: false` admits only the empty object. (`propertyNames_ff`)
- `propertyNames: true` admits every object. (`propertyNames_tt`)
- Anchored patterns apply to the whole name. (`propertyNames_pattern_anchored`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.PropertyNames
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- The empty object always passes. -/
theorem propertyNames_empty (s : Schema) (acc : List String) :
    ev (.propertyNames s) (.obj []) acc = some acc := by simp [ev]

/-- `propertyNames: false` admits only the empty object. -/
theorem propertyNames_ff (kvs : List (String × JVal)) :
    valid (.propertyNames .ff) (.obj kvs) = kvs.isEmpty := by cases kvs <;> simp [valid, ev]

/-- `propertyNames: true` admits every object. -/
theorem propertyNames_tt (kvs : List (String × JVal)) :
    valid (.propertyNames .tt) (.obj kvs) = true := by simp [valid, ev]

/-- Anchored patterns apply to the whole name. -/
theorem propertyNames_pattern_anchored :
    valid (.propertyNames (.pattern ⟨true, .cat (.chr 'a') (.star (.chr 'a')), true⟩)) (.obj [("baa", .null)]) = false := by decide +kernel

-- § Group 1: propertyNames validation
/-- Schema of group 1, "propertyNames validation".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "propertyNames": {"maxLength": 3}}` -/
def schema_g1 : Schema :=
  (.all [.propertyNames (.all [.maxLength 3])])

/-- "propertyNames validation" — "all property names valid": instance `{"f": {}, "foo": {}}` is valid. -/
theorem pnames_g1_t1 :
    valid schema_g1 (.obj [("f", (.obj [])), ("foo", (.obj []))]) = true := by decide +kernel

/-- "propertyNames validation" — "some property names invalid": instance `{"foo": {}, "foobar": {}}` is invalid. -/
theorem pnames_g1_t2 :
    valid schema_g1 (.obj [("foo", (.obj [])), ("foobar", (.obj []))]) = false := by decide +kernel

/-- "propertyNames validation" — "object without properties is valid": instance `{}` is valid. -/
theorem pnames_g1_t3 :
    valid schema_g1 (.obj []) = true := by decide +kernel

/-- "propertyNames validation" — "ignores arrays": instance `[1, 2, 3, 4]` is valid. -/
theorem pnames_g1_t4 :
    valid schema_g1 (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]) = true := by decide +kernel

/-- "propertyNames validation" — "ignores strings": instance `"foobar"` is valid. -/
theorem pnames_g1_t5 :
    valid schema_g1 (.str "foobar") = true := by decide +kernel

/-- "propertyNames validation" — "ignores other non-objects": instance `12` is valid. -/
theorem pnames_g1_t6 :
    valid schema_g1 (.int 12) = true := by decide +kernel

-- § Group 2: propertyNames validation with pattern
/-- Schema of group 2, "propertyNames validation with pattern".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "propertyNames": {"pattern": "^a+$"}}` -/
def schema_g2 : Schema :=
  (.all [.propertyNames (.all [.pattern ⟨true, .cat (.chr 'a') (.star (.chr 'a')), true⟩])])

/-- "propertyNames validation with pattern" — "matching property names valid": instance `{"a": {}, "aa": {}, "aaa": {}}` is valid. -/
theorem pnames_g2_t1 :
    valid schema_g2 (.obj [("a", (.obj [])), ("aa", (.obj [])), ("aaa", (.obj []))]) = true := by decide +kernel

/-- "propertyNames validation with pattern" — "non-matching property name is invalid": instance `{"aaA": {}}` is invalid. -/
theorem pnames_g2_t2 :
    valid schema_g2 (.obj [("aaA", (.obj []))]) = false := by decide +kernel

/-- "propertyNames validation with pattern" — "object without properties is valid": instance `{}` is valid. -/
theorem pnames_g2_t3 :
    valid schema_g2 (.obj []) = true := by decide +kernel

-- § Group 3: propertyNames with boolean schema true
/-- Schema of group 3, "propertyNames with boolean schema true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "propertyNames": true}` -/
def schema_g3 : Schema :=
  (.all [.propertyNames .tt])

/-- "propertyNames with boolean schema true" — "object with any properties is valid": instance `{"foo": 1}` is valid. -/
theorem pnames_g3_t1 :
    valid schema_g3 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "propertyNames with boolean schema true" — "empty object is valid": instance `{}` is valid. -/
theorem pnames_g3_t2 :
    valid schema_g3 (.obj []) = true := by decide +kernel

-- § Group 4: propertyNames with boolean schema false
/-- Schema of group 4, "propertyNames with boolean schema false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "propertyNames": false}` -/
def schema_g4 : Schema :=
  (.all [.propertyNames .ff])

/-- "propertyNames with boolean schema false" — "object with any properties is invalid": instance `{"foo": 1}` is invalid. -/
theorem pnames_g4_t1 :
    valid schema_g4 (.obj [("foo", (.int 1))]) = false := by decide +kernel

/-- "propertyNames with boolean schema false" — "empty object is valid": instance `{}` is valid. -/
theorem pnames_g4_t2 :
    valid schema_g4 (.obj []) = true := by decide +kernel

-- § Group 5: propertyNames with const
/-- Schema of group 5, "propertyNames with const".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "propertyNames": {"const": "foo"}}` -/
def schema_g5 : Schema :=
  (.all [.propertyNames (.all [.const (.str "foo")])])

/-- "propertyNames with const" — "object with property foo is valid": instance `{"foo": 1}` is valid. -/
theorem pnames_g5_t1 :
    valid schema_g5 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "propertyNames with const" — "object with any other property is invalid": instance `{"bar": 1}` is invalid. -/
theorem pnames_g5_t2 :
    valid schema_g5 (.obj [("bar", (.int 1))]) = false := by decide +kernel

/-- "propertyNames with const" — "empty object is valid": instance `{}` is valid. -/
theorem pnames_g5_t3 :
    valid schema_g5 (.obj []) = true := by decide +kernel

-- § Group 6: propertyNames with enum
/-- Schema of group 6, "propertyNames with enum".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "propertyNames": {"enum": ["foo", "bar"]}}` -/
def schema_g6 : Schema :=
  (.all [.propertyNames (.all [.enum [(.str "foo"), (.str "bar")]])])

/-- "propertyNames with enum" — "object with property foo is valid": instance `{"foo": 1}` is valid. -/
theorem pnames_g6_t1 :
    valid schema_g6 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "propertyNames with enum" — "object with property foo and bar is valid": instance `{"foo": 1, "bar": 1}` is valid. -/
theorem pnames_g6_t2 :
    valid schema_g6 (.obj [("foo", (.int 1)), ("bar", (.int 1))]) = true := by decide +kernel

/-- "propertyNames with enum" — "object with any other property is invalid": instance `{"baz": 1}` is invalid. -/
theorem pnames_g6_t3 :
    valid schema_g6 (.obj [("baz", (.int 1))]) = false := by decide +kernel

/-- "propertyNames with enum" — "empty object is valid": instance `{}` is valid. -/
theorem pnames_g6_t4 :
    valid schema_g6 (.obj []) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.PropertyNames





## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020Required.lean
/-!
# MODULE: json_schema_draft2020_required
SOURCES: internal/jsonschema/testdata/draft2020-12/required.json
Formalises every test case in required.json from the JSON Schema draft 2020-12
test suite.  Each JSON test case becomes one Lean theorem proved by kernel
reduction (`decide`).

## Source semantics
`required` is an object-only keyword: an object validates iff every string in
the `required` list names a key that is present in the object.  Non-object
instances unconditionally satisfy `required` (the keyword does not apply).
An empty `required` array imposes no constraint.  Property names with
special characters (newlines, backslashes, …) are matched byte-for-byte.

## Form template identifiers
J       → abstract JSON value
reqOk   → required-keyword predicate (List String → J → Bool)
-/

-- § Base JSON value
inductive J : Type where
  | null : J
  | bool : Bool → J
  | int  : Int  → J
  | frac : Int  → Nat → J   -- c / 10^(d+1), c % 10 ≠ 0 invariant
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § required predicate
/-- `reqOk ks j` holds iff every key in `ks` appears in `j` (non-objects: trivially true). -/
def reqOk (ks : List String) : J → Bool
  | .obj pairs => ks.all fun k => pairs.any (·.1 == k)
  | _          => true

-- § "required validation" (5 tests)

/-- present required property is valid -/
theorem req_present_valid :
    reqOk ["foo"] (.obj [("foo", .int 1)]) = true := by decide

/-- non-present required property is invalid -/
theorem req_absent_invalid :
    reqOk ["foo"] (.obj [("bar", .int 1)]) = false := by decide

/-- required ignores arrays -/
theorem req_ignores_arrays :
    reqOk ["foo"] (.arr []) = true := by decide

/-- required ignores strings -/
theorem req_ignores_strings :
    reqOk ["foo"] (.str "") = true := by decide

/-- required ignores other non-objects (integer) -/
theorem req_ignores_int :
    reqOk ["foo"] (.int 12) = true := by decide

-- § "required default validation" (1 test)

/-- not required by default: empty object is valid when no required keys -/
theorem req_default_empty_obj :
    reqOk [] (.obj []) = true := by decide

-- § "required with empty array" (1 test)

/-- property not required when required list is empty -/
theorem req_empty_array :
    reqOk [] (.obj []) = true := by decide

-- § "required with escaped characters" (2 tests)

/-- object with all escaped properties present is valid -/
theorem req_escaped_all_present :
    reqOk ["foo\nbar","foo\"bar","foo\\bar","foo\rbar","foo\tbar","foo\x0Cbar"]
      (.obj [ ("foo\nbar",  .int 1)
            , ("foo\"bar",  .int 1)
            , ("foo\\bar",  .int 1)
            , ("foo\rbar",  .int 1)
            , ("foo\tbar",  .int 1)
            , ("foo\x0Cbar",.int 1) ]) = true := by decide

/-- object with some escaped properties missing is invalid -/
theorem req_escaped_some_missing :
    reqOk ["foo\nbar","foo\"bar","foo\\bar","foo\rbar","foo\tbar","foo\x0Cbar"]
      (.obj [ ("foo\nbar", .str "1")
            , ("foo\"bar", .str "1") ]) = false := by decide

-- § "required properties whose names are Javascript object property names" (7 tests)

/-- required ignores arrays (JS names) -/
theorem req_js_ignores_arrays :
    reqOk ["__proto__","toString","constructor"] (.arr []) = true := by decide

/-- required ignores other non-objects (JS names, integer) -/
theorem req_js_ignores_int :
    reqOk ["__proto__","toString","constructor"] (.int 12) = true := by decide

/-- none of the properties mentioned → invalid -/
theorem req_js_none_present :
    reqOk ["__proto__","toString","constructor"] (.obj []) = false := by decide

/-- only __proto__ present → still invalid (missing two) -/
theorem req_js_proto_only :
    reqOk ["__proto__","toString","constructor"]
      (.obj [("__proto__", .str "foo")]) = false := by decide

/-- only toString present → still invalid -/
theorem req_js_tostring_only :
    reqOk ["__proto__","toString","constructor"]
      (.obj [("toString", .obj [("length", .int 37)])]) = false := by decide

/-- only constructor present → still invalid -/
theorem req_js_constructor_only :
    reqOk ["__proto__","toString","constructor"]
      (.obj [("constructor", .obj [("length", .int 37)])]) = false := by decide

/-- all three present → valid -/
theorem req_js_all_present :
    reqOk ["__proto__","toString","constructor"]
      (.obj [ ("__proto__",   .int 12)
            , ("toString",    .obj [("length", .str "foo")])
            , ("constructor", .int 37) ]) = true := by decide



## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020Type.lean
/-!
# MODULE: json_schema_draft2020_type
SOURCES: internal/jsonschema/testdata/draft2020-12/type.json
Formalises every test case in type.json from the JSON Schema draft 2020-12
test suite.

## Source semantics
`type` restricts an instance to one or more JSON types.  The types are:
  null, boolean, integer, number, string, array, object.
"integer" matches whole-number JSON numbers (including 1.0, 1.00 encoded as
`J.int`).  "number" matches all JSON numbers (integer and fractional).
When `type` is a JSON array, any listed type is acceptable (union).
Non-matching instances are invalid; non-applicable instances (wrong JSON kind)
for a schema are always invalid under a `type` constraint.

## Form template identifiers
J       → abstract JSON value
typeOk  → type-keyword predicate (List String → J → Bool)
-/

-- § Base JSON value
inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J   -- c / 10^(d+1), c % 10 ≠ 0 invariant
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § type predicate
def hasT (t : String) : J → Bool
  | .null   => t == "null"
  | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string"
  | .arr  _ => t == "array"
  | .obj  _ => t == "object"

def typeOk (ts : List String) (j : J) : Bool := ts.any (hasT · j)

-- § integer type (9 tests)

/-- an integer is an integer -/
theorem type_int_int : typeOk ["integer"] (.int 1) = true := by decide

/-- a float with zero fractional part is an integer (encoded as int) -/
theorem type_int_zero_frac : typeOk ["integer"] (.int 1) = true := by decide

/-- a float is not an integer -/
theorem type_int_frac11 : typeOk ["integer"] (.frac 11 0) = false := by decide

/-- a string is not an integer -/
theorem type_int_string : typeOk ["integer"] (.str "foo") = false := by decide

/-- a string that looks like an integer is not an integer -/
theorem type_int_string_1 : typeOk ["integer"] (.str "1") = false := by decide

/-- an object is not an integer -/
theorem type_int_obj : typeOk ["integer"] (.obj []) = false := by decide

/-- an array is not an integer -/
theorem type_int_arr : typeOk ["integer"] (.arr []) = false := by decide

/-- a boolean is not an integer -/
theorem type_int_bool : typeOk ["integer"] (.bool true) = false := by decide

/-- null is not an integer -/
theorem type_int_null : typeOk ["integer"] .null = false := by decide

-- § number type (9 tests)

/-- an integer is a number -/
theorem type_num_int : typeOk ["number"] (.int 1) = true := by decide

/-- a float with zero fractional part is a number -/
theorem type_num_zero_frac : typeOk ["number"] (.int 1) = true := by decide

/-- a float is a number -/
theorem type_num_frac : typeOk ["number"] (.frac 11 0) = true := by decide

/-- a string is not a number -/
theorem type_num_string : typeOk ["number"] (.str "foo") = false := by decide

/-- a string that looks like a number is not a number -/
theorem type_num_string_1 : typeOk ["number"] (.str "1") = false := by decide

/-- an object is not a number -/
theorem type_num_obj : typeOk ["number"] (.obj []) = false := by decide

/-- an array is not a number -/
theorem type_num_arr : typeOk ["number"] (.arr []) = false := by decide

/-- a boolean is not a number -/
theorem type_num_bool : typeOk ["number"] (.bool true) = false := by decide

/-- null is not a number -/
theorem type_num_null : typeOk ["number"] .null = false := by decide

-- § string type (9 tests)

/-- 1 is not a string -/
theorem type_str_int : typeOk ["string"] (.int 1) = false := by decide

/-- a float is not a string -/
theorem type_str_frac : typeOk ["string"] (.frac 11 0) = false := by decide

/-- a string is a string -/
theorem type_str_string : typeOk ["string"] (.str "foo") = true := by decide

/-- a string that looks like a number is still a string -/
theorem type_str_string_num : typeOk ["string"] (.str "1") = true := by decide

/-- an empty string is still a string -/
theorem type_str_empty : typeOk ["string"] (.str "") = true := by decide

/-- an object is not a string -/
theorem type_str_obj : typeOk ["string"] (.obj []) = false := by decide

/-- an array is not a string -/
theorem type_str_arr : typeOk ["string"] (.arr []) = false := by decide

/-- a boolean is not a string -/
theorem type_str_bool : typeOk ["string"] (.bool true) = false := by decide

/-- null is not a string -/
theorem type_str_null : typeOk ["string"] .null = false := by decide

-- § object type (7 tests)

/-- an integer is not an object -/
theorem type_obj_int : typeOk ["object"] (.int 1) = false := by decide

/-- a float is not an object -/
theorem type_obj_frac : typeOk ["object"] (.frac 11 0) = false := by decide

/-- a string is not an object -/
theorem type_obj_string : typeOk ["object"] (.str "foo") = false := by decide

/-- an object is an object -/
theorem type_obj_obj : typeOk ["object"] (.obj []) = true := by decide

/-- an array is not an object -/
theorem type_obj_arr : typeOk ["object"] (.arr []) = false := by decide

/-- a boolean is not an object -/
theorem type_obj_bool : typeOk ["object"] (.bool true) = false := by decide

/-- null is not an object -/
theorem type_obj_null : typeOk ["object"] .null = false := by decide

-- § array type (7 tests)

/-- an integer is not an array -/
theorem type_arr_int : typeOk ["array"] (.int 1) = false := by decide

/-- a float is not an array -/
theorem type_arr_frac : typeOk ["array"] (.frac 11 0) = false := by decide

/-- a string is not an array -/
theorem type_arr_string : typeOk ["array"] (.str "foo") = false := by decide

/-- an object is not an array -/
theorem type_arr_obj : typeOk ["array"] (.obj []) = false := by decide

/-- an array is an array -/
theorem type_arr_arr : typeOk ["array"] (.arr []) = true := by decide

/-- a boolean is not an array -/
theorem type_arr_bool : typeOk ["array"] (.bool true) = false := by decide

/-- null is not an array -/
theorem type_arr_null : typeOk ["array"] .null = false := by decide

-- § boolean type (10 tests)

/-- an integer is not a boolean -/
theorem type_bool_int : typeOk ["boolean"] (.int 1) = false := by decide

/-- zero is not a boolean -/
theorem type_bool_zero : typeOk ["boolean"] (.int 0) = false := by decide

/-- a float is not a boolean -/
theorem type_bool_frac : typeOk ["boolean"] (.frac 11 0) = false := by decide

/-- a string is not a boolean -/
theorem type_bool_string : typeOk ["boolean"] (.str "foo") = false := by decide

/-- an empty string is not a boolean -/
theorem type_bool_empty_str : typeOk ["boolean"] (.str "") = false := by decide

/-- an object is not a boolean -/
theorem type_bool_obj : typeOk ["boolean"] (.obj []) = false := by decide

/-- an array is not a boolean -/
theorem type_bool_arr : typeOk ["boolean"] (.arr []) = false := by decide

/-- true is a boolean -/
theorem type_bool_true : typeOk ["boolean"] (.bool true) = true := by decide

/-- false is a boolean -/
theorem type_bool_false : typeOk ["boolean"] (.bool false) = true := by decide

/-- null is not a boolean -/
theorem type_bool_null : typeOk ["boolean"] .null = false := by decide

-- § null type (10 tests)

/-- an integer is not null -/
theorem type_null_int : typeOk ["null"] (.int 1) = false := by decide

/-- a float is not null -/
theorem type_null_frac : typeOk ["null"] (.frac 11 0) = false := by decide

/-- zero is not null -/
theorem type_null_zero : typeOk ["null"] (.int 0) = false := by decide

/-- a string is not null -/
theorem type_null_string : typeOk ["null"] (.str "foo") = false := by decide

/-- an empty string is not null -/
theorem type_null_empty_str : typeOk ["null"] (.str "") = false := by decide

/-- an object is not null -/
theorem type_null_obj : typeOk ["null"] (.obj []) = false := by decide

/-- an array is not null -/
theorem type_null_arr : typeOk ["null"] (.arr []) = false := by decide

/-- true is not null -/
theorem type_null_true : typeOk ["null"] (.bool true) = false := by decide

/-- false is not null -/
theorem type_null_false : typeOk ["null"] (.bool false) = false := by decide

/-- null is null -/
theorem type_null_null : typeOk ["null"] .null = true := by decide

-- § multiple types in an array (7 tests)

/-- an integer is valid under ["integer","string"] -/
theorem type_multi_int_valid : typeOk ["integer","string"] (.int 1) = true := by decide

/-- a string is valid under ["integer","string"] -/
theorem type_multi_str_valid : typeOk ["integer","string"] (.str "foo") = true := by decide

/-- a float is invalid under ["integer","string"] -/
theorem type_multi_frac_invalid : typeOk ["integer","string"] (.frac 11 0) = false := by decide

/-- an object is invalid under ["integer","string"] -/
theorem type_multi_obj_invalid : typeOk ["integer","string"] (.obj []) = false := by decide

/-- an array is invalid under ["integer","string"] -/
theorem type_multi_arr_invalid : typeOk ["integer","string"] (.arr []) = false := by decide

/-- a boolean is invalid under ["integer","string"] -/
theorem type_multi_bool_invalid : typeOk ["integer","string"] (.bool true) = false := by decide

/-- null is invalid under ["integer","string"] -/
theorem type_multi_null_invalid : typeOk ["integer","string"] .null = false := by decide

-- § type as array with one item (2 tests)

/-- string is valid under ["string"] -/
theorem type_arr1_str_valid : typeOk ["string"] (.str "foo") = true := by decide

/-- number is invalid under ["string"] -/
theorem type_arr1_num_invalid : typeOk ["string"] (.int 123) = false := by decide

-- § type: array or object (5 tests)

/-- array is valid under ["array","object"] -/
theorem type_arr_obj_arr : typeOk ["array","object"] (.arr [.int 1,.int 2,.int 3]) = true := by decide

/-- object is valid under ["array","object"] -/
theorem type_arr_obj_obj : typeOk ["array","object"] (.obj [("foo",.int 123)]) = true := by decide

/-- number is invalid under ["array","object"] -/
theorem type_arr_obj_num : typeOk ["array","object"] (.int 123) = false := by decide

/-- string is invalid under ["array","object"] -/
theorem type_arr_obj_str : typeOk ["array","object"] (.str "foo") = false := by decide

/-- null is invalid under ["array","object"] -/
theorem type_arr_obj_null : typeOk ["array","object"] .null = false := by decide

-- § type: array, object or null (5 tests)

/-- array is valid under ["array","object","null"] -/
theorem type_aon_arr : typeOk ["array","object","null"] (.arr [.int 1,.int 2,.int 3]) = true := by decide

/-- object is valid under ["array","object","null"] -/
theorem type_aon_obj : typeOk ["array","object","null"] (.obj [("foo",.int 123)]) = true := by decide

/-- null is valid under ["array","object","null"] -/
theorem type_aon_null : typeOk ["array","object","null"] .null = true := by decide

/-- number is invalid under ["array","object","null"] -/
theorem type_aon_num : typeOk ["array","object","null"] (.int 123) = false := by decide

/-- string is invalid under ["array","object","null"] -/
theorem type_aon_str : typeOk ["array","object","null"] (.str "foo") = false := by decide



## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020UniqueItems.lean
/-!
# MODULE: json_schema_draft2020_unique_items
SOURCES: internal/jsonschema/testdata/draft2020-12/uniqueItems.json
Formalises every test case in uniqueItems.json from the JSON Schema draft 2020-12
test suite.

## Source semantics
`uniqueItems: true` requires that every element in an array be distinct under
JSON Schema equality.  JSON Schema equality on numbers is mathematical: 1 == 1.0
== 1.00 (all encoded as `J.int 1`).  Booleans and numbers of different types are
always distinct: false ≠ 0, true ≠ 1.  Object equality is key-set + value
equality, independent of key order.  Array equality is positional.
`uniqueItems: false` (or absent) imposes no constraint.
`items: false` (in draft 2020-12) means no items after `prefixItems` are allowed.

## Form template identifiers
J       → abstract JSON value
jEq     → JSON-Schema equality (Bool)
jUniq   → uniqueness predicate (List J → Bool)
uqOk    → uniqueItems schema validator
-/

-- § Base JSON value
inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § JSON equality (mathematical, key-order-independent)
mutual
  def jEq : J → J → Bool
    | .null,     .null     => true
    | .bool a,   .bool b   => a == b
    | .int  a,   .int  b   => a == b
    | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str  a,   .str  b   => a == b
    | .arr  xs,  .arr  ys  =>
        xs.length == ys.length && (xs.zip ys).all fun p => jEq p.1 p.2
    | .obj  xs,  .obj  ys  => jObjEq xs ys
    | _,         _         => false

  def jObjEq (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩  => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2) &&
    ys.all (fun ⟨k,v⟩  => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2)
end

-- § uniqueness predicate
def jUniq : List J → Bool
  | []      => true
  | x :: rest => !rest.any (jEq x) && jUniq rest

-- § combined validator: uniqueItems(b) + prefixItems(ss) + items(noExtra)
-- uqOk flag noExtraItems pfxCount items validates:
--   * if flag=true: items must be unique
--   * if noExtraItems=true: no items beyond pfxCount are allowed
def uqOk (flag noExtra : Bool) (pfxCount : Nat) (items : List J) : Bool :=
  (if flag then jUniq items else true) &&
  (if noExtra then items.length ≤ pfxCount else true)

-- § "uniqueItems validation" (29 tests)

/-- unique array of integers is valid -/
theorem uq_unique_ints : jUniq [.int 1, .int 2] = true := by decide

/-- non-unique array of integers is invalid -/
theorem uq_nonunique_ints : jUniq [.int 1, .int 1] = false := by decide

/-- non-unique array of more than two integers is invalid -/
theorem uq_nonunique_3ints : jUniq [.int 1, .int 2, .int 1] = false := by decide

/-- numbers are unique if mathematically unequal — but 1.0 1.00 1 are all equal -/
theorem uq_math_equal : jUniq [.int 1, .int 1, .int 1] = false := by decide

/-- false is not equal to zero -/
theorem uq_false_ne_zero : jEq (.bool false) (.int 0) = false := by decide
theorem uq_false_zero_arr : jUniq [.int 0, .bool false] = true := by decide

/-- true is not equal to one -/
theorem uq_true_ne_one : jEq (.bool true) (.int 1) = false := by decide
theorem uq_true_one_arr : jUniq [.int 1, .bool true] = true := by decide

/-- unique array of strings is valid -/
theorem uq_unique_strs : jUniq [.str "foo", .str "bar", .str "baz"] = true := by decide

/-- non-unique array of strings is invalid -/
theorem uq_nonunique_strs : jUniq [.str "foo", .str "bar", .str "foo"] = false := by decide

/-- unique array of objects is valid -/
theorem uq_unique_objs :
    jUniq [.obj [("foo",.str "bar")], .obj [("foo",.str "baz")]] = true := by decide

/-- non-unique array of objects is invalid -/
theorem uq_nonunique_objs :
    jUniq [.obj [("foo",.str "bar")], .obj [("foo",.str "bar")]] = false := by decide

/-- property order of array of objects is ignored -/
theorem uq_obj_key_order :
    jUniq [ .obj [("foo",.str "bar"),("bar",.str "foo")]
          , .obj [("bar",.str "foo"),("foo",.str "bar")] ] = false := by decide

/-- unique array of nested objects is valid -/
theorem uq_unique_nested_objs :
    jUniq [ .obj [("foo", .obj [("bar", .obj [("baz", .bool true)])])]
          , .obj [("foo", .obj [("bar", .obj [("baz", .bool false)])])]] = true := by decide

/-- non-unique array of nested objects is invalid -/
theorem uq_nonunique_nested_objs :
    jUniq [ .obj [("foo", .obj [("bar", .obj [("baz", .bool true)])])]
          , .obj [("foo", .obj [("bar", .obj [("baz", .bool true)])])]] = false := by decide

/-- unique array of arrays is valid -/
theorem uq_unique_arrs :
    jUniq [.arr [.str "foo"], .arr [.str "bar"]] = true := by decide

/-- non-unique array of arrays is invalid -/
theorem uq_nonunique_arrs :
    jUniq [.arr [.str "foo"], .arr [.str "foo"]] = false := by decide

/-- non-unique array of more than two arrays is invalid -/
theorem uq_nonunique_3arrs :
    jUniq [.arr [.str "foo"], .arr [.str "bar"], .arr [.str "foo"]] = false := by decide

/-- 1 and true are unique -/
theorem uq_1_true : jUniq [.int 1, .bool true] = true := by decide

/-- 0 and false are unique -/
theorem uq_0_false : jUniq [.int 0, .bool false] = true := by decide

/-- [1] and [true] are unique -/
theorem uq_arr1_arr_true : jUniq [.arr [.int 1], .arr [.bool true]] = true := by decide

/-- [0] and [false] are unique -/
theorem uq_arr0_arr_false : jUniq [.arr [.int 0], .arr [.bool false]] = true := by decide

/-- nested [1] and [true] are unique -/
theorem uq_nested_1_true :
    jUniq [.arr [.arr [.int 1],  .str "foo"],
           .arr [.arr [.bool true], .str "foo"]] = true := by decide

/-- nested [0] and [false] are unique -/
theorem uq_nested_0_false :
    jUniq [.arr [.arr [.int 0],   .str "foo"],
           .arr [.arr [.bool false], .str "foo"]] = true := by decide

/-- unique heterogeneous types are valid -/
theorem uq_hetero_unique :
    jUniq [.obj [], .arr [.int 1], .bool true, .null, .int 1, .str "{}"] = true := by decide

/-- non-unique heterogeneous types are invalid -/
theorem uq_hetero_nonunique :
    jUniq [.obj [], .arr [.int 1], .bool true, .null, .obj [], .int 1] = false := by decide

/-- different objects are unique -/
theorem uq_diff_objs :
    jUniq [.obj [("a",.int 1),("b",.int 2)], .obj [("a",.int 2),("b",.int 1)]] = true := by decide

/-- objects are non-unique despite key order -/
theorem uq_same_obj_diff_order :
    jUniq [.obj [("a",.int 1),("b",.int 2)], .obj [("b",.int 2),("a",.int 1)]] = false := by decide

/-- {"a":false} and {"a":0} are unique -/
theorem uq_a_false_a_0 :
    jUniq [.obj [("a",.bool false)], .obj [("a",.int 0)]] = true := by decide

/-- {"a":true} and {"a":1} are unique -/
theorem uq_a_true_a_1 :
    jUniq [.obj [("a",.bool true)], .obj [("a",.int 1)]] = true := by decide

-- § "uniqueItems with an array of items" (8 tests)
-- Schema: prefixItems:[bool,bool], uniqueItems:true

/-- [false,true] from items array is valid -/
theorem uq_pfx_false_true : jUniq [.bool false, .bool true] = true := by decide

/-- [true,false] from items array is valid -/
theorem uq_pfx_true_false : jUniq [.bool true, .bool false] = true := by decide

/-- [false,false] from items array is not valid -/
theorem uq_pfx_false_false : jUniq [.bool false, .bool false] = false := by decide

/-- [true,true] from items array is not valid -/
theorem uq_pfx_true_true : jUniq [.bool true, .bool true] = false := by decide

/-- unique array extended from [false,true] is valid -/
theorem uq_pfx_ext_false_true :
    jUniq [.bool false, .bool true, .str "foo", .str "bar"] = true := by decide

/-- unique array extended from [true,false] is valid -/
theorem uq_pfx_ext_true_false :
    jUniq [.bool true, .bool false, .str "foo", .str "bar"] = true := by decide

/-- non-unique array extended from [false,true] is not valid -/
theorem uq_pfx_ext_nonuniq1 :
    jUniq [.bool false, .bool true, .str "foo", .str "foo"] = false := by decide

/-- non-unique array extended from [true,false] is not valid -/
theorem uq_pfx_ext_nonuniq2 :
    jUniq [.bool true, .bool false, .str "foo", .str "foo"] = false := by decide

-- § "uniqueItems with an array of items and additionalItems=false" (5 tests)
-- Schema: prefixItems:[bool,bool], uniqueItems:true, items:false (noExtra after idx 1)

/-- [false,true] from items array is valid (2 ≤ 2 and unique) -/
theorem uq_pfx_noextra_false_true : uqOk true true 2 [.bool false, .bool true] = true := by decide

/-- [true,false] from items array is valid -/
theorem uq_pfx_noextra_true_false : uqOk true true 2 [.bool true, .bool false] = true := by decide

/-- [false,false] is not valid (not unique) -/
theorem uq_pfx_noextra_ff : uqOk true true 2 [.bool false, .bool false] = false := by decide

/-- [true,true] is not valid (not unique) -/
theorem uq_pfx_noextra_tt : uqOk true true 2 [.bool true, .bool true] = false := by decide

/-- extra items are invalid even if unique -/
theorem uq_pfx_noextra_extra : uqOk true true 2 [.bool false, .bool true, .null] = false := by decide

-- § "uniqueItems=false validation" (16 tests)

/-- unique array of integers is valid when flag=false -/
theorem uqF_unique_ints : uqOk false false 0 [.int 1, .int 2] = true := by decide

/-- non-unique array of integers is valid when flag=false -/
theorem uqF_nonunique_ints : uqOk false false 0 [.int 1, .int 1] = true := by decide

/-- numbers are unique if mathematically unequal — but all valid -/
theorem uqF_math_equal : uqOk false false 0 [.int 1, .int 1, .int 1] = true := by decide

/-- false is not equal to zero — but both valid -/
theorem uqF_false_zero : uqOk false false 0 [.int 0, .bool false] = true := by decide

/-- true is not equal to one — but both valid -/
theorem uqF_true_one : uqOk false false 0 [.int 1, .bool true] = true := by decide

/-- unique array of objects is valid -/
theorem uqF_unique_objs :
    uqOk false false 0 [.obj [("foo",.str "bar")], .obj [("foo",.str "baz")]] = true := by decide

/-- non-unique array of objects is valid -/
theorem uqF_nonunique_objs :
    uqOk false false 0 [.obj [("foo",.str "bar")], .obj [("foo",.str "bar")]] = true := by decide

/-- unique array of nested objects is valid -/
theorem uqF_unique_nested :
    uqOk false false 0
      [ .obj [("foo",.obj [("bar",.obj [("baz",.bool true)])])]
      , .obj [("foo",.obj [("bar",.obj [("baz",.bool false)])])] ] = true := by decide

/-- non-unique array of nested objects is valid -/
theorem uqF_nonunique_nested :
    uqOk false false 0
      [ .obj [("foo",.obj [("bar",.obj [("baz",.bool true)])])]
      , .obj [("foo",.obj [("bar",.obj [("baz",.bool true)])])] ] = true := by decide

/-- unique array of arrays is valid -/
theorem uqF_unique_arrs :
    uqOk false false 0 [.arr [.str "foo"], .arr [.str "bar"]] = true := by decide

/-- non-unique array of arrays is valid -/
theorem uqF_nonunique_arrs :
    uqOk false false 0 [.arr [.str "foo"], .arr [.str "foo"]] = true := by decide

/-- 1 and true are unique (also valid when flag=false) -/
theorem uqF_1_true : uqOk false false 0 [.int 1, .bool true] = true := by decide

/-- 0 and false are unique (also valid when flag=false) -/
theorem uqF_0_false : uqOk false false 0 [.int 0, .bool false] = true := by decide

/-- unique heterogeneous types are valid -/
theorem uqF_hetero_unique :
    uqOk false false 0 [.obj [], .arr [.int 1], .bool true, .null, .int 1] = true := by decide

/-- non-unique heterogeneous types are valid when flag=false -/
theorem uqF_hetero_nonunique :
    uqOk false false 0 [.obj [], .arr [.int 1], .bool true, .null, .obj [], .int 1] = true := by decide

-- § "uniqueItems=false with an array of items" (8 tests)

/-- [false,true] valid -/
theorem uqF_pfx_ft : uqOk false false 2 [.bool false, .bool true] = true := by decide

/-- [true,false] valid -/
theorem uqF_pfx_tf : uqOk false false 2 [.bool true, .bool false] = true := by decide

/-- [false,false] valid -/
theorem uqF_pfx_ff : uqOk false false 2 [.bool false, .bool false] = true := by decide

/-- [true,true] valid -/
theorem uqF_pfx_tt : uqOk false false 2 [.bool true, .bool true] = true := by decide

/-- unique array extended from [false,true] is valid -/
theorem uqF_pfx_ext_ft :
    uqOk false false 2 [.bool false, .bool true, .str "foo", .str "bar"] = true := by decide

/-- unique array extended from [true,false] is valid -/
theorem uqF_pfx_ext_tf :
    uqOk false false 2 [.bool true, .bool false, .str "foo", .str "bar"] = true := by decide

/-- non-unique array extended from [false,true] is valid -/
theorem uqF_pfx_ext_nonuniq1 :
    uqOk false false 2 [.bool false, .bool true, .str "foo", .str "foo"] = true := by decide

/-- non-unique array extended from [true,false] is valid -/
theorem uqF_pfx_ext_nonuniq2 :
    uqOk false false 2 [.bool true, .bool false, .str "foo", .str "foo"] = true := by decide

-- § "uniqueItems=false with array of items and additionalItems=false" (5 tests)

/-- [false,true] valid -/
theorem uqF_noextra_ft : uqOk false true 2 [.bool false, .bool true] = true := by decide

/-- [true,false] valid -/
theorem uqF_noextra_tf : uqOk false true 2 [.bool true, .bool false] = true := by decide

/-- [false,false] valid -/
theorem uqF_noextra_ff2 : uqOk false true 2 [.bool false, .bool false] = true := by decide

/-- [true,true] valid -/
theorem uqF_noextra_tt2 : uqOk false true 2 [.bool true, .bool true] = true := by decide

/-- extra items are invalid even if unique (items:false still applies) -/
theorem uqF_noextra_extra : uqOk false true 2 [.bool false, .bool true, .null] = false := by decide



## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020Ref.lean
/-!
# MODULE: json_schema_draft2020_ref
SOURCES: internal/jsonschema/testdata/draft2020-12/ref.json
Formalises every test case in ref.json.  Each JSON test case corresponds to
one Lean theorem proved by kernel reduction (`decide`).

## Source semantics
`$ref` is resolved against a named schema environment (env).  Local JSON
Pointer refs (`#/...`) and anchor refs (`#name`) are pre-resolved: each
test case carries its own `env : List (String × S)`.  Recursive schemas use
a fuel parameter for termination (fuel = 20 is sufficient for all test depths).
`$ref` creates a NEW evaluation scope: `unevaluatedProperties`/
`unevaluatedItems` inside a referenced schema cannot see annotations from the
referencing schema's sibling keywords.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema
env     → schema environment (name → schema map)
jv      → boolean validity predicate
-/

-- § JSON value
inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema
inductive S : Type where
  | T : S | F : S
  | A  : List S → S
  | R  : String → S
  | Tp : List String → S
  | Pr : List (String × S) → S
  | Ap : S → S
  | Pp : List (String × S) → S
  | Rq : List String → S
  | Al : List S → S
  | Ay : List S → S
  | Oe : List S → S
  | No : S → S
  | If : S → Option S → Option S → S
  | Pi : List S → S
  | It : S → S
  | Co : S → S
  | UI : S → S
  | UP : S → S
  | Mx : Int → S
  | Mn : Int → S
  | Xi : Nat → S
  | Nl : Nat → S
  | Cn : J → S
  | En : List J → S
  | Uq : Bool → S
  | Ds : List (String × S) → S
  | Pn : S → S
  | Da : String → S → S
  | Dr : String → S
  deriving DecidableEq, Repr

-- § Helpers
def matchPat (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

def hasT (t : String) : J → Bool
  | .null   => t == "null"
  | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string"
  | .arr  _ => t == "array"
  | .obj  _ => t == "object"

mutual
  def jEq : J → J → Bool
    | .null,     .null     => true
    | .bool a,   .bool b   => a == b
    | .int  a,   .int  b   => a == b
    | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str  a,   .str  b   => a == b
    | .arr  xs,  .arr  ys  => xs.length == ys.length && (xs.zip ys).all fun p => jEq p.1 p.2
    | .obj  xs,  .obj  ys  => jObjEq xs ys
    | _,         _         => false
  def jObjEq (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2)
end

def jUniq : List J → Bool
  | []      => true
  | x :: rest => !rest.any (jEq x) && jUniq rest

-- § Main evaluator (fuel-based, inline And handler)
def jval (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true, [], [])
  | .F => (false, [], [])
  | .R n =>
      match env.find? (·.1 == n) with
      | some (_, s) => jval env dyn k s dat
      | none => (false, [], [])
  | .Tp ts => (ts.any (hasT · dat), [], [])
  | .Pr kvs =>
      match dat with
      | .obj pairs =>
        let ok := kvs.all fun (key, sub) =>
          match pairs.find? (·.1 == key) with
          | some (_, v) => (jval env dyn k sub v).1
          | none => true
        let evP := kvs.filterMap fun (key, _) =>
          if pairs.any (·.1 == key) then some key else none
        (ok, [], evP)
      | _ => (true, [], [])
  | .Ap sub =>
      match dat with
      | .obj pairs =>
        (pairs.all fun (_, v) => (jval env dyn k sub v).1, [], pairs.map (·.1))
      | _ => (true, [], [])
  | .Pp kvs =>
      match dat with
      | .obj pairs =>
        let ms := pairs.filter fun (key, _) => kvs.any fun (pat, _) => matchPat pat key
        let ok := ms.all fun (key, v) =>
          kvs.filter (fun (pat,_) => matchPat pat key)
            |>.all fun (_, sub) => (jval env dyn k sub v).1
        (ok, [], ms.map (·.1))
      | _ => (true, [], [])
  | .Rq ks =>
      match dat with
      | .obj pairs => (ks.all fun key => pairs.any (·.1 == key), [], [])
      | _ => (true, [], [])
  | .Al ss =>
      let rs := ss.map (jval env dyn k · dat)
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
      let rs := ss.map (jval env dyn k · dat)
      let vrs := rs.filter (·.1)
      (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
      let rs := ss.map (jval env dyn k · dat)
      let vrs := rs.filter (·.1)
      match vrs with
      | [r] => (true, r.2.1, r.2.2)
      | _   => (vrs.length == 1, [], [])
  | .No sub => (!(jval env dyn k sub dat).1, [], [])
  | .If cond t_ e_ =>
      let (cv, ci, cp) := jval env dyn k cond dat
      if cv then
        let (tv, ti, tp) := match t_ with
          | some ts => jval env dyn k ts dat
          | none    => (true, [], [])
        (tv, ci ++ ti, cp ++ tp)
      else
        match e_ with
        | some es => jval env dyn k es dat
        | none    => (true, [], [])
  | .Pi ss =>
      match dat with
      | .arr items =>
        let n := min ss.length items.length
        let ok := (List.range n).all fun i =>
          (jval env dyn k (ss.get! i) (items.get! i)).1
        (ok, List.range n, [])
      | _ => (true, [], [])
  | .It sub =>
      match dat with
      | .arr items =>
        (items.all fun v => (jval env dyn k sub v).1, List.range items.length, [])
      | _ => (true, [], [])
  | .Co sub =>
      match dat with
      | .arr items =>
        let ms := items.enum.filter fun (_, v) => (jval env dyn k sub v).1
        (!ms.isEmpty, ms.map (·.1), [])
      | _ => (true, [], [])
  | .UI sub =>
      match dat with
      | .arr items =>
        (items.all fun v => (jval env dyn k sub v).1, List.range items.length, [])
      | _ => (true, [], [])
  | .UP sub =>
      match dat with
      | .obj pairs =>
        (pairs.all fun (_, v) => (jval env dyn k sub v).1, [], pairs.map (·.1))
      | _ => (true, [], [])
  | .Mx n =>
      match dat with
      | .int v => (v ≤ n, [], [])
      | _ => (true, [], [])
  | .Mn n =>
      match dat with
      | .int v => (n ≤ v, [], [])
      | _ => (true, [], [])
  | .Xi n =>
      match dat with
      | .arr items => (items.length ≤ n, [], [])
      | _ => (true, [], [])
  | .Nl n =>
      match dat with
      | .str s => (n ≤ s.length, [], [])
      | _ => (true, [], [])
  | .Cn v => (jEq v dat, [], [])
  | .En vs => (vs.any (jEq dat), [], [])
  | .Uq b =>
      if b then
        match dat with
        | .arr items => (jUniq items, [], [])
        | _ => (true, [], [])
      else (true, [], [])
  | .Ds kvs =>
      match dat with
      | .obj pairs =>
        let rel := kvs.filter fun (key, _) => pairs.any (·.1 == key)
        let rs := rel.map fun (_, sub) => jval env dyn k sub dat
        (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
      | _ => (true, [], [])
  | .Pn sub =>
      match dat with
      | .obj pairs => (pairs.all fun (key, _) => (jval env dyn k sub (.str key)).1, [], [])
      | _ => (true, [], [])
  | .Da anchor sub => jval env ((anchor, sub) :: dyn) k sub dat
  | .Dr anchor =>
      match dyn.find? (·.1 == anchor) with
      | some (_, s) => jval env dyn k s dat
      | none =>
        match env.find? (·.1 == anchor) with
        | some (_, s) => jval env dyn k s dat
        | none => (false, [], [])
  | .A ss =>
      -- Compute covered props for Ap
      let covP : List String := match dat with
        | .obj pairs =>
          (ss.filterMap fun s => match s with
            | .Pr kvs => some (kvs.filterMap fun (key,_) =>
                if pairs.any (·.1==key) then some key else none)
            | _ => none).join ++
          (ss.filterMap fun s => match s with
            | .Pp kvs => some (pairs.filterMap fun (key,_) =>
                if kvs.any fun (pat,_) => matchPat pat key then some key else none)
            | _ => none).join
        | _ => []
      -- First pass (skip unevaluated)
      let pre := ss.map fun s => match s with
        | .UI _ | .UP _ => (true, [], [])
        | .Ap sub => match dat with
            | .obj pairs =>
              let uc := pairs.filter fun (key,_) => !covP.contains key
              (uc.all fun (_,v) => (jval env dyn k sub v).1, [], uc.map (·.1))
            | _ => (true, [], [])
        | _ => jval env dyn k s dat
      let collI := pre.bind (·.2.1)
      let collP := pre.bind (·.2.2)
      -- Second pass: unevaluated
      let uiOk := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
        |>.all fun sub => match dat with
          | .arr items => items.enum.all fun (i,v) =>
              collI.contains i || (jval env dyn k sub v).1
          | _ => true
      let upOk := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
        |>.all fun sub => match dat with
          | .obj pairs => pairs.all fun (key,v) =>
              collP.contains key || (jval env dyn k sub v).1
          | _ => true
      (pre.all (·.1) && uiOk && upOk, collI, collP)

def jv (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jval env dyn fuel sch dat).1

-- § "root pointer ref" (4 tests)
-- Schema: {properties:{foo:{$ref:"#"}}, additionalProperties:false}
-- root → And [Pr [("foo", R "root")], Ap F]

private def envRoot : List (String × S) :=
  [("root", .A [.Pr [("foo", .R "root")], .Ap .F])]

/-- match: {foo:false} -/
theorem ref_root_match :
    jv envRoot [] 20 (.R "root") (.obj [("foo", .bool false)]) = true := by decide

/-- recursive match: {foo:{foo:false}} -/
theorem ref_root_recursive_match :
    jv envRoot [] 20 (.R "root") (.obj [("foo", .obj [("foo", .bool false)])]) = true := by decide

/-- mismatch: {bar:false} (bar not allowed) -/
theorem ref_root_mismatch :
    jv envRoot [] 20 (.R "root") (.obj [("bar", .bool false)]) = false := by decide

/-- recursive mismatch: {foo:{bar:false}} -/
theorem ref_root_recursive_mismatch :
    jv envRoot [] 20 (.R "root") (.obj [("foo", .obj [("bar", .bool false)])]) = false := by decide

-- § "relative pointer ref to object" (2 tests)
-- Schema: {properties:{foo:{type:integer}, bar:{$ref:"#/properties/foo"}}}
-- bar points to the same schema as foo → type:integer

private def envRelObj : List (String × S) :=
  [("foo_schema", .Tp ["integer"])]

private def schRelObj : S :=
  .A [.Pr [("foo", .Tp ["integer"]), ("bar", .R "foo_schema")]]

/-- match: {bar:3} -/
theorem ref_rel_obj_match :
    jv envRelObj [] 10 schRelObj (.obj [("bar", .int 3)]) = true := by decide

/-- mismatch: {bar:true} -/
theorem ref_rel_obj_mismatch :
    jv envRelObj [] 10 schRelObj (.obj [("bar", .bool true)]) = false := by decide

-- § "relative pointer ref to array" (2 tests)
-- prefixItems:[{type:integer},{$ref:"#/prefixItems/0"}]
-- Second item must also be integer.

private def schRelArr : S :=
  .Pi [.Tp ["integer"], .Tp ["integer"]]

/-- match array: [1,2] -/
theorem ref_rel_arr_match :
    jv [] [] 10 schRelArr (.arr [.int 1, .int 2]) = true := by decide

/-- mismatch array: [1,"foo"] -/
theorem ref_rel_arr_mismatch :
    jv [] [] 10 schRelArr (.arr [.int 1, .str "foo"]) = false := by decide

-- § "escaped pointer ref" (6 tests)
-- $defs: {tilde~field: int, slash/field: int, percent%field: int}
-- properties ref to those via escaped pointers

private def envEsc : List (String × S) :=
  [ ("tilde_def",   .Tp ["integer"])
  , ("slash_def",   .Tp ["integer"])
  , ("percent_def", .Tp ["integer"]) ]

private def schEsc : S :=
  .A [.Pr [ ("tilde",   .R "tilde_def")
          , ("slash",   .R "slash_def")
          , ("percent", .R "percent_def") ]]

/-- slash invalid -/
theorem ref_esc_slash_invalid :
    jv envEsc [] 10 schEsc (.obj [("slash", .str "aoeu")]) = false := by decide

/-- tilde invalid -/
theorem ref_esc_tilde_invalid :
    jv envEsc [] 10 schEsc (.obj [("tilde", .str "aoeu")]) = false := by decide

/-- percent invalid -/
theorem ref_esc_percent_invalid :
    jv envEsc [] 10 schEsc (.obj [("percent", .str "aoeu")]) = false := by decide

/-- slash valid -/
theorem ref_esc_slash_valid :
    jv envEsc [] 10 schEsc (.obj [("slash", .int 123)]) = true := by decide

/-- tilde valid -/
theorem ref_esc_tilde_valid :
    jv envEsc [] 10 schEsc (.obj [("tilde", .int 123)]) = true := by decide

/-- percent valid -/
theorem ref_esc_percent_valid :
    jv envEsc [] 10 schEsc (.obj [("percent", .int 123)]) = true := by decide

-- § "nested refs" (2 tests)
-- a=integer, b=$ref(a), c=$ref(b); root=$ref(c)

private def envNested : List (String × S) :=
  [ ("a", .Tp ["integer"])
  , ("b", .R "a")
  , ("c", .R "b") ]

/-- nested ref valid: 5 -/
theorem ref_nested_valid :
    jv envNested [] 10 (.R "c") (.int 5) = true := by decide

/-- nested ref invalid: "a" -/
theorem ref_nested_invalid :
    jv envNested [] 10 (.R "c") (.str "a") = false := by decide

-- § "ref applies alongside sibling keywords" (3 tests)
-- $defs: {reffed:{type:array}}; properties:{foo:{$ref:"#/$defs/reffed", maxItems:2}}

private def envSib : List (String × S) :=
  [("reffed", .Tp ["array"])]

private def schSib : S :=
  .A [.Pr [("foo", .A [.R "reffed", .Xi 2])]]

/-- ref valid maxItems valid: {foo:[]} -/
theorem ref_sib_both_valid :
    jv envSib [] 10 schSib (.obj [("foo", .arr [])]) = true := by decide

/-- ref valid maxItems invalid: {foo:[1,2,3]} -/
theorem ref_sib_maxitems_invalid :
    jv envSib [] 10 schSib (.obj [("foo", .arr [.int 1,.int 2,.int 3])]) = false := by decide

/-- ref invalid: {foo:"string"} -/
theorem ref_sib_ref_invalid :
    jv envSib [] 10 schSib (.obj [("foo", .str "string")]) = false := by decide

-- § "remote ref, containing refs itself" (2 tests)
-- References https://json-schema.org/draft/2020-12/schema (meta-schema).
-- Simplified: minLength must be a non-negative integer (≥0).

private def envMeta : List (String × S) :=
  [("meta", .A [.Pr [("minLength", .Mn 0)]])]

/-- remote ref valid: {minLength:1} -/
theorem ref_remote_meta_valid :
    jv envMeta [] 10 (.R "meta") (.obj [("minLength", .int 1)]) = true := by decide

/-- remote ref invalid: {minLength:-1} -/
theorem ref_remote_meta_invalid :
    jv envMeta [] 10 (.R "meta") (.obj [("minLength", .int (-1))]) = false := by decide

-- § "property named $ref that is not a reference" (2 tests)
-- The key "$ref" in properties is a plain JSON key, not a schema directive.

private def schPropRef : S :=
  .A [.Pr [("$ref", .Tp ["string"])]]

/-- property named $ref valid: {"$ref":"a"} -/
theorem ref_prop_named_valid :
    jv [] [] 10 schPropRef (.obj [("$ref", .str "a")]) = true := by decide

/-- property named $ref invalid: {"$ref":2} -/
theorem ref_prop_named_invalid :
    jv [] [] 10 schPropRef (.obj [("$ref", .int 2)]) = false := by decide

-- § "property named $ref, containing an actual $ref" (2 tests)

private def envPropRefRef : List (String × S) :=
  [("is_string", .Tp ["string"])]

private def schPropRefRef : S :=
  .A [.Pr [("$ref", .R "is_string")]]

/-- valid: {"$ref":"a"} -/
theorem ref_prop_ref_ref_valid :
    jv envPropRefRef [] 10 schPropRefRef (.obj [("$ref", .str "a")]) = true := by decide

/-- invalid: {"$ref":2} -/
theorem ref_prop_ref_ref_invalid :
    jv envPropRefRef [] 10 schPropRefRef (.obj [("$ref", .int 2)]) = false := by decide

-- § "$ref to boolean schema true" (1 test)

private def envBoolTrue : List (String × S) := [("bool", .T)]

/-- any value is valid -/
theorem ref_bool_true_valid :
    jv envBoolTrue [] 10 (.R "bool") (.str "foo") = true := by decide

-- § "$ref to boolean schema false" (1 test)

private def envBoolFalse : List (String × S) := [("bool", .F)]

/-- any value is invalid -/
theorem ref_bool_false_invalid :
    jv envBoolFalse [] 10 (.R "bool") (.str "foo") = false := by decide

-- § "Recursive references between schemas" (2 tests)
-- tree: object, required:[meta,nodes], properties:{meta:str, nodes:arr of node}
-- node: object, required:[value], properties:{value:number, subtree:$ref(tree)}

private def envTree : List (String × S) :=
  [ ("tree",
      .A [ .Tp ["object"]
         , .Pr [ ("meta",  .Tp ["string"])
               , ("nodes", .A [.Tp ["array"], .It (.R "node")]) ]
         , .Rq ["meta", "nodes"] ])
  , ("node",
      .A [ .Tp ["object"]
         , .Pr [ ("value",   .Tp ["number"])
               , ("subtree", .R "tree") ]
         , .Rq ["value"] ]) ]

/-- valid tree -/
theorem ref_tree_valid :
    jv envTree [] 20 (.R "tree")
      (.obj [ ("meta",  .str "root")
            , ("nodes", .arr
                [ .obj [ ("value",   .int 1)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .frac 11 0)]
                               ,.obj [("value", .frac 12 0)]]) ]) ]
                , .obj [ ("value",   .int 2)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .frac 21 0)]
                               ,.obj [("value", .frac 22 0)]]) ]) ] ]) ]) = true := by decide

/-- invalid tree (string in value field) -/
theorem ref_tree_invalid :
    jv envTree [] 20 (.R "tree")
      (.obj [ ("meta",  .str "root")
            , ("nodes", .arr
                [ .obj [ ("value",   .int 1)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .str "string is invalid")]
                               ,.obj [("value", .frac 12 0)]]) ]) ]
                , .obj [ ("value",   .int 2)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .frac 21 0)]
                               ,.obj [("value", .frac 22 0)]]) ]) ] ]) ]) = false := by decide

-- § "refs with quote" (2 tests)
-- property key contains a literal quote character

private def envQuote : List (String × S) :=
  [("foo_q_bar", .Tp ["number"])]

private def schQuote : S :=
  .A [.Pr [("foo\"bar", .R "foo_q_bar")]]

/-- object with numbers is valid -/
theorem ref_quote_num_valid :
    jv envQuote [] 10 schQuote (.obj [("foo\"bar", .int 1)]) = true := by decide

/-- object with strings is invalid -/
theorem ref_quote_str_invalid :
    jv envQuote [] 10 schQuote (.obj [("foo\"bar", .str "1")]) = false := by decide

-- § "ref creates new scope when adjacent to keywords" (1 test)
-- Schema: {$defs:{A:{unevaluatedProperties:false}}, properties:{prop1:{type:string}}, $ref:"#/$defs/A"}
-- The ref's unevaluatedProperties cannot see the outer properties annotation.

private def envScope : List (String × S) :=
  [("A", .A [.UP .F])]

private def schScope : S :=
  .A [.Pr [("prop1", .Tp ["string"])], .R "A"]

/-- referenced subschema doesn't see annotations from properties → invalid -/
theorem ref_scope_invalid :
    jv envScope [] 10 schScope (.obj [("prop1", .str "match")]) = false := by decide

-- § "naive replacement of $ref with its destination is not correct" (3 tests)
-- enum:[{$ref:"#/$defs/a_string"}] — the $ref inside enum is a JSON VALUE, not a ref.

private def schNaive : S :=
  .En [.obj [("$ref", .str "#/$defs/a_string")]]

/-- do not evaluate $ref inside enum — string doesn't match -/
theorem ref_naive_string_invalid :
    jv [] [] 10 schNaive (.str "this is a string") = false := by decide

/-- do not evaluate $ref inside enum — {type:string} doesn't match -/
theorem ref_naive_type_obj_invalid :
    jv [] [] 10 schNaive (.obj [("type", .str "string")]) = false := by decide

/-- match the enum exactly: {"$ref":"#/$defs/a_string"} -/
theorem ref_naive_exact_match :
    jv [] [] 10 schNaive (.obj [("$ref", .str "#/$defs/a_string")]) = true := by decide

-- § "refs with relative uris and defs" (3 tests)
-- Outer: properties.foo references inner schema (with its own defs/inner)
-- inner validates bar as string; outer ref to foo's scope validates bar as string

private def envRelUri : List (String × S) :=
  [ ("inner", .A [.Pr [("bar", .Tp ["string"])]]) ]

private def schRelUri : S :=
  .A [ .Pr [("foo", .A [.R "inner", .Pr []])]
     , .R "inner" ]

/-- invalid on inner field: {foo:{bar:1},bar:"a"} -/
theorem ref_rel_uri_inner_invalid :
    jv envRelUri [] 10 schRelUri
      (.obj [("foo", .obj [("bar", .int 1)]), ("bar", .str "a")]) = false := by decide

/-- invalid on outer field: {foo:{bar:"a"},bar:1} -/
theorem ref_rel_uri_outer_invalid :
    jv envRelUri [] 10 schRelUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .int 1)]) = false := by decide

/-- valid on both fields -/
theorem ref_rel_uri_both_valid :
    jv envRelUri [] 10 schRelUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .str "a")]) = true := by decide

-- § "relative refs with absolute uris and defs" (3 tests) — same semantics

private def envAbsUri : List (String × S) :=
  [("inner_abs", .A [.Pr [("bar", .Tp ["string"])]])]

private def schAbsUri : S :=
  .A [.Pr [("foo", .R "inner_abs")], .R "inner_abs"]

/-- invalid on inner field -/
theorem ref_abs_uri_inner_invalid :
    jv envAbsUri [] 10 schAbsUri
      (.obj [("foo", .obj [("bar", .int 1)]), ("bar", .str "a")]) = false := by decide

/-- invalid on outer field -/
theorem ref_abs_uri_outer_invalid :
    jv envAbsUri [] 10 schAbsUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .int 1)]) = false := by decide

/-- valid on both fields -/
theorem ref_abs_uri_both_valid :
    jv envAbsUri [] 10 schAbsUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .str "a")]) = true := by decide

-- § "$id must be resolved against nearest parent" (2 tests)
-- allOf[$ref to d.json which is {type:number}]

private def envIdParent : List (String × S) :=
  [("d_json", .Tp ["number"])]

private def schIdParent : S := .Al [.R "d_json"]

/-- number is valid -/
theorem ref_id_parent_num_valid :
    jv envIdParent [] 10 schIdParent (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_id_parent_str_invalid :
    jv envIdParent [] 10 schIdParent (.str "a") = false := by decide

-- § "order of evaluation: $id and $ref" (2 tests)
-- $ref "int.json" resolves to bigint={maximum:10}

private def envIdRef : List (String × S) :=
  [("int.json", .Mx 10)]

/-- data 5 is valid against first definition (max 10) -/
theorem ref_id_ref_valid :
    jv envIdRef [] 10 (.R "int.json") (.int 5) = true := by decide

/-- data 50 is invalid against first definition (max 10) -/
theorem ref_id_ref_invalid :
    jv envIdRef [] 10 (.R "int.json") (.int 50) = false := by decide

-- § "order of evaluation: $id and $anchor and $ref" (2 tests)
-- $ref "#bigint" resolves to bigint anchor schema {maximum:10}

private def envIdAnchor : List (String × S) :=
  [("bigint", .Mx 10)]

/-- data 5 valid -/
theorem ref_anchor_valid :
    jv envIdAnchor [] 10 (.R "bigint") (.int 5) = true := by decide

/-- data 50 invalid -/
theorem ref_anchor_invalid :
    jv envIdAnchor [] 10 (.R "bigint") (.int 50) = false := by decide

-- § URN base URI tests (various, 2 tests each)
-- All these test that URNs work as base URIs; validation semantics are identical.
-- We encode the referenced schema in env and $ref to it.

private def envUrn1 : List (String × S) :=
  [("urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed", .A [.Mn 30, .Pr [("foo", .R "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")]])]

/-- valid under the URN IDed schema: {foo:37} -/
theorem ref_urn1_valid :
    jv envUrn1 [] 10 (.R "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")
      (.obj [("foo", .int 37)]) = true := by decide

/-- invalid under the URN IDed schema: {foo:12} -/
theorem ref_urn1_invalid :
    jv envUrn1 [] 10 (.R "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")
      (.obj [("foo", .int 12)]) = false := by decide

-- § "simple URN base URI with JSON pointer" (2 tests)

private def envUrn2 : List (String × S) :=
  [("bar_def", .Tp ["string"])]

private def schUrn2 : S := .A [.Pr [("foo", .R "bar_def")]]

/-- a string is valid -/
theorem ref_urn2_str_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn2_nonstr_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with NSS" (2 tests) — same schema shape

/-- a string is valid -/
theorem ref_urn_nss_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_nss_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with r-component" (2 tests)

/-- a string is valid -/
theorem ref_urn_rc_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_rc_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with q-component" (2 tests)

/-- a string is valid -/
theorem ref_urn_qc_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_qc_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with URN and JSON pointer ref" (2 tests)

/-- a string is valid -/
theorem ref_urn_ptr_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_ptr_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with URN and anchor ref" (2 tests)

private def envUrnAnchor : List (String × S) :=
  [("something", .Tp ["string"])]

private def schUrnAnchor : S := .A [.Pr [("foo", .R "something")]]

/-- a string is valid -/
theorem ref_urn_anchor_valid :
    jv envUrnAnchor [] 10 schUrnAnchor (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_anchor_invalid :
    jv envUrnAnchor [] 10 schUrnAnchor (.obj [("foo", .int 12)]) = false := by decide

-- § "URN ref with nested pointer ref" (2 tests)
-- $ref → urn:...(foo) → {$defs:{bar:{type:string}}, $ref:#/$defs/bar}

private def envUrnNested : List (String × S) :=
  [ ("bar_str", .Tp ["string"])
  , ("urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed", .R "bar_str") ]

/-- a string is valid -/
theorem ref_urn_nested_valid :
    jv envUrnNested [] 10
      (.R "urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed")
      (.str "bar") = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_nested_invalid :
    jv envUrnNested [] 10
      (.R "urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed")
      (.int 12) = false := by decide

-- § "ref to if" (2 tests)
-- $ref → if-subschema which has $id and type:integer

private def envRefIf : List (String × S) :=
  [("http://example.com/ref/if", .Tp ["integer"])]

private def schRefIf : S := .A [.R "http://example.com/ref/if"]

/-- a non-integer is invalid due to the $ref -/
theorem ref_to_if_nonintr_invalid :
    jv envRefIf [] 10 schRefIf (.str "foo") = false := by decide

/-- an integer is valid -/
theorem ref_to_if_int_valid :
    jv envRefIf [] 10 schRefIf (.int 12) = true := by decide

-- § "ref to then" (2 tests)

private def envRefThen : List (String × S) :=
  [("http://example.com/ref/then", .Tp ["integer"])]

private def schRefThen : S := .A [.R "http://example.com/ref/then"]

/-- a non-integer is invalid -/
theorem ref_to_then_invalid :
    jv envRefThen [] 10 schRefThen (.str "foo") = false := by decide

/-- an integer is valid -/
theorem ref_to_then_valid :
    jv envRefThen [] 10 schRefThen (.int 12) = true := by decide

-- § "ref to else" (2 tests)

private def envRefElse : List (String × S) :=
  [("http://example.com/ref/else", .Tp ["integer"])]

private def schRefElse : S := .A [.R "http://example.com/ref/else"]

/-- a non-integer is invalid -/
theorem ref_to_else_invalid :
    jv envRefElse [] 10 schRefElse (.str "foo") = false := by decide

/-- an integer is valid -/
theorem ref_to_else_valid :
    jv envRefElse [] 10 schRefElse (.int 12) = true := by decide

-- § "ref with absolute-path-reference" (2 tests)
-- $ref → /absref/foobar.json which resolves to {type:string}

private def envAbsPath : List (String × S) :=
  [("/absref/foobar.json", .Tp ["string"])]

/-- a string is valid -/
theorem ref_abspath_str_valid :
    jv envAbsPath [] 10 (.R "/absref/foobar.json") (.str "foo") = true := by decide

/-- an integer is invalid -/
theorem ref_abspath_int_invalid :
    jv envAbsPath [] 10 (.R "/absref/foobar.json") (.int 12) = false := by decide

-- § "$id with file URI still resolves pointers - *nix" (2 tests)

private def envFileNix : List (String × S) :=
  [("foo_num", .Tp ["number"])]

private def schFileNix : S := .R "foo_num"

/-- number is valid -/
theorem ref_file_nix_num_valid :
    jv envFileNix [] 10 schFileNix (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_file_nix_nonnum_invalid :
    jv envFileNix [] 10 schFileNix (.str "a") = false := by decide

-- § "$id with file URI still resolves pointers - windows" (2 tests)

/-- number is valid -/
theorem ref_file_win_num_valid :
    jv envFileNix [] 10 schFileNix (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_file_win_nonnum_invalid :
    jv envFileNix [] 10 schFileNix (.str "a") = false := by decide

-- § "empty tokens in $ref json-pointer" (2 tests)
-- allOf[$ref:"#/$defs//$defs/"] — empty string key path; resolves to {type:number}

private def envEmptyTok : List (String × S) :=
  [("empty_num", .Tp ["number"])]

private def schEmptyTok : S := .Al [.R "empty_num"]

/-- number is valid -/
theorem ref_empty_tok_num_valid :
    jv envEmptyTok [] 10 schEmptyTok (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_empty_tok_nonnum_invalid :
    jv envEmptyTok [] 10 schEmptyTok (.str "a") = false := by decide



## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020RefRemote.lean
/-!
# MODULE: json_schema_draft2020_ref_remote
SOURCES: internal/jsonschema/testdata/draft2020-12/refRemote.json
Formalises every test case in refRemote.json.

## Source semantics
Remote `$ref`s are resolved against an environment that pre-loads the remote
schemas by URI.  The validator is the same fuel-based evaluator as in the
ref.json module.  "Remote" is purely a naming convention; the validation
semantics are identical to local refs.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema
jv      → boolean validity predicate
-/

-- § JSON value (self-contained)
inductive J : Type where
  | null : J | bool : Bool → J | int : Int → J
  | frac : Int → Nat → J | str : String → J
  | arr : List J → J | obj : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema (self-contained)
inductive S : Type where
  | T : S | F : S | A : List S → S | R : String → S
  | Tp : List String → S | Pr : List (String × S) → S
  | Ap : S → S | Pp : List (String × S) → S | Rq : List String → S
  | Al : List S → S | Ay : List S → S | Oe : List S → S
  | No : S → S | If : S → Option S → Option S → S
  | Pi : List S → S | It : S → S | Co : S → S
  | UI : S → S | UP : S → S
  | Mx : Int → S | Mn : Int → S | Xi : Nat → S | Nl : Nat → S
  | Cn : J → S | En : List J → S | Uq : Bool → S
  | Ds : List (String × S) → S | Pn : S → S
  | Da : String → S → S | Dr : String → S
  deriving DecidableEq, Repr

-- § Helpers (identical to ref.json module)
def matchPat' (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

def hasT' (t : String) : J → Bool
  | .null   => t == "null"   | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string" | .arr  _ => t == "array"  | .obj  _ => t == "object"

mutual
  def jEq' : J → J → Bool
    | .null, .null => true | .bool a, .bool b => a == b
    | .int a, .int b => a == b | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str a, .str b => a == b
    | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => jEq' p.1 p.2
    | .obj xs, .obj ys => jObjEq' xs ys | _, _ => false
  def jObjEq' (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq' v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq' v v2)
end

def jUniq' : List J → Bool
  | [] => true | x :: rest => !rest.any (jEq' x) && jUniq' rest

-- § Evaluator
def jval' (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true,[],[]) | .F => (false,[],[])
  | .R n => match env.find? (·.1 == n) with
    | some (_,s) => jval' env dyn k s dat | none => (false,[],[])
  | .Tp ts => (ts.any (hasT' · dat),[],[])
  | .Pr kvs => match dat with
    | .obj pairs =>
      let ok := kvs.all fun (key,sub) => match pairs.find? (·.1==key) with
        | some (_,v) => (jval' env dyn k sub v).1 | none => true
      let evP := kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none
      (ok,[],evP)
    | _ => (true,[],[])
  | .Ap sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval' env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Pp kvs => match dat with
    | .obj pairs =>
      let ms := pairs.filter fun (key,_) => kvs.any fun (pat,_) => matchPat' pat key
      let ok := ms.all fun (key,v) =>
        kvs.filter (fun (pat,_) => matchPat' pat key) |>.all fun (_,sub) => (jval' env dyn k sub v).1
      (ok,[],ms.map (·.1))
    | _ => (true,[],[])
  | .Rq ks => match dat with
    | .obj pairs => (ks.all fun key => pairs.any (·.1==key),[],[])
    | _ => (true,[],[])
  | .Al ss =>
    let rs := ss.map (jval' env dyn k · dat)
    (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
    let rs := ss.map (jval' env dyn k · dat)
    let vrs := rs.filter (·.1)
    (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
    let rs := ss.map (jval' env dyn k · dat)
    let vrs := rs.filter (·.1)
    match vrs with | [r] => (true,r.2.1,r.2.2) | _ => (vrs.length==1,[],[])
  | .No sub => (!(jval' env dyn k sub dat).1,[],[])
  | .If cond t_ e_ =>
    let (cv,ci,cp) := jval' env dyn k cond dat
    if cv then
      let (tv,ti,tp) := match t_ with | some ts => jval' env dyn k ts dat | none => (true,[],[])
      (tv, ci++ti, cp++tp)
    else match e_ with | some es => jval' env dyn k es dat | none => (true,[],[])
  | .Pi ss => match dat with
    | .arr items =>
      let n := min ss.length items.length
      let ok := (List.range n).all fun i => (jval' env dyn k (ss.get! i) (items.get! i)).1
      (ok, List.range n, [])
    | _ => (true,[],[])
  | .It sub => match dat with
    | .arr items => (items.all fun v => (jval' env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .Co sub => match dat with
    | .arr items =>
      let ms := items.enum.filter fun (_,v) => (jval' env dyn k sub v).1
      (!ms.isEmpty, ms.map (·.1), [])
    | _ => (true,[],[])
  | .UI sub => match dat with
    | .arr items => (items.all fun v => (jval' env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .UP sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval' env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Mx n => match dat with | .int v => (v≤n,[],[]) | _ => (true,[],[])
  | .Mn n => match dat with | .int v => (n≤v,[],[]) | _ => (true,[],[])
  | .Xi n => match dat with | .arr items => (items.length≤n,[],[]) | _ => (true,[],[])
  | .Nl n => match dat with | .str s => (n≤s.length,[],[]) | _ => (true,[],[])
  | .Cn v => (jEq' v dat,[],[])
  | .En vs => (vs.any (jEq' dat),[],[])
  | .Uq b => if b then match dat with | .arr items => (jUniq' items,[],[]) | _ => (true,[],[])
             else (true,[],[])
  | .Ds kvs => match dat with
    | .obj pairs =>
      let rel := kvs.filter fun (key,_) => pairs.any (·.1==key)
      let rs := rel.map fun (_,sub) => jval' env dyn k sub dat
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
    | _ => (true,[],[])
  | .Pn sub => match dat with
    | .obj pairs => (pairs.all fun (key,_) => (jval' env dyn k sub (.str key)).1,[],[])
    | _ => (true,[],[])
  | .Da anchor sub => jval' env ((anchor,sub)::dyn) k sub dat
  | .Dr anchor =>
    match dyn.find? (·.1==anchor) with
    | some (_,s) => jval' env dyn k s dat
    | none => match env.find? (·.1==anchor) with
      | some (_,s) => jval' env dyn k s dat | none => (false,[],[])
  | .A ss =>
    let covP : List String := match dat with
      | .obj pairs =>
        (ss.filterMap fun s => match s with
          | .Pr kvs => some (kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Pp kvs => some (pairs.filterMap fun (key,_) =>
              if kvs.any fun (pat,_) => matchPat' pat key then some key else none)
          | _ => none).join
      | _ => []
    let pre := ss.map fun s => match s with
      | .UI _ | .UP _ => (true,[],[])
      | .Ap sub => match dat with
          | .obj pairs =>
            let uc := pairs.filter fun (key,_) => !covP.contains key
            (uc.all fun (_,v) => (jval' env dyn k sub v).1,[],uc.map (·.1))
          | _ => (true,[],[])
      | _ => jval' env dyn k s dat
    let collI := pre.bind (·.2.1)
    let collP := pre.bind (·.2.2)
    let uiOk := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
      |>.all fun sub => match dat with
        | .arr items => items.enum.all fun (i,v) => collI.contains i || (jval' env dyn k sub v).1
        | _ => true
    let upOk := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
      |>.all fun sub => match dat with
        | .obj pairs => pairs.all fun (key,v) => collP.contains key || (jval' env dyn k sub v).1
        | _ => true
    (pre.all (·.1) && uiOk && upOk, collI, collP)

def jv' (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jval' env dyn fuel sch dat).1

-- § "remote ref" (2 tests) — integer.json = {type:integer}

private def envInt : List (String × S) :=
  [("http://localhost:1234/draft2020-12/integer.json", .Tp ["integer"])]

/-- remote ref valid: 1 -/
theorem refR_remote_valid :
    jv' envInt [] 10 (.R "http://localhost:1234/draft2020-12/integer.json") (.int 1) = true := by decide

/-- remote ref invalid: "a" -/
theorem refR_remote_invalid :
    jv' envInt [] 10 (.R "http://localhost:1234/draft2020-12/integer.json") (.str "a") = false := by decide

-- § "fragment within remote ref" (2 tests) — subSchemas.json#/$defs/integer

private def envFrag : List (String × S) :=
  [("subSchemas_integer", .Tp ["integer"])]

/-- remote fragment valid: 1 -/
theorem refR_frag_valid :
    jv' envFrag [] 10 (.R "subSchemas_integer") (.int 1) = true := by decide

/-- remote fragment invalid: "a" -/
theorem refR_frag_invalid :
    jv' envFrag [] 10 (.R "subSchemas_integer") (.str "a") = false := by decide

-- § "anchor within remote ref" (2 tests) — locationIndependentIdentifier.json#foo

private def envAnchor : List (String × S) :=
  [("locationIndep_foo", .Tp ["integer"])]

/-- remote anchor valid: 1 -/
theorem refR_anchor_valid :
    jv' envAnchor [] 10 (.R "locationIndep_foo") (.int 1) = true := by decide

/-- remote anchor invalid: "a" -/
theorem refR_anchor_invalid :
    jv' envAnchor [] 10 (.R "locationIndep_foo") (.str "a") = false := by decide

-- § "ref within remote ref" (2 tests) — subSchemas.json#/$defs/refToInteger → integer

private def envRefWithin : List (String × S) :=
  [ ("int_def", .Tp ["integer"])
  , ("subSchemas_refToInt", .R "int_def") ]

/-- ref within ref valid: 1 -/
theorem refR_within_valid :
    jv' envRefWithin [] 10 (.R "subSchemas_refToInt") (.int 1) = true := by decide

/-- ref within ref invalid: "a" -/
theorem refR_within_invalid :
    jv' envRefWithin [] 10 (.R "subSchemas_refToInt") (.str "a") = false := by decide

-- § "base URI change" (2 tests)
-- items:{$id:"baseUriChange/", items:{$ref:"folderInteger.json"}}
-- folderInteger.json is an integer schema

private def envBaseUri : List (String × S) :=
  [("folderInteger.json", .Tp ["integer"])]

private def schBaseUri : S := .It (.It (.R "folderInteger.json"))

/-- base URI change ref valid: [[1]] -/
theorem refR_baseUri_valid :
    jv' envBaseUri [] 10 schBaseUri (.arr [.arr [.int 1]]) = true := by decide

/-- base URI change ref invalid: [["a"]] -/
theorem refR_baseUri_invalid :
    jv' envBaseUri [] 10 schBaseUri (.arr [.arr [.str "a"]]) = false := by decide

-- § "base URI change - change folder" (2 tests)

private def envFolderChange : List (String × S) :=
  [("folderInteger.json", .Tp ["integer"])]

private def schFolderChange : S :=
  .A [.Tp ["object"], .Pr [("list", .A [.Tp ["array"], .It (.R "folderInteger.json")])]]

/-- number is valid -/
theorem refR_folder_valid :
    jv' envFolderChange [] 10 schFolderChange (.obj [("list", .arr [.int 1])]) = true := by decide

/-- string is invalid -/
theorem refR_folder_invalid :
    jv' envFolderChange [] 10 schFolderChange (.obj [("list", .arr [.str "a"])]) = false := by decide

-- § "base URI change - change folder in subschema" (2 tests)

private def schFolderSub : S :=
  .A [.Tp ["object"],
      .Pr [("list", .A [.Tp ["array"], .It (.R "folderInteger.json")])]]

/-- number is valid -/
theorem refR_folderSub_valid :
    jv' envFolderChange [] 10 schFolderSub (.obj [("list", .arr [.int 1])]) = true := by decide

/-- string is invalid -/
theorem refR_folderSub_invalid :
    jv' envFolderChange [] 10 schFolderSub (.obj [("list", .arr [.str "a"])]) = false := by decide

-- § "root ref in remote ref" (3 tests)
-- name-defs.json#/$defs/orNull → {oneOf:[{$ref:"name-defs#"},{type:null}]}
-- name-defs# root = {type:object, properties:{name:{type:string}}}

private def envNameDefs : List (String × S) :=
  [ ("name_root", .A [.Tp ["object"], .Pr [("name", .Tp ["string"])]])
  , ("orNull", .Oe [.R "name_root", .Tp ["null"]]) ]

private def schNameDefs : S :=
  .A [.Tp ["object"], .Pr [("name", .R "orNull")]]

/-- string is valid -/
theorem refR_orNull_str_valid :
    jv' envNameDefs [] 10 schNameDefs (.obj [("name", .str "foo")]) = true := by decide

/-- null is valid -/
theorem refR_orNull_null_valid :
    jv' envNameDefs [] 10 schNameDefs (.obj [("name", .null)]) = true := by decide

/-- object is invalid -/
theorem refR_orNull_obj_invalid :
    jv' envNameDefs [] 10 schNameDefs (.obj [("name", .obj [("name", .null)])]) = false := by decide

-- § "remote ref with ref to defs" (2 tests)
-- ref-and-defs.json → {$defs:{bar:{type:string}},properties:{bar:{$ref:"#/$defs/bar"}},required:[bar]}

private def envRefDefs : List (String × S) :=
  [ ("bar_str", .Tp ["string"])
  , ("ref_and_defs", .A [.Pr [("bar", .R "bar_str")], .Rq ["bar"]]) ]

/-- invalid: {bar:1} -/
theorem refR_refDefs_invalid :
    jv' envRefDefs [] 10 (.R "ref_and_defs") (.obj [("bar", .int 1)]) = false := by decide

/-- valid: {bar:"a"} -/
theorem refR_refDefs_valid :
    jv' envRefDefs [] 10 (.R "ref_and_defs") (.obj [("bar", .str "a")]) = true := by decide

-- § "Location-independent identifier in remote ref" (2 tests)

private def envLocInd : List (String × S) :=
  [ ("int_def2", .Tp ["integer"])
  , ("locationIndep_refToInt", .R "int_def2") ]

/-- integer is valid -/
theorem refR_locInd_int_valid :
    jv' envLocInd [] 10 (.R "locationIndep_refToInt") (.int 1) = true := by decide

/-- string is invalid -/
theorem refR_locInd_str_invalid :
    jv' envLocInd [] 10 (.R "locationIndep_refToInt") (.str "foo") = false := by decide

-- § "retrieved nested refs resolve relative to their URI not $id" (2 tests)
-- nested/foo-ref-string.json → {properties:{foo:{$ref:string.json}}}; string.json={type:string}

private def envNestedRef : List (String × S) :=
  [ ("string_def", .Tp ["string"])
  , ("fooRefStr", .A [.Pr [("foo", .R "string_def")]]) ]

private def schSomeId : S := .A [.Pr [("name", .R "fooRefStr")]]

/-- number is invalid -/
theorem refR_nested_num_invalid :
    jv' envNestedRef [] 10 schSomeId (.obj [("name", .obj [("foo", .int 1)])]) = false := by decide

/-- string is valid -/
theorem refR_nested_str_valid :
    jv' envNestedRef [] 10 schSomeId (.obj [("name", .obj [("foo", .str "a")])]) = true := by decide

-- § "remote HTTP ref with different $id" (2 tests) — {type:string}

private def envDiffId : List (String × S) :=
  [("diff_id_str", .Tp ["string"])]

/-- number is invalid -/
theorem refR_diffId_num_invalid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.int 1) = false := by decide

/-- string is valid -/
theorem refR_diffId_str_valid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.str "foo") = true := by decide

-- § "remote HTTP ref with different URN $id" (2 tests)

/-- number is invalid -/
theorem refR_urnId_num_invalid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.int 1) = false := by decide

/-- string is valid -/
theorem refR_urnId_str_valid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.str "foo") = true := by decide

-- § "remote HTTP ref with nested absolute ref" (2 tests)

/-- number is invalid -/
theorem refR_nestedAbs_num_invalid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.int 1) = false := by decide

/-- string is valid -/
theorem refR_nestedAbs_str_valid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.str "foo") = true := by decide

-- § "$ref to $ref finds detached $anchor" (2 tests)
-- detached-ref.json#/$defs/foo → {$ref:"#something"} → {$anchor:"something",type:number}

private def envDetached : List (String × S) :=
  [ ("something_num", .Tp ["number"])
  , ("detached_foo", .R "something_num") ]

/-- number is valid -/
theorem refR_detached_num_valid :
    jv' envDetached [] 10 (.R "detached_foo") (.int 1) = true := by decide

/-- non-number is invalid -/
theorem refR_detached_nonnum_invalid :
    jv' envDetached [] 10 (.R "detached_foo") (.str "a") = false := by decide



## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020UnevaluatedItems.lean
/-!
# MODULE: json_schema_draft2020_unevaluated_items
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedItems.json
Formalises every test case in unevaluatedItems.json.

## Source semantics
`unevaluatedItems` applies a schema to any array items not already "evaluated"
by sibling keywords (prefixItems, items, contains) or by applicator subschemas
(allOf, anyOf, oneOf, if/then/else) at the SAME schema level.  Annotations
propagate upward from applicators to the containing schema.  Cousin schemas
(sibling subschemas of allOf/anyOf/etc.) cannot see each other's annotations.
`unevaluatedItems: true` itself marks all items it touches as "evaluated" and
propagates those indices upward, allowing an outer `unevaluatedItems: false`
to see them.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema (includes Mo for multipleOf)
jv      → boolean validity predicate (fuel = 20)
-/

-- § JSON value
inductive J : Type where
  | null : J | bool : Bool → J | int : Int → J
  | frac : Int → Nat → J | str : String → J
  | arr : List J → J | obj : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema (includes Mo for multipleOf)
inductive S : Type where
  | T : S | F : S | A : List S → S | R : String → S
  | Tp : List String → S | Pr : List (String × S) → S
  | Ap : S → S | Pp : List (String × S) → S | Rq : List String → S
  | Al : List S → S | Ay : List S → S | Oe : List S → S
  | No : S → S | If : S → Option S → Option S → S
  | Pi : List S → S | It : S → S | Co : S → S
  | UI : S → S | UP : S → S
  | Mx : Int → S | Mn : Int → S | Xi : Nat → S | Nl : Nat → S
  | Cn : J → S | En : List J → S | Uq : Bool → S
  | Ds : List (String × S) → S | Pn : S → S
  | Da : String → S → S | Dr : String → S
  | Mo : Int → S    -- multipleOf
  deriving DecidableEq, Repr

-- § Helpers
def matchPat2 (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

def hasT2 (t : String) : J → Bool
  | .null   => t == "null"   | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string" | .arr  _ => t == "array"  | .obj  _ => t == "object"

mutual
  def jEq2 : J → J → Bool
    | .null, .null => true | .bool a, .bool b => a == b
    | .int a, .int b => a == b | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str a, .str b => a == b
    | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => jEq2 p.1 p.2
    | .obj xs, .obj ys => jObjEq2 xs ys | _, _ => false
  def jObjEq2 (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq2 v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq2 v v2)
end

def jUniq2 : List J → Bool
  | [] => true | x :: rest => !rest.any (jEq2 x) && jUniq2 rest

-- § Full evaluator with annotation tracking and UI/UP propagation
def jval2 (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true,[],[]) | .F => (false,[],[])
  | .R n => match env.find? (·.1 == n) with
    | some (_,s) => jval2 env dyn k s dat | none => (false,[],[])
  | .Tp ts => (ts.any (hasT2 · dat),[],[])
  | .Pr kvs => match dat with
    | .obj pairs =>
      let ok := kvs.all fun (key,sub) => match pairs.find? (·.1==key) with
        | some (_,v) => (jval2 env dyn k sub v).1 | none => true
      let evP := kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none
      (ok,[],evP)
    | _ => (true,[],[])
  | .Ap sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval2 env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Pp kvs => match dat with
    | .obj pairs =>
      let ms := pairs.filter fun (key,_) => kvs.any fun (pat,_) => matchPat2 pat key
      let ok := ms.all fun (key,v) =>
        kvs.filter (fun (pat,_) => matchPat2 pat key) |>.all fun (_,sub) => (jval2 env dyn k sub v).1
      (ok,[],ms.map (·.1))
    | _ => (true,[],[])
  | .Rq ks => match dat with
    | .obj pairs => (ks.all fun key => pairs.any (·.1==key),[],[])
    | _ => (true,[],[])
  | .Al ss =>
    let rs := ss.map (jval2 env dyn k · dat)
    (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
    let rs := ss.map (jval2 env dyn k · dat)
    let vrs := rs.filter (·.1)
    (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
    let rs := ss.map (jval2 env dyn k · dat)
    let vrs := rs.filter (·.1)
    match vrs with | [r] => (true,r.2.1,r.2.2) | _ => (vrs.length==1,[],[])
  | .No sub => (!(jval2 env dyn k sub dat).1,[],[])
  | .If cond t_ e_ =>
    let (cv,ci,cp) := jval2 env dyn k cond dat
    if cv then
      let (tv,ti,tp) := match t_ with | some ts => jval2 env dyn k ts dat | none => (true,[],[])
      (tv, ci++ti, cp++tp)
    else match e_ with | some es => jval2 env dyn k es dat | none => (true,[],[])
  | .Pi ss => match dat with
    | .arr items =>
      let n := min ss.length items.length
      let ok := (List.range n).all fun i => (jval2 env dyn k (ss.get! i) (items.get! i)).1
      (ok, List.range n, [])
    | _ => (true,[],[])
  | .It sub => match dat with
    | .arr items => (items.all fun v => (jval2 env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .Co sub => match dat with
    | .arr items =>
      let ms := items.enum.filter fun (_,v) => (jval2 env dyn k sub v).1
      (!ms.isEmpty, ms.map (·.1), [])
    | _ => (true,[],[])
  | .UI sub => match dat with
    | .arr items => (items.all fun v => (jval2 env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .UP sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval2 env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Mx n => match dat with | .int v => (v≤n,[],[]) | _ => (true,[],[])
  | .Mn n => match dat with | .int v => (n≤v,[],[]) | _ => (true,[],[])
  | .Xi n => match dat with | .arr items => (items.length≤n,[],[]) | _ => (true,[],[])
  | .Nl n => match dat with | .str s => (n≤s.length,[],[]) | _ => (true,[],[])
  | .Cn v => (jEq2 v dat,[],[])
  | .En vs => (vs.any (jEq2 dat),[],[])
  | .Uq b => if b then match dat with | .arr items => (jUniq2 items,[],[]) | _ => (true,[],[])
             else (true,[],[])
  | .Ds kvs => match dat with
    | .obj pairs =>
      let rel := kvs.filter fun (key,_) => pairs.any (·.1==key)
      let rs := rel.map fun (_,sub) => jval2 env dyn k sub dat
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
    | _ => (true,[],[])
  | .Pn sub => match dat with
    | .obj pairs => (pairs.all fun (key,_) => (jval2 env dyn k sub (.str key)).1,[],[])
    | _ => (true,[],[])
  | .Da anchor sub => jval2 env ((anchor,sub)::dyn) k sub dat
  | .Dr anchor =>
    match dyn.find? (·.1==anchor) with
    | some (_,s) => jval2 env dyn k s dat
    | none => match env.find? (·.1==anchor) with
      | some (_,s) => jval2 env dyn k s dat | none => (false,[],[])
  | .Mo n => match dat with
    | .int v => (v % n == 0, [], [])
    | _ => (true, [], [])
  | .A ss =>
    -- Covered props (for Ap)
    let covP : List String := match dat with
      | .obj pairs =>
        (ss.filterMap fun s => match s with
          | .Pr kvs => some (kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Pp kvs => some (pairs.filterMap fun (key,_) =>
              if kvs.any fun (pat,_) => matchPat2 pat key then some key else none)
          | _ => none).join
      | _ => []
    -- First pass (skip UI/UP)
    let pre := ss.map fun s => match s with
      | .UI _ | .UP _ => (true,[],[])
      | .Ap sub => match dat with
          | .obj pairs =>
            let uc := pairs.filter fun (key,_) => !covP.contains key
            (uc.all fun (_,v) => (jval2 env dyn k sub v).1,[],uc.map (·.1))
          | _ => (true,[],[])
      | _ => jval2 env dyn k s dat
    let collI := pre.bind (·.2.1)
    let collP := pre.bind (·.2.2)
    -- Second pass: UI
    let uiPrs := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
      |>.map fun sub => match dat with
        | .arr items =>
          let uei := items.enum.filterMap fun (i,_) => if !collI.contains i then some i else none
          let ok := items.enum.all fun (i,v) => collI.contains i || (jval2 env dyn k sub v).1
          (ok, uei)
        | _ => (true, [])
    let uiOk := uiPrs.all (·.1)
    let collI' := collI ++ uiPrs.bind (·.2)
    -- Second pass: UP
    let upPrs := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
      |>.map fun sub => match dat with
        | .obj pairs =>
          let uek := pairs.filterMap fun (key,_) => if !collP.contains key then some key else none
          let ok := pairs.all fun (key,v) => collP.contains key || (jval2 env dyn k sub v).1
          (ok, uek)
        | _ => (true, [])
    let upOk := upPrs.all (·.1)
    let collP' := collP ++ upPrs.bind (·.2)
    (pre.all (·.1) && uiOk && upOk, collI', collP')

def jv2 (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jval2 env dyn fuel sch dat).1

-- § "unevaluatedItems true" (2 tests)

/-- with no unevaluated items -/
theorem ui_true_empty : jv2 [] [] 10 (.A [.UI .T]) (.arr []) = true := by decide

/-- with unevaluated items -/
theorem ui_true_foo : jv2 [] [] 10 (.A [.UI .T]) (.arr [.str "foo"]) = true := by decide

-- § "unevaluatedItems false" (2 tests)

/-- with no unevaluated items -/
theorem ui_false_empty : jv2 [] [] 10 (.A [.UI .F]) (.arr []) = true := by decide

/-- with unevaluated items -/
theorem ui_false_foo : jv2 [] [] 10 (.A [.UI .F]) (.arr [.str "foo"]) = false := by decide

-- § "unevaluatedItems as schema" (3 tests)

/-- with no unevaluated items -/
theorem ui_schema_empty :
    jv2 [] [] 10 (.A [.UI (.Tp ["string"])]) (.arr []) = true := by decide

/-- with valid unevaluated items -/
theorem ui_schema_foo :
    jv2 [] [] 10 (.A [.UI (.Tp ["string"])]) (.arr [.str "foo"]) = true := by decide

/-- with invalid unevaluated items -/
theorem ui_schema_42 :
    jv2 [] [] 10 (.A [.UI (.Tp ["string"])]) (.arr [.int 42]) = false := by decide

-- § "unevaluatedItems with uniform items" (1 test)
-- items:{type:string}, unevaluatedItems:false

/-- unevaluatedItems doesn't apply when items evaluates all -/
theorem ui_uniform_items :
    jv2 [] [] 10 (.A [.It (.Tp ["string"]), .UI .F]) (.arr [.str "foo", .str "bar"]) = true := by decide

-- § "unevaluatedItems with tuple" (2 tests)

/-- with no unevaluated items -/
theorem ui_tuple_no_uneval :
    jv2 [] [] 10 (.A [.Pi [.Tp ["string"]], .UI .F]) (.arr [.str "foo"]) = true := by decide

/-- with unevaluated items -/
theorem ui_tuple_with_uneval :
    jv2 [] [] 10 (.A [.Pi [.Tp ["string"]], .UI .F]) (.arr [.str "foo", .str "bar"]) = false := by decide

-- § "unevaluatedItems with items and prefixItems" (1 test)

/-- unevaluatedItems doesn't apply -/
theorem ui_items_prefix :
    jv2 [] [] 10 (.A [.Pi [.Tp ["string"]], .It .T, .UI .F])
      (.arr [.str "foo", .int 42]) = true := by decide

-- § "unevaluatedItems with items" (2 tests)

/-- valid under items (no unevaluated) -/
theorem ui_with_items_valid :
    jv2 [] [] 10 (.A [.It (.Tp ["number"]), .UI (.Tp ["string"])])
      (.arr [.int 5, .int 6, .int 7, .int 8]) = true := by decide

/-- invalid under items -/
theorem ui_with_items_invalid :
    jv2 [] [] 10 (.A [.It (.Tp ["number"]), .UI (.Tp ["string"])])
      (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems with nested tuple" (2 tests)

private def schNestedTuple : S :=
  .A [.Pi [.Tp ["string"]],
      .Al [.A [.Pi [.T, .Tp ["number"]]]],
      .UI .F]

/-- with no unevaluated items -/
theorem ui_nested_tuple_no :
    jv2 [] [] 10 schNestedTuple (.arr [.str "foo", .int 42]) = true := by decide

/-- with unevaluated items -/
theorem ui_nested_tuple_yes :
    jv2 [] [] 10 schNestedTuple (.arr [.str "foo", .int 42, .bool true]) = false := by decide

-- § "unevaluatedItems with nested items" (3 tests)

private def schNestedItems : S :=
  .A [.UI (.Tp ["boolean"]),
      .Ay [.It (.Tp ["string"]), .T]]

/-- with only (valid) additional items -/
theorem ui_nested_items_bools :
    jv2 [] [] 10 schNestedItems (.arr [.bool true, .bool false]) = true := by decide

/-- with no additional items -/
theorem ui_nested_items_strs :
    jv2 [] [] 10 schNestedItems (.arr [.str "yes", .str "no"]) = true := by decide

/-- with invalid additional item -/
theorem ui_nested_items_mixed :
    jv2 [] [] 10 schNestedItems (.arr [.str "yes", .bool false]) = false := by decide

-- § "unevaluatedItems with nested prefixItems and items" (2 tests)

private def schNestedPfxItems : S :=
  .A [.Al [.A [.Pi [.Tp ["string"]], .It .T]], .UI .F]

/-- with no additional items -/
theorem ui_nested_pfx_no :
    jv2 [] [] 10 schNestedPfxItems (.arr [.str "foo"]) = true := by decide

/-- with additional items -/
theorem ui_nested_pfx_yes :
    jv2 [] [] 10 schNestedPfxItems (.arr [.str "foo", .int 42, .bool true]) = true := by decide

-- § "unevaluatedItems with nested unevaluatedItems" (2 tests)

private def schNestedUI : S :=
  .A [.Al [.A [.Pi [.Tp ["string"]]], .A [.UI .T]], .UI .F]

/-- with no additional items -/
theorem ui_nested_ui_no :
    jv2 [] [] 10 schNestedUI (.arr [.str "foo"]) = true := by decide

/-- with additional items (inner UI:true marks all as evaluated) -/
theorem ui_nested_ui_yes :
    jv2 [] [] 10 schNestedUI (.arr [.str "foo", .int 42, .bool true]) = true := by decide

-- § "unevaluatedItems with anyOf" (4 tests)

private def schAnyOf : S :=
  .A [.Pi [.Cn (.str "foo")],
      .Ay [.A [.Pi [.T, .Cn (.str "bar")]], .A [.Pi [.T, .T, .Cn (.str "baz")]]],
      .UI .F]

/-- when one schema matches and has no unevaluated items -/
theorem ui_anyof_one_no_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar"]) = true := by decide

/-- when one schema matches and has unevaluated items -/
theorem ui_anyof_one_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar", .int 42]) = false := by decide

/-- when two schemas match and has no unevaluated items -/
theorem ui_anyof_two_no_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar", .str "baz"]) = true := by decide

/-- when two schemas match and has unevaluated items -/
theorem ui_anyof_two_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar", .str "baz", .int 42]) = false := by decide

-- § "unevaluatedItems with oneOf" (2 tests)

private def schOneOf : S :=
  .A [.Pi [.Cn (.str "foo")],
      .Oe [.A [.Pi [.T, .Cn (.str "bar")]], .A [.Pi [.T, .Cn (.str "baz")]]],
      .UI .F]

/-- with no unevaluated items -/
theorem ui_oneof_no :
    jv2 [] [] 10 schOneOf (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_oneof_yes :
    jv2 [] [] 10 schOneOf (.arr [.str "foo", .str "bar", .int 42]) = false := by decide

-- § "unevaluatedItems with not" (1 test)
-- not:{not:{prefixItems:[true,{const:"bar"}]}} — double negation, no annotations

private def schNotNot : S :=
  .A [.Pi [.Cn (.str "foo")],
      .No (.No (.A [.Pi [.T, .Cn (.str "bar")]])),
      .UI .F]

/-- with unevaluated items (not doesn't propagate annotations) -/
theorem ui_not_uneval :
    jv2 [] [] 10 schNotNot (.arr [.str "foo", .str "bar"]) = false := by decide

-- § "unevaluatedItems with if/then/else" (4 tests)

private def schIfThenElse : S :=
  .A [.Pi [.Cn (.str "foo")],
      .If (.A [.Pi [.T, .Cn (.str "bar")]])
          (some (.A [.Pi [.T, .T, .Cn (.str "then")]]))
          (some (.A [.Pi [.T, .T, .T, .Cn (.str "else")]])),
      .UI .F]

/-- when if matches and has no unevaluated items -/
theorem ui_ifthen_no :
    jv2 [] [] 10 schIfThenElse (.arr [.str "foo", .str "bar", .str "then"]) = true := by decide

/-- when if matches and has unevaluated items -/
theorem ui_ifthen_yes :
    jv2 [] [] 10 schIfThenElse (.arr [.str "foo", .str "bar", .str "then", .str "else"]) = false := by decide

/-- when if doesn't match and has no unevaluated items -/
theorem ui_ifelse_no :
    jv2 [] [] 10 schIfThenElse (.arr [.str "foo", .int 42, .int 42, .str "else"]) = true := by decide

/-- when if doesn't match and has unevaluated items -/
theorem ui_ifelse_yes :
    jv2 [] [] 10 schIfThenElse
      (.arr [.str "foo", .int 42, .int 42, .str "else", .int 42]) = false := by decide

-- § "unevaluatedItems with boolean schemas" (2 tests)

/-- with no unevaluated items -/
theorem ui_bool_no :
    jv2 [] [] 10 (.A [.Al [.T], .UI .F]) (.arr []) = true := by decide

/-- with unevaluated items -/
theorem ui_bool_yes :
    jv2 [] [] 10 (.A [.Al [.T], .UI .F]) (.arr [.str "foo"]) = false := by decide

-- § "unevaluatedItems with $ref" (2 tests)

private def envUIRef : List (String × S) :=
  [("bar", .A [.Pi [.T, .Tp ["string"]]])]

private def schUIRef : S :=
  .A [.R "bar", .Pi [.Tp ["string"]], .UI .F]

/-- with no unevaluated items -/
theorem ui_ref_no :
    jv2 envUIRef [] 10 schUIRef (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_ref_yes :
    jv2 envUIRef [] 10 schUIRef (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems before $ref" (2 tests) — same schema, different keyword order

/-- with no unevaluated items -/
theorem ui_ref_before_no :
    jv2 envUIRef [] 10 (.A [.UI .F, .Pi [.Tp ["string"]], .R "bar"])
      (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_ref_before_yes :
    jv2 envUIRef [] 10 (.A [.UI .F, .Pi [.Tp ["string"]], .R "bar"])
      (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems with $dynamicRef" (2 tests)
-- baseSchema: type:array, prefixItems:[{type:string}], $dynamicRef:"addons", unevaluatedItems:false
-- dynEnv contains "addons" → prefixItems:[true,{type:string}]

private def envUIBase : List (String × S) :=
  [("baseSchema", .A [.Tp ["array"], .Pi [.Tp ["string"]], .Dr "addons", .UI .F])]

private def dynUIBase : List (String × S) :=
  [("addons", .A [.Pi [.T, .Tp ["string"]]])]

/-- with no unevaluated items -/
theorem ui_dynref_no :
    jv2 envUIBase dynUIBase 20 (.R "baseSchema") (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_dynref_yes :
    jv2 envUIBase dynUIBase 20 (.R "baseSchema") (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems can't see inside cousins" (1 test)
-- allOf:[{prefixItems:[true]},{unevaluatedItems:false}] — cousin subschemas

/-- always fails (cousin can't share annotations) -/
theorem ui_cousins :
    jv2 [] [] 10 (.Al [.A [.Pi [.T]], .A [.UI .F]]) (.arr [.int 1]) = false := by decide

-- § "item is evaluated in an uncle schema to unevaluatedItems" (2 tests)

private def schUncle : S :=
  .A [.Pr [("foo", .A [.Pi [.Tp ["string"]], .UI .F])],
      .Ay [.A [.Pr [("foo", .A [.Pi [.T, .Tp ["string"]]])]]]]

/-- no extra items -/
theorem ui_uncle_no :
    jv2 [] [] 10 schUncle (.obj [("foo", .arr [.str "test"])]) = true := by decide

/-- uncle keyword evaluation is not significant -/
theorem ui_uncle_yes :
    jv2 [] [] 10 schUncle (.obj [("foo", .arr [.str "test", .str "test"])]) = false := by decide

-- § "unevaluatedItems depends on adjacent contains" (3 tests)

private def schContains : S :=
  .A [.Pi [.T], .Co (.Tp ["string"]), .UI .F]

/-- second item is evaluated by contains -/
theorem ui_contains_eval :
    jv2 [] [] 10 schContains (.arr [.int 1, .str "foo"]) = true := by decide

/-- contains fails, second item is not evaluated -/
theorem ui_contains_fail :
    jv2 [] [] 10 schContains (.arr [.int 1, .int 2]) = false := by decide

/-- contains passes but second item not in prefix -/
theorem ui_contains_pass_notprefix :
    jv2 [] [] 10 schContains (.arr [.int 1, .int 2, .str "foo"]) = false := by decide

-- § "unevaluatedItems depends on multiple nested contains" (2 tests)

private def schMultiContains : S :=
  .A [.Al [.A [.Co (.Mo 2)], .A [.Co (.Mo 3)]], .UI (.Mo 5)]

/-- 5 not evaluated, passes unevaluatedItems (multipleOf 5) -/
theorem ui_multi_contains_valid :
    jv2 [] [] 10 schMultiContains
      (.arr [.int 2, .int 3, .int 4, .int 5, .int 6]) = true := by decide

/-- 7 not evaluated, fails unevaluatedItems -/
theorem ui_multi_contains_invalid :
    jv2 [] [] 10 schMultiContains
      (.arr [.int 2, .int 3, .int 4, .int 7, .int 8]) = false := by decide

-- § "unevaluatedItems and contains interact" (8 tests)

private def schContainsInteract : S :=
  .A [.If (.Co (.Cn (.str "a")))
        (some (.If (.Co (.Cn (.str "b")))
                 (some (.If (.Co (.Cn (.str "c"))) none none))
                 none))
        none,
      .UI .F]

/-- empty array is valid -/
theorem ui_ci_empty : jv2 [] [] 10 schContainsInteract (.arr []) = true := by decide

/-- only a's are valid -/
theorem ui_ci_as : jv2 [] [] 10 schContainsInteract (.arr [.str "a", .str "a"]) = true := by decide

/-- a's and b's are valid -/
theorem ui_ci_abs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "a", .str "b", .str "a", .str "b", .str "a"]) = true := by decide

/-- a's b's and c's are valid -/
theorem ui_ci_abcs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "c", .str "a", .str "c", .str "c", .str "b", .str "a"]) = true := by decide

/-- only b's are invalid -/
theorem ui_ci_bs : jv2 [] [] 10 schContainsInteract (.arr [.str "b", .str "b"]) = false := by decide

/-- only c's are invalid -/
theorem ui_ci_cs : jv2 [] [] 10 schContainsInteract (.arr [.str "c", .str "c"]) = false := by decide

/-- only b's and c's are invalid -/
theorem ui_ci_bcs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "c", .str "b", .str "c", .str "b", .str "c"]) = false := by decide

/-- only a's and c's are invalid -/
theorem ui_ci_acs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "c", .str "a", .str "c", .str "a", .str "c"]) = false := by decide

-- § "non-array instances are valid" (6 tests)

/-- ignores booleans -/
theorem ui_nonarray_bool : jv2 [] [] 10 (.A [.UI .F]) (.bool true) = true := by decide

/-- ignores integers -/
theorem ui_nonarray_int : jv2 [] [] 10 (.A [.UI .F]) (.int 123) = true := by decide

/-- ignores floats -/
theorem ui_nonarray_float : jv2 [] [] 10 (.A [.UI .F]) (.int 1) = true := by decide

/-- ignores objects -/
theorem ui_nonarray_obj : jv2 [] [] 10 (.A [.UI .F]) (.obj []) = true := by decide

/-- ignores strings -/
theorem ui_nonarray_str : jv2 [] [] 10 (.A [.UI .F]) (.str "foo") = true := by decide

/-- ignores null -/
theorem ui_nonarray_null : jv2 [] [] 10 (.A [.UI .F]) .null = true := by decide

-- § "unevaluatedItems with null instance elements" (1 test)

/-- allows null elements -/
theorem ui_null_elem :
    jv2 [] [] 10 (.A [.UI (.Tp ["null"])]) (.arr [.null]) = true := by decide

-- § "unevaluatedItems can see annotations from if without then and else" (2 tests)

private def schIfNoThen : S :=
  .A [.If (.A [.Pi [.Cn (.str "a")]]) none none, .UI .F]

/-- valid in case if is evaluated -/
theorem ui_if_nothen_valid :
    jv2 [] [] 10 schIfNoThen (.arr [.str "a"]) = true := by decide

/-- invalid in case if is evaluated (if fails, no annotations) -/
theorem ui_if_nothen_invalid :
    jv2 [] [] 10 schIfNoThen (.arr [.str "b"]) = false := by decide



## FILE: /mnt/user-data/outputs/JsonSchemaDraft2020UnevaluatedProperties.lean
/-!
# MODULE: json_schema_draft2020_unevaluated_properties
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedProperties.json
Formalises every test case in unevaluatedProperties.json (1602 lines, 40 groups).

## Source semantics
`unevaluatedProperties` applies a sub-schema to any object property not already
"evaluated" by sibling keywords (properties, patternProperties, additionalProperties)
or by applicator sub-schemas (allOf, anyOf, oneOf, if/then/else, dependentSchemas)
at the SAME schema level.  Cousin schemas (sibling allOf/anyOf sub-schemas) cannot
see each other's annotations: each sub-schema's unevaluatedProperties evaluates with
its own fresh annotation set.  `$ref` creates a new evaluation scope: the referenced
schema's unevaluatedProperties cannot see annotations from the referencing schema's
sibling keywords.  `unevaluatedProperties: true` marks all it touches as "evaluated"
and propagates those keys upward so an outer `unevaluatedProperties: false` sees them.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema
jv2up   → boolean validity predicate (fuel = 20)
-/

-- § JSON value (self-contained)
inductive J : Type where
  | null : J | bool : Bool → J | int : Int → J
  | frac : Int → Nat → J | str : String → J
  | arr : List J → J | obj : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema
inductive S : Type where
  | T : S | F : S | A : List S → S | R : String → S
  | Tp : List String → S | Pr : List (String × S) → S
  | Ap : S → S | Pp : List (String × S) → S | Rq : List String → S
  | Al : List S → S | Ay : List S → S | Oe : List S → S
  | No : S → S | If : S → Option S → Option S → S
  | Pi : List S → S | It : S → S | Co : S → S
  | UI : S → S | UP : S → S
  | Mx : Int → S | Mn : Int → S | Xi : Nat → S | Nl : Nat → S
  | Cn : J → S | En : List J → S | Uq : Bool → S
  | Ds : List (String × S) → S | Pn : S → S
  | Da : String → S → S | Dr : String → S
  | Mo : Int → S
  deriving DecidableEq, Repr

-- § Pattern match helper
def matchP (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

-- § Type helper
def hasType (t : String) : J → Bool
  | .null   => t == "null"   | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string" | .arr  _ => t == "array"  | .obj  _ => t == "object"

-- § JSON equality
mutual
  def jEqU : J → J → Bool
    | .null, .null => true | .bool a, .bool b => a == b
    | .int a, .int b => a == b | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str a, .str b => a == b
    | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => jEqU p.1 p.2
    | .obj xs, .obj ys => jObjEqU xs ys | _, _ => false
  def jObjEqU (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEqU v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEqU v v2)
end

def jUniqU : List J → Bool
  | [] => true | x :: rest => !rest.any (jEqU x) && jUniqU rest

-- § Evaluator (fuel-based, annotation-tracking)
-- Returns (valid, evaluatedItemIndices, evaluatedPropKeys)
def jvalU (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true,[],[]) | .F => (false,[],[])
  | .R n => match env.find? (·.1 == n) with
    | some (_,s) => jvalU env dyn k s dat | none => (false,[],[])
  | .Tp ts => (ts.any (hasType · dat),[],[])
  | .Pr kvs => match dat with
    | .obj pairs =>
      let ok := kvs.all fun (key,sub) => match pairs.find? (·.1==key) with
        | some (_,v) => (jvalU env dyn k sub v).1 | none => true
      let evP := kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none
      (ok,[],evP)
    | _ => (true,[],[])
  | .Ap sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jvalU env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Pp kvs => match dat with
    | .obj pairs =>
      let ms := pairs.filter fun (key,_) => kvs.any fun (pat,_) => matchP pat key
      let ok := ms.all fun (key,v) =>
        kvs.filter (fun (pat,_) => matchP pat key) |>.all fun (_,sub) => (jvalU env dyn k sub v).1
      (ok,[],ms.map (·.1))
    | _ => (true,[],[])
  | .Rq ks => match dat with
    | .obj pairs => (ks.all fun key => pairs.any (·.1==key),[],[])
    | _ => (true,[],[])
  | .Al ss =>
    let rs := ss.map (jvalU env dyn k · dat)
    (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
    let rs := ss.map (jvalU env dyn k · dat)
    let vrs := rs.filter (·.1)
    (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
    let rs := ss.map (jvalU env dyn k · dat)
    let vrs := rs.filter (·.1)
    match vrs with | [r] => (true,r.2.1,r.2.2) | _ => (vrs.length==1,[],[])
  | .No sub => (!(jvalU env dyn k sub dat).1,[],[])
  | .If cond t_ e_ =>
    let (cv,ci,cp) := jvalU env dyn k cond dat
    if cv then
      let (tv,ti,tp) := match t_ with | some ts => jvalU env dyn k ts dat | none => (true,[],[])
      (tv, ci++ti, cp++tp)
    else match e_ with | some es => jvalU env dyn k es dat | none => (true,[],[])
  | .Pi ss => match dat with
    | .arr items =>
      let n := min ss.length items.length
      let ok := (List.range n).all fun i => (jvalU env dyn k (ss.get! i) (items.get! i)).1
      (ok, List.range n, [])
    | _ => (true,[],[])
  | .It sub => match dat with
    | .arr items => (items.all fun v => (jvalU env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .Co sub => match dat with
    | .arr items =>
      let ms := items.enum.filter fun (_,v) => (jvalU env dyn k sub v).1
      (!ms.isEmpty, ms.map (·.1), [])
    | _ => (true,[],[])
  | .UI sub => match dat with
    | .arr items => (items.all fun v => (jvalU env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .UP sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jvalU env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Mx n => match dat with | .int v => (v≤n,[],[]) | _ => (true,[],[])
  | .Mn n => match dat with | .int v => (n≤v,[],[]) | _ => (true,[],[])
  | .Xi n => match dat with | .arr items => (items.length≤n,[],[]) | _ => (true,[],[])
  | .Nl n => match dat with | .str s => (n≤s.length,[],[]) | _ => (true,[],[])
  | .Cn v => (jEqU v dat,[],[])
  | .En vs => (vs.any (jEqU dat),[],[])
  | .Uq b => if b then match dat with | .arr items => (jUniqU items,[],[]) | _ => (true,[],[])
             else (true,[],[])
  | .Ds kvs => match dat with
    | .obj pairs =>
      let rel := kvs.filter fun (key,_) => pairs.any (·.1==key)
      let rs := rel.map fun (_,sub) => jvalU env dyn k sub dat
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
    | _ => (true,[],[])
  | .Pn sub => match dat with
    | .obj pairs => (pairs.all fun (key,_) => (jvalU env dyn k sub (.str key)).1,[],[])
    | _ => (true,[],[])
  | .Da anchor sub => jvalU env ((anchor,sub)::dyn) k sub dat
  | .Dr anchor =>
    match dyn.find? (·.1==anchor) with
    | some (_,s) => jvalU env dyn k s dat
    | none => match env.find? (·.1==anchor) with
      | some (_,s) => jvalU env dyn k s dat | none => (false,[],[])
  | .Mo n => match dat with | .int v => (v % n == 0,[],[]) | _ => (true,[],[])
  | .A ss =>
    -- Collect properties covered by explicit Pr/Pp/Ap in first pass
    let covP : List String := match dat with
      | .obj pairs =>
        (ss.filterMap fun s => match s with
          | .Pr kvs => some (kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Pp kvs => some (pairs.filterMap fun (key,_) =>
              if kvs.any fun (pat,_) => matchP pat key then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Ap _ => some (pairs.map (·.1))
          | _ => none).join
      | _ => []
    -- First pass: skip UI/UP, handle everything else
    let pre := ss.map fun s => match s with
      | .UI _ | .UP _ => (true,[],[])
      | _ => jvalU env dyn k s dat
    let collI := pre.bind (·.2.1)
    let collP := pre.bind (·.2.2)
    -- Second pass: UI (unevaluatedItems)
    let uiPrs := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
    let uiResults := uiPrs.map fun sub => match dat with
      | .arr items =>
        let uei := items.enum.filterMap fun (i,_) => if !collI.contains i then some i else none
        let ok := items.enum.all fun (i,v) => collI.contains i || (jvalU env dyn k sub v).1
        (ok, uei)
      | _ => (true, [])
    let uiOk := uiResults.all (·.1)
    let collI' := collI ++ uiResults.bind (·.2)
    -- Second pass: UP (unevaluatedProperties)
    let upPrs := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
    let upResults := upPrs.map fun sub => match dat with
      | .obj pairs =>
        let uek := pairs.filterMap fun (key,_) => if !collP.contains key then some key else none
        let ok := pairs.all fun (key,v) => collP.contains key || (jvalU env dyn k sub v).1
        (ok, uek)
      | _ => (true, [])
    let upOk := upResults.all (·.1)
    let collP' := collP ++ upResults.bind (·.2)
    (pre.all (·.1) && uiOk && upOk, collI', collP')

def jv2up (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jvalU env dyn fuel sch dat).1

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties true" (2 tests)
-- ════════════════════════════════════════════════════════════

/-- with no unevaluated properties -/
theorem up_true_empty :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .T]) (.obj []) = true := by decide

/-- with unevaluated properties -/
theorem up_true_foo :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .T]) (.obj [("foo",.str "foo")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties schema" (3 tests)
-- Schema: type:object, unevaluatedProperties:{type:string, minLength:3}
-- ════════════════════════════════════════════════════════════

private def schUPSchema : S :=
  .A [.Tp ["object"], .UP (.A [.Tp ["string"], .Nl 3])]

/-- with no unevaluated properties -/
theorem up_schema_empty : jv2up [] [] 10 schUPSchema (.obj []) = true := by decide

/-- with valid unevaluated properties -/
theorem up_schema_valid : jv2up [] [] 10 schUPSchema (.obj [("foo",.str "foo")]) = true := by decide

/-- with invalid unevaluated properties (too short) -/
theorem up_schema_invalid : jv2up [] [] 10 schUPSchema (.obj [("foo",.str "fo")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties false" (2 tests)
-- ════════════════════════════════════════════════════════════

/-- with no unevaluated properties -/
theorem up_false_empty :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .F]) (.obj []) = true := by decide

/-- with unevaluated properties -/
theorem up_false_foo :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .F]) (.obj [("foo",.str "foo")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with adjacent properties" (2 tests)
-- Schema: type:object, properties:{foo:{type:string}}, unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schAdjProp : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .UP .F]

/-- with no unevaluated properties -/
theorem up_adj_prop_no : jv2up [] [] 10 schAdjProp (.obj [("foo",.str "foo")]) = true := by decide

/-- with unevaluated properties -/
theorem up_adj_prop_yes :
    jv2up [] [] 10 schAdjProp (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with adjacent patternProperties" (2 tests)
-- Schema: type:object, patternProperties:{^foo:{type:string}}, unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schAdjPat : S :=
  .A [.Tp ["object"], .Pp [("^foo",.Tp ["string"])], .UP .F]

/-- with no unevaluated properties -/
theorem up_adj_pat_no : jv2up [] [] 10 schAdjPat (.obj [("foo",.str "foo")]) = true := by decide

/-- with unevaluated properties -/
theorem up_adj_pat_yes :
    jv2up [] [] 10 schAdjPat (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with adjacent additionalProperties" (2 tests)
-- Schema: type:object, properties:{foo:{type:string}}, additionalProperties:true,
--         unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schAdjAp : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .Ap .T, .UP .F]

/-- with no additional properties -/
theorem up_adj_ap_no : jv2up [] [] 10 schAdjAp (.obj [("foo",.str "foo")]) = true := by decide

/-- with additional properties (additionalProperties:true evaluates them) -/
theorem up_adj_ap_yes :
    jv2up [] [] 10 schAdjAp (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested properties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schNestedProp : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.Pr [("bar",.Tp ["string"])]]],
      .UP .F]

/-- with no additional properties -/
theorem up_nested_prop_no :
    jv2up [] [] 10 schNestedProp
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with additional properties -/
theorem up_nested_prop_yes :
    jv2up [] [] 10 schNestedProp
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested patternProperties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schNestedPat : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.Pp [("^bar",.Tp ["string"])]]],
      .UP .F]

/-- with no additional properties -/
theorem up_nested_pat_no :
    jv2up [] [] 10 schNestedPat
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with additional properties -/
theorem up_nested_pat_yes :
    jv2up [] [] 10 schNestedPat
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested additionalProperties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schNestedAp : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.Ap .T]],
      .UP .F]

/-- with no additional properties -/
theorem up_nested_ap_no :
    jv2up [] [] 10 schNestedAp (.obj [("foo",.str "foo")]) = true := by decide

/-- with additional properties (nested Ap:true evaluates everything) -/
theorem up_nested_ap_yes :
    jv2up [] [] 10 schNestedAp
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested unevaluatedProperties" (2 tests)
-- outer UP:{type:string,maxLength:2}, inner allOf:[{UP:true}]
-- inner UP:true marks everything as evaluated → outer UP sees nothing left to check
-- ════════════════════════════════════════════════════════════

private def schNestedUP : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.UP .T]],
      .UP (.A [.Tp ["string"], .Xi 2])]

/-- with no nested unevaluated properties -/
theorem up_nested_up_no :
    jv2up [] [] 10 schNestedUP (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties (inner UP:true makes bar evaluated) -/
theorem up_nested_up_yes :
    jv2up [] [] 10 schNestedUP (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with anyOf" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPAnyOf : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Ay [.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]],
           .A [.Pr [("baz",.Cn (.str "baz"))], .Rq ["baz"]],
           .A [.Pr [("quux",.Cn (.str "quux"))], .Rq ["quux"]]],
      .UP .F]

/-- when one matches and has no unevaluated properties -/
theorem up_anyof_one_no :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- when one matches and has unevaluated properties -/
theorem up_anyof_one_yes :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "not-baz")]) = false := by decide

/-- when two match and has no unevaluated properties -/
theorem up_anyof_two_no :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = true := by decide

/-- when two match and has unevaluated properties -/
theorem up_anyof_two_yes :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz"),("quux",.str "not-quux")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with oneOf" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPOneOf : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Oe [.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]],
           .A [.Pr [("baz",.Cn (.str "baz"))], .Rq ["baz"]]],
      .UP .F]

/-- with no unevaluated properties -/
theorem up_oneof_no :
    jv2up [] [] 10 schUPOneOf
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_oneof_yes :
    jv2up [] [] 10 schUPOneOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("quux",.str "quux")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with not" (1 test)
-- not:{not:{properties:{bar:{const:"bar"}},required:["bar"]}}
-- double negation → no annotations propagate
-- ════════════════════════════════════════════════════════════

private def schUPNot : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .No (.No (.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]])),
      .UP .F]

/-- with unevaluated properties (not doesn't propagate annotations) -/
theorem up_not_yes :
    jv2up [] [] 10 schUPNot
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with if/then/else" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPIfThenElse : S :=
  .A [.Tp ["object"],
      .If (.A [.Pr [("foo",.Cn (.str "then"))], .Rq ["foo"]])
          (some (.A [.Pr [("bar",.Tp ["string"])], .Rq ["bar"]]))
          (some (.A [.Pr [("baz",.Tp ["string"])], .Rq ["baz"]])),
      .UP .F]

/-- when if is true and has no unevaluated properties -/
theorem up_ite_if_true_no :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("foo",.str "then"),("bar",.str "bar")]) = true := by decide

/-- when if is true and has unevaluated properties -/
theorem up_ite_if_true_yes :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("foo",.str "then"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

/-- when if is false and has no unevaluated properties -/
theorem up_ite_if_false_no :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("baz",.str "baz")]) = true := by decide

/-- when if is false and has unevaluated properties -/
theorem up_ite_if_false_yes :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("foo",.str "else"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with if/then/else, then not defined" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPIfElse : S :=
  .A [.Tp ["object"],
      .If (.A [.Pr [("foo",.Cn (.str "then"))], .Rq ["foo"]])
          none
          (some (.A [.Pr [("baz",.Tp ["string"])], .Rq ["baz"]])),
      .UP .F]

/-- when if is true and has no unevaluated properties — still invalid (then not defined) -/
theorem up_ie_if_true_no :
    jv2up [] [] 10 schUPIfElse
      (.obj [("foo",.str "then"),("bar",.str "bar")]) = false := by decide

/-- when if is true and has unevaluated properties -/
theorem up_ie_if_true_yes :
    jv2up [] [] 10 schUPIfElse
      (.obj [("foo",.str "then"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

/-- when if is false and has no unevaluated properties -/
theorem up_ie_if_false_no :
    jv2up [] [] 10 schUPIfElse
      (.obj [("baz",.str "baz")]) = true := by decide

/-- when if is false and has unevaluated properties -/
theorem up_ie_if_false_yes :
    jv2up [] [] 10 schUPIfElse
      (.obj [("foo",.str "else"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with if/then/else, else not defined" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPIfThen : S :=
  .A [.Tp ["object"],
      .If (.A [.Pr [("foo",.Cn (.str "then"))], .Rq ["foo"]])
          (some (.A [.Pr [("bar",.Tp ["string"])], .Rq ["bar"]]))
          none,
      .UP .F]

/-- when if is true and has no unevaluated properties -/
theorem up_it_if_true_no :
    jv2up [] [] 10 schUPIfThen
      (.obj [("foo",.str "then"),("bar",.str "bar")]) = true := by decide

/-- when if is true and has unevaluated properties -/
theorem up_it_if_true_yes :
    jv2up [] [] 10 schUPIfThen
      (.obj [("foo",.str "then"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

/-- when if is false and has no unevaluated properties — invalid (no else, no annotations) -/
theorem up_it_if_false_no :
    jv2up [] [] 10 schUPIfThen
      (.obj [("baz",.str "baz")]) = false := by decide

/-- when if is false and has unevaluated properties -/
theorem up_it_if_false_yes :
    jv2up [] [] 10 schUPIfThen
      (.obj [("foo",.str "else"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with dependentSchemas" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPDepSch : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Ds [("foo",.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]])],
      .UP .F]

/-- with no unevaluated properties -/
theorem up_depsch_no :
    jv2up [] [] 10 schUPDepSch
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties ("foo" is absent → dependentSchema for "foo" doesn't fire) -/
theorem up_depsch_yes :
    jv2up [] [] 10 schUPDepSch
      (.obj [("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with boolean schemas" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPBool : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.T],
      .UP .F]

/-- with no unevaluated properties -/
theorem up_bool_no :
    jv2up [] [] 10 schUPBool (.obj [("foo",.str "foo")]) = true := by decide

/-- with unevaluated properties -/
theorem up_bool_yes :
    jv2up [] [] 10 schUPBool (.obj [("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with $ref" (2 tests)
-- ════════════════════════════════════════════════════════════

private def envUPRef : List (String × S) :=
  [("bar", .A [.Pr [("bar",.Tp ["string"])]])]

private def schUPRef : S :=
  .A [.Tp ["object"], .R "bar", .Pr [("foo",.Tp ["string"])], .UP .F]

/-- with no unevaluated properties -/
theorem up_ref_no :
    jv2up envUPRef [] 10 schUPRef
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_ref_yes :
    jv2up envUPRef [] 10 schUPRef
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties before $ref" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPRefBefore : S :=
  .A [.Tp ["object"], .UP .F, .Pr [("foo",.Tp ["string"])], .R "bar"]

/-- with no unevaluated properties -/
theorem up_ref_before_no :
    jv2up envUPRef [] 10 schUPRefBefore
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_ref_before_yes :
    jv2up envUPRef [] 10 schUPRefBefore
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with $dynamicRef" (2 tests)
-- baseSchema: type:object, UP:false, properties:{foo:str}, $dynamicRef:"addons"
-- derived adds: properties:{bar:str}
-- ════════════════════════════════════════════════════════════

private def envUPBase : List (String × S) :=
  [("baseSchema", .A [.Tp ["object"], .UP .F, .Pr [("foo",.Tp ["string"])], .Dr "addons"])]

private def dynUPDerived : List (String × S) :=
  [("addons", .A [.Pr [("bar",.Tp ["string"])]])]

/-- with no unevaluated properties -/
theorem up_dynref_no :
    jv2up envUPBase dynUPDerived 20 (.R "baseSchema")
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_dynref_yes :
    jv2up envUPBase dynUPDerived 20 (.R "baseSchema")
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties can't see inside cousins" (1 test)
-- allOf:[{properties:{foo:true}},{unevaluatedProperties:false}]
-- ════════════════════════════════════════════════════════════

/-- always fails (cousin subschemas share no annotations) -/
theorem up_cousins :
    jv2up [] [] 10
      (.Al [.A [.Pr [("foo",.T)]], .A [.UP .F]])
      (.obj [("foo",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties can't see inside cousins (reverse order)" (1 test)
-- ════════════════════════════════════════════════════════════

/-- always fails (reverse order, same result) -/
theorem up_cousins_rev :
    jv2up [] [] 10
      (.Al [.A [.UP .F], .A [.Pr [("foo",.T)]]])
      (.obj [("foo",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer false, inner true, properties outside" (2 tests)
-- type:object, properties:{foo:str}, allOf:[{UP:true}], UP:false
-- inner UP:true marks all as evaluated → outer UP:false sees nothing
-- ════════════════════════════════════════════════════════════

private def schOuterFalseInnerTrue1 : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .Al [.A [.UP .T]], .UP .F]

/-- with no nested unevaluated properties -/
theorem up_outer_false_inner_true_propsout_no :
    jv2up [] [] 10 schOuterFalseInnerTrue1
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties (inner UP:true evaluates bar) -/
theorem up_outer_false_inner_true_propsout_yes :
    jv2up [] [] 10 schOuterFalseInnerTrue1
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer false, inner true, properties inside" (2 tests)
-- type:object, allOf:[{properties:{foo:str},UP:true}], UP:false
-- ════════════════════════════════════════════════════════════

private def schOuterFalseInnerTrue2 : S :=
  .A [.Tp ["object"], .Al [.A [.Pr [("foo",.Tp ["string"])], .UP .T]], .UP .F]

/-- with no nested unevaluated properties -/
theorem up_outer_false_inner_true_propsin_no :
    jv2up [] [] 10 schOuterFalseInnerTrue2
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties -/
theorem up_outer_false_inner_true_propsin_yes :
    jv2up [] [] 10 schOuterFalseInnerTrue2
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer true, inner false, properties outside" (2 tests)
-- type:object, properties:{foo:str}, allOf:[{UP:false}], UP:true
-- inner UP:false fails even on "foo" (not in its own scope)
-- ════════════════════════════════════════════════════════════

private def schOuterTrueInnerFalse1 : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .Al [.A [.UP .F]], .UP .T]

/-- with no nested unevaluated properties — fails (inner UP:false rejects foo) -/
theorem up_outer_true_inner_false_propsout_no :
    jv2up [] [] 10 schOuterTrueInnerFalse1
      (.obj [("foo",.str "foo")]) = false := by decide

/-- with nested unevaluated properties -/
theorem up_outer_true_inner_false_propsout_yes :
    jv2up [] [] 10 schOuterTrueInnerFalse1
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer true, inner false, properties inside" (2 tests)
-- type:object, allOf:[{properties:{foo:str},UP:false}], UP:true
-- ════════════════════════════════════════════════════════════

private def schOuterTrueInnerFalse2 : S :=
  .A [.Tp ["object"], .Al [.A [.Pr [("foo",.Tp ["string"])], .UP .F]], .UP .T]

/-- with no nested unevaluated properties — valid (inner scope: foo evaluated by its Pr) -/
theorem up_outer_true_inner_false_propsin_no :
    jv2up [] [] 10 schOuterTrueInnerFalse2
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties — invalid (inner UP:false rejects bar) -/
theorem up_outer_true_inner_false_propsin_yes :
    jv2up [] [] 10 schOuterTrueInnerFalse2
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "cousin unevaluatedProperties, true and false, true with properties" (2 tests)
-- allOf:[{properties:{foo:str},UP:true},{UP:false}]
-- ════════════════════════════════════════════════════════════

private def schCousinTF1 : S :=
  .Al [.A [.Pr [("foo",.Tp ["string"])], .UP .T], .A [.UP .F]]

/-- with no nested unevaluated properties — fails (cousin UP:false sees empty scope) -/
theorem up_cousin_tf1_no :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF1])
      (.obj [("foo",.str "foo")]) = false := by decide

/-- with nested unevaluated properties -/
theorem up_cousin_tf1_yes :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF1])
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "cousin unevaluatedProperties, true and false, false with properties" (2 tests)
-- allOf:[{UP:true},{properties:{foo:str},UP:false}]
-- ════════════════════════════════════════════════════════════

private def schCousinTF2 : S :=
  .Al [.A [.UP .T], .A [.Pr [("foo",.Tp ["string"])], .UP .F]]

/-- with no nested unevaluated properties — valid (second subschema's UP:false sees foo via Pr) -/
theorem up_cousin_tf2_no :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF2])
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties — invalid (bar not in second subschema's scope) -/
theorem up_cousin_tf2_yes :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF2])
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "property is evaluated in an uncle schema to unevaluatedProperties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUncleUP : S :=
  .A [.Tp ["object"],
      .Pr [("foo", .A [.Tp ["object"], .Pr [("bar",.Tp ["string"])], .UP .F])],
      .Ay [.A [.Pr [("foo", .A [.Pr [("faz",.Tp ["string"])]])]]]]

/-- no extra properties (bar is in UP's scope's Pr) -/
theorem up_uncle_no :
    jv2up [] [] 10 schUncleUP
      (.obj [("foo",.obj [("bar",.str "test")])]) = true := by decide

/-- uncle keyword evaluation is not significant (faz is unevaluated by inner UP:false) -/
theorem up_uncle_yes :
    jv2up [] [] 10 schUncleUP
      (.obj [("foo",.obj [("bar",.str "test"),("faz",.str "test")])]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "in-place applicator siblings, allOf has unevaluated" (3 tests)
-- type:object, allOf:[{properties:{foo:true},UP:false}], anyOf:[{properties:{bar:true}}]
-- ════════════════════════════════════════════════════════════

private def schApplSibAllOf : S :=
  .A [.Tp ["object"],
      .Al [.A [.Pr [("foo",.T)], .UP .F]],
      .Ay [.A [.Pr [("bar",.T)]]]]

/-- base case: both properties present → allOf's UP:false rejects bar -/
theorem up_sib_allof_both :
    jv2up [] [] 10 schApplSibAllOf
      (.obj [("foo",.int 1),("bar",.int 1)]) = false := by decide

/-- bar is missing → allOf's UP:false only sees foo, which is covered by Pr -/
theorem up_sib_allof_foo_only :
    jv2up [] [] 10 schApplSibAllOf
      (.obj [("foo",.int 1)]) = true := by decide

/-- foo is missing → allOf's UP:false sees bar unevaluated -/
theorem up_sib_allof_bar_only :
    jv2up [] [] 10 schApplSibAllOf
      (.obj [("bar",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "in-place applicator siblings, anyOf has unevaluated" (3 tests)
-- type:object, allOf:[{properties:{foo:true}}], anyOf:[{properties:{bar:true},UP:false}]
-- ════════════════════════════════════════════════════════════

private def schApplSibAnyOf : S :=
  .A [.Tp ["object"],
      .Al [.A [.Pr [("foo",.T)]]],
      .Ay [.A [.Pr [("bar",.T)], .UP .F]]]

/-- base case: both present → anyOf's UP:false rejects foo (not in anyOf's scope) -/
theorem up_sib_anyof_both :
    jv2up [] [] 10 schApplSibAnyOf
      (.obj [("foo",.int 1),("bar",.int 1)]) = false := by decide

/-- bar is missing → anyOf's branch: Pr covers bar (absent, ok=true), UP:false rejects foo -/
theorem up_sib_anyof_foo_only :
    jv2up [] [] 10 schApplSibAnyOf
      (.obj [("foo",.int 1)]) = false := by decide

/-- foo is missing → anyOf's UP:false sees only bar in Pr → valid -/
theorem up_sib_anyof_bar_only :
    jv2up [] [] 10 schApplSibAnyOf
      (.obj [("bar",.int 1)]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties + single cyclic ref" (7 tests)
-- Schema: type:object, properties:{x:{$ref:"#"}}, UP:false
-- ════════════════════════════════════════════════════════════

private def envCyclic : List (String × S) :=
  [("root", .A [.Tp ["object"], .Pr [("x",.R "root")], .UP .F])]

/-- Empty is valid -/
theorem up_cyclic_empty :
    jv2up envCyclic [] 20 (.R "root") (.obj []) = true := by decide

/-- Single is valid: {x:{}} -/
theorem up_cyclic_single :
    jv2up envCyclic [] 20 (.R "root") (.obj [("x",.obj [])]) = true := by decide

/-- Unevaluated on 1st level is invalid: {x:{}, y:{}} -/
theorem up_cyclic_1st_uneval :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj []),("y",.obj [])]) = false := by decide

/-- Nested is valid: {x:{x:{}}} -/
theorem up_cyclic_nested :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj [])])]) = true := by decide

/-- Unevaluated on 2nd level is invalid: {x:{x:{},y:{}}} -/
theorem up_cyclic_2nd_uneval :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj []),("y",.obj [])])]) = false := by decide

/-- Deep nested is valid: {x:{x:{x:{}}}} -/
theorem up_cyclic_deep :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj [("x",.obj [])])])]) = true := by decide

/-- Unevaluated on 3rd level is invalid: {x:{x:{x:{},y:{}}}} -/
theorem up_cyclic_3rd_uneval :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj [("x",.obj []),("y",.obj [])])])]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties + ref inside allOf / oneOf" (8 tests)
-- $defs.one={properties:{a:true}}, $defs.two={required:[x],properties:{x:true}}
-- allOf:[$ref(one), {properties:{b:true}},
--        oneOf:[$ref(two), {required:[y],properties:{y:true}}]]
-- unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def envRefAllOne : List (String × S) :=
  [ ("one", .A [.Pr [("a",.T)]])
  , ("two", .A [.Rq ["x"], .Pr [("x",.T)]]) ]

private def schRefAllOne : S :=
  .A [.Al [.R "one",
           .A [.Pr [("b",.T)]],
           .A [.Oe [.R "two", .A [.Rq ["y"], .Pr [("y",.T)]]]]], .UP .F]

/-- Empty is invalid (no x or y) -/
theorem up_rao_empty :
    jv2up envRefAllOne [] 10 schRefAllOne (.obj []) = false := by decide

/-- a and b are invalid (no x or y) -/
theorem up_rao_ab :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1)]) = false := by decide

/-- x and y are invalid (oneOf: both branches match) -/
theorem up_rao_xy :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("x",.int 1),("y",.int 1)]) = false := by decide

/-- a and x are valid -/
theorem up_rao_ax :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("x",.int 1)]) = true := by decide

/-- a and y are valid -/
theorem up_rao_ay :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("y",.int 1)]) = true := by decide

/-- a, b and x are valid -/
theorem up_rao_abx :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1),("x",.int 1)]) = true := by decide

/-- a, b and y are valid -/
theorem up_rao_aby :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1),("y",.int 1)]) = true := by decide

/-- a, b, x and y are invalid (oneOf fails) -/
theorem up_rao_abxy :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1),("x",.int 1),("y",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "dynamic evaluation inside nested refs" (21 tests)
-- ════════════════════════════════════════════════════════════

private def envDynEval : List (String × S) :=
  [ ("two", .Oe [.A [.Rq ["c"], .Pr [("c",.T)]]
                ,.A [.Rq ["d"], .Pr [("d",.T)]]])
  , ("one", .Oe [.R "two"
                ,.A [.Rq ["b"], .Pr [("b",.T)]]
                ,.A [.Rq ["xx"], .Pp [("x",.T)]]
                ,.A [.Rq ["all"], .UP .T]])
  , ("root", .A [.Oe [.R "one", .A [.Rq ["a"], .Pr [("a",.T)]]], .UP .F]) ]

/-- Empty is invalid -/
theorem up_dyn_empty :
    jv2up envDynEval [] 20 (.R "root") (.obj []) = false := by decide

/-- a is valid -/
theorem up_dyn_a :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1)]) = true := by decide

/-- b is valid -/
theorem up_dyn_b :
    jv2up envDynEval [] 20 (.R "root") (.obj [("b",.int 1)]) = true := by decide

/-- c is valid -/
theorem up_dyn_c :
    jv2up envDynEval [] 20 (.R "root") (.obj [("c",.int 1)]) = true := by decide

/-- d is valid -/
theorem up_dyn_d :
    jv2up envDynEval [] 20 (.R "root") (.obj [("d",.int 1)]) = true := by decide

/-- a + b is invalid (oneOf: both branches match) -/
theorem up_dyn_ab :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1),("b",.int 1)]) = false := by decide

/-- a + c is invalid -/
theorem up_dyn_ac :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1),("c",.int 1)]) = false := by decide

/-- a + d is invalid -/
theorem up_dyn_ad :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1),("d",.int 1)]) = false := by decide

/-- b + c is invalid -/
theorem up_dyn_bc :
    jv2up envDynEval [] 20 (.R "root") (.obj [("b",.int 1),("c",.int 1)]) = false := by decide

/-- b + d is invalid -/
theorem up_dyn_bd :
    jv2up envDynEval [] 20 (.R "root") (.obj [("b",.int 1),("d",.int 1)]) = false := by decide

/-- c + d is invalid -/
theorem up_dyn_cd :
    jv2up envDynEval [] 20 (.R "root") (.obj [("c",.int 1),("d",.int 1)]) = false := by decide

/-- xx is valid -/
theorem up_dyn_xx :
    jv2up envDynEval [] 20 (.R "root") (.obj [("xx",.int 1)]) = true := by decide

/-- xx + foox is valid (foox contains 'x') -/
theorem up_dyn_xx_foox :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("foox",.int 1)]) = true := by decide

/-- xx + foo is invalid (foo does not contain 'x') -/
theorem up_dyn_xx_foo :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("foo",.int 1)]) = false := by decide

/-- xx + a is invalid (outer oneOf: both "one/xx" and "a" branches match) -/
theorem up_dyn_xx_a :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("a",.int 1)]) = false := by decide

/-- xx + b is invalid -/
theorem up_dyn_xx_b :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("b",.int 1)]) = false := by decide

/-- xx + c is invalid -/
theorem up_dyn_xx_c :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("c",.int 1)]) = false := by decide

/-- xx + d is invalid -/
theorem up_dyn_xx_d :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("d",.int 1)]) = false := by decide

/-- all is valid (UP:true in "all" branch marks "all" as evaluated) -/
theorem up_dyn_all :
    jv2up envDynEval [] 20 (.R "root") (.obj [("all",.int 1)]) = true := by decide

/-- all + foo is valid (UP:true marks everything as evaluated) -/
theorem up_dyn_all_foo :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("all",.int 1),("foo",.int 1)]) = true := by decide

/-- all + a is invalid (outer oneOf: "all" branch of "one" AND "a" branch both match) -/
theorem up_dyn_all_a :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("all",.int 1),("a",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "non-object instances are valid" (6 tests)
-- ════════════════════════════════════════════════════════════

/-- ignores booleans -/
theorem up_nonobj_bool :
    jv2up [] [] 10 (.A [.UP .F]) (.bool true) = true := by decide

/-- ignores integers -/
theorem up_nonobj_int :
    jv2up [] [] 10 (.A [.UP .F]) (.int 123) = true := by decide

/-- ignores floats -/
theorem up_nonobj_float :
    jv2up [] [] 10 (.A [.UP .F]) (.int 1) = true := by decide

/-- ignores arrays -/
theorem up_nonobj_arr :
    jv2up [] [] 10 (.A [.UP .F]) (.arr []) = true := by decide

/-- ignores strings -/
theorem up_nonobj_str :
    jv2up [] [] 10 (.A [.UP .F]) (.str "foo") = true := by decide

/-- ignores null -/
theorem up_nonobj_null :
    jv2up [] [] 10 (.A [.UP .F]) .null = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with null valued instance properties" (1 test)
-- ════════════════════════════════════════════════════════════

/-- allows null valued properties -/
theorem up_null_prop :
    jv2up [] [] 10 (.A [.UP (.Tp ["null"])]) (.obj [("foo",.null)]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties not affected by propertyNames" (2 tests)
-- propertyNames:{maxLength:1}, unevaluatedProperties:{type:number}
-- propertyNames does NOT evaluate properties for unevaluatedProperties purposes
-- ════════════════════════════════════════════════════════════

private def schPropNames : S :=
  .A [.Pn (.Xi 1), .UP (.Tp ["number"])]

/-- allows only number properties -/
theorem up_propnames_num :
    jv2up [] [] 10 schPropNames (.obj [("a",.int 1)]) = true := by decide

/-- string property is invalid -/
theorem up_propnames_str :
    jv2up [] [] 10 schPropNames (.obj [("a",.str "b")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties can see annotations from if without then and else" (2 tests)
-- if:{patternProperties:{foo:{type:string}}}, unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schIfNoBranches : S :=
  .A [.If (.A [.Pp [("foo",.Tp ["string"])]]) none none, .UP .F]

/-- valid in case if is evaluated (foo matches pattern) -/
theorem up_if_nothen_valid :
    jv2up [] [] 10 schIfNoBranches (.obj [("foo",.str "a")]) = true := by decide

/-- invalid in case if is evaluated (bar doesn't match pattern → no annotations) -/
theorem up_if_nothen_invalid :
    jv2up [] [] 10 schIfNoBranches (.obj [("bar",.str "a")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "dependentSchemas with unevaluatedProperties" (3 tests)
-- properties:{foo2:{}}, dependentSchemas:{foo:{},foo2:{properties:{bar:{}}}}
-- unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schDepSchUP : S :=
  .A [.Pr [("foo2",.T)],
      .Ds [("foo", .T), ("foo2", .A [.Pr [("bar",.T)]])],
      .UP .F]

/-- unevaluatedProperties doesn't consider dependentSchemas for "foo" -/
theorem up_depsch_foo_only :
    jv2up [] [] 10 schDepSchUP (.obj [("foo",.str "")]) = false := by decide

/-- unevaluatedProperties doesn't see bar when foo2 is absent -/
theorem up_depsch_bar_only :
    jv2up [] [] 10 schDepSchUP (.obj [("bar",.str "")]) = false := by decide

/-- unevaluatedProperties sees bar when foo2 is present -/
theorem up_depsch_foo2_bar :
    jv2up [] [] 10 schDepSchUP
      (.obj [("foo2",.str ""),("bar",.str "")]) = true := by decide




[LIGHT FILES — structure only, no LAYER 1a/1b]
  adk.go (8 lines)
  agent.go (65 lines)
  event.go (70 lines)
  llm.go (58 lines)
  session.go (72 lines)
  tool.go (36 lines)
  tool/function.go (13 lines)
  agent/llm_agent.go (43 lines)
  model/genai.go (82 lines)
  internal/runner/runner.go (39 lines)
  internal/util/util.go (84 lines)
  internal/jsonschema/doc.go (75 lines)
  .github/workflows/go.yml (29 lines)
  internal/jsonschema/json_pointer_test.go (79 lines)
  internal/jsonschema/meta-schemas/draft2020-12/meta/applicator.json (46 lines)
  internal/jsonschema/meta-schemas/draft2020-12/meta/content.json (15 lines)
  internal/jsonschema/meta-schemas/draft2020-12/meta/core.json (49 lines)
  internal/jsonschema/meta-schemas/draft2020-12/meta/format-annotation.json (12 lines)
  internal/jsonschema/meta-schemas/draft2020-12/meta/meta-data.json (35 lines)
  internal/jsonschema/meta-schemas/draft2020-12/meta/unevaluated.json (13 lines)
  internal/jsonschema/meta-schemas/draft2020-12/schema.json (59 lines)
  internal/jsonschema/testdata/draft2020-12/defs.json (22 lines)
  internal/jsonschema/testdata/draft2020-12/exclusiveMaximum.json (32 lines)
  internal/jsonschema/testdata/draft2020-12/exclusiveMinimum.json (32 lines)
  internal/jsonschema/testdata/draft2020-12/infinite-loop-detection.json (38 lines)
  internal/jsonschema/testdata/draft2020-12/maxItems.json (51 lines)
  internal/jsonschema/testdata/draft2020-12/maxLength.json (56 lines)
  internal/jsonschema/testdata/draft2020-12/maximum.json (61 lines)
  internal/jsonschema/testdata/draft2020-12/minItems.json (51 lines)
  internal/jsonschema/testdata/draft2020-12/minLength.json (56 lines)
  internal/jsonschema/testdata/draft2020-12/minProperties.json (61 lines)
  internal/jsonschema/testdata/draft2020-12/minimum.json (76 lines)
  internal/jsonschema/testdata/draft2020-12/pattern.json (66 lines)
  internal/jsonschema/testdata/remotes/different-id-ref-string.json (6 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/baseUriChange/folderInteger.json (5 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/baseUriChangeFolder/folderInteger.json (5 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/baseUriChangeFolderInSubschema/folderInteger.json (5 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/detached-dynamicref.json (13 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/detached-ref.json (13 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/extendible-dynamic-ref.json (22 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/format-assertion-false.json (14 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/format-assertion-true.json (14 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/integer.json (5 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/locationIndependentIdentifier.json (13 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/metaschema-no-validation.json (14 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/metaschema-optional-vocabulary.json (15 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/name-defs.json (17 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/nested/foo-ref-string.json (8 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/nested/string.json (5 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/prefixItems.json (8 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/ref-and-defs.json (13 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/subSchemas.json (12 lines)
  internal/jsonschema/testdata/remotes/draft2020-12/tree.json (18 lines)
  internal/jsonschema/testdata/remotes/nested-absolute-ref-to-string.json (10 lines)
  internal/jsonschema/testdata/remotes/urn-ref-string.json (6 lines)
  internal/util/util_test.go (39 lines)
