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
