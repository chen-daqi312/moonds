/-!
# MODULE: json_schema_core
SOURCES: internal/jsonschema/schema.go
The `Schema` data type of JSON Schema draft 2020-12: its well-formedness checks,
its JSON (un)marshalling rules for `type`, booleans, `const` and integer keywords,
its description string, and the preorder traversal of its subschema tree.

## Source semantics
* `Type` and `Types` are mutually exclusive, as are `Defs` and `Definitions`;
  `basicChecks` (and hence `MarshalJSON`) rejects a schema that sets both.
* `MarshalJSON` writes `type` as a string from `Type`, an array from `Types`, or omits it.
* `UnmarshalJSON`: `true` is the empty schema, `false` is `falseSchema` = `{not: {}}`;
  a `type` starting with `"` sets `Type`, with `[` sets `Types`, anything else is an
  error; an explicit `const: null` becomes a non-nil pointer to nil while an absent
  `const` stays nil.
* The integer keywords accept integral JSON numbers (with or without a decimal point)
  in the int32 range only.
* `String` prefers the URI, then the (dynamic) anchor, then the JSON Pointer path,
  then `<anonymous schema>`.
* `every f` applies `f` in preorder and stops at the first false; `everyChild`
  visits the immediate children, maps in sorted key order; `schemaFieldInfos` lists
  the JSON-visible fields sorted by JSON name (`type` is not among them).
* `Ptr x` points to a fresh variable holding `x`.

## Form template identifiers
Schema (type/defs presence) → `Shape`; basicChecks → `basicChecks`;
MarshalJSON's "type" → `marshalType`; UnmarshalJSON(bool) → `ofBool`; falseSchema → `falseSchema`
over `Kw` (keyword subset); the "type" raw dispatch → `unmarshalType`;
unmarshalAnyPtr → `unmarshalConst`; integer.UnmarshalJSON → `unmarshalInteger` over `NumLit`;
Ptr → `ptr`; String → `describe`; schema tree → `STree`/`SForest`;
every → `STree.every`; everyChild → `STree.everyChild`; all → `STree.nodes`;
children → `STree.children`; schemaFieldInfos → `schemaFieldNames`;
schemaFieldMap → `fieldMap`; the declaration order → `declaredFieldNames`.
-/

namespace EinsteinOS.Schema

-- § Type / Types and Defs / Definitions exclusivity

/-- The parts of a `Schema` that `basicChecks` inspects. -/
structure Shape where
  typ : String := ""
  types : Option (List String) := none
  hasDefs : Bool := false
  hasDefinitions : Bool := false

/-- `basicChecks`. -/
def basicChecks (s : Shape) : Except String Unit :=
  if s.typ ≠ "" ∧ s.types.isSome then .error "both Type and Types are set; at most one should be"
  else if s.hasDefs ∧ s.hasDefinitions then .error "both Defs and Definitions are set; at most one should be"
  else .ok ()

/-- `basicChecks` succeeds exactly when neither exclusive pair is doubly set. -/
theorem basicChecks_ok_iff (s : Shape) :
    (basicChecks s).toOption = some () ↔
      ¬(s.typ ≠ "" ∧ s.types.isSome) ∧ ¬(s.hasDefs ∧ s.hasDefinitions) := by
  unfold basicChecks
  by_cases h1 : s.typ ≠ "" ∧ s.types.isSome
  · simp [h1, Except.toOption]
  · by_cases h2 : s.hasDefs ∧ s.hasDefinitions
    · simp [h1, h2, Except.toOption]
    · simp [h1, h2, Except.toOption]

/-- Setting both `Type` and `Types` is rejected. -/
theorem basicChecks_type_types (t : String) (ts : List String) (h : t ≠ "") :
    (basicChecks { typ := t, types := some ts }).toOption = none := by
  simp [basicChecks, h, Except.toOption]

/-- Setting both `$defs` and `definitions` is rejected. -/
theorem basicChecks_defs_definitions :
    (basicChecks { hasDefs := true, hasDefinitions := true }).toOption = none := by
  simp [basicChecks, Except.toOption]

/-- The JSON value written for `type`. -/
inductive TypeJSON where
  | str (t : String)
  | arr (ts : List String)
  deriving DecidableEq

/-- `MarshalJSON`: fail on `basicChecks`, else emit `type` from `Type` or `Types`. -/
def marshalType (s : Shape) : Except String (Option TypeJSON) :=
  match basicChecks s with
  | .error e => .error e
  | .ok () =>
    if s.typ ≠ "" then .ok (some (.str s.typ))
    else match s.types with
      | some ts => .ok (some (.arr ts))
      | none => .ok none

/-- `MarshalJSON` fails exactly when `basicChecks` fails. -/
theorem marshalType_error_iff (s : Shape) :
    (marshalType s).toOption = none ↔ (basicChecks s).toOption = none := by
  unfold marshalType
  cases h : basicChecks s with
  | error e => simp [Except.toOption]
  | ok u =>
    cases u
    simp only [Except.toOption]
    by_cases ht : s.typ ≠ ""
    · simp [ht]
    · cases s.types <;> simp [ht]

/-- A single `Type` is marshalled as a JSON string. -/
theorem marshalType_single (t : String) (h : t ≠ "") :
    (marshalType { typ := t }).toOption = some (some (.str t)) := by
  simp [marshalType, basicChecks, h, Except.toOption]

/-- `Types` is marshalled as a JSON array. -/
theorem marshalType_multi (ts : List String) :
    (marshalType { types := some ts }).toOption = some (some (.arr ts)) := by
  simp [marshalType, basicChecks, Except.toOption]

/-- With neither set, `type` is omitted. -/
theorem marshalType_none : (marshalType {}).toOption = some none := by
  simp [marshalType, basicChecks, Except.toOption]

-- § Boolean schemas

/-- The keyword subset needed to state the boolean-schema rules. -/
inductive Kw where
  | empty
  | notOf (k : Kw)
  deriving DecidableEq

/-- `falseSchema`: `{not: {}}`, which fails every value. -/
def falseSchema : Kw := .notOf .empty

/-- `UnmarshalJSON` of a JSON boolean. -/
def ofBool : Bool → Kw
  | true => .empty
  | false => falseSchema

/-- Validity of a value against the keyword subset (the value is irrelevant here). -/
def Kw.accepts : Kw → Bool
  | .empty => true
  | .notOf k => !k.accepts

/-- `true` unmarshals to the empty schema. -/
theorem ofBool_true : ofBool true = .empty := rfl

/-- `false` unmarshals to `falseSchema`. -/
theorem ofBool_false : ofBool false = falseSchema := rfl

/-- The empty schema validates every instance. -/
theorem empty_accepts : Kw.empty.accepts = true := rfl

/-- `falseSchema` fails to validate any value. -/
theorem falseSchema_rejects : falseSchema.accepts = false := rfl

/-- A boolean schema accepts exactly when the boolean is `true`. -/
theorem ofBool_accepts (b : Bool) : (ofBool b).accepts = b := by cases b <;> rfl

-- § Unmarshalling "type"

/-- The result of unmarshalling the raw `type` member. -/
inductive TypeField where
  | absent
  | single
  | multi
  deriving DecidableEq

/-- The dispatch on the first byte of the raw `type` value. -/
def unmarshalType (raw : List Char) : Except String TypeField :=
  match raw with
  | [] => .ok .absent
  | c :: _ =>
    if c = '"' then .ok .single
    else if c = '[' then .ok .multi
    else .error "invalid value for \"type\""

/-- A JSON string for `type` sets `Type`. -/
theorem unmarshalType_string : (unmarshalType "\"string\"".toList).toOption = some .single := by
  decide

/-- A JSON array for `type` sets `Types`. -/
theorem unmarshalType_array :
    (unmarshalType "[\"null\",\"string\"]".toList).toOption = some .multi := by decide

/-- Any other JSON value for `type` is an error. -/
theorem unmarshalType_other : (unmarshalType "3".toList).toOption = none := by decide

/-- An absent `type` sets neither field. -/
theorem unmarshalType_absent : (unmarshalType []).toOption = some .absent := rfl

-- § Unmarshalling "const"

/-- The value of `Const`: `none` is a nil pointer, `some none` a pointer to JSON null. -/
abbrev ConstField := Option (Option (List Char))

/-- `unmarshalAnyPtr` on the raw `const` member. -/
def unmarshalConst (raw : List Char) : ConstField :=
  if raw = [] then none
  else if raw = "null".toList then some none
  else some (some raw)

/-- An absent `const` leaves `Const` nil. -/
theorem unmarshalConst_absent : unmarshalConst [] = none := rfl

/-- An explicit `const: null` gives a non-nil pointer to null, unlike an absent `const`. -/
theorem unmarshalConst_null : unmarshalConst "null".toList = some none := by decide

/-- Absent and explicit-null `const` are distinguished. -/
theorem unmarshalConst_null_ne_absent : unmarshalConst "null".toList ≠ unmarshalConst [] := by
  decide

-- § Integer keywords

/-- A JSON number literal: `int i` has no decimal point; `dec m e` denotes `m / 10^e`. -/
inductive NumLit where
  | int (i : Int)
  | dec (m : Int) (e : Nat)

/-- Least and greatest int32 values. -/
def minInt32 : Int := -2147483648
/-- Greatest int32 value. -/
def maxInt32 : Int := 2147483647

/-- `integer.UnmarshalJSON`: integral value check, then the int32 range check. -/
def unmarshalInteger : NumLit → Except String Int
  | .int i =>
    if i < minInt32 ∨ i > maxInt32 then .error "integer is out of range" else .ok i
  | .dec m e =>
    if m % (10 ^ e : Int) ≠ 0 then .error "not an integer value"
    else
      let i := m / (10 ^ e : Int)
      if i < minInt32 ∨ i > maxInt32 then .error "integer is out of range" else .ok i

/-- Every accepted integer keyword value is within the int32 range. -/
theorem unmarshalInteger_range (n : NumLit) (i : Int)
    (h : unmarshalInteger n = .ok i) : minInt32 ≤ i ∧ i ≤ maxInt32 := by
  cases n with
  | int j =>
    simp only [unmarshalInteger] at h
    split at h
    · cases h
    · cases h; omega
  | dec m e =>
    simp only [unmarshalInteger] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; omega

/-- A decimal number with zero fraction such as `3.0` is accepted as `3`. -/
theorem unmarshalInteger_dec_integral : (unmarshalInteger (.dec 30 1)).toOption = some 3 := by
  decide

/-- A number with a non-zero fraction such as `3.5` is rejected. -/
theorem unmarshalInteger_dec_fraction : (unmarshalInteger (.dec 35 1)).toOption = none := by
  decide

/-- `2^31` is out of range on every platform. -/
theorem unmarshalInteger_overflow : (unmarshalInteger (.int 2147483648)).toOption = none := by
  decide

/-- The smallest int32 is accepted. -/
theorem unmarshalInteger_min :
    (unmarshalInteger (.int (-2147483648))).toOption = some (-2147483648) := by decide

/-- An in-range integer without decimal point is accepted unchanged. -/
theorem unmarshalInteger_int (i : Int) (h1 : minInt32 ≤ i) (h2 : i ≤ maxInt32) :
    unmarshalInteger (.int i) = .ok i := by
  simp [unmarshalInteger, show ¬(i < minInt32 ∨ i > maxInt32) by omega]

-- § Ptr

/-- `Ptr`: a pointer (`some`) to a new variable holding `x`. -/
def ptr {T : Type} (x : T) : Option T := some x

/-- Dereferencing `Ptr x` gives `x`. -/
theorem ptr_deref {T : Type} (x : T) : (ptr x).get rfl = x := rfl

/-- `Ptr x` is never nil. -/
theorem ptr_ne_none {T : Type} (x : T) : ptr x ≠ none := by simp [ptr]

-- § String

/-- The inputs of `String`. -/
structure Desc where
  uri : Option String := none
  anchor : String := ""
  dynamicAnchor : String := ""
  baseUri : String := ""
  path : String := ""

/-- `String`: a short description of the schema. -/
def describe (d : Desc) : String :=
  match d.uri with
  | some u => if u ≠ "" then u else rest d
  | none => rest d
where
  rest (d : Desc) : String :=
    let a := if d.anchor ≠ "" then d.anchor else d.dynamicAnchor
    if a ≠ "" then d.baseUri ++ ", anchor " ++ a
    else if d.path ≠ "" then d.path
    else "<anonymous schema>"

/-- A schema with a non-empty URI is described by its URI. -/
theorem describe_uri (d : Desc) (u : String) (h1 : d.uri = some u) (h2 : u ≠ "") :
    describe d = u := by simp [describe, h1, h2]

/-- Without a URI, an anchor is described relative to the base URI. -/
theorem describe_anchor (d : Desc) (h1 : d.uri = none) (h2 : d.anchor ≠ "") :
    describe d = d.baseUri ++ ", anchor " ++ d.anchor := by
  simp [describe, describe.rest, h1, h2]

/-- `$anchor` takes precedence over `$dynamicAnchor` (`cmp.Or`). -/
theorem describe_dynamic_anchor (d : Desc) (h1 : d.uri = none) (h2 : d.anchor = "")
    (h3 : d.dynamicAnchor ≠ "") :
    describe d = d.baseUri ++ ", anchor " ++ d.dynamicAnchor := by
  simp [describe, describe.rest, h1, h2, h3]

/-- Without URI or anchors, the JSON Pointer path describes the schema. -/
theorem describe_path (d : Desc) (h1 : d.uri = none) (h2 : d.anchor = "")
    (h3 : d.dynamicAnchor = "") (h4 : d.path ≠ "") : describe d = d.path := by
  simp [describe, describe.rest, h1, h2, h3, h4]

/-- A schema with nothing to identify it is anonymous. -/
theorem describe_anonymous : describe {} = "<anonymous schema>" := by
  simp [describe, describe.rest]

-- § Subschema traversal

mutual
/-- A schema with its immediate subschemas in `everyChild` order. -/
inductive STree (α : Type) where
  | node (a : α) (cs : SForest α)
/-- A sequence of subschemas. -/
inductive SForest (α : Type) where
  | nil
  | cons (t : STree α) (r : SForest α)
end

mutual
/-- `every`: apply `f` preorder to every schema, stopping at the first false. -/
def STree.every {α : Type} (f : STree α → Bool) : STree α → Bool
  | t@(.node _ cs) => f t && SForest.every f cs
/-- `every` over a sequence of subtrees. -/
def SForest.every {α : Type} (f : STree α → Bool) : SForest α → Bool
  | .nil => true
  | .cons t r => STree.every f t && SForest.every f r
end

mutual
/-- `all`: the schemas in preorder. -/
def STree.nodes {α : Type} : STree α → List (STree α)
  | t@(.node _ cs) => t :: SForest.nodes cs
/-- Preorder of a sequence of subtrees. -/
def SForest.nodes {α : Type} : SForest α → List (STree α)
  | .nil => []
  | .cons t r => STree.nodes t ++ SForest.nodes r
end

/-- The immediate children of a forest as a list. -/
def SForest.toList {α : Type} : SForest α → List (STree α)
  | .nil => []
  | .cons t r => t :: r.toList

/-- `children`: the immediate subschemas. -/
def STree.children {α : Type} : STree α → List (STree α)
  | .node _ cs => cs.toList

/-- `everyChild`: whether `f` holds for every immediate child. -/
def STree.everyChild {α : Type} (f : STree α → Bool) (t : STree α) : Bool :=
  t.children.all f

mutual
/-- `every f` is exactly "`f` holds on every schema of the preorder `all`". -/
theorem STree.every_eq_all {α : Type} (f : STree α → Bool) :
    ∀ t : STree α, t.every f = t.nodes.all f
  | .node a cs => by
    simp [STree.every, STree.nodes, SForest.every_eq_all f cs]
/-- The forest version of `every_eq_all`. -/
theorem SForest.every_eq_all {α : Type} (f : STree α → Bool) :
    ∀ cs : SForest α, cs.every f = cs.nodes.all f
  | .nil => rfl
  | .cons t r => by
    simp [SForest.every, SForest.nodes, STree.every_eq_all f t, SForest.every_eq_all f r]
end

/-- The schema itself is the first schema visited. -/
theorem nodes_head {α : Type} (t : STree α) : t.nodes.head? = some t := by
  cases t; simp [STree.nodes]

/-- If `f` fails on the root, `every` fails without looking further. -/
theorem every_root_false {α : Type} (f : STree α → Bool) (t : STree α) (h : f t = false) :
    t.every f = false := by
  cases t; simp [STree.every] at h ⊢; simp [h]

/-- If `every f` holds, `f` holds on the root. -/
theorem every_root {α : Type} (f : STree α → Bool) (t : STree α) (h : t.every f = true) :
    f t = true := by
  cases t; simp [STree.every] at h; exact h.1

mutual
/-- Every immediate child appears in the preorder of its forest. -/
theorem SForest.mem_nodes_of_mem {α : Type} :
    ∀ (cs : SForest α) (c : STree α), c ∈ cs.toList → c ∈ cs.nodes
  | .nil, c, h => by simp [SForest.toList] at h
  | .cons t r, c, h => by
    simp [SForest.toList] at h
    simp only [SForest.nodes, List.mem_append]
    rcases h with rfl | h
    · left; cases c; simp [STree.nodes]
    · right; exact SForest.mem_nodes_of_mem r c h
end

mutual
/-- The preorder of an immediate child is part of the preorder of its forest. -/
theorem SForest.nodes_of_child {α : Type} :
    ∀ (fs : SForest α) (d y : STree α), d ∈ fs.toList → y ∈ d.nodes → y ∈ fs.nodes
  | .nil, d, y, hd, _ => by simp [SForest.toList] at hd
  | .cons t' r, d, y, hd, hy => by
    simp [SForest.toList] at hd
    simp only [SForest.nodes, List.mem_append]
    rcases hd with rfl | hd
    · exact Or.inl hy
    · exact Or.inr (SForest.nodes_of_child r d y hd hy)
end

/-- If `every f` holds, it holds for each immediate child (`everyChild` recursion). -/
theorem every_child {α : Type} (f : STree α → Bool) (t c : STree α)
    (h : t.every f = true) (hc : c ∈ t.children) : c.every f = true := by
  cases t with
  | node a cs =>
    simp only [STree.every, Bool.and_eq_true] at h
    rw [SForest.every_eq_all] at h
    rw [STree.every_eq_all]
    simp only [List.all_eq_true] at h ⊢
    intro x hx
    apply h.2
    exact SForest.nodes_of_child cs c x hc hx

/-- `everyChild` holds for a leaf schema with no subschemas. -/
theorem everyChild_leaf {α : Type} (f : STree α → Bool) (a : α) :
    (STree.node a .nil).everyChild f = true := rfl

-- § Field metadata

/-- The JSON names of the `Schema` fields in declaration order (`Type`/`Types` are `json:"-"`). -/
def declaredFieldNames : List String :=
  ["$id", "$schema", "$ref", "$comment", "$defs", "definitions", "$anchor", "$dynamicAnchor",
   "$dynamicRef", "$vocabulary", "title", "description", "default", "deprecated", "readOnly",
   "writeOnly", "examples", "enum", "const", "multipleOf", "minimum", "maximum",
   "exclusiveMinimum", "exclusiveMaximum", "minLength", "maxLength", "pattern", "prefixItems",
   "items", "minItems", "maxItems", "additionalItems", "uniqueItems", "contains", "minContains",
   "maxContains", "unevaluatedItems", "minProperties", "maxProperties", "required",
   "dependentRequired", "properties", "patternProperties", "additionalProperties",
   "propertyNames", "unevaluatedProperties", "allOf", "anyOf", "oneOf", "not", "if", "then",
   "else", "dependentSchemas", "contentEncoding", "contentMediaType", "contentSchema", "format"]

/-- `schemaFieldInfos`: the same names sorted by JSON name. -/
def schemaFieldNames : List String :=
  ["$anchor", "$comment", "$defs", "$dynamicAnchor", "$dynamicRef", "$id", "$ref", "$schema",
   "$vocabulary", "additionalItems", "additionalProperties", "allOf", "anyOf", "const",
   "contains", "contentEncoding", "contentMediaType", "contentSchema", "default", "definitions",
   "dependentRequired", "dependentSchemas", "deprecated", "description", "else", "enum",
   "examples", "exclusiveMaximum", "exclusiveMinimum", "format", "if", "items", "maxContains",
   "maxItems", "maxLength", "maxProperties", "maximum", "minContains", "minItems", "minLength",
   "minProperties", "minimum", "multipleOf", "not", "oneOf", "pattern", "patternProperties",
   "prefixItems", "properties", "propertyNames", "readOnly", "required", "then", "title",
   "unevaluatedItems", "unevaluatedProperties", "uniqueItems", "writeOnly"]

/-- The JSON names of fields holding subschemas (`*Schema`, `[]*Schema`, `map[string]*Schema`),
    in the sorted order in which `everyChild` visits them. -/
def schemaChildFieldNames : List String :=
  ["$defs", "additionalItems", "additionalProperties", "allOf", "anyOf", "contains",
   "contentSchema", "definitions", "dependentSchemas", "else", "if", "items", "not", "oneOf",
   "patternProperties", "prefixItems", "properties", "propertyNames", "then",
   "unevaluatedItems", "unevaluatedProperties"]

/-- `schemaFieldInfos` is sorted strictly by JSON name. -/
theorem schemaFieldNames_sorted : schemaFieldNames.Pairwise (· < ·) := by decide

/-- `schemaFieldInfos` contains exactly the declared JSON-visible fields. -/
theorem schemaFieldNames_perm : schemaFieldNames.isPerm declaredFieldNames = true := by decide

/-- There are 58 JSON-visible `Schema` fields. -/
theorem schemaFieldNames_length : schemaFieldNames.length = 58 := rfl

/-- JSON names are unique, so `schemaFieldMap` is well defined. -/
theorem schemaFieldNames_nodup : schemaFieldNames.Nodup :=
  List.Pairwise.imp (fun h => String.ne_of_lt h) schemaFieldNames_sorted

/-- `type` is not a JSON-visible field name, so it needs special handling in pointers. -/
theorem type_not_field : "type" ∉ schemaFieldNames := by decide

/-- The children are visited in sorted field order. -/
theorem schemaChildFieldNames_sorted : schemaChildFieldNames.Pairwise (· < ·) := by decide

/-- Every subschema-holding field is one of the JSON-visible fields. -/
theorem schemaChildFieldNames_sub : schemaChildFieldNames.all (· ∈ schemaFieldNames) = true := by
  decide

/-- `schemaFieldMap`: from JSON name to field. -/
def fieldMap (name : String) : Option String :=
  if name ∈ schemaFieldNames then some name else none

/-- Every JSON-visible field can be found by its JSON name. -/
theorem fieldMap_mem (n : String) (h : n ∈ schemaFieldNames) : fieldMap n = some n := by
  simp [fieldMap, h]

/-- Looking up `type` in the field map finds nothing. -/
theorem fieldMap_type : fieldMap "type" = none := by simp [fieldMap, type_not_field]

end EinsteinOS.Schema
