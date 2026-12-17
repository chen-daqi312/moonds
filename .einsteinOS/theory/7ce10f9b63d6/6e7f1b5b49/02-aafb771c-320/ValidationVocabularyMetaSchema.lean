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
