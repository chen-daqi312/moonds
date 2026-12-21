/-!
# MODULE: validation_vocabulary_meta_schema
SOURCES: internal/jsonschema/meta-schemas/draft2020-12/meta/validation.json
Executable model of the JSON Schema draft 2020-12 "Validation vocabulary meta-schema": which
values each validation keyword may take inside a schema, and the defaults it declares.

## Source semantics
* The meta-schema is identified by `$id` `https://json-schema.org/draft/2020-12/meta/validation`,
  is written against `https://json-schema.org/draft/2020-12/schema`, and carries the dynamic
  anchor `meta`. A schema is an object or a boolean.
* `type` is one simple type name, or a non-empty array of distinct simple type names; the simple
  types are exactly array, boolean, integer, null, number, object, string.
* `const` accepts anything; `enum` is an array of anything.
* `multipleOf` is a number strictly greater than 0; `maximum`, `exclusiveMaximum`, `minimum`,
  `exclusiveMinimum` are numbers.
* `maxLength`, `maxItems`, `maxContains`, `maxProperties` are non-negative integers; `minLength`,
  `minItems`, `minProperties` are non-negative integers defaulting to 0; `minContains` is a
  non-negative integer defaulting to 1.
* `pattern` is a string (format `regex`, an annotation). `uniqueItems` is a boolean defaulting
  to false.
* `required` is an array of distinct strings defaulting to `[]`; `dependentRequired` is an object
  whose every value is such a string array.
* Keywords not listed here are not constrained by this vocabulary.

## Form template identifiers
simpleTypes → `SimpleType`/`simpleTypeNames`; nonNegativeInteger → `isNonNegInt`;
nonNegativeIntegerDefault0 → `minKeywords` + `defaultOf`; stringArray → `isStringArray`;
properties → `keywordOk`; top-level `type: [object, boolean]` → `metaValid`;
JSON instance → `JVal`; JSON number → `JNum` (rational `num / (den+1)`).
-/

namespace EinsteinOS.ValidationVocabulary

-- § JSON values

/-- A JSON number as an exact rational `num / (den + 1)`. -/
structure JNum where
  num : Int
  den : Nat
  deriving Repr

/-- A JSON value. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : JNum)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))
  deriving Repr

/-- Integral JSON number. -/
def JNum.ofInt (i : Int) : JNum := ⟨i, 0⟩

/-- The number is an integer (its denominator divides its numerator). -/
def JNum.isInt (n : JNum) : Bool := n.num % ((n.den + 1 : Nat) : Int) == 0

/-- The number is strictly positive. -/
def JNum.isPos (n : JNum) : Bool := decide (0 < n.num)

/-- Object lookup. -/
def lookup (kvs : List (String × JVal)) (k : String) : Option JVal :=
  (kvs.find? (fun p => p.1 == k)).map Prod.snd

-- § meta-schema identity

/-- `$schema`. -/
def metaSchemaDialect : String := "https://json-schema.org/draft/2020-12/schema"
/-- `$id`. -/
def metaSchemaId : String := "https://json-schema.org/draft/2020-12/meta/validation"
/-- `$dynamicAnchor`. -/
def dynamicAnchor : String := "meta"
/-- `title`. -/
def title : String := "Validation vocabulary meta-schema"

/-- "$schema": the meta-schema is written in the draft 2020-12 dialect. -/
theorem dialect_is_2020_12 : metaSchemaDialect = "https://json-schema.org/draft/2020-12/schema" := rfl

/-- "$id": the meta-schema's identifier lives under the 2020-12 `meta/` path. -/
theorem id_under_dialect :
    "https://json-schema.org/draft/2020-12/".toList.isPrefixOf metaSchemaId.toList = true := by decide

/-- "$dynamicAnchor": the anchor is `meta`, shared by all 2020-12 vocabulary meta-schemas. -/
theorem anchor_meta : dynamicAnchor = "meta" := rfl

/-- "title". -/
theorem title_exact : title = "Validation vocabulary meta-schema" := rfl

-- § simpleTypes

/-- `$defs/simpleTypes`. -/
inductive SimpleType where
  | array | boolean | integer | null | number | object | string
  deriving DecidableEq, Repr

/-- The JSON spelling of each simple type. -/
def SimpleType.name : SimpleType → String
  | .array => "array" | .boolean => "boolean" | .integer => "integer" | .null => "null"
  | .number => "number" | .object => "object" | .string => "string"

/-- All simple types in the order of the `enum`. -/
def allSimpleTypes : List SimpleType := [.array, .boolean, .integer, .null, .number, .object, .string]

/-- The `enum` of simpleTypes, as strings. -/
def simpleTypeNames : List String := allSimpleTypes.map SimpleType.name

/-- Is this string a simple type name? -/
def isSimpleTypeName (s : String) : Bool := simpleTypeNames.contains s

/-- "simpleTypes" enumerates exactly these seven names, in this order. -/
theorem simpleTypeNames_exact :
    simpleTypeNames = ["array", "boolean", "integer", "null", "number", "object", "string"] := rfl

/-- There are seven simple types. -/
theorem simpleTypes_count : simpleTypeNames.length = 7 := rfl

/-- The names are distinct, so the enum is well-formed. -/
theorem simpleTypeNames_nodup : simpleTypeNames.Nodup := by decide

/-- Every simple type is listed. -/
theorem allSimpleTypes_complete (t : SimpleType) : t ∈ allSimpleTypes := by
  cases t <;> decide

/-- `name` is injective: distinct types have distinct spellings. -/
theorem name_injective (a b : SimpleType) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [SimpleType.name] at h)

/-- `integer` is a simple type name. -/
theorem integer_is_simple : isSimpleTypeName "integer" = true := by decide

/-- `float` is not a simple type name. -/
theorem float_not_simple : isSimpleTypeName "float" = false := by decide

-- § helper definitions

/-- `$defs/nonNegativeInteger`: an integer with `minimum: 0`. -/
def isNonNegInt : JVal → Bool
  | .num n => n.isInt && decide (0 ≤ n.num)
  | _ => false

/-- The strings of an array of strings, or `none`. -/
def strings? : List JVal → Option (List String)
  | [] => some []
  | .str s :: xs => (strings? xs).map (s :: ·)
  | _ :: _ => none

/-- Boolean duplicate-freeness for strings (`uniqueItems: true`). -/
def nodupB : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- `$defs/stringArray`: an array of strings with `uniqueItems: true`. -/
def isStringArray : JVal → Bool
  | .arr xs => match strings? xs with
    | some ss => nodupB ss
    | none => false
  | _ => false

/-- `nodupB` agrees with `List.Nodup`. -/
theorem nodupB_iff (l : List String) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x xs ih => simp [nodupB, ih]

/-- "nonNegativeInteger": 0 is accepted. -/
theorem nonNeg_zero : isNonNegInt (.num (.ofInt 0)) = true := by decide

/-- "minimum: 0": every natural number is accepted. -/
theorem nonNeg_nat (k : Nat) : isNonNegInt (.num (.ofInt k)) = true := by
  simp [isNonNegInt, JNum.ofInt, JNum.isInt]

/-- "minimum: 0": negative integers are rejected. -/
theorem nonNeg_rejects_neg (k : Nat) : isNonNegInt (.num (.ofInt (-(k + 1 : Nat)))) = false := by
  simp [isNonNegInt, JNum.ofInt, JNum.isInt]

/-- "type: integer": a proper fraction such as 1/2 is rejected. -/
theorem nonNeg_rejects_half : isNonNegInt (.num ⟨1, 1⟩) = false := by decide

/-- "type: integer": 4/2 counts as the integer 2 and is accepted. -/
theorem nonNeg_accepts_four_halves : isNonNegInt (.num ⟨4, 1⟩) = true := by decide

/-- "type: integer": a string is rejected. -/
theorem nonNeg_rejects_string (s : String) : isNonNegInt (.str s) = false := rfl

/-- "stringArray": the empty array is accepted (it is also the default). -/
theorem stringArray_empty : isStringArray (.arr []) = true := rfl

/-- "stringArray": distinct strings are accepted. -/
theorem stringArray_distinct : isStringArray (.arr [.str "a", .str "b"]) = true := by decide

/-- "uniqueItems: true": a repeated string is rejected. -/
theorem stringArray_dup : isStringArray (.arr [.str "a", .str "a"]) = false := by decide

/-- "items: {type: string}": a non-string item is rejected. -/
theorem stringArray_non_string : isStringArray (.arr [.str "a", .null]) = false := by decide

/-- "type: array": a bare string is not a string array. -/
theorem stringArray_not_array (s : String) : isStringArray (.str s) = false := rfl

/-- An accepted string array has distinct entries. -/
theorem stringArray_sound (xs : List JVal) (ss : List String) (h : strings? xs = some ss)
    (ha : isStringArray (.arr xs) = true) : ss.Nodup := by
  simp [isStringArray, h] at ha
  exact (nodupB_iff ss).1 ha

-- § keyword constraints

/-- The numeric bound keywords: `type: number`. -/
def numberKeywords : List String := ["maximum", "exclusiveMaximum", "minimum", "exclusiveMinimum"]

/-- Keywords typed `nonNegativeInteger` without a default. -/
def maxKeywords : List String := ["maxLength", "maxItems", "maxContains", "maxProperties"]

/-- Keywords typed `nonNegativeIntegerDefault0`. -/
def minKeywords : List String := ["minLength", "minItems", "minProperties"]

/-- `type` keyword: a simple type, or a non-empty array of distinct simple types. -/
def typeOk : JVal → Bool
  | .str s => isSimpleTypeName s
  | .arr xs => match strings? xs with
    | some ss => !ss.isEmpty && ss.all isSimpleTypeName && nodupB ss
    | none => false
  | _ => false

/-- Is the value a number? -/
def isNumber : JVal → Bool
  | .num _ => true
  | _ => false

/-- What the meta-schema allows for keyword `k` with value `v`. -/
def keywordOk (k : String) (v : JVal) : Bool :=
  if k == "type" then typeOk v
  else if k == "const" then true
  else if k == "enum" then (match v with | .arr _ => true | _ => false)
  else if k == "multipleOf" then (match v with | .num n => n.isPos | _ => false)
  else if numberKeywords.contains k then isNumber v
  else if maxKeywords.contains k || minKeywords.contains k || k == "minContains" then isNonNegInt v
  else if k == "pattern" then (match v with | .str _ => true | _ => false)
  else if k == "uniqueItems" then (match v with | .bool _ => true | _ => false)
  else if k == "required" then isStringArray v
  else if k == "dependentRequired" then
    (match v with | .obj kvs => kvs.all (fun p => isStringArray p.2) | _ => false)
  else true

/-- The top-level `"type": ["object", "boolean"]` plus `properties`. -/
def metaValid : JVal → Bool
  | .bool _ => true
  | .obj kvs => kvs.all (fun p => keywordOk p.1 p.2)
  | _ => false

/-- The keywords this vocabulary constrains (the keys of `properties`). -/
def vocabularyKeywords : List String :=
  ["type", "const", "enum", "multipleOf"] ++ numberKeywords ++
  ["maxLength", "minLength", "pattern", "maxItems", "minItems", "uniqueItems",
   "maxContains", "minContains", "maxProperties", "minProperties", "required", "dependentRequired"]

/-- The vocabulary has exactly 20 keywords. -/
theorem vocabulary_count : vocabularyKeywords.length = 20 := rfl

/-- Keywords are not repeated. -/
theorem vocabulary_nodup : vocabularyKeywords.Nodup := by decide

/-- The max/min families are disjoint and both inside the vocabulary. -/
theorem max_min_in_vocab :
    (maxKeywords ++ minKeywords ++ ["minContains"]).all vocabularyKeywords.contains = true := by decide

-- § top-level shape

/-- "type: [object, boolean]": `true` is a valid schema. -/
theorem bool_true_valid : metaValid (.bool true) = true := rfl

/-- "type: [object, boolean]": `false` is a valid schema. -/
theorem bool_false_valid : metaValid (.bool false) = true := rfl

/-- The empty object is a valid schema. -/
theorem empty_obj_valid : metaValid (.obj []) = true := rfl

/-- "type: [object, boolean]": a string is not a schema. -/
theorem string_not_schema (s : String) : metaValid (.str s) = false := rfl

/-- "type: [object, boolean]": an array is not a schema. -/
theorem array_not_schema (xs : List JVal) : metaValid (.arr xs) = false := rfl

/-- "type: [object, boolean]": a number is not a schema. -/
theorem number_not_schema (n : JNum) : metaValid (.num n) = false := rfl

/-- "type: [object, boolean]": `null` is not a schema. -/
theorem null_not_schema : metaValid .null = false := rfl

/-- No `additionalProperties`: keywords outside the vocabulary are unconstrained. -/
theorem unknown_keyword_free (k : String) (v : JVal) (hk : vocabularyKeywords.contains k = false) :
    keywordOk k v = true := by
  simp only [vocabularyKeywords, numberKeywords, List.contains_append, Bool.or_eq_false_iff,
    List.contains_cons, List.contains_nil] at hk
  simp only [keywordOk, numberKeywords, maxKeywords, minKeywords, List.contains_cons,
    List.contains_nil]
  simp_all

/-- An object schema is valid iff every one of its keywords is valid. -/
theorem obj_valid_iff (kvs : List (String × JVal)) :
    metaValid (.obj kvs) = true ↔ ∀ p ∈ kvs, keywordOk p.1 p.2 = true := by
  simp [metaValid]

/-- Adding a valid keyword to a valid schema keeps it valid. -/
theorem cons_valid (k : String) (v : JVal) (kvs : List (String × JVal))
    (hk : keywordOk k v = true) (h : metaValid (.obj kvs) = true) :
    metaValid (.obj ((k, v) :: kvs)) = true := by
  simp_all [metaValid]

-- § type

/-- "type": a single simple type name is accepted. -/
theorem type_single (t : SimpleType) : keywordOk "type" (.str t.name) = true := by
  cases t <;> decide

/-- "type": an unknown type name is rejected. -/
theorem type_unknown : keywordOk "type" (.str "float") = false := by decide

/-- "type" array form: distinct simple types are accepted. -/
theorem type_array_ok : keywordOk "type" (.arr [.str "string", .str "null"]) = true := by decide

/-- "minItems: 1": the empty type array is rejected. -/
theorem type_array_empty : keywordOk "type" (.arr []) = false := by decide

/-- "uniqueItems: true": a repeated type is rejected. -/
theorem type_array_dup : keywordOk "type" (.arr [.str "string", .str "string"]) = false := by decide

/-- "items: simpleTypes": an unknown name inside the array is rejected. -/
theorem type_array_unknown : keywordOk "type" (.arr [.str "string", .str "date"]) = false := by
  decide

/-- "type": a number is neither form and is rejected. -/
theorem type_number_rejected (n : JNum) : keywordOk "type" (.num n) = false := by
  simp [keywordOk, typeOk]

/-- An accepted `type` array is non-empty, duplicate-free and made of simple types. -/
theorem type_array_sound (xs : List JVal) (ss : List String) (h : strings? xs = some ss)
    (ha : typeOk (.arr xs) = true) :
    ss ≠ [] ∧ (∀ s ∈ ss, isSimpleTypeName s = true) ∧ ss.Nodup := by
  simp only [typeOk, h, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at ha
  exact ⟨ha.1.1, ha.1.2, (nodupB_iff ss).1 ha.2⟩

-- § const, enum

/-- "const: true": any value is accepted for `const`. -/
theorem const_any (v : JVal) : keywordOk "const" v = true := by
  simp [keywordOk]

/-- "enum: {type: array, items: true}": any array is accepted. -/
theorem enum_any_array (xs : List JVal) : keywordOk "enum" (.arr xs) = true := by
  simp [keywordOk]

/-- "enum": an empty array is accepted (2020-12 drops minItems on enum). -/
theorem enum_empty : keywordOk "enum" (.arr []) = true := enum_any_array []

/-- "enum: {type: array}": a non-array is rejected. -/
theorem enum_non_array (s : String) : keywordOk "enum" (.str s) = false := by
  simp [keywordOk]

-- § numeric keywords

/-- "multipleOf: exclusiveMinimum 0": a positive number is accepted. -/
theorem multipleOf_pos (k : Nat) (d : Nat) :
    keywordOk "multipleOf" (.num ⟨(k + 1 : Nat), d⟩) = true := by
  simp [keywordOk, JNum.isPos]

/-- "exclusiveMinimum: 0": zero is rejected for `multipleOf`. -/
theorem multipleOf_zero : keywordOk "multipleOf" (.num (.ofInt 0)) = false := by decide

/-- "exclusiveMinimum: 0": negatives are rejected for `multipleOf`. -/
theorem multipleOf_neg : keywordOk "multipleOf" (.num (.ofInt (-3))) = false := by decide

/-- "multipleOf: type number": fractions such as 0.5 are allowed. -/
theorem multipleOf_half : keywordOk "multipleOf" (.num ⟨1, 1⟩) = true := by decide

/-- "multipleOf: type number": a string is rejected. -/
theorem multipleOf_string (s : String) : keywordOk "multipleOf" (.str s) = false := by
  simp [keywordOk]

/-- "maximum": any number, including negatives and fractions, is accepted. -/
theorem maximum_any_number (n : JNum) : keywordOk "maximum" (.num n) = true := by
  simp [keywordOk, numberKeywords, isNumber]

/-- "exclusiveMaximum": any number is accepted. -/
theorem exclusiveMaximum_any_number (n : JNum) : keywordOk "exclusiveMaximum" (.num n) = true := by
  simp [keywordOk, numberKeywords, isNumber]

/-- "minimum": any number is accepted. -/
theorem minimum_any_number (n : JNum) : keywordOk "minimum" (.num n) = true := by
  simp [keywordOk, numberKeywords, isNumber]

/-- "exclusiveMinimum": any number is accepted (2020-12: a number, no longer a boolean). -/
theorem exclusiveMinimum_any_number (n : JNum) : keywordOk "exclusiveMinimum" (.num n) = true := by
  simp [keywordOk, numberKeywords, isNumber]

/-- "exclusiveMinimum: type number": the draft-04 boolean form is rejected. -/
theorem exclusiveMinimum_bool (b : Bool) : keywordOk "exclusiveMinimum" (.bool b) = false := by
  simp [keywordOk, numberKeywords, isNumber]

/-- The four bound keywords reject strings. -/
theorem bounds_reject_string (s : String) :
    numberKeywords.all (fun k => keywordOk k (.str s) == false) = true := by
  simp [numberKeywords, keywordOk, isNumber]

-- § counting keywords

/-- "maxLength", "maxItems", "maxContains", "maxProperties": exactly nonNegativeInteger. -/
theorem max_keywords_nonNeg (v : JVal) :
    maxKeywords.all (fun k => keywordOk k v == isNonNegInt v) = true := by
  simp [maxKeywords, keywordOk, numberKeywords]

/-- "minLength", "minItems", "minProperties": exactly nonNegativeInteger (with default 0). -/
theorem min_keywords_nonNeg (v : JVal) :
    minKeywords.all (fun k => keywordOk k v == isNonNegInt v) = true := by
  simp [minKeywords, keywordOk, numberKeywords, maxKeywords]

/-- "minContains": exactly nonNegativeInteger (with default 1). -/
theorem minContains_nonNeg (v : JVal) : keywordOk "minContains" v = isNonNegInt v := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "maxLength": 0 is allowed. -/
theorem maxLength_zero : keywordOk "maxLength" (.num (.ofInt 0)) = true := by decide

/-- "maxLength": -1 is rejected. -/
theorem maxLength_neg : keywordOk "maxLength" (.num (.ofInt (-1))) = false := by decide

/-- "minItems": 2.5 is rejected. -/
theorem minItems_fraction : keywordOk "minItems" (.num ⟨5, 1⟩) = false := by decide

/-- "minContains": 0 is allowed (so `contains` may be satisfied vacuously). -/
theorem minContains_zero : keywordOk "minContains" (.num (.ofInt 0)) = true := by decide

-- § pattern, uniqueItems

/-- "pattern: type string": any string is accepted (format regex is only an annotation). -/
theorem pattern_string (s : String) : keywordOk "pattern" (.str s) = true := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "pattern: type string": a number is rejected. -/
theorem pattern_number (n : JNum) : keywordOk "pattern" (.num n) = false := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "uniqueItems: type boolean": both booleans are accepted. -/
theorem uniqueItems_bool (b : Bool) : keywordOk "uniqueItems" (.bool b) = true := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "uniqueItems: type boolean": the string "true" is rejected. -/
theorem uniqueItems_string : keywordOk "uniqueItems" (.str "true") = false := by decide

-- § required, dependentRequired

/-- "required": exactly a stringArray. -/
theorem required_is_stringArray (v : JVal) : keywordOk "required" v = isStringArray v := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "required": duplicate property names are rejected. -/
theorem required_dup : keywordOk "required" (.arr [.str "id", .str "id"]) = false := by decide

/-- "required": a list of distinct names is accepted. -/
theorem required_ok : keywordOk "required" (.arr [.str "id", .str "name"]) = true := by decide

/-- "dependentRequired: additionalProperties stringArray": each value must be a stringArray. -/
theorem dependentRequired_iff (kvs : List (String × JVal)) :
    keywordOk "dependentRequired" (.obj kvs) = true ↔ ∀ p ∈ kvs, isStringArray p.2 = true := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "dependentRequired": the empty object is accepted. -/
theorem dependentRequired_empty : keywordOk "dependentRequired" (.obj []) = true := by decide

/-- "dependentRequired: type object": an array is rejected. -/
theorem dependentRequired_array (xs : List JVal) : keywordOk "dependentRequired" (.arr xs) = false := by
  simp [keywordOk, numberKeywords, maxKeywords, minKeywords]

/-- "dependentRequired": a value with a duplicate name is rejected. -/
theorem dependentRequired_dup :
    keywordOk "dependentRequired" (.obj [("card", .arr [.str "addr", .str "addr"])]) = false := by
  decide

-- § defaults

/-- The `default` annotations of the vocabulary. -/
def defaultOf (k : String) : Option JVal :=
  if minKeywords.contains k then some (.num (.ofInt 0))
  else if k == "minContains" then some (.num (.ofInt 1))
  else if k == "uniqueItems" then some (.bool false)
  else if k == "required" then some (.arr [])
  else none

/-- The value in effect for a keyword: the given one, else its default. -/
def effective (kvs : List (String × JVal)) (k : String) : Option JVal :=
  (lookup kvs k).or (defaultOf k)

/-- "nonNegativeIntegerDefault0": minLength/minItems/minProperties default to 0. -/
theorem min_defaults_zero :
    minKeywords.all (fun k => match defaultOf k with
      | some (.num ⟨0, 0⟩) => true | _ => false) = true := by
  decide

/-- "minContains default 1". -/
theorem minContains_default : (defaultOf "minContains").isSome = true ∧
    keywordOk "minContains" ((defaultOf "minContains").getD .null) = true := by decide

/-- "uniqueItems default false". -/
theorem uniqueItems_default :
    keywordOk "uniqueItems" ((defaultOf "uniqueItems").getD .null) = true ∧
    (match defaultOf "uniqueItems" with | some (.bool false) => true | _ => false) = true := by decide

/-- "stringArray default []": `required` defaults to the empty array. -/
theorem required_default :
    (match defaultOf "required" with | some (.arr []) => true | _ => false) = true := by decide

/-- The max keywords have no default (absent means unbounded). -/
theorem max_no_default : maxKeywords.all (fun k => (defaultOf k).isNone) = true := by decide

/-- Every declared default is itself a valid value for its keyword. -/
theorem defaults_valid :
    vocabularyKeywords.all (fun k => match defaultOf k with
      | some v => keywordOk k v | none => true) = true := by decide

/-- An explicitly given value overrides the default. -/
theorem effective_given (kvs : List (String × JVal)) (k : String) (v : JVal)
    (h : lookup kvs k = some v) : effective kvs k = some v := by
  simp [effective, h]

/-- An absent keyword takes its default. -/
theorem effective_absent (kvs : List (String × JVal)) (k : String) (h : lookup kvs k = none) :
    effective kvs k = defaultOf k := by
  simp [effective, h]

/-- Example: in `{}` the effective `minContains` is 1. -/
theorem effective_minContains_empty :
    (match effective [] "minContains" with | some (.num ⟨1, 0⟩) => true | _ => false) = true := by
  decide

end EinsteinOS.ValidationVocabulary
