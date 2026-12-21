/-!
# MODULE: json_schema_properties
SOURCES: internal/jsonschema/testdata/draft2020-12/properties.json
Theorems for JSON Schema 2020-12 `properties` keyword, including its interaction
with `patternProperties` and `additionalProperties`.

## Source semantics
- `properties`: for each property key present in the schema, if that key is also
  present in the data object, the value must satisfy the corresponding schema.
- Missing data properties pass silently (not required unless `required` says so).
- Non-objects are ignored by `properties`.
- `patternProperties`: schemas applied to properties whose key matches the pattern.
- `additionalProperties`: applied to properties not matched by `properties` or `patternProperties`.
- Boolean property schemas: `true` = accept all values; `false` = reject all values.
- Property names with special characters (newlines, backslashes, etc.) are treated literally.

## Form template identifiers
- `validateProperties specs d` → keyword validator
- `validatePatternProps pats d` → pattern-based validator
- `validateAdditionalProps knownKeys patternMatchers addlSchema d` → additional props
-/

-- ============================================================
-- Foundation
-- ============================================================

inductive Json : Type where
  | null : Json
  | bool : Bool → Json
  | num  : Int → Nat → Json
  | str  : String → Json
  | arr  : List Json → Json
  | obj  : List (String × Json) → Json

/-- type check -/
def typeCheck (t : String) : Json → Bool
  | .null   => t == "null"
  | .bool _ => t == "boolean"
  | .num n d =>
      t == "number" ||
      (t == "integer" && n % (Int.ofNat (10^d)) == 0)
  | .str _  => t == "string"
  | .arr _  => t == "array"
  | .obj _  => t == "object"

/-- maxItems -/
def validateMaxItems (max : Nat) : Json → Bool
  | .arr xs => xs.length ≤ max
  | _       => true

/-- minItems -/
def validateMinItems (min : Nat) : Json → Bool
  | .arr xs => min ≤ xs.length
  | _       => true

/-- `properties` keyword -/
def validateProperties (specs : List (String × (Json → Bool))) : Json → Bool
  | .obj pairs =>
      pairs.all fun (k, v) =>
        match specs.find? (fun (s, _) => s == k) with
        | none        => true
        | some (_, f) => f v
  | _ => true

/-- `patternProperties` with specific pattern matchers -/
def validatePatternProps
    (patterns : List ((String → Bool) × (Json → Bool))) : Json → Bool
  | .obj pairs =>
      pairs.all fun (k, v) =>
        patterns.all fun (pat, schema) =>
          if pat k then schema v else true
  | _ => true

/-- `additionalProperties`:
    for data properties not in knownKeys and not matched by any patternMatcher,
    apply addlSchema. -/
def validateAdditionalProps
    (knownKeys      : List String)
    (patternMatchers : List (String → Bool))
    (addlSchema     : Json → Bool) : Json → Bool
  | .obj pairs =>
      pairs.all fun (k, v) =>
        if knownKeys.any (· == k) then true
        else if patternMatchers.any (· k) then true
        else addlSchema v
  | _ => true

-- ============================================================
-- § 1  object properties validation
--   {properties: {foo:{type:integer}, bar:{type:string}}}
-- ============================================================

/-- {foo:1, bar:"baz"}: both valid -/
theorem props_both_valid :
    validateProperties
      [("foo", typeCheck "integer"), ("bar", typeCheck "string")]
      (.obj [("foo", .num 1 0), ("bar", .str "baz")]) = true := by decide

/-- {foo:1, bar:{}}: bar is object not string → invalid -/
theorem props_one_invalid :
    validateProperties
      [("foo", typeCheck "integer"), ("bar", typeCheck "string")]
      (.obj [("foo", .num 1 0), ("bar", .obj [])]) = false := by decide

/-- {foo:[], bar:{}}: both invalid -/
theorem props_both_invalid :
    validateProperties
      [("foo", typeCheck "integer"), ("bar", typeCheck "string")]
      (.obj [("foo", .arr []), ("bar", .obj [])]) = false := by decide

/-- {quux:[]}: property not in schema → not validated → valid -/
theorem props_other_props_ok :
    validateProperties
      [("foo", typeCheck "integer"), ("bar", typeCheck "string")]
      (.obj [("quux", .arr [])]) = true := by decide

/-- []: array ignored -/
theorem props_ignores_array :
    validateProperties
      [("foo", typeCheck "integer"), ("bar", typeCheck "string")]
      (.arr []) = true := by decide

/-- 12: number ignored -/
theorem props_ignores_number :
    validateProperties
      [("foo", typeCheck "integer"), ("bar", typeCheck "string")]
      (.num 12 0) = true := by decide

-- ============================================================
-- § 2  properties + patternProperties + additionalProperties interaction
--   properties: {foo:{type:array,maxItems:3}, bar:{type:array}}
--   patternProperties: {f.o → {minItems:2}}
--   additionalProperties: {type:integer}
-- ============================================================

-- Pattern "f.o": contains 'f' then any char then 'o'
def matchFdotO' (s : String) : Bool :=
  let chars := s.toList
  let rec go : List Char → Bool
    | 'f' :: _ :: 'o' :: _ => true
    | _ :: rest             => go rest
    | _                     => false
  go chars

def propsInteraction (d : Json) : Bool :=
  validateProperties
    [ ("foo", fun j => typeCheck "array" j && validateMaxItems 3 j)
    , ("bar", typeCheck "array")
    ] d &&
  validatePatternProps
    [(matchFdotO', validateMinItems 2)] d &&
  validateAdditionalProps
    ["foo", "bar"] [matchFdotO'] (typeCheck "integer") d

/-- {foo:[1,2]}: array ≤3 items (props ok), foo matches f.o (minItems≥2 ok) → valid -/
theorem props_inter_foo_arr2 :
    propsInteraction (.obj [("foo", .arr [.num 1 0, .num 2 0])]) = true := by decide

/-- {foo:[1,2,3,4]}: 4 items > maxItems:3 → invalid -/
theorem props_inter_foo_too_many :
    propsInteraction (.obj [("foo", .arr [.num 1 0, .num 2 0, .num 3 0, .num 4 0])]) = false :=
  by decide

/-- {foo:[]}: 0 < minItems:2 (patternProperty) → invalid -/
theorem props_inter_foo_too_few :
    propsInteraction (.obj [("foo", .arr [])]) = false := by decide

/-- {fxo:[1,2]}: fxo matches f.o (minItems≥2 ok), not in properties → additional not applied -/
theorem props_inter_fxo_valid :
    propsInteraction (.obj [("fxo", .arr [.num 1 0, .num 2 0])]) = true := by decide

/-- {fxo:[]}: fxo matches f.o, minItems:2 fails → invalid -/
theorem props_inter_fxo_invalid :
    propsInteraction (.obj [("fxo", .arr [])]) = false := by decide

/-- {bar:[]}: bar in properties, additional ignores it -/
theorem props_inter_bar_valid :
    propsInteraction (.obj [("bar", .arr [])]) = true := by decide

/-- {quux:3}: quux is additional (not in props, not matching f.o), integer ok -/
theorem props_inter_quux_int :
    propsInteraction (.obj [("quux", .num 3 0)]) = true := by decide

/-- {quux:"foo"}: quux is additional, "foo" is not integer → invalid -/
theorem props_inter_quux_string :
    propsInteraction (.obj [("quux", .str "foo")]) = false := by decide

-- ============================================================
-- § 3  properties with boolean schemas  {foo:true, bar:false}
-- ============================================================

/-- {}: no properties → valid -/
theorem props_bool_empty_valid :
    validateProperties [("foo", fun _ => true), ("bar", fun _ => false)]
      (.obj []) = true := by decide

/-- {foo:1}: foo's schema is true → valid -/
theorem props_bool_true_prop_valid :
    validateProperties [("foo", fun _ => true), ("bar", fun _ => false)]
      (.obj [("foo", .num 1 0)]) = true := by decide

/-- {bar:2}: bar's schema is false → invalid -/
theorem props_bool_false_prop_invalid :
    validateProperties [("foo", fun _ => true), ("bar", fun _ => false)]
      (.obj [("bar", .num 2 0)]) = false := by decide

/-- {foo:1,bar:2}: bar's schema fails → invalid -/
theorem props_bool_both_invalid :
    validateProperties [("foo", fun _ => true), ("bar", fun _ => false)]
      (.obj [("foo", .num 1 0), ("bar", .num 2 0)]) = false := by decide

-- ============================================================
-- § 4  properties with escaped characters
-- ============================================================

-- Property keys with special characters
def escapedPropsSchema : List (String × (Json → Bool)) :=
  [ ("foo\nbar", typeCheck "number")
  , ("foo\"bar", typeCheck "number")
  , ("foo\\bar", typeCheck "number")
  , ("foo\rbar", typeCheck "number")
  , ("foo\tbar", typeCheck "number")
  , ("foo~bar", typeCheck "number")  -- U+00AB LEFT-POINTING DOUBLE ANGLE QUOTATION
  ]

/-- all escaped property names with numeric values → valid -/
theorem props_escaped_numbers_valid :
    validateProperties escapedPropsSchema
      (.obj [ ("foo\nbar",  .num 1 0)
            , ("foo\"bar",  .num 1 0)
            , ("foo\\bar",  .num 1 0)
            , ("foo\rbar",  .num 1 0)
            , ("foo\tbar",  .num 1 0)
            , ("foo~bar", .num 1 0)
            ]) = true := by decide

/-- all string values → invalid -/
theorem props_escaped_strings_invalid :
    validateProperties escapedPropsSchema
      (.obj [ ("foo\nbar",  .str "1")
            , ("foo\"bar",  .str "1")
            , ("foo\\bar",  .str "1")
            , ("foo\rbar",  .str "1")
            , ("foo\tbar",  .str "1")
            , ("foo~bar", .str "1")
            ]) = false := by decide

-- ============================================================
-- § 5  properties with null valued instance properties
-- ============================================================

/-- {foo:null}: {properties:{foo:{type:null}}} → valid -/
theorem props_null_value :
    validateProperties [("foo", typeCheck "null")]
      (.obj [("foo", .null)]) = true := by decide

-- ============================================================
-- § 6  properties whose names are JavaScript object property names
--   (__proto__, toString, constructor) — must NOT be universally present
-- ============================================================

def jsSpecialPropsSchema : List (String × (Json → Bool)) :=
  [ ("__proto__",  typeCheck "number")
  , ("toString",   validateProperties [("length", typeCheck "string")])
  , ("constructor", typeCheck "number")
  ]

/-- []: array ignored -/
theorem props_js_ignores_array :
    validateProperties jsSpecialPropsSchema (.arr []) = true := by decide

/-- 12: number ignored -/
theorem props_js_ignores_number :
    validateProperties jsSpecialPropsSchema (.num 12 0) = true := by decide

/-- {}: none of the special properties present → valid -/
theorem props_js_none_present :
    validateProperties jsSpecialPropsSchema (.obj []) = true := by decide

/-- {__proto__:"foo"}: must be number, "foo" is string → invalid -/
theorem props_js_proto_invalid :
    validateProperties jsSpecialPropsSchema
      (.obj [("__proto__", .str "foo")]) = false := by decide

/-- {toString:{length:37}}: length must be string, 37 is integer → invalid -/
theorem props_js_tostring_invalid :
    validateProperties jsSpecialPropsSchema
      (.obj [("toString", .obj [("length", .num 37 0)])]) = false := by decide

/-- {constructor:{length:37}}: must be number, object is not → invalid -/
theorem props_js_constructor_invalid :
    validateProperties jsSpecialPropsSchema
      (.obj [("constructor", .obj [("length", .num 37 0)])]) = false := by decide

/-- all present and valid -/
theorem props_js_all_valid :
    validateProperties jsSpecialPropsSchema
      (.obj [ ("__proto__",  .num 12 0)
            , ("toString",   .obj [("length", .str "foo")])
            , ("constructor", .num 37 0)
            ]) = true := by decide
