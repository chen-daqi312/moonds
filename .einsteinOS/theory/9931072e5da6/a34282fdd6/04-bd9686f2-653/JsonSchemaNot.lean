/-!
# MODULE: json_schema_not
SOURCES: internal/jsonschema/testdata/draft2020-12/not.json
Theorems for JSON Schema 2020-12 `not` keyword.

## Source semantics
- `not S` is valid for data `d` iff `S` rejects `d`.
- `not {}` (empty schema) rejects everything since `{}` accepts everything.
- `not true` rejects everything; `not false` accepts everything.
- Double negation `not (not {})` accepts everything.
- Inside `not`, annotations (e.g. from `unevaluatedProperties`) are still collected
  even though the outer `not` discards the final annotation output.
  Specifically: `not: {anyOf:[true,{properties:{foo:true}}], unevaluatedProperties:false}`
  — the `true` branch of anyOf does NOT annotate properties;
    the `properties:{foo:true}` branch annotates the data properties covered by it.
  An unevaluated data property (not covered by any branch's property annotations) causes
  the inner schema to fail, so `not` succeeds.

## Form template identifiers
- `validateNot schema d` → `!schema d`
- `typeCheck t d` → Bool type validation
- `forbidPropNot propName d` → forbidden-property pattern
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

/-- `not` keyword -/
def validateNot (schema : Json → Bool) (d : Json) : Bool := !schema d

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

/-- `properties` keyword -/
def validateProperties (specs : List (String × (Json → Bool))) : Json → Bool
  | .obj pairs =>
      pairs.all fun (k, v) =>
        match specs.find? (fun (s, _) => s == k) with
        | none        => true
        | some (_, f) => f v
  | _ => true

-- ============================================================
-- § 1  not  {not: {type: "integer"}}
-- ============================================================

/-- "foo" is not an integer → allowed -/
theorem not_integer_string_allowed :
    validateNot (typeCheck "integer") (.str "foo") = true := by decide

/-- 1 is an integer → disallowed -/
theorem not_integer_int_disallowed :
    validateNot (typeCheck "integer") (.num 1 0) = false := by decide

-- ============================================================
-- § 2  not multiple types  {not: {type: ["integer","boolean"]}}
-- ============================================================

def notIntOrBool (d : Json) : Bool :=
  validateNot (fun j => typeCheck "integer" j || typeCheck "boolean" j) d

/-- "foo": not int and not bool → valid -/
theorem not_multi_string_valid :
    notIntOrBool (.str "foo") = true := by decide

/-- 1 is integer → invalid -/
theorem not_multi_int_invalid :
    notIntOrBool (.num 1 0) = false := by decide

/-- true is boolean → invalid -/
theorem not_multi_bool_invalid :
    notIntOrBool (.bool true) = false := by decide

-- ============================================================
-- § 3  not more complex schema  {not: {type:"object", properties:{foo:{type:"string"}}}}
-- ============================================================

def complexInner (d : Json) : Bool :=
  typeCheck "object" d &&
  validateProperties [("foo", typeCheck "string")] d

/-- 1: not an object → inner fails → not valid -/
theorem not_complex_number_match :
    validateNot complexInner (.num 1 0) = true := by decide

/-- {"foo":1}: object with foo:1 (not string) → inner fails → not valid -/
theorem not_complex_obj_bad_foo :
    validateNot complexInner (.obj [("foo", .num 1 0)]) = true := by decide

/-- {"foo":"bar"}: object with foo:"bar" (string) → inner passes → not invalid -/
theorem not_complex_obj_string_foo :
    validateNot complexInner (.obj [("foo", .str "bar")]) = false := by decide

-- ============================================================
-- § 4  forbidden property  {properties: {foo: {not: {}}}}
-- ============================================================

/-- {"foo":1,"bar":2}: foo present and not:{} rejects it → invalid -/
theorem not_forbidden_prop_present :
    validateProperties [("foo", validateNot (fun _ => true))]
      (.obj [("foo", .num 1 0), ("bar", .num 2 0)]) = false := by decide

/-- {"bar":1,"baz":2}: foo absent → valid -/
theorem not_forbidden_prop_absent :
    validateProperties [("foo", validateNot (fun _ => true))]
      (.obj [("bar", .num 1 0), ("baz", .num 2 0)]) = true := by decide

-- ============================================================
-- § 5  forbid everything with empty schema  {not: {}}
-- ============================================================

/-- number is invalid -/
theorem not_empty_number : validateNot (fun _ => true) (.num 1 0) = false := by decide

/-- string is invalid -/
theorem not_empty_string : validateNot (fun _ => true) (.str "foo") = false := by decide

/-- boolean true is invalid -/
theorem not_empty_bool_true : validateNot (fun _ => true) (.bool true) = false := by decide

/-- boolean false is invalid -/
theorem not_empty_bool_false : validateNot (fun _ => true) (.bool false) = false := by decide

/-- null is invalid -/
theorem not_empty_null : validateNot (fun _ => true) .null = false := by decide

/-- object is invalid -/
theorem not_empty_object :
    validateNot (fun _ => true) (.obj [("foo", .str "bar")]) = false := by decide

/-- empty object is invalid -/
theorem not_empty_empty_object : validateNot (fun _ => true) (.obj []) = false := by decide

/-- array is invalid -/
theorem not_empty_array : validateNot (fun _ => true) (.arr [.str "foo"]) = false := by decide

/-- empty array is invalid -/
theorem not_empty_empty_array : validateNot (fun _ => true) (.arr []) = false := by decide

-- ============================================================
-- § 6  forbid everything with boolean schema true  {not: true}
-- ============================================================

/-- number invalid -/
theorem not_true_number : validateNot (fun _ => true) (.num 1 0) = false := by decide

/-- string invalid -/
theorem not_true_string : validateNot (fun _ => true) (.str "foo") = false := by decide

/-- bool true invalid -/
theorem not_true_bool_true : validateNot (fun _ => true) (.bool true) = false := by decide

/-- bool false invalid -/
theorem not_true_bool_false : validateNot (fun _ => true) (.bool false) = false := by decide

/-- null invalid -/
theorem not_true_null : validateNot (fun _ => true) .null = false := by decide

/-- object invalid -/
theorem not_true_object :
    validateNot (fun _ => true) (.obj [("foo", .str "bar")]) = false := by decide

/-- empty object invalid -/
theorem not_true_empty_object : validateNot (fun _ => true) (.obj []) = false := by decide

/-- array invalid -/
theorem not_true_array : validateNot (fun _ => true) (.arr [.str "foo"]) = false := by decide

/-- empty array invalid -/
theorem not_true_empty_array : validateNot (fun _ => true) (.arr []) = false := by decide

-- ============================================================
-- § 7  allow everything with boolean schema false  {not: false}
-- ============================================================

/-- number valid -/
theorem not_false_number : validateNot (fun _ => false) (.num 1 0) = true := by decide

/-- string valid -/
theorem not_false_string : validateNot (fun _ => false) (.str "foo") = true := by decide

/-- bool true valid -/
theorem not_false_bool_true : validateNot (fun _ => false) (.bool true) = true := by decide

/-- bool false valid -/
theorem not_false_bool_false : validateNot (fun _ => false) (.bool false) = true := by decide

/-- null valid -/
theorem not_false_null : validateNot (fun _ => false) .null = true := by decide

/-- object valid -/
theorem not_false_object :
    validateNot (fun _ => false) (.obj [("foo", .str "bar")]) = true := by decide

/-- empty object valid -/
theorem not_false_empty_object : validateNot (fun _ => false) (.obj []) = true := by decide

/-- array valid -/
theorem not_false_array : validateNot (fun _ => false) (.arr [.str "foo"]) = true := by decide

/-- empty array valid -/
theorem not_false_empty_array : validateNot (fun _ => false) (.arr []) = true := by decide

-- ============================================================
-- § 8  double negation  {not: {not: {}}}
-- ============================================================

/-- any value: not(not({})) = not(false) = true -/
theorem not_double_negation :
    validateNot (validateNot (fun _ => true)) (.str "foo") = true := by decide

-- ============================================================
-- § 9  collect annotations inside 'not'  (unevaluatedProperties)
--   Schema: not: { anyOf:[true, {properties:{foo:true}}], unevaluatedProperties:false }
--   Semantics:
--     - anyOf always passes (true branch)
--     - Annotations: true schema → {}; {properties:{foo:true}} → {foo} if present in data
--     - unevaluatedProperties:false: every data property must be in the annotation set
--     - not inverts the inner validity
-- ============================================================

/-- Inner schema: annotation-aware validator
    Annotated properties = those covered by {properties:{foo:true}} -/
def innerNotUnevalSchema (d : Json) : Bool :=
  match d with
  | .obj pairs =>
      -- The annotated set is exactly {"foo"} (from properties:{foo:true})
      -- true-branch of anyOf doesn't add property annotations
      let annotated : List String := ["foo"]
      -- unevaluatedProperties:false: all data keys must be in annotated
      pairs.all fun (k, _) => annotated.any (· == k)
  | _ => true

/-- Full 'not' validator -/
def validateNotUnevalProps (d : Json) : Bool :=
  validateNot innerNotUnevalSchema d

/-- {"bar":1}: "bar" is unevaluated → inner invalid → not valid -/
theorem not_unevalprops_bar_valid :
    validateNotUnevalProps (.obj [("bar", .num 1 0)]) = true := by decide

/-- {"foo":1}: "foo" is evaluated → inner valid → not invalid -/
theorem not_unevalprops_foo_invalid :
    validateNotUnevalProps (.obj [("foo", .num 1 0)]) = false := by decide
