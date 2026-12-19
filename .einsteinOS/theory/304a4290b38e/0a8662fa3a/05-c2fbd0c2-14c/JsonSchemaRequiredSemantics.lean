/-!
# MODULE: json_schema_required_semantics
SOURCES: internal/jsonschema/testdata/draft2020-12/required.json
Formalizes JSON Schema draft 2020-12 `required` keyword validation: each test
case in required.json becomes a proved theorem about the required-property predicate.

## Source semantics
The `required` keyword applies only to object instances.  For an object, every
key listed in `required` must be present among the object's property names.
Non-object instances (arrays, strings, numbers, booleans, null) are always valid
regardless of the `required` list.  An empty `required` array imposes no
constraint.  Property names with special characters (newlines, quotes, etc.)
are treated as ordinary strings.

## Form template identifiers
JsonValue        → json_instance_value
hasKey           → object_key_presence_predicate
validateRequired → required_keyword_validator
-/

namespace JsonSchemaRequired

-- § Core JSON value type

/-- JSON instance values used in draft-2020-12 tests. -/
inductive JsonValue : Type where
  | jNull : JsonValue
  | jBool : Bool → JsonValue
  | jNum  : Nat → Nat → JsonValue   -- n / 10^d
  | jStr  : String → JsonValue
  | jArr  : List JsonValue → JsonValue
  | jObj  : List (String × JsonValue) → JsonValue

-- § Core predicate

/-- Check whether a property with the given name is present in an object's field list. -/
def hasKey (fields : List (String × JsonValue)) (key : String) : Bool :=
  fields.any (fun (k, _) => k == key)

/-- Validate a JSON value against a required-keyword list.
    Only objects are constrained; all other types pass unconditionally. -/
def validateRequired (required : List String) : JsonValue → Bool
  | .jObj fields => required.all (hasKey fields)
  | _ => true

-- § Core structural theorems

/-- An object passes required iff every required key is present. -/
theorem validateRequired_obj (req : List String) (fields : List (String × JsonValue)) :
    validateRequired req (.jObj fields) = req.all (hasKey fields) := rfl

/-- Non-object values always pass required, regardless of the key list. -/
theorem validateRequired_non_obj_null (req : List String) :
    validateRequired req .jNull = true := rfl

theorem validateRequired_non_obj_bool (req : List String) (b : Bool) :
    validateRequired req (.jBool b) = true := rfl

theorem validateRequired_non_obj_num (req : List String) (n d : Nat) :
    validateRequired req (.jNum n d) = true := rfl

theorem validateRequired_non_obj_str (req : List String) (s : String) :
    validateRequired req (.jStr s) = true := rfl

theorem validateRequired_non_obj_arr (req : List String) (xs : List JsonValue) :
    validateRequired req (.jArr xs) = true := rfl

/-- Empty required list imposes no constraint on any object. -/
theorem validateRequired_empty (v : JsonValue) :
    validateRequired [] v = true := by
  cases v <;> rfl

/-- Adding a present key to required preserves validity. -/
theorem validateRequired_key_present
    (req : List String) (k : String) (v : JsonValue)
    (fields : List (String × JsonValue))
    (hpres : hasKey fields k = true)
    (hrest : validateRequired req (.jObj fields) = true) :
    validateRequired (k :: req) (.jObj fields) = true := by
  simp only [validateRequired, List.all_cons, hpres, Bool.true_and]
  exact hrest

/-- If a required key is absent, validation fails. -/
theorem validateRequired_key_absent
    (req : List String) (k : String)
    (fields : List (String × JsonValue))
    (habs : hasKey fields k = false) :
    validateRequired (k :: req) (.jObj fields) = false := by
  simp only [validateRequired, List.all_cons, habs, Bool.false_and]

-- § required validation test cases (required.json §1)

/-- present required property is valid: {foo:1} vs required:[foo] -/
theorem tc_required_present_valid :
    validateRequired ["foo"] (.jObj [("foo", .jNum 1 0)]) = true := by decide

/-- non-present required property is invalid: {bar:1} vs required:[foo] -/
theorem tc_required_absent_invalid :
    validateRequired ["foo"] (.jObj [("bar", .jNum 1 0)]) = false := by decide

/-- required ignores arrays: [] vs required:[foo] -/
theorem tc_required_ignores_arrays :
    validateRequired ["foo"] (.jArr []) = true := rfl

/-- required ignores strings: "" vs required:[foo] -/
theorem tc_required_ignores_strings :
    validateRequired ["foo"] (.jStr "") = true := rfl

/-- required ignores other non-objects: 12 vs required:[foo] -/
theorem tc_required_ignores_numbers :
    validateRequired ["foo"] (.jNum 12 0) = true := rfl

-- § required default validation test cases (required.json §2)

/-- not required by default: {} validates against schema with no required -/
theorem tc_required_not_by_default :
    validateRequired [] (.jObj []) = true := rfl

-- § required with empty array test cases (required.json §3)

/-- property not required: {} vs required:[] -/
theorem tc_required_empty_arr :
    validateRequired [] (.jObj []) = true := rfl

-- § required with escaped characters test cases (required.json §4)
-- Keys contain \n, \", \\, \r, \t, \f characters

/-- object with all escaped-character properties present is valid -/
theorem tc_required_escaped_all_present :
    validateRequired
      ["foo\nbar", "foo\"bar", "foo\\bar", "foo\rbar", "foo\tbar", "foo\x0cbar"]
      (.jObj [("foo\nbar",   .jNum 1 0),
              ("foo\"bar",   .jNum 1 0),
              ("foo\\bar",   .jNum 1 0),
              ("foo\rbar",   .jNum 1 0),
              ("foo\tbar",   .jNum 1 0),
              ("foo\x0cbar", .jNum 1 0)]) = true := by decide

/-- object with some escaped-character properties missing is invalid -/
theorem tc_required_escaped_some_missing :
    validateRequired
      ["foo\nbar", "foo\"bar", "foo\\bar", "foo\rbar", "foo\tbar", "foo\x0cbar"]
      (.jObj [("foo\nbar",  .jStr "1"),
              ("foo\"bar",  .jStr "1")]) = false := by decide

-- § required: JS prototype property names test cases (required.json §5)
-- Ensure __proto__, toString, constructor are treated as normal string keys

/-- required ignores arrays for JS proto names -/
theorem tc_required_jsproto_ignores_arrays :
    validateRequired ["__proto__", "toString", "constructor"] (.jArr []) = true := rfl

/-- required ignores non-objects for JS proto names -/
theorem tc_required_jsproto_ignores_num :
    validateRequired ["__proto__", "toString", "constructor"] (.jNum 12 0) = true := rfl

/-- object missing all JS proto required keys is invalid -/
theorem tc_required_jsproto_none_present :
    validateRequired ["__proto__", "toString", "constructor"] (.jObj []) = false := by decide

/-- object with only __proto__ is invalid (missing toString, constructor) -/
theorem tc_required_jsproto_only_proto :
    validateRequired ["__proto__", "toString", "constructor"]
      (.jObj [("__proto__", .jStr "foo")]) = false := by decide

/-- object with only toString is invalid (missing __proto__, constructor) -/
theorem tc_required_jsproto_only_tostring :
    validateRequired ["__proto__", "toString", "constructor"]
      (.jObj [("toString", .jObj [("length", .jNum 37 0)])]) = false := by decide

/-- object with only constructor is invalid (missing __proto__, toString) -/
theorem tc_required_jsproto_only_constructor :
    validateRequired ["__proto__", "toString", "constructor"]
      (.jObj [("constructor", .jObj [("length", .jNum 37 0)])]) = false := by decide

/-- object with all three JS proto properties present is valid -/
theorem tc_required_jsproto_all_present :
    validateRequired ["__proto__", "toString", "constructor"]
      (.jObj [("__proto__",   .jNum 12 0),
              ("toString",    .jObj [("length", .jStr "foo")]),
              ("constructor", .jNum 37 0)]) = true := by decide

end JsonSchemaRequired
