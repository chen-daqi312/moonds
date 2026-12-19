/-!
# MODULE: json_schema_type_semantics
SOURCES: internal/jsonschema/testdata/draft2020-12/type.json
Formalizes JSON Schema draft 2020-12 `type` keyword validation: each test case
in type.json becomes a proved theorem about the type-classification predicate.

## Source semantics
The `type` keyword restricts valid instances to one or more primitive type tags.
"integer" accepts whole numbers including floats with zero fractional part.
"number" accepts any numeric value. Type checking is strict: booleans are not
numbers, strings are not numbers, and type tags form a disjoint partition.

## Form template identifiers
JsonValue    → json_instance_value
isInteger    → integer_type_predicate
isNumber     → number_type_predicate
isString     → string_type_predicate
isObject     → object_type_predicate
isArray      → array_type_predicate
isBool       → boolean_type_predicate
isNull       → null_type_predicate
validateUnion → union_type_validator
-/

namespace JsonSchemaType

-- § Core JSON value type

/-- JSON instance values used in draft-2020-12 tests.
    jNum n d represents n / 10^d; d = 0 gives exact integer n. -/
inductive JsonValue : Type where
  | jNull : JsonValue
  | jBool : Bool → JsonValue
  | jNum  : Nat → Nat → JsonValue
  | jStr  : String → JsonValue
  | jArr  : List JsonValue → JsonValue
  | jObj  : List (String × JsonValue) → JsonValue

-- § Type classification predicates

/-- A value is of integer type if it is a jNum n d with n % 10^d = 0. -/
def isInteger : JsonValue → Bool
  | .jNum n d => n % Nat.pow 10 d == 0
  | _ => false

/-- A value is of number type if it is any jNum. -/
def isNumber : JsonValue → Bool
  | .jNum _ _ => true
  | _ => false

/-- A value is of string type if it is a jStr. -/
def isString : JsonValue → Bool
  | .jStr _ => true
  | _ => false

/-- A value is of object type if it is a jObj. -/
def isObject : JsonValue → Bool
  | .jObj _ => true
  | _ => false

/-- A value is of array type if it is a jArr. -/
def isArray : JsonValue → Bool
  | .jArr _ => true
  | _ => false

/-- A value is of boolean type if it is a jBool. -/
def isBool : JsonValue → Bool
  | .jBool _ => true
  | _ => false

/-- A value is of null type if it is jNull. -/
def isNull : JsonValue → Bool
  | .jNull => true
  | _ => false

/-- Union type validator: valid under any predicate in the list. -/
def validateUnion (preds : List (JsonValue → Bool)) (v : JsonValue) : Bool :=
  preds.any (· v)

-- § Core structural theorems

/-- Integer type accepts jNum values with zero fractional part. -/
theorem isInteger_jNum_iff (n d : Nat) :
    isInteger (.jNum n d) = true ↔ n % Nat.pow 10 d = 0 := by
  simp only [isInteger]
  constructor
  · intro h; exact Nat.eq_of_beq_eq_true h
  · intro h; rw [h]; rfl

/-- Number type accepts any jNum value. -/
theorem isNumber_jNum (n d : Nat) : isNumber (.jNum n d) = true := rfl

/-- Integer implies number: every integer-typed value is also number-typed. -/
theorem integer_implies_number (v : JsonValue) (h : isInteger v = true) :
    isNumber v = true := by
  match v with
  | .jNum _ _ => rfl
  | .jNull | .jBool _ | .jStr _ | .jArr _ | .jObj _ => simp [isInteger] at h

/-- The seven primitive types are mutually exclusive on each value. -/
theorem type_tags_disjoint (v : JsonValue) :
    [isNull v, isBool v, isNumber v, isString v, isArray v, isObject v].count true ≤ 1 := by
  match v with
  | .jNull | .jBool _ | .jNum _ _ | .jStr _ | .jArr _ | .jObj _ =>
    simp only [isNull, isBool, isNumber, isString, isArray, isObject]; decide

-- § integer type test cases (type.json §1)

/-- an integer (1) is an integer -/
theorem tc_int_integer_match : isInteger (.jNum 1 0) = true := by decide

/-- a float with zero fractional part is an integer (1.0 = jNum 10 1) -/
theorem tc_float_zero_frac_integer : isInteger (.jNum 10 1) = true := by decide

/-- a float with nonzero fractional part is not an integer (1.1 = jNum 11 1) -/
theorem tc_float_nonzero_not_integer : isInteger (.jNum 11 1) = false := by decide

/-- a string is not an integer -/
theorem tc_string_not_integer : isInteger (.jStr "foo") = false := rfl

/-- a string that looks like a number is not an integer -/
theorem tc_numlike_string_not_integer : isInteger (.jStr "1") = false := rfl

/-- an empty object is not an integer -/
theorem tc_obj_not_integer : isInteger (.jObj []) = false := rfl

/-- an empty array is not an integer -/
theorem tc_arr_not_integer : isInteger (.jArr []) = false := rfl

/-- true is not an integer -/
theorem tc_true_not_integer : isInteger (.jBool true) = false := rfl

/-- null is not an integer -/
theorem tc_null_not_integer : isInteger .jNull = false := rfl

-- § number type test cases (type.json §2)

/-- an integer (1) is a number -/
theorem tc_int_is_number : isNumber (.jNum 1 0) = true := rfl

/-- a float with zero fractional part is a number (1.0) -/
theorem tc_float_zero_is_number : isNumber (.jNum 10 1) = true := rfl

/-- a float is a number (1.1) -/
theorem tc_float_is_number : isNumber (.jNum 11 1) = true := rfl

/-- a string is not a number -/
theorem tc_string_not_number : isNumber (.jStr "foo") = false := rfl

/-- a string that looks like a number is not a number -/
theorem tc_numlike_string_not_number : isNumber (.jStr "1") = false := rfl

/-- an object is not a number -/
theorem tc_obj_not_number : isNumber (.jObj []) = false := rfl

/-- an array is not a number -/
theorem tc_arr_not_number : isNumber (.jArr []) = false := rfl

/-- a boolean is not a number -/
theorem tc_bool_not_number : isNumber (.jBool true) = false := rfl

/-- null is not a number -/
theorem tc_null_not_number : isNumber .jNull = false := rfl

-- § string type test cases (type.json §3)

/-- an integer is not a string -/
theorem tc_int_not_string : isString (.jNum 1 0) = false := rfl

/-- a float is not a string -/
theorem tc_float_not_string : isString (.jNum 11 1) = false := rfl

/-- a string is a string -/
theorem tc_string_is_string : isString (.jStr "foo") = true := rfl

/-- a numlike string is still a string -/
theorem tc_numlike_string_is_string : isString (.jStr "1") = true := rfl

/-- an empty string is a string -/
theorem tc_empty_string_is_string : isString (.jStr "") = true := rfl

/-- an object is not a string -/
theorem tc_obj_not_string : isString (.jObj []) = false := rfl

/-- an array is not a string -/
theorem tc_arr_not_string : isString (.jArr []) = false := rfl

/-- a boolean is not a string -/
theorem tc_bool_not_string : isString (.jBool true) = false := rfl

/-- null is not a string -/
theorem tc_null_not_string : isString .jNull = false := rfl

-- § object type test cases (type.json §4)

/-- an integer is not an object -/
theorem tc_int_not_object : isObject (.jNum 1 0) = false := rfl

/-- a float is not an object -/
theorem tc_float_not_object : isObject (.jNum 11 1) = false := rfl

/-- a string is not an object -/
theorem tc_string_not_object : isObject (.jStr "foo") = false := rfl

/-- an empty object is an object -/
theorem tc_obj_is_object : isObject (.jObj []) = true := rfl

/-- an array is not an object -/
theorem tc_arr_not_object : isObject (.jArr []) = false := rfl

/-- a boolean is not an object -/
theorem tc_bool_not_object : isObject (.jBool true) = false := rfl

/-- null is not an object -/
theorem tc_null_not_object : isObject .jNull = false := rfl

-- § array type test cases (type.json §5)

/-- an integer is not an array -/
theorem tc_int_not_array : isArray (.jNum 1 0) = false := rfl

/-- a float is not an array -/
theorem tc_float_not_array : isArray (.jNum 11 1) = false := rfl

/-- a string is not an array -/
theorem tc_string_not_array : isArray (.jStr "foo") = false := rfl

/-- an object is not an array -/
theorem tc_obj_not_array : isArray (.jObj []) = false := rfl

/-- an empty array is an array -/
theorem tc_arr_is_array : isArray (.jArr []) = true := rfl

/-- a boolean is not an array -/
theorem tc_bool_not_array : isArray (.jBool true) = false := rfl

/-- null is not an array -/
theorem tc_null_not_array : isArray .jNull = false := rfl

-- § boolean type test cases (type.json §6)

/-- an integer is not a boolean -/
theorem tc_int_not_bool : isBool (.jNum 1 0) = false := rfl

/-- zero is not a boolean -/
theorem tc_zero_not_bool : isBool (.jNum 0 0) = false := rfl

/-- a float is not a boolean -/
theorem tc_float_not_bool : isBool (.jNum 11 1) = false := rfl

/-- a string is not a boolean -/
theorem tc_string_not_bool : isBool (.jStr "foo") = false := rfl

/-- an empty string is not a boolean -/
theorem tc_empty_string_not_bool : isBool (.jStr "") = false := rfl

/-- an object is not a boolean -/
theorem tc_obj_not_bool : isBool (.jObj []) = false := rfl

/-- an array is not a boolean -/
theorem tc_arr_not_bool : isBool (.jArr []) = false := rfl

/-- true is a boolean -/
theorem tc_true_is_bool : isBool (.jBool true) = true := rfl

/-- false is a boolean -/
theorem tc_false_is_bool : isBool (.jBool false) = true := rfl

/-- null is not a boolean -/
theorem tc_null_not_bool : isBool .jNull = false := rfl

-- § null type test cases (type.json §7)

/-- an integer is not null -/
theorem tc_int_not_null : isNull (.jNum 1 0) = false := rfl

/-- a float is not null -/
theorem tc_float_not_null : isNull (.jNum 11 1) = false := rfl

/-- zero is not null -/
theorem tc_zero_not_null : isNull (.jNum 0 0) = false := rfl

/-- a string is not null -/
theorem tc_string_not_null : isNull (.jStr "foo") = false := rfl

/-- an empty string is not null -/
theorem tc_empty_string_not_null : isNull (.jStr "") = false := rfl

/-- an object is not null -/
theorem tc_obj_not_null : isNull (.jObj []) = false := rfl

/-- an array is not null -/
theorem tc_arr_not_null : isNull (.jArr []) = false := rfl

/-- true is not null -/
theorem tc_true_not_null : isNull (.jBool true) = false := rfl

/-- false is not null -/
theorem tc_false_not_null : isNull (.jBool false) = false := rfl

/-- null is null -/
theorem tc_null_is_null : isNull .jNull = true := rfl

-- § multiple types (union) test cases (type.json §8-11)

/-- union [integer, string]: an integer is valid -/
theorem tc_union_int_str_int :
    validateUnion [isInteger, isString] (.jNum 1 0) = true := by decide

/-- union [integer, string]: a string is valid -/
theorem tc_union_int_str_str :
    validateUnion [isInteger, isString] (.jStr "foo") = true := by decide

/-- union [integer, string]: a float (1.1) is invalid -/
theorem tc_union_int_str_float :
    validateUnion [isInteger, isString] (.jNum 11 1) = false := by decide

/-- union [integer, string]: an object is invalid -/
theorem tc_union_int_str_obj :
    validateUnion [isInteger, isString] (.jObj []) = false := by decide

/-- union [integer, string]: an array is invalid -/
theorem tc_union_int_str_arr :
    validateUnion [isInteger, isString] (.jArr []) = false := by decide

/-- union [integer, string]: a boolean is invalid -/
theorem tc_union_int_str_bool :
    validateUnion [isInteger, isString] (.jBool true) = false := by decide

/-- union [integer, string]: null is invalid -/
theorem tc_union_int_str_null :
    validateUnion [isInteger, isString] .jNull = false := by decide

/-- union [string]: string is valid -/
theorem tc_union_one_str_valid :
    validateUnion [isString] (.jStr "foo") = true := rfl

/-- union [string]: number is invalid -/
theorem tc_union_one_str_num :
    validateUnion [isString] (.jNum 123 0) = false := rfl

/-- union [array, object]: array is valid -/
theorem tc_union_arr_obj_arr :
    validateUnion [isArray, isObject]
      (.jArr [.jNum 1 0, .jNum 2 0, .jNum 3 0]) = true := rfl

/-- union [array, object]: object is valid -/
theorem tc_union_arr_obj_obj :
    validateUnion [isArray, isObject]
      (.jObj [("foo", .jNum 123 0)]) = true := by decide

/-- union [array, object]: number is invalid -/
theorem tc_union_arr_obj_num :
    validateUnion [isArray, isObject] (.jNum 123 0) = false := by decide

/-- union [array, object]: string is invalid -/
theorem tc_union_arr_obj_str :
    validateUnion [isArray, isObject] (.jStr "foo") = false := by decide

/-- union [array, object]: null is invalid -/
theorem tc_union_arr_obj_null :
    validateUnion [isArray, isObject] .jNull = false := by decide

/-- union [array, object, null]: array is valid -/
theorem tc_union_arr_obj_null_arr :
    validateUnion [isArray, isObject, isNull]
      (.jArr [.jNum 1 0, .jNum 2 0, .jNum 3 0]) = true := rfl

/-- union [array, object, null]: object is valid -/
theorem tc_union_arr_obj_null_obj :
    validateUnion [isArray, isObject, isNull]
      (.jObj [("foo", .jNum 123 0)]) = true := by decide

/-- union [array, object, null]: null is valid -/
theorem tc_union_arr_obj_null_null :
    validateUnion [isArray, isObject, isNull] .jNull = true := by decide

/-- union [array, object, null]: number is invalid -/
theorem tc_union_arr_obj_null_num :
    validateUnion [isArray, isObject, isNull] (.jNum 123 0) = false := by decide

/-- union [array, object, null]: string is invalid -/
theorem tc_union_arr_obj_null_str :
    validateUnion [isArray, isObject, isNull] (.jStr "foo") = false := by decide

end JsonSchemaType
