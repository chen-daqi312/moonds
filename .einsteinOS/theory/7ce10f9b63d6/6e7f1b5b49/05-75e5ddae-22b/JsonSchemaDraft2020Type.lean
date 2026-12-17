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
