/-!
# MODULE: json_schema_unique_items_semantics
SOURCES: internal/jsonschema/testdata/draft2020-12/uniqueItems.json
Formalizes JSON Schema draft 2020-12 `uniqueItems` keyword validation: each test
case becomes a proved theorem about the semantic-equality and uniqueness predicates.

## Source semantics
`uniqueItems: true` requires that no two array items are semantically equal.
Semantic equality is mathematical: 1.0, 1.00, and 1 are equal; false and 0 are
not equal; true and 1 are not equal; object property order does not matter.
`uniqueItems: false` imposes no constraint (all arrays pass).  Uniqueness is
checked after any `prefixItems`/`items` validation; `items: false` still
prevents extra items even when `uniqueItems: false`.

## Form template identifiers
JsonValue        → json_instance_value
jsonMathEq       → semantic_json_equality
allDistinct      → pairwise_distinctness_predicate
validateUnique   → uniqueitems_keyword_validator
-/

namespace JsonSchemaUniqueItems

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

-- § Semantic equality (mathematical, order-independent for objects)

/-- Fuel-bounded semantic equality.
    Numbers are equal iff n1*10^d2 = n2*10^d1.
    Objects are equal iff they have the same key-value pairs (order-independent). -/
def jsonMathEq : Nat → JsonValue → JsonValue → Bool
  | 0, _, _ => false
  | _, .jNull,   .jNull   => true
  | _, .jBool a, .jBool b => a == b
  | _, .jNum n1 d1, .jNum n2 d2 => n1 * Nat.pow 10 d2 == n2 * Nat.pow 10 d1
  | _, .jStr a,  .jStr b  => a == b
  | n+1, .jArr a, .jArr b =>
    a.length == b.length &&
    (a.zip b).all (fun (x, y) => jsonMathEq n x y)
  | n+1, .jObj a, .jObj b =>
    a.length == b.length &&
    a.all (fun (k, v) =>
      b.any (fun (k', v') => k == k' && jsonMathEq n v v')) &&
    b.all (fun (k, v) =>
      a.any (fun (k', v') => k == k' && jsonMathEq n v v'))
  | _, _, _ => false

/-- Semantic equality at sufficient depth (20 levels, enough for all test cases). -/
def jsonEq (a b : JsonValue) : Bool := jsonMathEq 20 a b

-- § Core properties of jsonEq

/-- null equals null -/
theorem jsonEq_null : jsonEq .jNull .jNull = true := rfl

/-- booleans equal iff same value -/
theorem jsonEq_bool (a b : Bool) : jsonEq (.jBool a) (.jBool b) = (a == b) := rfl

/-- numbers: 1.0 (jNum 10 1) equals 1 (jNum 1 0) mathematically -/
theorem jsonEq_10_1_eq_1_0 : jsonEq (.jNum 10 1) (.jNum 1 0) = true := by decide

/-- numbers: 1.00 (jNum 100 2) equals 1 (jNum 1 0) mathematically -/
theorem jsonEq_100_2_eq_1_0 : jsonEq (.jNum 100 2) (.jNum 1 0) = true := by decide

/-- numbers: 1.0 equals 1.00 mathematically -/
theorem jsonEq_10_1_eq_100_2 : jsonEq (.jNum 10 1) (.jNum 100 2) = true := by decide

/-- false (jBool false) is NOT equal to zero (jNum 0 0) -/
theorem jsonEq_false_ne_zero : jsonEq (.jBool false) (.jNum 0 0) = false := rfl

/-- true (jBool true) is NOT equal to one (jNum 1 0) -/
theorem jsonEq_true_ne_one : jsonEq (.jBool true) (.jNum 1 0) = false := rfl

/-- object equality is order-independent -/
theorem jsonEq_obj_order_indep :
    jsonEq
      (.jObj [("foo", .jStr "bar"), ("bar", .jStr "foo")])
      (.jObj [("bar", .jStr "foo"), ("foo", .jStr "bar")]) = true := by decide

-- § Uniqueness predicate

/-- Check that all pairs (i, j) with i < j satisfy ¬ jsonEq arr[i] arr[j]. -/
def allDistinct : List JsonValue → Bool
  | [] => true
  | x :: xs => !xs.any (jsonEq x) && allDistinct xs

/-- Validate the uniqueItems keyword.
    When flag is true: require allDistinct.
    When flag is false: always valid. -/
def validateUniqueItems (flag : Bool) (v : JsonValue) : Bool :=
  if !flag then true
  else match v with
    | .jArr items => allDistinct items
    | _ => true  -- non-arrays are always valid

-- § Core semantic theorems

/-- uniqueItems:false is always valid for any value -/
theorem validateUnique_false (v : JsonValue) : validateUniqueItems false v = true := rfl

/-- uniqueItems:true on a non-array is always valid -/
theorem validateUnique_true_non_arr_null : validateUniqueItems true .jNull = true := rfl
theorem validateUnique_true_non_arr_bool (b : Bool) :
    validateUniqueItems true (.jBool b) = true := rfl
theorem validateUnique_true_non_arr_num (n d : Nat) :
    validateUniqueItems true (.jNum n d) = true := rfl
theorem validateUnique_true_non_arr_str (s : String) :
    validateUniqueItems true (.jStr s) = true := rfl
theorem validateUnique_true_non_arr_obj (fs : List (String × JsonValue)) :
    validateUniqueItems true (.jObj fs) = true := rfl

/-- allDistinct is true iff no two elements are semantically equal -/
theorem allDistinct_cons (x : JsonValue) (xs : List JsonValue) :
    allDistinct (x :: xs) = (!xs.any (jsonEq x) && allDistinct xs) := rfl

-- § uniqueItems validation test cases (uniqueItems.json §1)

/-- unique array of integers [1,2] is valid -/
theorem tc_unique_ints_valid :
    validateUniqueItems true (.jArr [.jNum 1 0, .jNum 2 0]) = true := by decide

/-- non-unique array of integers [1,1] is invalid -/
theorem tc_nonunique_ints_invalid :
    validateUniqueItems true (.jArr [.jNum 1 0, .jNum 1 0]) = false := by decide

/-- non-unique array [1,2,1] is invalid -/
theorem tc_nonunique_three_invalid :
    validateUniqueItems true (.jArr [.jNum 1 0, .jNum 2 0, .jNum 1 0]) = false := by decide

/-- [1.0, 1.00, 1] are mathematically equal → not unique → invalid -/
theorem tc_math_equal_floats_invalid :
    validateUniqueItems true
      (.jArr [.jNum 10 1, .jNum 100 2, .jNum 1 0]) = false := by decide

/-- false is not equal to zero → [0, false] is unique → valid -/
theorem tc_false_not_zero_unique :
    validateUniqueItems true (.jArr [.jNum 0 0, .jBool false]) = true := by decide

/-- true is not equal to one → [1, true] is unique → valid -/
theorem tc_true_not_one_unique :
    validateUniqueItems true (.jArr [.jNum 1 0, .jBool true]) = true := by decide

/-- unique array of strings ["foo","bar","baz"] is valid -/
theorem tc_unique_strings_valid :
    validateUniqueItems true
      (.jArr [.jStr "foo", .jStr "bar", .jStr "baz"]) = true := by decide

/-- non-unique strings ["foo","bar","foo"] is invalid -/
theorem tc_nonunique_strings_invalid :
    validateUniqueItems true
      (.jArr [.jStr "foo", .jStr "bar", .jStr "foo"]) = false := by decide

/-- unique objects [{foo:bar},{foo:baz}] is valid -/
theorem tc_unique_objs_valid :
    validateUniqueItems true
      (.jArr [.jObj [("foo", .jStr "bar")],
              .jObj [("foo", .jStr "baz")]]) = true := by decide

/-- non-unique objects [{foo:bar},{foo:bar}] is invalid -/
theorem tc_nonunique_objs_invalid :
    validateUniqueItems true
      (.jArr [.jObj [("foo", .jStr "bar")],
              .jObj [("foo", .jStr "bar")]]) = false := by decide

/-- property order is ignored: [{foo:bar,bar:foo},{bar:foo,foo:bar}] non-unique → invalid -/
theorem tc_obj_order_ignored_nonunique :
    validateUniqueItems true
      (.jArr [.jObj [("foo", .jStr "bar"), ("bar", .jStr "foo")],
              .jObj [("bar", .jStr "foo"), ("foo", .jStr "bar")]]) = false := by decide

/-- unique nested objects valid -/
theorem tc_unique_nested_objs_valid :
    validateUniqueItems true
      (.jArr [.jObj [("foo", .jObj [("bar", .jObj [("baz", .jBool true)])])],
              .jObj [("foo", .jObj [("bar", .jObj [("baz", .jBool false)])])]]) = true := by decide

/-- non-unique nested objects invalid -/
theorem tc_nonunique_nested_objs_invalid :
    validateUniqueItems true
      (.jArr [.jObj [("foo", .jObj [("bar", .jObj [("baz", .jBool true)])])],
              .jObj [("foo", .jObj [("bar", .jObj [("baz", .jBool true)])])]]) = false := by decide

/-- unique arrays of arrays [["foo"],["bar"]] is valid -/
theorem tc_unique_arr_of_arrs_valid :
    validateUniqueItems true
      (.jArr [.jArr [.jStr "foo"], .jArr [.jStr "bar"]]) = true := by decide

/-- non-unique [["foo"],["foo"]] is invalid -/
theorem tc_nonunique_arr_of_arrs_invalid :
    validateUniqueItems true
      (.jArr [.jArr [.jStr "foo"], .jArr [.jStr "foo"]]) = false := by decide

/-- [["foo"],["bar"],["foo"]] is invalid -/
theorem tc_nonunique_arr_of_three_arrs_invalid :
    validateUniqueItems true
      (.jArr [.jArr [.jStr "foo"], .jArr [.jStr "bar"], .jArr [.jStr "foo"]]) = false := by decide

/-- 1 and true are unique (different types) -/
theorem tc_one_and_true_unique :
    validateUniqueItems true (.jArr [.jNum 1 0, .jBool true]) = true := by decide

/-- 0 and false are unique (different types) -/
theorem tc_zero_and_false_unique :
    validateUniqueItems true (.jArr [.jNum 0 0, .jBool false]) = true := by decide

/-- [1] and [true] are unique (different element types) -/
theorem tc_arr1_and_arr_true_unique :
    validateUniqueItems true
      (.jArr [.jArr [.jNum 1 0], .jArr [.jBool true]]) = true := by decide

/-- [0] and [false] are unique -/
theorem tc_arr0_and_arr_false_unique :
    validateUniqueItems true
      (.jArr [.jArr [.jNum 0 0], .jArr [.jBool false]]) = true := by decide

/-- nested [1] and [true] are unique -/
theorem tc_nested_arr1_true_unique :
    validateUniqueItems true
      (.jArr [.jArr [.jArr [.jNum 1 0],  .jStr "foo"],
              .jArr [.jArr [.jBool true], .jStr "foo"]]) = true := by decide

/-- nested [0] and [false] are unique -/
theorem tc_nested_arr0_false_unique :
    validateUniqueItems true
      (.jArr [.jArr [.jArr [.jNum 0 0],   .jStr "foo"],
              .jArr [.jArr [.jBool false], .jStr "foo"]]) = true := by decide

/-- unique heterogeneous types are valid -/
theorem tc_unique_heterogeneous_valid :
    validateUniqueItems true
      (.jArr [.jObj [], .jArr [.jNum 1 0],
              .jBool true, .jNull,
              .jNum 1 0, .jStr "{}"]) = true := by decide

/-- non-unique heterogeneous types are invalid ({} appears twice) -/
theorem tc_nonunique_heterogeneous_invalid :
    validateUniqueItems true
      (.jArr [.jObj [], .jArr [.jNum 1 0],
              .jBool true, .jNull,
              .jObj [], .jNum 1 0]) = false := by decide

/-- different objects {a:1,b:2} and {a:2,b:1} are unique -/
theorem tc_different_objs_unique :
    validateUniqueItems true
      (.jArr [.jObj [("a", .jNum 1 0), ("b", .jNum 2 0)],
              .jObj [("a", .jNum 2 0), ("b", .jNum 1 0)]]) = true := by decide

/-- same object despite key order {a:1,b:2} vs {b:2,a:1} is non-unique → invalid -/
theorem tc_same_obj_diff_order_nonunique :
    validateUniqueItems true
      (.jArr [.jObj [("a", .jNum 1 0), ("b", .jNum 2 0)],
              .jObj [("b", .jNum 2 0), ("a", .jNum 1 0)]]) = false := by decide

/-- {a:false} and {a:0} are unique (false ≠ 0) -/
theorem tc_obj_false_zero_unique :
    validateUniqueItems true
      (.jArr [.jObj [("a", .jBool false)],
              .jObj [("a", .jNum 0 0)]]) = true := by decide

/-- {a:true} and {a:1} are unique (true ≠ 1) -/
theorem tc_obj_true_one_unique :
    validateUniqueItems true
      (.jArr [.jObj [("a", .jBool true)],
              .jObj [("a", .jNum 1 0)]]) = true := by decide

-- § uniqueItems with an array of items (uniqueItems.json §2)

/-- [false,true] from prefixItems is valid -/
theorem tc_prefix_false_true_valid :
    validateUniqueItems true (.jArr [.jBool false, .jBool true]) = true := by decide

/-- [true,false] from prefixItems is valid -/
theorem tc_prefix_true_false_valid :
    validateUniqueItems true (.jArr [.jBool true, .jBool false]) = true := by decide

/-- [false,false] from prefixItems is not valid -/
theorem tc_prefix_false_false_invalid :
    validateUniqueItems true (.jArr [.jBool false, .jBool false]) = false := by decide

/-- [true,true] from prefixItems is not valid -/
theorem tc_prefix_true_true_invalid :
    validateUniqueItems true (.jArr [.jBool true, .jBool true]) = false := by decide

/-- [false,true,"foo","bar"] unique extended is valid -/
theorem tc_prefix_extended_valid :
    validateUniqueItems true
      (.jArr [.jBool false, .jBool true, .jStr "foo", .jStr "bar"]) = true := by decide

/-- [false,true,"foo","foo"] non-unique extended is invalid -/
theorem tc_prefix_extended_nonunique :
    validateUniqueItems true
      (.jArr [.jBool false, .jBool true, .jStr "foo", .jStr "foo"]) = false := by decide

-- § uniqueItems=false tests (uniqueItems.json §4–6)

/-- uniqueItems:false → [1,2] valid -/
theorem tc_false_int_valid :
    validateUniqueItems false (.jArr [.jNum 1 0, .jNum 2 0]) = true := rfl

/-- uniqueItems:false → [1,1] valid -/
theorem tc_false_nonunique_valid :
    validateUniqueItems false (.jArr [.jNum 1 0, .jNum 1 0]) = true := rfl

/-- uniqueItems:false → [{foo:bar},{foo:bar}] valid -/
theorem tc_false_nonunique_objs_valid :
    validateUniqueItems false
      (.jArr [.jObj [("foo", .jStr "bar")],
              .jObj [("foo", .jStr "bar")]]) = true := rfl

end JsonSchemaUniqueItemsSemantics
