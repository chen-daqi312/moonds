/-!
# MODULE: json_schema_enum
SOURCES: internal/jsonschema/testdata/draft2020-12/enum.json
Theorems for JSON Schema 2020-12 `enum` keyword: a value is valid iff it deep-equals
one of the listed enum values.

## Source semantics
- `validateEnum vals d` holds iff `d` is deep-equal to some element of `vals`.
- Deep equality is type-aware: `false ≠ 0`, `true ≠ 1`, but `0 = 0.0`.
- Object comparison is order-sensitive (matching test-data key order).

## Form template identifiers
- `Json.null` → JSON null
- `Json.bool b` → JSON boolean
- `Json.num n d` → JSON number n/10^d  (e.g. 1.5 = num 15 1)
- `Json.str s` → JSON string
- `Json.arr xs` → JSON array
- `Json.obj ps` → JSON object as ordered key-value list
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

mutual
  def jsonEq : Json → Json → Bool
    | .null,   .null   => true
    | .bool a, .bool b => a == b
    | .num a m, .num b n =>
      if m ≤ n then a * (10 : Int) ^ (n - m) == b
      else          b * (10 : Int) ^ (m - n) == a
    | .str a,  .str b  => a == b
    | .arr as, .arr bs => jsonEqList as bs
    | .obj as, .obj bs => jsonEqObj  as bs
    | _,       _       => false
  def jsonEqList : List Json → List Json → Bool
    | [],      []      => true
    | x :: xs, y :: ys => jsonEq x y && jsonEqList xs ys
    | _,       _       => false
  def jsonEqObj  : List (String × Json) → List (String × Json) → Bool
    | [],             []             => true
    | (k1,v1) :: r1, (k2,v2) :: r2  =>
        k1 == k2 && jsonEq v1 v2 && jsonEqObj r1 r2
    | _,             _               => false
end

/-- `enum` keyword: data is valid iff deep-equal to some element of `vals`. -/
def validateEnum (vals : List Json) (d : Json) : Bool :=
  vals.any (jsonEq d)

/-- type = "object" check -/
def isObj : Json → Bool | .obj _ => true | _ => false

/-- `required` keyword -/
def validateRequired (keys : List String) : Json → Bool
  | .obj pairs => keys.all (fun k => pairs.any (fun (k', _) => k' == k))
  | _          => true

/-- `properties` keyword -/
def validateProperties (specs : List (String × (Json → Bool))) : Json → Bool
  | .obj pairs =>
      pairs.all fun (k, v) =>
        match specs.find? (fun (s, _) => s == k) with
        | none        => true
        | some (_, f) => f v
  | _ => true

-- ============================================================
-- § 1  simple enum [1, 2, 3]
-- ============================================================

/-- one of the enum is valid: 1 ∈ {1,2,3} -/
theorem enum_simple_one_valid :
    validateEnum [.num 1 0, .num 2 0, .num 3 0] (.num 1 0) = true := by decide

/-- something else is invalid: 4 ∉ {1,2,3} -/
theorem enum_simple_four_invalid :
    validateEnum [.num 1 0, .num 2 0, .num 3 0] (.num 4 0) = false := by decide

-- ============================================================
-- § 2  heterogeneous enum [6, "foo", [], true, {"foo": 12}]
-- ============================================================

/-- [] is one of the heterogeneous enum values -/
theorem enum_hetero_arr_valid :
    validateEnum [.num 6 0, .str "foo", .arr [], .bool true,
                  .obj [("foo", .num 12 0)]]
      (.arr []) = true := by decide

/-- null is not in the heterogeneous enum -/
theorem enum_hetero_null_invalid :
    validateEnum [.num 6 0, .str "foo", .arr [], .bool true,
                  .obj [("foo", .num 12 0)]]
      .null = false := by decide

/-- {"foo": false} ≠ {"foo": 12}: deep value comparison -/
theorem enum_hetero_obj_deep_invalid :
    validateEnum [.num 6 0, .str "foo", .arr [], .bool true,
                  .obj [("foo", .num 12 0)]]
      (.obj [("foo", .bool false)]) = false := by decide

/-- {"foo": 12} matches its enum entry exactly -/
theorem enum_hetero_obj_valid :
    validateEnum [.num 6 0, .str "foo", .arr [], .bool true,
                  .obj [("foo", .num 12 0)]]
      (.obj [("foo", .num 12 0)]) = true := by decide

/-- {"foo":12,"boo":42} has an extra property → not in enum -/
theorem enum_hetero_extra_prop_invalid :
    validateEnum [.num 6 0, .str "foo", .arr [], .bool true,
                  .obj [("foo", .num 12 0)]]
      (.obj [("foo", .num 12 0), ("boo", .num 42 0)]) = false := by decide

-- ============================================================
-- § 3  heterogeneous enum with null [6, null]
-- ============================================================

/-- null is a first-class enum member -/
theorem enum_null_valid :
    validateEnum [.num 6 0, .null] .null = true := by decide

/-- 6 matches its numeric entry -/
theorem enum_null_six_valid :
    validateEnum [.num 6 0, .null] (.num 6 0) = true := by decide

/-- "test" is not in [6, null] -/
theorem enum_null_test_invalid :
    validateEnum [.num 6 0, .null] (.str "test") = false := by decide

-- ============================================================
-- § 4  enums in properties
--   schema = {type:object, properties:{foo:enum["foo"], bar:enum["bar"]},
--             required:["bar"]}
-- ============================================================

/-- Combined validator for § 4 schema -/
def enumInProps (d : Json) : Bool :=
  isObj d &&
  validateProperties
    [("foo", validateEnum [.str "foo"]), ("bar", validateEnum [.str "bar"])] d &&
  validateRequired ["bar"] d

/-- both properties present and valid -/
theorem enum_props_both_valid :
    enumInProps (.obj [("foo", .str "foo"), ("bar", .str "bar")]) = true := by decide

/-- wrong foo value -/
theorem enum_props_wrong_foo :
    enumInProps (.obj [("foo", .str "foot"), ("bar", .str "bar")]) = false := by decide

/-- wrong bar value -/
theorem enum_props_wrong_bar :
    enumInProps (.obj [("foo", .str "foo"), ("bar", .str "bart")]) = false := by decide

/-- missing optional foo is valid -/
theorem enum_props_missing_foo :
    enumInProps (.obj [("bar", .str "bar")]) = true := by decide

/-- missing required bar is invalid -/
theorem enum_props_missing_bar :
    enumInProps (.obj [("foo", .str "foo")]) = false := by decide

/-- missing all properties: bar is required -/
theorem enum_props_missing_all :
    enumInProps (.obj []) = false := by decide

-- ============================================================
-- § 5  enum with escaped characters ["foo\nbar", "foo\rbar"]
-- ============================================================

/-- member "foo\nbar" (newline) is valid -/
theorem enum_escaped_newline_valid :
    validateEnum [.str "foo\nbar", .str "foo\rbar"] (.str "foo\nbar") = true := by decide

/-- member "foo\rbar" (carriage-return) is valid -/
theorem enum_escaped_cr_valid :
    validateEnum [.str "foo\nbar", .str "foo\rbar"] (.str "foo\rbar") = true := by decide

/-- "abc" is not in the enum -/
theorem enum_escaped_abc_invalid :
    validateEnum [.str "foo\nbar", .str "foo\rbar"] (.str "abc") = false := by decide

-- ============================================================
-- § 6  enum with false does not match 0
-- ============================================================

/-- false is valid in enum [false] -/
theorem enum_false_bool_valid :
    validateEnum [.bool false] (.bool false) = true := by decide

/-- integer 0 ≠ false (different constructors) -/
theorem enum_false_int_zero_invalid :
    validateEnum [.bool false] (.num 0 0) = false := by decide

/-- float 0.0 ≠ false (different constructors) -/
theorem enum_false_float_zero_invalid :
    validateEnum [.bool false] (.num 0 1) = false := by decide

-- ============================================================
-- § 7  enum with [false] does not match [0]
-- ============================================================

/-- [false] is valid in enum [[false]] -/
theorem enum_arr_false_valid :
    validateEnum [.arr [.bool false]] (.arr [.bool false]) = true := by decide

/-- [0] ≠ [false] -/
theorem enum_arr_zero_neq_false :
    validateEnum [.arr [.bool false]] (.arr [.num 0 0]) = false := by decide

/-- [0.0] ≠ [false] -/
theorem enum_arr_float_zero_neq_false :
    validateEnum [.arr [.bool false]] (.arr [.num 0 1]) = false := by decide

-- ============================================================
-- § 8  enum with true does not match 1
-- ============================================================

/-- true is valid in enum [true] -/
theorem enum_true_bool_valid :
    validateEnum [.bool true] (.bool true) = true := by decide

/-- integer 1 ≠ true -/
theorem enum_true_int_one_invalid :
    validateEnum [.bool true] (.num 1 0) = false := by decide

/-- float 1.0 ≠ true -/
theorem enum_true_float_one_invalid :
    validateEnum [.bool true] (.num 10 1) = false := by decide

-- ============================================================
-- § 9  enum with [true] does not match [1]
-- ============================================================

/-- [true] is valid in enum [[true]] -/
theorem enum_arr_true_valid :
    validateEnum [.arr [.bool true]] (.arr [.bool true]) = true := by decide

/-- [1] ≠ [true] -/
theorem enum_arr_one_neq_true :
    validateEnum [.arr [.bool true]] (.arr [.num 1 0]) = false := by decide

/-- [1.0] ≠ [true] -/
theorem enum_arr_float_one_neq_true :
    validateEnum [.arr [.bool true]] (.arr [.num 10 1]) = false := by decide

-- ============================================================
-- § 10  enum with 0 does not match false
-- ============================================================

/-- false ∉ enum [0] (different types) -/
theorem enum_zero_false_invalid :
    validateEnum [.num 0 0] (.bool false) = false := by decide

/-- integer 0 ∈ enum [0] -/
theorem enum_zero_int_valid :
    validateEnum [.num 0 0] (.num 0 0) = true := by decide

/-- 0.0 = 0 numerically: 0·10^1 = 0·10^0 -/
theorem enum_zero_float_valid :
    validateEnum [.num 0 0] (.num 0 1) = true := by decide

-- ============================================================
-- § 11  enum with [0] does not match [false]
-- ============================================================

/-- [false] ∉ enum [[0]] -/
theorem enum_arr_zero_false_invalid :
    validateEnum [.arr [.num 0 0]] (.arr [.bool false]) = false := by decide

/-- [0] ∈ enum [[0]] -/
theorem enum_arr_zero_int_valid :
    validateEnum [.arr [.num 0 0]] (.arr [.num 0 0]) = true := by decide

/-- [0.0] = [0] numerically -/
theorem enum_arr_zero_float_valid :
    validateEnum [.arr [.num 0 0]] (.arr [.num 0 1]) = true := by decide

-- ============================================================
-- § 12  enum with 1 does not match true
-- ============================================================

/-- true ∉ enum [1] -/
theorem enum_one_true_invalid :
    validateEnum [.num 1 0] (.bool true) = false := by decide

/-- integer 1 ∈ enum [1] -/
theorem enum_one_int_valid :
    validateEnum [.num 1 0] (.num 1 0) = true := by decide

/-- 1.0 = 1 numerically: 10·10^0 = 1·10^1 -/
theorem enum_one_float_valid :
    validateEnum [.num 1 0] (.num 10 1) = true := by decide

-- ============================================================
-- § 13  enum with [1] does not match [true]
-- ============================================================

/-- [true] ∉ enum [[1]] -/
theorem enum_arr_one_true_invalid :
    validateEnum [.arr [.num 1 0]] (.arr [.bool true]) = false := by decide

/-- [1] ∈ enum [[1]] -/
theorem enum_arr_one_int_valid :
    validateEnum [.arr [.num 1 0]] (.arr [.num 1 0]) = true := by decide

/-- [1.0] = [1] -/
theorem enum_arr_one_float_valid :
    validateEnum [.arr [.num 1 0]] (.arr [.num 10 1]) = true := by decide

-- ============================================================
-- § 14  special characters in strings
-- ============================================================

/-- string with tilde matches itself in the enum -/
theorem enum_nul_match :
    validateEnum [.str "hello~there"] (.str "hello~there") = true := by decide

/-- "hellothere" (without tilde) does not match the tilde-containing enum value -/
theorem enum_nul_no_match :
    validateEnum [.str "hello~there"] (.str "hellothere") = false := by decide
