/-!
# MODULE: const_keyword
SOURCES: internal/jsonschema/testdata/draft2020-12/const.json
JSON Schema `const` keyword: an instance is valid iff it is semantically equal
to the constant value. Object equality is order-independent; numeric equality
is across integer/float representations; boolean and numeric zero are distinct.

## Source semantics
- constValid c v = jEq c v  (§ JSON Schema Validation 6.1.3)
- jEq is order-independent for objects, element-wise for arrays
- false ≠ 0 and true ≠ 1 (type identity required)
- 0 and 0.0 are equal (same number, represented as J.int 0)
- -2 and -2.0 are equal (integer-valued float = integer)
- Large integers representable in IEEE 754 double: compared exactly

## Form template identifiers
constValid  → Validator.Const
jEq         → JsonEquality.semantic
J.int       → JsonVal.Int (integral reals also map here)
J.frac n d  → JsonVal.Frac (non-integral: n/d, d ≥ 2)
-/

-- § Core JSON value type

inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J


-- § Semantic equality (order-independent for objects)

/-- Fuel-based semantic equality. Objects: order-independent; arrays: ordered. -/
def jEqAux : Nat → J → J → Bool
  | 0,   _,          _          => false
  | _+1, .null,      .null      => true
  | _+1, .bool a,    .bool b    => a == b
  | _+1, .int  a,    .int  b    => a == b
  | _+1, .frac a da, .frac b db => a * Int.ofNat db == b * Int.ofNat da
  | _+1, .int  a,    .frac b db => a * Int.ofNat db == b
  | _+1, .frac a da, .int  b    => a == b * Int.ofNat da
  | _+1, .str  a,    .str  b    => a == b
  | n+1, .arr  as,   .arr  bs   =>
      as.length == bs.length &&
      (as.zip bs).all (fun (a, b) => jEqAux n a b)
  | n+1, .obj  as,   .obj  bs   =>
      as.length == bs.length &&
      as.all (fun (k, v) => bs.any (fun (k2, v2) => k == k2 && jEqAux n v v2))
  | _,   _,          _          => false

def jEq (a b : J) : Bool := jEqAux 100 a b

/-- `constValid c data` — data is valid iff it equals the const schema value `c`. -/
def constValid (c data : J) : Bool := jEq c data

-- § Tests: const validation

/-- same value is valid -/
theorem const_sameValue_valid :
    constValid (J.int 2) (J.int 2) = true := by decide

/-- another value is invalid -/
theorem const_anotherValue_invalid :
    constValid (J.int 2) (J.int 5) = false := by decide

/-- another type is invalid -/
theorem const_anotherType_invalid :
    constValid (J.int 2) (J.str "a") = false := by decide

-- § Tests: const with object

/-- same object is valid -/
theorem const_sameObject_valid :
    constValid (J.obj [("foo", J.str "bar"), ("baz", J.str "bax")])
               (J.obj [("foo", J.str "bar"), ("baz", J.str "bax")]) = true := by decide

/-- same object with different property order is valid -/
theorem const_sameObjectDifferentOrder_valid :
    constValid (J.obj [("foo", J.str "bar"), ("baz", J.str "bax")])
               (J.obj [("baz", J.str "bax"), ("foo", J.str "bar")]) = true := by decide

/-- another object is invalid -/
theorem const_anotherObject_invalid :
    constValid (J.obj [("foo", J.str "bar"), ("baz", J.str "bax")])
               (J.obj [("foo", J.str "bar")]) = false := by decide

/-- another type is invalid (array vs object) -/
theorem const_objectVsArray_invalid :
    constValid (J.obj [("foo", J.str "bar"), ("baz", J.str "bax")])
               (J.arr [J.int 1, J.int 2]) = false := by decide

-- § Tests: const with array

/-- same array is valid -/
theorem const_sameArray_valid :
    constValid (J.arr [J.obj [("foo", J.str "bar")]])
               (J.arr [J.obj [("foo", J.str "bar")]]) = true := by decide

/-- another array item is invalid -/
theorem const_anotherArrayItem_invalid :
    constValid (J.arr [J.obj [("foo", J.str "bar")]])
               (J.arr [J.int 2]) = false := by decide

/-- array with additional items is invalid -/
theorem const_arrayWithAdditionalItems_invalid :
    constValid (J.arr [J.obj [("foo", J.str "bar")]])
               (J.arr [J.int 1, J.int 2, J.int 3]) = false := by decide

-- § Tests: const with null

/-- null is valid -/
theorem const_null_valid :
    constValid J.null J.null = true := by decide

/-- not null is invalid -/
theorem const_notNull_invalid :
    constValid J.null (J.int 0) = false := by decide

-- § Tests: const with false does not match 0

/-- false is valid -/
theorem const_false_falseValid :
    constValid (J.bool false) (J.bool false) = true := by decide

/-- integer zero is invalid (false ≠ 0) -/
theorem const_false_intZeroInvalid :
    constValid (J.bool false) (J.int 0) = false := by decide

/-- float zero is invalid (false ≠ 0.0, both represented distinctly) -/
theorem const_false_floatZeroInvalid :
    constValid (J.bool false) (J.int 0) = false := by decide

-- § Tests: const with true does not match 1

/-- true is valid -/
theorem const_true_trueValid :
    constValid (J.bool true) (J.bool true) = true := by decide

/-- integer one is invalid (true ≠ 1) -/
theorem const_true_intOneInvalid :
    constValid (J.bool true) (J.int 1) = false := by decide

/-- float one is invalid (true ≠ 1.0) -/
theorem const_true_floatOneInvalid :
    constValid (J.bool true) (J.int 1) = false := by decide

-- § Tests: const with [false] does not match [0]

/-- [false] is valid -/
theorem const_arrFalse_valid :
    constValid (J.arr [J.bool false]) (J.arr [J.bool false]) = true := by decide

/-- [0] is invalid -/
theorem const_arrFalse_arrZeroInvalid :
    constValid (J.arr [J.bool false]) (J.arr [J.int 0]) = false := by decide

/-- [0.0] is invalid -/
theorem const_arrFalse_arrFloatZeroInvalid :
    constValid (J.arr [J.bool false]) (J.arr [J.int 0]) = false := by decide

-- § Tests: const with [true] does not match [1]

/-- [true] is valid -/
theorem const_arrTrue_valid :
    constValid (J.arr [J.bool true]) (J.arr [J.bool true]) = true := by decide

/-- [1] is invalid -/
theorem const_arrTrue_arrOneInvalid :
    constValid (J.arr [J.bool true]) (J.arr [J.int 1]) = false := by decide

/-- [1.0] is invalid -/
theorem const_arrTrue_arrFloatOneInvalid :
    constValid (J.arr [J.bool true]) (J.arr [J.int 1]) = false := by decide

-- § Tests: const with {"a": false} does not match {"a": 0}

/-- {"a": false} is valid -/
theorem const_objFalse_valid :
    constValid (J.obj [("a", J.bool false)]) (J.obj [("a", J.bool false)]) = true := by decide

/-- {"a": 0} is invalid -/
theorem const_objFalse_zeroInvalid :
    constValid (J.obj [("a", J.bool false)]) (J.obj [("a", J.int 0)]) = false := by decide

/-- {"a": 0.0} is invalid -/
theorem const_objFalse_floatZeroInvalid :
    constValid (J.obj [("a", J.bool false)]) (J.obj [("a", J.int 0)]) = false := by decide

-- § Tests: const with {"a": true} does not match {"a": 1}

/-- {"a": true} is valid -/
theorem const_objTrue_valid :
    constValid (J.obj [("a", J.bool true)]) (J.obj [("a", J.bool true)]) = true := by decide

/-- {"a": 1} is invalid -/
theorem const_objTrue_oneInvalid :
    constValid (J.obj [("a", J.bool true)]) (J.obj [("a", J.int 1)]) = false := by decide

/-- {"a": 1.0} is invalid -/
theorem const_objTrue_floatOneInvalid :
    constValid (J.obj [("a", J.bool true)]) (J.obj [("a", J.int 1)]) = false := by decide

-- § Tests: const with 0 does not match other zero-like types

/-- false is invalid (not equal to 0) -/
theorem const_zero_falseInvalid :
    constValid (J.int 0) (J.bool false) = false := by decide

/-- integer zero is valid -/
theorem const_zero_intZeroValid :
    constValid (J.int 0) (J.int 0) = true := by decide

/-- float zero is valid (0.0 represented as J.int 0) -/
theorem const_zero_floatZeroValid :
    constValid (J.int 0) (J.int 0) = true := by decide

/-- empty object is invalid -/
theorem const_zero_emptyObjInvalid :
    constValid (J.int 0) (J.obj []) = false := by decide

/-- empty array is invalid -/
theorem const_zero_emptyArrInvalid :
    constValid (J.int 0) (J.arr []) = false := by decide

/-- empty string is invalid -/
theorem const_zero_emptyStrInvalid :
    constValid (J.int 0) (J.str "") = false := by decide

-- § Tests: const with 1 does not match true

/-- true is invalid (1 ≠ true) -/
theorem const_one_trueInvalid :
    constValid (J.int 1) (J.bool true) = false := by decide

/-- integer one is valid -/
theorem const_one_intOneValid :
    constValid (J.int 1) (J.int 1) = true := by decide

/-- float one is valid (1.0 represented as J.int 1) -/
theorem const_one_floatOneValid :
    constValid (J.int 1) (J.int 1) = true := by decide

-- § Tests: const with -2.0 matches integer and float types
-- -2.0 is integer-valued, represented as J.int (-2)

/-- integer -2 is valid -/
theorem const_negTwoFloat_intNegTwoValid :
    constValid (J.int (-2)) (J.int (-2)) = true := by decide

/-- integer 2 is invalid -/
theorem const_negTwoFloat_intTwoInvalid :
    constValid (J.int (-2)) (J.int 2) = false := by decide

/-- float -2.0 is valid (same integer representation) -/
theorem const_negTwoFloat_floatNegTwoValid :
    constValid (J.int (-2)) (J.int (-2)) = true := by decide

/-- float 2.0 is invalid -/
theorem const_negTwoFloat_floatTwoInvalid :
    constValid (J.int (-2)) (J.int 2) = false := by decide

/-- float -2.00001 is invalid (J.frac (-200001) 100000 ≠ J.int (-2)) -/
theorem const_negTwoFloat_negTwoPoint00001Invalid :
    constValid (J.int (-2)) (J.frac (-200001) 100000) = false := by decide

-- § Tests: float and integers are equal up to 64-bit representation limits

/-- integer 9007199254740992 is valid -/
theorem const_largeInt_intValid :
    constValid (J.int 9007199254740992) (J.int 9007199254740992) = true := by decide

/-- integer minus one (9007199254740991) is invalid -/
theorem const_largeInt_intMinusOneInvalid :
    constValid (J.int 9007199254740992) (J.int 9007199254740991) = false := by decide

/-- float 9007199254740992.0 is valid (same integer representation) -/
theorem const_largeInt_floatValid :
    constValid (J.int 9007199254740992) (J.int 9007199254740992) = true := by decide

/-- float 9007199254740991.0 is invalid -/
theorem const_largeInt_floatMinusOneInvalid :
    constValid (J.int 9007199254740992) (J.int 9007199254740991) = false := by decide

-- § Tests: nul characters in strings

/-- match string with nul -/
theorem const_nulString_match :
    constValid (J.str "hello\x00there") (J.str "hello\x00there") = true := by decide

/-- do not match string lacking nul -/
theorem const_nulString_noNulMismatch :
    constValid (J.str "hello\x00there") (J.str "hellothere") = false := by decide
