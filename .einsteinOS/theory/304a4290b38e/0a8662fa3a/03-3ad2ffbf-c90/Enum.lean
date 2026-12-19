/-!
# MODULE: enum_keyword
SOURCES: internal/jsonschema/testdata/draft2020-12/enum.json
JSON Schema `enum` keyword: an instance is valid iff it is semantically equal
to at least one of the enum values. Equality is type-strict (false ≠ 0, true ≠ 1).

## Source semantics
- enumValid vs data = vs.any (jEq data)   (§ JSON Schema Validation 6.1.2)
- Object comparison is order-independent, array comparison is ordered
- false ≠ 0, true ≠ 1 (type identity required, not JavaScript coercion)
- 0 and 0.0 are equal (same number), [0] and [0.0] are equal
- Enum values are compared with deep equality
- Enum values in properties: each property enum checked independently

## Form template identifiers
enumValid   → Validator.Enum
jEq         → JsonEquality.semantic
J.int       → JsonVal.Int (integral reals also map here)
J.bool      → JsonVal.Bool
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


-- § Semantic equality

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

/-- `enumValid vs data`: data matches one of the enum values by semantic equality. -/
def enumValid (vs : List J) (data : J) : Bool := vs.any (fun v => jEq v data)

-- § Tests: simple enum validation  {enum: [1, 2, 3]}

private def simpleEnum : List J := [J.int 1, J.int 2, J.int 3]

/-- one of the enum is valid -/
theorem enum_simple_oneOfEnum_valid :
    enumValid simpleEnum (J.int 1) = true := by decide

/-- something else is invalid -/
theorem enum_simple_somethingElse_invalid :
    enumValid simpleEnum (J.int 4) = false := by decide

-- § Tests: heterogeneous enum validation  {enum: [6, "foo", [], true, {"foo": 12}]}

private def hetEnum : List J :=
  [J.int 6, J.str "foo", J.arr [], J.bool true, J.obj [("foo", J.int 12)]]

/-- one of the enum is valid (empty array) -/
theorem enum_het_emptyArrValid :
    enumValid hetEnum (J.arr []) = true := by decide

/-- something else is invalid (null not in enum) -/
theorem enum_het_nullInvalid :
    enumValid hetEnum J.null = false := by decide

/-- objects are deep compared -/
theorem enum_het_wrongObjInvalid :
    enumValid hetEnum (J.obj [("foo", J.bool false)]) = false := by decide

/-- valid object matches -/
theorem enum_het_validObjMatches :
    enumValid hetEnum (J.obj [("foo", J.int 12)]) = true := by decide

/-- extra properties in object is invalid -/
theorem enum_het_extraPropsInvalid :
    enumValid hetEnum (J.obj [("foo", J.int 12), ("boo", J.int 42)]) = false := by decide

-- § Tests: heterogeneous enum-with-null validation  {enum: [6, null]}

private def nullEnum : List J := [J.int 6, J.null]

/-- null is valid -/
theorem enum_withNull_nullValid :
    enumValid nullEnum J.null = true := by decide

/-- number is valid -/
theorem enum_withNull_numberValid :
    enumValid nullEnum (J.int 6) = true := by decide

/-- something else is invalid -/
theorem enum_withNull_stringInvalid :
    enumValid nullEnum (J.str "test") = false := by decide

-- § Tests: enums in properties
-- {type: object, properties: {foo: {enum: ["foo"]}, bar: {enum: ["bar"]}}, required: [bar]}

def jIsObj : J → Bool | .obj _ => true | _ => false

def enumInPropsValid (data : J) : Bool :=
  match data with
  | .obj kvs =>
    kvs.any (fun (k, _) => k == "bar") &&
    (match kvs.find? (fun (k, _) => k == "foo") with
     | some (_, v) => enumValid [J.str "foo"] v
     | none => true) &&
    (match kvs.find? (fun (k, _) => k == "bar") with
     | some (_, v) => enumValid [J.str "bar"] v
     | none => false)
  | _ => false

/-- both properties are valid -/
theorem enum_inProps_bothValid :
    enumInPropsValid (J.obj [("foo", J.str "foo"), ("bar", J.str "bar")]) = true := by decide

/-- wrong foo value -/
theorem enum_inProps_wrongFooInvalid :
    enumInPropsValid (J.obj [("foo", J.str "foot"), ("bar", J.str "bar")]) = false := by decide

/-- wrong bar value -/
theorem enum_inProps_wrongBarInvalid :
    enumInPropsValid (J.obj [("foo", J.str "foo"), ("bar", J.str "bart")]) = false := by decide

/-- missing optional property is valid -/
theorem enum_inProps_missingFooValid :
    enumInPropsValid (J.obj [("bar", J.str "bar")]) = true := by decide

/-- missing required property is invalid -/
theorem enum_inProps_missingBarInvalid :
    enumInPropsValid (J.obj [("foo", J.str "foo")]) = false := by decide

/-- missing all properties is invalid -/
theorem enum_inProps_emptyInvalid :
    enumInPropsValid (J.obj []) = false := by decide

-- § Tests: enum with escaped characters  {enum: ["foo\nbar", "foo\rbar"]}

private def escEnum : List J := [J.str "foo\nbar", J.str "foo\rbar"]

/-- member 1 is valid -/
theorem enum_escaped_member1_valid :
    enumValid escEnum (J.str "foo\nbar") = true := by decide

/-- member 2 is valid -/
theorem enum_escaped_member2_valid :
    enumValid escEnum (J.str "foo\rbar") = true := by decide

/-- another string is invalid -/
theorem enum_escaped_anotherStr_invalid :
    enumValid escEnum (J.str "abc") = false := by decide

-- § Tests: enum with false does not match 0  {enum: [false]}

private def falseEnum : List J := [J.bool false]

/-- false is valid -/
theorem enum_false_falseValid :
    enumValid falseEnum (J.bool false) = true := by decide

/-- integer zero is invalid -/
theorem enum_false_intZeroInvalid :
    enumValid falseEnum (J.int 0) = false := by decide

/-- float zero is invalid -/
theorem enum_false_floatZeroInvalid :
    enumValid falseEnum (J.int 0) = false := by decide

-- § Tests: enum with [false] does not match [0]  {enum: [[false]]}

private def arrFalseEnum : List J := [J.arr [J.bool false]]

/-- [false] is valid -/
theorem enum_arrFalse_valid :
    enumValid arrFalseEnum (J.arr [J.bool false]) = true := by decide

/-- [0] is invalid -/
theorem enum_arrFalse_zeroInvalid :
    enumValid arrFalseEnum (J.arr [J.int 0]) = false := by decide

/-- [0.0] is invalid -/
theorem enum_arrFalse_floatZeroInvalid :
    enumValid arrFalseEnum (J.arr [J.int 0]) = false := by decide

-- § Tests: enum with true does not match 1  {enum: [true]}

private def trueEnum : List J := [J.bool true]

/-- true is valid -/
theorem enum_true_trueValid :
    enumValid trueEnum (J.bool true) = true := by decide

/-- integer one is invalid -/
theorem enum_true_intOneInvalid :
    enumValid trueEnum (J.int 1) = false := by decide

/-- float one is invalid -/
theorem enum_true_floatOneInvalid :
    enumValid trueEnum (J.int 1) = false := by decide

-- § Tests: enum with [true] does not match [1]  {enum: [[true]]}

private def arrTrueEnum : List J := [J.arr [J.bool true]]

/-- [true] is valid -/
theorem enum_arrTrue_valid :
    enumValid arrTrueEnum (J.arr [J.bool true]) = true := by decide

/-- [1] is invalid -/
theorem enum_arrTrue_oneInvalid :
    enumValid arrTrueEnum (J.arr [J.int 1]) = false := by decide

/-- [1.0] is invalid -/
theorem enum_arrTrue_floatOneInvalid :
    enumValid arrTrueEnum (J.arr [J.int 1]) = false := by decide

-- § Tests: enum with 0 does not match false  {enum: [0]}

private def zeroEnum : List J := [J.int 0]

/-- false is invalid -/
theorem enum_zero_falseInvalid :
    enumValid zeroEnum (J.bool false) = false := by decide

/-- integer zero is valid -/
theorem enum_zero_intZeroValid :
    enumValid zeroEnum (J.int 0) = true := by decide

/-- float zero is valid (same integer representation) -/
theorem enum_zero_floatZeroValid :
    enumValid zeroEnum (J.int 0) = true := by decide

-- § Tests: enum with [0] does not match [false]  {enum: [[0]]}

private def arrZeroEnum : List J := [J.arr [J.int 0]]

/-- [false] is invalid -/
theorem enum_arrZero_falseInvalid :
    enumValid arrZeroEnum (J.arr [J.bool false]) = false := by decide

/-- [0] is valid -/
theorem enum_arrZero_zeroValid :
    enumValid arrZeroEnum (J.arr [J.int 0]) = true := by decide

/-- [0.0] is valid -/
theorem enum_arrZero_floatZeroValid :
    enumValid arrZeroEnum (J.arr [J.int 0]) = true := by decide

-- § Tests: enum with 1 does not match true  {enum: [1]}

private def oneEnum : List J := [J.int 1]

/-- true is invalid -/
theorem enum_one_trueInvalid :
    enumValid oneEnum (J.bool true) = false := by decide

/-- integer one is valid -/
theorem enum_one_intOneValid :
    enumValid oneEnum (J.int 1) = true := by decide

/-- float one is valid -/
theorem enum_one_floatOneValid :
    enumValid oneEnum (J.int 1) = true := by decide

-- § Tests: enum with [1] does not match [true]  {enum: [[1]]}

private def arrOneEnum : List J := [J.arr [J.int 1]]

/-- [true] is invalid -/
theorem enum_arrOne_trueInvalid :
    enumValid arrOneEnum (J.arr [J.bool true]) = false := by decide

/-- [1] is valid -/
theorem enum_arrOne_oneValid :
    enumValid arrOneEnum (J.arr [J.int 1]) = true := by decide

/-- [1.0] is valid -/
theorem enum_arrOne_floatOneValid :
    enumValid arrOneEnum (J.arr [J.int 1]) = true := by decide

-- § Tests: nul characters in strings  {enum: ["hello\u0000there"]}

private def nulEnum : List J := [J.str "hello\x00there"]

/-- match string with nul -/
theorem enum_nul_matchWithNul :
    enumValid nulEnum (J.str "hello\x00there") = true := by decide

/-- do not match string lacking nul -/
theorem enum_nul_noNulMismatch :
    enumValid nulEnum (J.str "hellothere") = false := by decide
