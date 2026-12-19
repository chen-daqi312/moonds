/-!
# MODULE: all_of_keyword
SOURCES: internal/jsonschema/testdata/draft2020-12/allOf.json
JSON Schema `allOf` keyword: an instance is valid iff it satisfies every sub-schema
in the list. Boolean schemas are supported (true = always valid, false = always invalid).
Combined applicators (allOf + anyOf + oneOf) are all independently evaluated.

## Source semantics
- allOf [S₁, …, Sₙ] is valid iff ∀ i, Sᵢ(data) holds   (§ 10.2.1.1)
- anyOf [S₁, …, Sₙ] is valid iff ∃ i, Sᵢ(data) holds   (§ 10.2.1.2)
- oneOf [S₁, …, Sₙ] is valid iff exactly one Sᵢ(data) holds (§ 10.2.1.3)
- Empty allOf schema: empty schema → always valid (§ 4.3.1)
- Nested allOf: each outer schema evaluates independently
- Base schema + allOf: all must hold simultaneously
- multipleOf: v % k = 0

## Form template identifiers
S.allOf → SchemaExpr.AllOf
S.anyOf → SchemaExpr.AnyOf
S.oneOf → SchemaExpr.OneOf
S.ty    → SchemaExpr.Type
S.mul   → SchemaExpr.MultipleOf
S.max   → SchemaExpr.Maximum
S.min   → SchemaExpr.Minimum
S.req   → SchemaExpr.Required
S.props → SchemaExpr.Properties
S.tt    → SchemaExpr.True
S.ff    → SchemaExpr.False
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


-- § Schema type

inductive S : Type where
  | tt   : S
  | ff   : S
  | ty   : String → S
  | max  : Int → S
  | min  : Int → S
  | mul  : Int → S
  | req  : List String → S
  | props : List (String × S) → S
  | null_ : S
  | allOf : List S → S
  | anyOf : List S → S
  | oneOf : List S → S


-- § Helpers

def intLE (a b : Int) : Bool :=
  match a - b with | .ofNat (.succ _) => false | _ => true

def checkType : String → J → Bool
  | "null",    .null    => true
  | "boolean", .bool _  => true
  | "integer", .int _   => true
  | "number",  .int _   => true
  | "number",  .frac _ _ => true
  | "string",  .str _   => true
  | "array",   .arr _   => true
  | "object",  .obj _   => true
  | _,         _        => false

def satisfiesMax (m : Int) : J → Bool
  | .int n    => intLE n m
  | .frac n d => intLE n (m * Int.ofNat d)
  | _         => false

def satisfiesMin (m : Int) : J → Bool
  | .int n    => intLE m n
  | .frac n d => intLE (m * Int.ofNat d) n
  | _         => false

def satisfiesMul (k : Int) : J → Bool
  | .int n => n % k == 0
  | _      => false

-- § Fuel-based validator

def jv : Nat → S → J → Bool
  | 0, _, _ => false
  | n+1, s, data =>
  match s with
  | .tt         => true
  | .ff         => false
  | .ty t       => checkType t data
  | .max m      => satisfiesMax m data
  | .min m      => satisfiesMin m data
  | .mul k      => satisfiesMul k data
  | .null_      => match data with | .null => true | _ => false
  | .req ks     =>
      match data with
      | .obj kvs => ks.all (fun k => kvs.any (fun (k2, _) => k == k2))
      | _        => false
  | .props ps   =>
      match data with
      | .obj kvs =>
          ps.all (fun (k, schema) =>
            match kvs.find? (fun (k2, _) => k == k2) with
            | some (_, v) => jv n schema v
            | none        => true)
      | _ => true
  | .allOf ss   => ss.all (fun s2 => jv n s2 data)
  | .anyOf ss   => ss.any (fun s2 => jv n s2 data)
  | .oneOf ss   =>
      let count := ss.foldl (fun acc s2 => if jv n s2 data then acc + 1 else acc) 0
      count == 1

-- § Tests: allOf — {allOf: [{properties:{bar:integer},required:[bar]}, {properties:{foo:string},required:[foo]}]}

private def allOf1 : S := S.allOf [
  S.allOf [S.props [("bar", S.ty "integer")], S.req ["bar"]],
  S.allOf [S.props [("foo", S.ty "string")],  S.req ["foo"]]
]

/-- allOf — both present and valid -/
theorem allOf_basic_valid :
    jv 10 allOf1 (J.obj [("foo", J.str "baz"), ("bar", J.int 2)]) = true := by decide

/-- mismatch second — bar missing -/
theorem allOf_basic_mismatchSecond :
    jv 10 allOf1 (J.obj [("foo", J.str "baz")]) = false := by decide

/-- mismatch first — foo missing -/
theorem allOf_basic_mismatchFirst :
    jv 10 allOf1 (J.obj [("bar", J.int 2)]) = false := by decide

/-- wrong type — bar is string not integer -/
theorem allOf_basic_wrongType :
    jv 10 allOf1 (J.obj [("foo", J.str "baz"), ("bar", J.str "quux")]) = false := by decide

-- § Tests: allOf with base schema

private def allOfBase : S := S.allOf [
  S.props [("bar", S.ty "integer")],
  S.req ["bar"],
  S.props [("foo", S.ty "string")],
  S.req ["foo"],
  S.props [("baz", S.null_)],
  S.req ["baz"]
]

/-- valid — all three properties present and correct type -/
theorem allOf_base_valid :
    jv 10 allOfBase (J.obj [("foo", J.str "quux"), ("bar", J.int 2), ("baz", J.null)]) = true := by decide

/-- mismatch base schema — bar missing -/
theorem allOf_base_mismatchBase :
    jv 10 allOfBase (J.obj [("foo", J.str "quux"), ("baz", J.null)]) = false := by decide

/-- mismatch first allOf — foo missing -/
theorem allOf_base_mismatchFirst :
    jv 10 allOfBase (J.obj [("bar", J.int 2), ("baz", J.null)]) = false := by decide

/-- mismatch second allOf — baz missing -/
theorem allOf_base_mismatchSecond :
    jv 10 allOfBase (J.obj [("foo", J.str "quux"), ("bar", J.int 2)]) = false := by decide

/-- mismatch both allOf — only bar present -/
theorem allOf_base_mismatchBoth :
    jv 10 allOfBase (J.obj [("bar", J.int 2)]) = false := by decide

-- § Tests: allOf simple types — {allOf: [{maximum: 30}, {minimum: 20}]}

private def allOfSimple : S := S.allOf [S.max 30, S.min 20]

/-- valid — 25 is in [20, 30] -/
theorem allOf_simple_valid :
    jv 10 allOfSimple (J.int 25) = true := by decide

/-- mismatch one — 35 > 30 -/
theorem allOf_simple_mismatchOne :
    jv 10 allOfSimple (J.int 35) = false := by decide

-- § Tests: allOf with boolean schemas, all true

private def allOfAllTrue : S := S.allOf [S.tt, S.tt]

/-- any value is valid -/
theorem allOf_boolAllTrue_valid :
    jv 10 allOfAllTrue (J.str "foo") = true := by decide

-- § Tests: allOf with boolean schemas, some false

private def allOfSomeFalse : S := S.allOf [S.tt, S.ff]

/-- any value is invalid -/
theorem allOf_boolSomeFalse_invalid :
    jv 10 allOfSomeFalse (J.str "foo") = false := by decide

-- § Tests: allOf with boolean schemas, all false

private def allOfAllFalse : S := S.allOf [S.ff, S.ff]

/-- any value is invalid -/
theorem allOf_boolAllFalse_invalid :
    jv 10 allOfAllFalse (J.str "foo") = false := by decide

-- § Tests: allOf with one empty schema  — {allOf: [{}]}
-- Empty schema: in draft 2020-12 {} is equivalent to true

private def allOfOneEmpty : S := S.allOf [S.tt]

/-- any data is valid -/
theorem allOf_oneEmpty_valid :
    jv 10 allOfOneEmpty (J.int 1) = true := by decide

-- § Tests: allOf with two empty schemas

private def allOfTwoEmpty : S := S.allOf [S.tt, S.tt]

/-- any data is valid -/
theorem allOf_twoEmpty_valid :
    jv 10 allOfTwoEmpty (J.int 1) = true := by decide

-- § Tests: allOf with the first empty schema  {allOf: [{}, {type: number}]}

private def allOfFirstEmpty : S := S.allOf [S.tt, S.ty "number"]

/-- number is valid -/
theorem allOf_firstEmpty_number_valid :
    jv 10 allOfFirstEmpty (J.int 1) = true := by decide

/-- string is invalid -/
theorem allOf_firstEmpty_string_invalid :
    jv 10 allOfFirstEmpty (J.str "foo") = false := by decide

-- § Tests: allOf with the last empty schema  {allOf: [{type: number}, {}]}

private def allOfLastEmpty : S := S.allOf [S.ty "number", S.tt]

/-- number is valid -/
theorem allOf_lastEmpty_number_valid :
    jv 10 allOfLastEmpty (J.int 1) = true := by decide

/-- string is invalid -/
theorem allOf_lastEmpty_string_invalid :
    jv 10 allOfLastEmpty (J.str "foo") = false := by decide

-- § Tests: nested allOf  {allOf: [{allOf: [{type: null}]}]}

private def allOfNested : S := S.allOf [S.allOf [S.ty "null"]]

/-- null is valid -/
theorem allOf_nested_null_valid :
    jv 10 allOfNested J.null = true := by decide

/-- anything non-null is invalid -/
theorem allOf_nested_nonNull_invalid :
    jv 10 allOfNested (J.int 123) = false := by decide

-- § Tests: allOf combined with anyOf, oneOf
-- {allOf: [{multipleOf: 2}], anyOf: [{multipleOf: 3}], oneOf: [{multipleOf: 5}]}
-- Combined schema: all three must hold

private def allOfCombined : S := S.allOf [S.mul 2, S.anyOf [S.mul 3], S.oneOf [S.mul 5]]

/-- allOf: false, anyOf: false, oneOf: false — data 1 -/
theorem allOf_combined_1_invalid :
    jv 10 allOfCombined (J.int 1) = false := by decide

/-- allOf: false, anyOf: false, oneOf: true — data 5 -/
theorem allOf_combined_5_invalid :
    jv 10 allOfCombined (J.int 5) = false := by decide

/-- allOf: false, anyOf: true, oneOf: false — data 3 -/
theorem allOf_combined_3_invalid :
    jv 10 allOfCombined (J.int 3) = false := by decide

/-- allOf: false, anyOf: true, oneOf: true — data 15 -/
theorem allOf_combined_15_invalid :
    jv 10 allOfCombined (J.int 15) = false := by decide

/-- allOf: true, anyOf: false, oneOf: false — data 2 -/
theorem allOf_combined_2_invalid :
    jv 10 allOfCombined (J.int 2) = false := by decide

/-- allOf: true, anyOf: false, oneOf: true — data 10 -/
theorem allOf_combined_10_invalid :
    jv 10 allOfCombined (J.int 10) = false := by decide

/-- allOf: true, anyOf: true, oneOf: false — data 6 -/
theorem allOf_combined_6_invalid :
    jv 10 allOfCombined (J.int 6) = false := by decide

/-- allOf: true, anyOf: true, oneOf: true — data 30 -/
theorem allOf_combined_30_valid :
    jv 10 allOfCombined (J.int 30) = true := by decide
