/-!
# MODULE: any_of_keyword
SOURCES: internal/jsonschema/testdata/draft2020-12/anyOf.json
JSON Schema `anyOf` keyword: an instance is valid iff it satisfies at least one
sub-schema. Base schema constraints are independent and must also hold (conjunction).

## Source semantics
- anyOf [S₁, …, Sₙ] valid iff ∃ i, Sᵢ(data)             (§ 10.2.1.2)
- Base schema: must hold independently of anyOf; modelled as allOf[baseSch, anyOf[…]]
- anyOf [true, …] always passes (true schema matches everything)
- anyOf [false, false] always fails (no branch can pass)
- Nested anyOf: outer anyOf satisfied iff inner anyOf is satisfied
- Complex-type branches: each branch is {properties:…, required:…} = allOf[props, req]
- Fractional numbers: J.frac n d represents n/d (d ≥ 2)

## Form template identifiers
S.anyOf  → SchemaExpr.AnyOf
S.allOf  → SchemaExpr.AllOf  (needed for base-schema conjunction and complex branches)
S.ty     → SchemaExpr.Type
S.min    → SchemaExpr.Minimum (≥)
S.maxLen → SchemaExpr.MaxLength
S.minLen → SchemaExpr.MinLength
S.tt     → SchemaExpr.True
S.ff     → SchemaExpr.False
J.frac   → JsonVal.Frac  (2.5 → frac 5 2, 1.5 → frac 3 2)
-/

-- § Core JSON value type

inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J   -- n/d, d ≥ 2
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J


-- § Schema type

inductive S : Type where
  | tt     : S
  | ff     : S
  | ty     : String → S
  | min    : Int → S
  | max    : Int → S
  | maxLen : Nat → S
  | minLen : Nat → S
  | req    : List String → S
  | props  : List (String × S) → S
  | anyOf  : List S → S
  | allOf  : List S → S   -- needed for base-schema conjunction and complex branch semantics


-- § Helpers

def intLE (a b : Int) : Bool :=
  match a - b with | .ofNat (.succ _) => false | _ => true

def checkType : String → J → Bool
  | "null",    .null      => true
  | "boolean", .bool _    => true
  | "integer", .int _     => true
  | "number",  .int _     => true
  | "number",  .frac _ _  => true
  | "string",  .str _     => true
  | "array",   .arr _     => true
  | "object",  .obj _     => true
  | _,         _          => false

def satisfiesMin (m : Int) : J → Bool
  | .int n    => intLE m n
  | .frac n d => intLE (m * Int.ofNat d) n
  | _         => false

def satisfiesMax (m : Int) : J → Bool
  | .int n    => intLE n m
  | .frac n d => intLE n (m * Int.ofNat d)
  | _         => false

def satisfiesMaxLen (n : Nat) : J → Bool
  | .str s => Nat.ble s.length n
  | _      => false

def satisfiesMinLen (n : Nat) : J → Bool
  | .str s => Nat.ble n s.length
  | _      => false

-- § Fuel-based validator

def jv : Nat → S → J → Bool
  | 0, _, _ => false
  | n+1, s, data =>
  match s with
  | .tt         => true
  | .ff         => false
  | .ty t       => checkType t data
  | .min m      => satisfiesMin m data
  | .max m      => satisfiesMax m data
  | .maxLen l   => satisfiesMaxLen l data
  | .minLen l   => satisfiesMinLen l data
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
  | .anyOf ss   => ss.any (fun s2 => jv n s2 data)
  | .allOf ss   => ss.all (fun s2 => jv n s2 data)

-- § Tests: anyOf — {anyOf: [{type: integer}, {minimum: 2}]}

private def anyOf1 : S := S.anyOf [S.ty "integer", S.min 2]

/-- first anyOf valid — 1 is an integer -/
theorem anyOf_basic_firstValid :
    jv 10 anyOf1 (J.int 1) = true := by decide

/-- second anyOf valid — 2.5 ≥ 2 (not integer) -/
theorem anyOf_basic_secondValid :
    jv 10 anyOf1 (J.frac 5 2) = true := by decide

/-- both anyOf valid — 3 is integer and ≥ 2 -/
theorem anyOf_basic_bothValid :
    jv 10 anyOf1 (J.int 3) = true := by decide

/-- neither anyOf valid — 1.5 is not integer and 1.5 < 2 -/
theorem anyOf_basic_neitherInvalid :
    jv 10 anyOf1 (J.frac 3 2) = false := by decide

-- § Tests: anyOf with base schema
-- {type: string, anyOf: [{maxLength: 2}, {minLength: 4}]}
-- Base schema `type: string` and the anyOf are BOTH required (conjunction).
-- Modelled as allOf[type:string, anyOf[maxLen 2, minLen 4]].

private def anyOf2 : S := S.allOf [S.ty "string", S.anyOf [S.maxLen 2, S.minLen 4]]

/-- mismatch base schema — 3 is not a string -/
theorem anyOf_base_mismatchBase :
    jv 10 anyOf2 (J.int 3) = false := by decide

/-- one anyOf valid — "foobar" is a string with length 6 ≥ 4 -/
theorem anyOf_base_oneValid :
    jv 10 anyOf2 (J.str "foobar") = true := by decide

/-- both anyOf invalid — "foo" is a string but length 3 satisfies neither ≤ 2 nor ≥ 4 -/
theorem anyOf_base_bothInvalid :
    jv 10 anyOf2 (J.str "foo") = false := by decide

-- § Tests: anyOf with boolean schemas, all true

private def anyOfAllTrue : S := S.anyOf [S.tt, S.tt]

/-- any value is valid -/
theorem anyOf_boolAllTrue_valid :
    jv 10 anyOfAllTrue (J.str "foo") = true := by decide

-- § Tests: anyOf with boolean schemas, some true

private def anyOfSomeTrue : S := S.anyOf [S.tt, S.ff]

/-- any value is valid (at least one schema is true) -/
theorem anyOf_boolSomeTrue_valid :
    jv 10 anyOfSomeTrue (J.str "foo") = true := by decide

-- § Tests: anyOf with boolean schemas, all false

private def anyOfAllFalse : S := S.anyOf [S.ff, S.ff]

/-- any value is invalid (no branch passes) -/
theorem anyOf_boolAllFalse_invalid :
    jv 10 anyOfAllFalse (J.str "foo") = false := by decide

-- § Tests: anyOf complex types
-- {anyOf: [{properties:{bar:integer},required:[bar]}, {properties:{foo:string},required:[foo]}]}
-- Each branch is {properties:…, required:…} which means BOTH must hold → S.allOf[props, req].

private def anyOfComplex : S := S.anyOf [
  S.allOf [S.props [("bar", S.ty "integer")], S.req ["bar"]],
  S.allOf [S.props [("foo", S.ty "string")],  S.req ["foo"]]
]

/-- first anyOf valid (complex) — only bar present and integer -/
theorem anyOf_complex_firstValid :
    jv 10 anyOfComplex (J.obj [("bar", J.int 2)]) = true := by decide

/-- second anyOf valid (complex) — only foo present and string -/
theorem anyOf_complex_secondValid :
    jv 10 anyOfComplex (J.obj [("foo", J.str "baz")]) = true := by decide

/-- both anyOf valid (complex) — both present and correct types -/
theorem anyOf_complex_bothValid :
    jv 10 anyOfComplex (J.obj [("foo", J.str "baz"), ("bar", J.int 2)]) = true := by decide

/-- neither anyOf valid (complex) — foo is int (not string), bar is string (not int) -/
theorem anyOf_complex_neitherInvalid :
    jv 10 anyOfComplex (J.obj [("foo", J.int 2), ("bar", J.str "quux")]) = false := by decide

-- § Tests: anyOf with one empty schema  {anyOf: [{type: number}, {}]}

private def anyOfOneEmpty : S := S.anyOf [S.ty "number", S.tt]

/-- string is valid — empty schema (true) matches -/
theorem anyOf_oneEmpty_string_valid :
    jv 10 anyOfOneEmpty (J.str "foo") = true := by decide

/-- number is valid — both schemas match -/
theorem anyOf_oneEmpty_number_valid :
    jv 10 anyOfOneEmpty (J.int 123) = true := by decide

-- § Tests: nested anyOf  {anyOf: [{anyOf: [{type: null}]}]}

private def anyOfNested : S := S.anyOf [S.anyOf [S.ty "null"]]

/-- null is valid -/
theorem anyOf_nested_null_valid :
    jv 10 anyOfNested J.null = true := by decide

/-- anything non-null is invalid -/
theorem anyOf_nested_nonNull_invalid :
    jv 10 anyOfNested (J.int 123) = false := by decide
