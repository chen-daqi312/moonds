/-!
# MODULE: json_schema_one_of
SOURCES: internal/jsonschema/testdata/draft2020-12/oneOf.json
Theorems for JSON Schema 2020-12 `oneOf` keyword.

## Source semantics
- `oneOf [s1,…,sn]` is valid iff exactly one `si` validates the data.
- With a base schema: the base schema AND exactly one branch must validate.
- Boolean schemas: `true` accepts everything; `false` rejects everything.
- Nested `oneOf` obeys the same counting rule at each level.

## Form template identifiers
- `countValid schemas d` → number of schemas in the list that validate d
- `validateOneOf schemas d` → countValid = 1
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

/-- minimum: d ≥ floor -/
def validateMinimum (floorN : Int) (floorD : Nat) : Json → Bool
  | .num n e =>
      if e ≤ floorD then n * (10:Int)^(floorD-e) >= floorN
      else               n >= floorN * (10:Int)^(e-floorD)
  | _ => true

/-- minLength: string length ≥ n -/
def validateMinLength (n : Nat) : Json → Bool
  | .str s => n ≤ s.toList.length
  | _      => true

/-- maxLength: string length ≤ n -/
def validateMaxLength (n : Nat) : Json → Bool
  | .str s => s.toList.length ≤ n
  | _      => true

/-- required -/
def validateRequired (keys : List String) : Json → Bool
  | .obj pairs => keys.all (fun k => pairs.any (fun (k', _) => k' == k))
  | _          => true

/-- Count how many schemas in the list validate d -/
def countValid (schemas : List (Json → Bool)) (d : Json) : Nat :=
  (schemas.filter (· d)).length

/-- `oneOf` -/
def validateOneOf (schemas : List (Json → Bool)) (d : Json) : Bool :=
  countValid schemas d == 1

-- ============================================================
-- § 1  oneOf [{type:integer}, {minimum:2}]
-- ============================================================

/-- 1: integer (first) but not ≥ 2 (second fails) → exactly 1 passes -/
theorem oneOf_first_valid :
    validateOneOf [typeCheck "integer", validateMinimum 2 0] (.num 1 0) = true := by decide

/-- 2.5: not integer (first fails), ≥ 2 (second passes) → exactly 1 -/
theorem oneOf_second_valid :
    validateOneOf [typeCheck "integer", validateMinimum 2 0] (.num 25 1) = true := by decide

/-- 3: integer AND ≥ 2 → both pass → invalid (not exactly 1) -/
theorem oneOf_both_valid_invalid :
    validateOneOf [typeCheck "integer", validateMinimum 2 0] (.num 3 0) = false := by decide

/-- 1.5: not integer, not ≥ 2 → neither passes → invalid -/
theorem oneOf_neither_valid :
    validateOneOf [typeCheck "integer", validateMinimum 2 0] (.num 15 1) = false := by decide

-- ============================================================
-- § 2  oneOf with base schema  {type:"string", oneOf:[{minLength:2},{maxLength:4}]}
-- ============================================================

def oneOfStr (d : Json) : Bool :=
  typeCheck "string" d &&
  validateOneOf [validateMinLength 2, validateMaxLength 4] d

/-- 3 (integer): base schema fails → invalid -/
theorem oneOf_base_mismatch :
    oneOfStr (.num 3 0) = false := by decide

/-- "foobar" (6 chars): minLength≥2 passes, maxLength≤4 fails → exactly 1 → valid -/
theorem oneOf_base_one_branch :
    oneOfStr (.str "foobar") = true := by decide

/-- "foo" (3 chars): both branches pass → invalid -/
theorem oneOf_base_both_pass :
    oneOfStr (.str "foo") = false := by decide

-- ============================================================
-- § 3  oneOf with boolean schemas, all true
-- ============================================================

/-- any value: all 3 true schemas pass → 3 ≠ 1 → invalid -/
theorem oneOf_all_true :
    validateOneOf [fun _ => true, fun _ => true, fun _ => true] (.str "foo") = false := by decide

-- ============================================================
-- § 4  oneOf with boolean schemas, one true
-- ============================================================

/-- any value: exactly 1 true schema passes → valid -/
theorem oneOf_one_true :
    validateOneOf [fun _ => true, fun _ => false, fun _ => false] (.str "foo") = true := by decide

-- ============================================================
-- § 5  oneOf with boolean schemas, more than one true
-- ============================================================

/-- any value: 2 true schemas pass → invalid -/
theorem oneOf_two_true :
    validateOneOf [fun _ => true, fun _ => true, fun _ => false] (.str "foo") = false := by decide

-- ============================================================
-- § 6  oneOf with boolean schemas, all false
-- ============================================================

/-- any value: 0 schemas pass → invalid -/
theorem oneOf_all_false :
    validateOneOf [fun _ => false, fun _ => false, fun _ => false] (.str "foo") = false := by decide

-- ============================================================
-- § 7  oneOf complex types
-- ============================================================

def hasBar (d : Json) : Bool :=
  typeCheck "object" d ||  -- any object satisfies…
  validateRequired ["bar"] d && match d with
    | .obj pairs => pairs.any (fun (k, v) => k == "bar" && typeCheck "integer" v)
    | _ => false

-- Simplified: branch 1 = {properties:{bar:{type:integer}}, required:[bar]}
def branch1 (d : Json) : Bool :=
  validateRequired ["bar"] d &&
  match d with
  | .obj pairs =>
      pairs.all fun (k, v) => if k == "bar" then typeCheck "integer" v else true
  | _ => false

-- Branch 2 = {properties:{foo:{type:string}}, required:[foo]}
def branch2 (d : Json) : Bool :=
  validateRequired ["foo"] d &&
  match d with
  | .obj pairs =>
      pairs.all fun (k, v) => if k == "foo" then typeCheck "string" v else true
  | _ => false

/-- {"bar":2}: first branch valid, second fails (no foo) → exactly 1 -/
theorem oneOf_complex_first :
    validateOneOf [branch1, branch2] (.obj [("bar", .num 2 0)]) = true := by decide

/-- {"foo":"baz"}: second branch valid, first fails (no bar) → exactly 1 -/
theorem oneOf_complex_second :
    validateOneOf [branch1, branch2] (.obj [("foo", .str "baz")]) = true := by decide

/-- {"foo":"baz","bar":2}: both branches valid → invalid -/
theorem oneOf_complex_both :
    validateOneOf [branch1, branch2]
      (.obj [("foo", .str "baz"), ("bar", .num 2 0)]) = false := by decide

/-- {"foo":2,"bar":"quux"}: bar not integer (branch1 fails), foo not string (branch2 fails) -/
theorem oneOf_complex_neither :
    validateOneOf [branch1, branch2]
      (.obj [("foo", .num 2 0), ("bar", .str "quux")]) = false := by decide

-- ============================================================
-- § 8  oneOf with empty schema  [{type:number}, {}]
-- ============================================================

/-- "foo": not a number (first fails), {} always passes (second) → exactly 1 -/
theorem oneOf_empty_schema_one :
    validateOneOf [typeCheck "number", fun _ => true] (.str "foo") = true := by decide

/-- 123: number (first passes) AND {} (second passes) → both → invalid -/
theorem oneOf_empty_schema_both :
    validateOneOf [typeCheck "number", fun _ => true] (.num 123 0) = false := by decide

-- ============================================================
-- § 9  oneOf with required  {type:object, oneOf:[{required:[foo,bar]},{required:[foo,baz]}]}
-- ============================================================

def oneOfRequired (d : Json) : Bool :=
  typeCheck "object" d &&
  validateOneOf
    [validateRequired ["foo", "bar"], validateRequired ["foo", "baz"]]
    d

/-- {"bar":2}: missing foo → neither branch → invalid -/
theorem oneOf_required_neither :
    oneOfRequired (.obj [("bar", .num 2 0)]) = false := by decide

/-- {"foo":1,"bar":2}: first branch valid, second fails (no baz) → exactly 1 -/
theorem oneOf_required_first :
    oneOfRequired (.obj [("foo", .num 1 0), ("bar", .num 2 0)]) = true := by decide

/-- {"foo":1,"baz":3}: second branch valid, first fails (no bar) → exactly 1 -/
theorem oneOf_required_second :
    oneOfRequired (.obj [("foo", .num 1 0), ("baz", .num 3 0)]) = true := by decide

/-- {"foo":1,"bar":2,"baz":3}: both branches valid → invalid -/
theorem oneOf_required_both :
    oneOfRequired (.obj [("foo", .num 1 0), ("bar", .num 2 0), ("baz", .num 3 0)]) = false :=
  by decide

-- ============================================================
-- § 10  oneOf with missing optional property
-- ============================================================

def oneOfOpt (d : Json) : Bool :=
  validateOneOf
    [ (fun j => validateRequired ["bar"] j)
    , (fun j => validateRequired ["foo"] j)
    ] d

/-- {"bar":8}: first valid, second fails (no foo) → exactly 1 -/
theorem oneOf_opt_first :
    oneOfOpt (.obj [("bar", .num 8 0)]) = true := by decide

/-- {"foo":"foo"}: second valid, first fails (no bar) → exactly 1 -/
theorem oneOf_opt_second :
    oneOfOpt (.obj [("foo", .str "foo")]) = true := by decide

/-- {"foo":"foo","bar":8}: both valid → invalid -/
theorem oneOf_opt_both :
    oneOfOpt (.obj [("foo", .str "foo"), ("bar", .num 8 0)]) = false := by decide

/-- {"baz":"quux"}: neither valid → invalid -/
theorem oneOf_opt_neither :
    oneOfOpt (.obj [("baz", .str "quux")]) = false := by decide

-- ============================================================
-- § 11  nested oneOf  {oneOf: [{oneOf: [{type:null}]}]}
-- ============================================================

def nestedOneOf (d : Json) : Bool :=
  validateOneOf
    [fun j => validateOneOf [typeCheck "null"] j]
    d

/-- null: inner oneOf passes (1 schema: null type), outer oneOf has 1 pass → valid -/
theorem oneOf_nested_null_valid :
    nestedOneOf .null = true := by decide

/-- 123: inner oneOf fails (not null), outer oneOf has 0 pass → invalid -/
theorem oneOf_nested_nonnull_invalid :
    nestedOneOf (.num 123 0) = false := by decide
