/-!
# MODULE: contains_keyword
SOURCES: internal/jsonschema/testdata/draft2020-12/contains.json
JSON Schema `contains` keyword: an array instance is valid iff at least one of
its elements satisfies the sub-schema. Non-array instances always pass.

## Source semantics
- contains: S → arr valid iff ∃ elem ∈ arr, S(elem) holds  (§ 10.3.1.3)
- Empty arrays always fail (no element to satisfy the sub-schema)
- Non-array values always pass (keyword does not apply)
- contains: false → no array can be valid (false schema matches nothing)
- items + contains: BOTH keywords must be satisfied independently
- contains: {if: false, else: true} ≡ contains: true (else branch always taken)

## Form template identifiers
containsValid  → Validator.Contains
jv             → recursive schema validator (fuel-based)
S              → schema expression type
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


-- § Schema type (subset needed for these tests)

inductive S : Type where
  | tt   : S                   -- true schema
  | ff   : S                   -- false schema
  | ty   : String → S          -- type check
  | co   : J → S               -- const
  | min  : Int → S             -- minimum
  | mul  : Int → S             -- multipleOf
  | co_  : S → S               -- contains
  | it   : S → S               -- items
  | ite  : S → S → S → S      -- if/then/else
  | and_ : S → S → S           -- both schemas


-- § Helper functions

def jIsNull  : J → Bool | .null    => true | _ => false
def jIsInt_  : J → Bool | .int _   => true | _ => false

def intLE_ (a b : Int) : Bool :=
  match a - b with
  | .ofNat (.succ _) => false
  | _ => true

def satisfiesMin (m : Int) : J → Bool
  | .int n    => intLE_ m n
  | .frac n d => intLE_ (m * Int.ofNat d) n
  | _         => false

def satisfiesMul (k : Int) : J → Bool
  | .int n => n % k == 0
  | _      => false

def checkType_ : String → J → Bool
  | "null",    .null    => true
  | "boolean", .bool _  => true
  | "integer", .int _   => true
  | "number",  .int _   => true
  | "number",  .frac _ _ => true
  | "string",  .str _   => true
  | "array",   .arr _   => true
  | "object",  .obj _   => true
  | _,         _        => false

-- Fuel-based semantic equality (for const sub-schema)
def jEqAux_ : Nat → J → J → Bool
  | 0,   _,       _       => false
  | _+1, .null,   .null   => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .int  a, .int  b => a == b
  | _+1, .str  a, .str  b => a == b
  | n+1, .arr  as, .arr  bs =>
      as.length == bs.length && (as.zip bs).all (fun (a, b) => jEqAux_ n a b)
  | _,   _,       _       => false

def jEq_ (a b : J) : Bool := jEqAux_ 20 a b

-- § Fuel-based schema validator

def jv : Nat → S → J → Bool
  | 0, _, _ => false
  | n+1, s, data =>
  match s with
  | .tt         => true
  | .ff         => false
  | .ty t       => checkType_ t data
  | .co c       => jEq_ c data
  | .min m      => satisfiesMin m data
  | .mul k      => satisfiesMul k data
  | .co_ cs     =>
      match data with
      | .arr items => items.any (fun x => jv n cs x)
      | _          => true
  | .it is      =>
      match data with
      | .arr items => items.all (fun x => jv n is x)
      | _          => true
  | .ite i t e  => if jv n i data then jv n t data else jv n e data
  | .and_ s1 s2 => jv n s1 data && jv n s2 data

-- § Tests: contains keyword validation  {contains: {minimum: 5}}

private def schMin5 : S := S.co_ (S.min 5)

/-- array with item matching schema (5) is valid -/
theorem contains_min5_item5_valid :
    jv 10 schMin5 (J.arr [J.int 3, J.int 4, J.int 5]) = true := by decide

/-- array with item matching schema (6) is valid -/
theorem contains_min5_item6_valid :
    jv 10 schMin5 (J.arr [J.int 3, J.int 4, J.int 6]) = true := by decide

/-- array with two items matching schema (5, 6) is valid -/
theorem contains_min5_twoItems_valid :
    jv 10 schMin5 (J.arr [J.int 3, J.int 4, J.int 5, J.int 6]) = true := by decide

/-- array without items matching schema is invalid -/
theorem contains_min5_noMatch_invalid :
    jv 10 schMin5 (J.arr [J.int 2, J.int 3, J.int 4]) = false := by decide

/-- empty array is invalid -/
theorem contains_min5_emptyArr_invalid :
    jv 10 schMin5 (J.arr []) = false := by decide

/-- not array is valid -/
theorem contains_min5_notArray_valid :
    jv 10 schMin5 (J.obj []) = true := by decide

-- § Tests: contains keyword with const keyword  {contains: {const: 5}}

private def schConst5 : S := S.co_ (S.co (J.int 5))

/-- array with item 5 is valid -/
theorem contains_const5_item5_valid :
    jv 10 schConst5 (J.arr [J.int 3, J.int 4, J.int 5]) = true := by decide

/-- array with two items 5 is valid -/
theorem contains_const5_twoItem5_valid :
    jv 10 schConst5 (J.arr [J.int 3, J.int 4, J.int 5, J.int 5]) = true := by decide

/-- array without item 5 is invalid -/
theorem contains_const5_noItem5_invalid :
    jv 10 schConst5 (J.arr [J.int 1, J.int 2, J.int 3, J.int 4]) = false := by decide

-- § Tests: contains keyword with boolean schema true  {contains: true}

private def schContainsTrue : S := S.co_ S.tt

/-- any non-empty array is valid -/
theorem contains_true_nonEmpty_valid :
    jv 10 schContainsTrue (J.arr [J.str "foo"]) = true := by decide

/-- empty array is invalid -/
theorem contains_true_empty_invalid :
    jv 10 schContainsTrue (J.arr []) = false := by decide

-- § Tests: contains keyword with boolean schema false  {contains: false}

private def schContainsFalse : S := S.co_ S.ff

/-- any non-empty array is invalid -/
theorem contains_false_nonEmpty_invalid :
    jv 10 schContainsFalse (J.arr [J.str "foo"]) = false := by decide

/-- empty array is invalid -/
theorem contains_false_empty_invalid :
    jv 10 schContainsFalse (J.arr []) = false := by decide

/-- non-arrays are valid -/
theorem contains_false_nonArray_valid :
    jv 10 schContainsFalse (J.str "contains does not apply to strings") = true := by decide

-- § Tests: items + contains  {items: {multipleOf: 2}, contains: {multipleOf: 3}}

private def schItemsContains : S := S.and_ (S.it (S.mul 2)) (S.co_ (S.mul 3))

/-- matches items, does not match contains -/
theorem contains_itemsContains_onlyItems_invalid :
    jv 10 schItemsContains (J.arr [J.int 2, J.int 4, J.int 8]) = false := by decide

/-- does not match items, matches contains -/
theorem contains_itemsContains_onlyContains_invalid :
    jv 10 schItemsContains (J.arr [J.int 3, J.int 6, J.int 9]) = false := by decide

/-- matches both items and contains -/
theorem contains_itemsContains_both_valid :
    jv 10 schItemsContains (J.arr [J.int 6, J.int 12]) = true := by decide

/-- matches neither items nor contains -/
theorem contains_itemsContains_neither_invalid :
    jv 10 schItemsContains (J.arr [J.int 1, J.int 5]) = false := by decide

-- § Tests: contains with false if subschema  {contains: {if: false, else: true}}
-- if: false never passes, so else: true always applies → equivalent to contains: true

private def schContainsFalseIf : S := S.co_ (S.ite S.ff S.tt S.tt)

/-- any non-empty array is valid -/
theorem contains_falseIf_nonEmpty_valid :
    jv 10 schContainsFalseIf (J.arr [J.str "foo"]) = true := by decide

/-- empty array is invalid -/
theorem contains_falseIf_empty_invalid :
    jv 10 schContainsFalseIf (J.arr []) = false := by decide

-- § Tests: contains with null instance elements  {contains: {type: "null"}}

private def schContainsNull : S := S.co_ (S.ty "null")

/-- allows null items -/
theorem contains_nullItems_valid :
    jv 10 schContainsNull (J.arr [J.null]) = true := by decide
