/-!
# MODULE: json_schema_prefix_items
SOURCES: internal/jsonschema/testdata/draft2020-12/prefixItems.json
Theorems for JSON Schema 2020-12 `prefixItems` keyword.

## Source semantics
- `prefixItems [s0, s1, …]` applies schema si to array element i (0-based).
- Elements beyond the last prefixItem schema are unconstrained (unless `items` restricts them).
- Non-arrays are ignored.
- Boolean schemas: `true` accepts any element value; `false` rejects all.
- JS pseudo-arrays (plain objects) are not arrays, so prefixItems ignores them.

## Form template identifiers
- `validatePrefixItems schemas d` → positional schema validation
- `typeCheck t d` → type validation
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

/-- `prefixItems`: apply positional schemas to array elements -/
def validatePrefixItems (schemas : List (Json → Bool)) : Json → Bool
  | .arr xs => (schemas.zip xs).all (fun (s, v) => s v)
  | _       => true

/-- `items` after n prefix schemas -/
def validateItemsAfter (n : Nat) (schema : Json → Bool) : Json → Bool
  | .arr xs => (xs.drop n).all schema
  | _       => true

-- ============================================================
-- § 1  a schema given for prefixItems  [{type:integer}, {type:string}]
-- ============================================================

/-- [1,"foo"]: integer at 0, string at 1 → valid -/
theorem prefixItems_correct_types :
    validatePrefixItems [typeCheck "integer", typeCheck "string"]
      (.arr [.num 1 0, .str "foo"]) = true := by decide

/-- ["foo",1]: string at 0 is not integer → invalid -/
theorem prefixItems_wrong_types :
    validatePrefixItems [typeCheck "integer", typeCheck "string"]
      (.arr [.str "foo", .num 1 0]) = false := by decide

/-- [1]: only one element, only first schema applies → valid -/
theorem prefixItems_incomplete :
    validatePrefixItems [typeCheck "integer", typeCheck "string"]
      (.arr [.num 1 0]) = true := by decide

/-- [1,"foo",true]: extra element beyond schemas is unconstrained → valid -/
theorem prefixItems_extra_allowed :
    validatePrefixItems [typeCheck "integer", typeCheck "string"]
      (.arr [.num 1 0, .str "foo", .bool true]) = true := by decide

/-- []: empty array → vacuously valid -/
theorem prefixItems_empty :
    validatePrefixItems [typeCheck "integer", typeCheck "string"]
      (.arr []) = true := by decide

/-- {"0":"invalid","1":"valid","length":2}: object (pseudo-array) ignored -/
theorem prefixItems_ignores_object :
    validatePrefixItems [typeCheck "integer", typeCheck "string"]
      (.obj [("0", .str "invalid"), ("1", .str "valid"), ("length", .num 2 0)]) = true := by decide

-- ============================================================
-- § 2  prefixItems with boolean schemas  [true, false]
-- ============================================================

/-- [1]: only first element → first schema (true) applies → valid -/
theorem prefixItems_bool_one :
    validatePrefixItems [fun _ => true, fun _ => false]
      (.arr [.num 1 0]) = true := by decide

/-- [1,"foo"]: second element → second schema (false) rejects → invalid -/
theorem prefixItems_bool_two :
    validatePrefixItems [fun _ => true, fun _ => false]
      (.arr [.num 1 0, .str "foo"]) = false := by decide

/-- []: no elements → vacuously valid -/
theorem prefixItems_bool_empty :
    validatePrefixItems [fun _ => true, fun _ => false]
      (.arr []) = true := by decide

-- ============================================================
-- § 3  additional items allowed by default
--   prefixItems:[{type:integer}]  (no items restriction)
-- ============================================================

/-- [1,"foo",false]: only first element validated (integer ok); rest unconstrained → valid -/
theorem prefixItems_additional_allowed :
    validatePrefixItems [typeCheck "integer"]
      (.arr [.num 1 0, .str "foo", .bool false]) = true := by decide

-- ============================================================
-- § 4  prefixItems with null instance elements
-- ============================================================

/-- [null]: null at index 0 satisfies {type:null} -/
theorem prefixItems_null_element :
    validatePrefixItems [typeCheck "null"] (.arr [.null]) = true := by decide
