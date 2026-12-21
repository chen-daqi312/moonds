/-!
# MODULE: json_schema_items
SOURCES: internal/jsonschema/testdata/draft2020-12/items.json
Theorems for JSON Schema 2020-12 `items` and `prefixItems` keywords.

## Source semantics
- `items` (2020-12): applies to all array elements *beyond* the prefixItems length.
  With no prefixItems, it applies to every element.
- `prefixItems`: validates positional schemas against the first N elements.
- `items: false` after N prefixItems means no extra elements are allowed.
- `items: true` / `items: false` as boolean schemas accept/reject everything.
- Non-arrays are ignored by both keywords.
- `items` does NOT look inside `allOf`/`anyOf` for prefixItems—it uses only the
  current schema's own `prefixItems`.

## Form template identifiers
- `validateItems schema d` → apply `schema` to every element of array d
- `validatePrefixItems schemas d` → positional validation of first min(|schemas|,|d|) items
- `validateItemsAfter n schema d` → apply `schema` to elements at index ≥ n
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

/-- `type` keyword — integer check: n/10^d is integer iff 10^d | n -/
def validateType (t : String) : Json → Bool
  | .null   => t == "null"
  | .bool _ => t == "boolean"
  | .num n d =>
      t == "number" ||
      (t == "integer" && n % (Int.ofNat (10 ^ d)) == 0)
  | .str _  => t == "string"
  | .arr _  => t == "array"
  | .obj _  => t == "object"

/-- `items` (no prefixItems context): every element must satisfy schema -/
def validateItems (schema : Json → Bool) : Json → Bool
  | .arr xs => xs.all schema
  | _       => true

/-- `prefixItems`: positional schemas applied to the first min(|schemas|,|xs|) elements -/
def validatePrefixItems (schemas : List (Json → Bool)) : Json → Bool
  | .arr xs => (schemas.zip xs).all (fun (s, v) => s v)
  | _       => true

/-- `items` after n prefixItems: apply schema to elements at index ≥ n -/
def validateItemsAfter (n : Nat) (schema : Json → Bool) : Json → Bool
  | .arr xs => (xs.drop n).all schema
  | _       => true

/-- maximum items count -/
def validateMaxItems (max : Nat) : Json → Bool
  | .arr xs => xs.length ≤ max
  | _       => true

/-- minimum items count -/
def validateMinItems (min : Nat) : Json → Bool
  | .arr xs => min ≤ xs.length
  | _       => true

/-- `required` keyword -/
def validateRequired (keys : List String) : Json → Bool
  | .obj pairs => keys.all (fun k => pairs.any (fun (k', _) => k' == k))
  | _          => true

-- ============================================================
-- § 1  a schema given for items  — {items: {type: "integer"}}
-- ============================================================

/-- [1,2,3]: all integers valid -/
theorem items_schema_all_int_valid :
    validateItems (validateType "integer") (.arr [.num 1 0, .num 2 0, .num 3 0]) = true := by decide

/-- [1,"x"]: string is not an integer -/
theorem items_schema_wrong_type :
    validateItems (validateType "integer") (.arr [.num 1 0, .str "x"]) = false := by decide

/-- {"foo":"bar"}: non-array ignored -/
theorem items_schema_ignores_object :
    validateItems (validateType "integer") (.obj [("foo", .str "bar")]) = true := by decide

/-- {"0":"invalid","length":1}: JS pseudo-array is an object, ignored -/
theorem items_schema_ignores_pseudoarray :
    validateItems (validateType "integer")
      (.obj [("0", .str "invalid"), ("length", .num 1 0)]) = true := by decide

-- ============================================================
-- § 2  items with boolean schema (true)
-- ============================================================

/-- any array is valid with items:true -/
theorem items_bool_true_array :
    validateItems (fun _ => true) (.arr [.num 1 0, .str "foo", .bool true]) = true := by decide

/-- empty array valid with items:true -/
theorem items_bool_true_empty :
    validateItems (fun _ => true) (.arr []) = true := by decide

-- ============================================================
-- § 3  items with boolean schema (false)
-- ============================================================

/-- non-empty array invalid with items:false -/
theorem items_bool_false_nonempty :
    validateItems (fun _ => false) (.arr [.num 1 0, .str "foo", .bool true]) = false := by decide

/-- empty array valid with items:false (vacuously) -/
theorem items_bool_false_empty :
    validateItems (fun _ => false) (.arr []) = true := by decide

-- ============================================================
-- § 4  items and subitems
--   Each top-level element must be an array of exactly 2 objects with "foo".
--   items:false at every level prevents extra elements.
-- ============================================================

/-- Combined validator: element must be array of ≤ 2 objects each with "foo" -/
def subItem (v : Json) : Bool :=
  validateType "object" v && validateRequired ["foo"] v

def item (v : Json) : Bool :=
  validateType "array" v &&
  validateItemsAfter 2 (fun _ => false) v &&
  validatePrefixItems [subItem, subItem] v

def topSchema (d : Json) : Bool :=
  validateType "array" d &&
  validateItemsAfter 3 (fun _ => false) d &&
  validatePrefixItems [item, item, item] d

/-- valid items: 3×2 matrix of {foo:null} objects -/
theorem items_subitems_valid :
    topSchema (.arr [
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]]
    ]) = true := by decide

/-- too many items at top level -/
theorem items_subitems_too_many_top :
    topSchema (.arr [
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]]
    ]) = false := by decide

/-- too many sub-items in first element -/
theorem items_subitems_too_many_sub :
    topSchema (.arr [
      .arr [.obj [("foo", .null)], .obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]]
    ]) = false := by decide

/-- wrong item type (object instead of array at index 0) -/
theorem items_subitems_wrong_item :
    topSchema (.arr [
      .obj [("foo", .null)],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]]
    ]) = false := by decide

/-- wrong sub-item (missing "foo" property) -/
theorem items_subitems_wrong_subitem :
    topSchema (.arr [
      .arr [.obj [], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]],
      .arr [.obj [("foo", .null)], .obj [("foo", .null)]]
    ]) = false := by decide

/-- fewer items is valid: 2×1 matrix -/
theorem items_subitems_fewer_valid :
    topSchema (.arr [
      .arr [.obj [("foo", .null)]],
      .arr [.obj [("foo", .null)]]
    ]) = true := by decide

-- ============================================================
-- § 5  nested items  (4 levels of arrays of arrays of arrays of numbers)
--   Schema: {type:array, items:{type:array, items:{type:array, items:{type:array, items:{type:number}}}}}
-- ============================================================

-- S4: innermost elements must be numbers
def validateNum : Json → Bool := validateType "number"

-- S3: arrays of numbers
def validateL4 (j : Json) : Bool :=
  validateType "array" j && validateItems validateNum j

-- S2: arrays of arrays of numbers
def validateL3 (j : Json) : Bool :=
  validateType "array" j && validateItems validateL4 j

-- S1: arrays of arrays of arrays of numbers
def validateL2 (j : Json) : Bool :=
  validateType "array" j && validateItems validateL3 j

-- S0: top-level array
def validateLevel1 : Json → Bool :=
  fun d => validateType "array" d && validateItems validateL2 d

/-- valid nested array -/
theorem items_nested_valid :
    validateLevel1 (.arr [
      .arr [.arr [.arr [.num 1 0]], .arr [.arr [.num 2 0], .arr [.num 3 0]]],
      .arr [.arr [.arr [.num 4 0], .arr [.num 5 0], .arr [.num 6 0]]]
    ]) = true := by decide

/-- nested array with invalid type at innermost -/
theorem items_nested_invalid_type :
    validateLevel1 (.arr [
      .arr [.arr [.arr [.str "1"]], .arr [.arr [.num 2 0], .arr [.num 3 0]]],
      .arr [.arr [.arr [.num 4 0], .arr [.num 5 0], .arr [.num 6 0]]]
    ]) = false := by decide

/-- not deep enough: missing one level -/
theorem items_nested_not_deep :
    validateLevel1 (.arr [
      .arr [.arr [.num 1 0], .arr [.num 2 0], .arr [.num 3 0]],
      .arr [.arr [.num 4 0], .arr [.num 5 0], .arr [.num 6 0]]
    ]) = false := by decide

-- ============================================================
-- § 6  prefixItems with no additional items allowed
--   prefixItems:[{},{},{}]  items:false
-- ============================================================

def threePrefix (d : Json) : Bool :=
  validatePrefixItems [fun _ => true, fun _ => true, fun _ => true] d &&
  validateItemsAfter 3 (fun _ => false) d

/-- empty array -/
theorem items_prefix_empty : threePrefix (.arr []) = true := by decide

/-- one item -/
theorem items_prefix_one : threePrefix (.arr [.num 1 0]) = true := by decide

/-- two items -/
theorem items_prefix_two : threePrefix (.arr [.num 1 0, .num 2 0]) = true := by decide

/-- exactly three items -/
theorem items_prefix_three : threePrefix (.arr [.num 1 0, .num 2 0, .num 3 0]) = true := by decide

/-- four items: fourth exceeds prefix, items:false rejects it -/
theorem items_prefix_four_invalid :
    threePrefix (.arr [.num 1 0, .num 2 0, .num 3 0, .num 4 0]) = false := by decide

-- ============================================================
-- § 7  items does not look in applicators (allOf)
--   allOf:[{prefixItems:[{minimum:3}]}]  items:{minimum:5}
--   The items keyword only sees the top-level schema's own prefixItems (none here).
-- ============================================================

-- Top-level schema has no prefixItems; items applies from index 0.
-- allOf's prefixItems is in a nested schema—it does NOT set the offset for the
-- top-level items keyword.

def itemsNoLookAhead (d : Json) : Bool :=
  -- allOf[0] checks: prefixItems [{minimum 3}] on d (only index-0 must be ≥ 3)
  -- top-level items: {minimum 5} applies from index 0 (no top-level prefixItems)
  let allOfCheck :=
    validatePrefixItems
      [fun j => match j with | .num n e => (if e ≤ 0 then n * (10:Int)^(0-e) >= 3 else n >= 3 * (10:Int)^(e-0)) | _ => true]
      d
  let itemsCheck := validateItems
    (fun j => match j with | .num n e => (if e ≤ 0 then n * (10:Int)^(0-e) >= 5 else n >= 5 * (10:Int)^(e-0)) | _ => true)
    d
  allOfCheck && itemsCheck

/-- [3,5]: allOf passes (3≥3 at index 0), items fails (3 < 5 at index 0) -/
theorem items_no_lookahead_invalid :
    itemsNoLookAhead (.arr [.num 3 0, .num 5 0]) = false := by decide

/-- [5,5]: allOf passes (5≥3), items passes (both ≥ 5) -/
theorem items_no_lookahead_valid :
    itemsNoLookAhead (.arr [.num 5 0, .num 5 0]) = true := by decide

-- ============================================================
-- § 8  prefixItems adjusts starting index for items
--   prefixItems:[{type:string}]  items:{type:integer}
-- ============================================================

def prefixAdjustsItems (d : Json) : Bool :=
  validatePrefixItems [validateType "string"] d &&
  validateItemsAfter 1 (validateType "integer") d

/-- ["x",2,3]: "x" is string (prefix ok), 2 and 3 are integers (items ok) -/
theorem items_prefix_adjust_valid :
    prefixAdjustsItems (.arr [.str "x", .num 2 0, .num 3 0]) = true := by decide

/-- ["x","y"]: "y" at index 1 must be integer but is string -/
theorem items_prefix_adjust_invalid :
    prefixAdjustsItems (.arr [.str "x", .str "y"]) = false := by decide

-- ============================================================
-- § 9  items with heterogeneous array
--   prefixItems:[{}]  items:false
-- ============================================================

def heteroItemsFalse (d : Json) : Bool :=
  validatePrefixItems [fun _ => true] d &&
  validateItemsAfter 1 (fun _ => false) d

/-- ["foo","bar",37]: two extra elements rejected by items:false -/
theorem items_hetero_invalid :
    heteroItemsFalse (.arr [.str "foo", .str "bar", .num 37 0]) = false := by decide

/-- [null]: exactly one element, covered by prefixItems -/
theorem items_hetero_valid :
    heteroItemsFalse (.arr [.null]) = true := by decide

-- ============================================================
-- § 10  items with null instance elements
--   items:{type:null}
-- ============================================================

/-- [null]: null element is of type "null" -/
theorem items_null_elements :
    validateItems (validateType "null") (.arr [.null]) = true := by decide
