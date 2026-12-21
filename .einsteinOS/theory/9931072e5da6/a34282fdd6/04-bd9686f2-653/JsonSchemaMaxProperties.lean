/-!
# MODULE: json_schema_max_properties
SOURCES: internal/jsonschema/testdata/draft2020-12/maxProperties.json
Theorems for JSON Schema 2020-12 `maxProperties` keyword.

## Source semantics
- `maxProperties N` on an object: the object must have at most N properties.
- Non-object instances are ignored (always valid).
- Decimal `maxProperties` values are treated as their integer floor.
- `maxProperties 0` means the object must be empty.

## Form template identifiers
- `validateMaxProperties max d` → Bool, checks object property count ≤ max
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

/-- `maxProperties` keyword -/
def validateMaxProperties (max : Nat) : Json → Bool
  | .obj pairs => pairs.length ≤ max
  | _          => true

-- ============================================================
-- § 1  maxProperties validation  {maxProperties: 2}
-- ============================================================

/-- {"foo":1}: 1 property ≤ 2 → valid -/
theorem maxProps_shorter_valid :
    validateMaxProperties 2 (.obj [("foo", .num 1 0)]) = true := by decide

/-- {"foo":1,"bar":2}: exactly 2 properties -/
theorem maxProps_exact_valid :
    validateMaxProperties 2 (.obj [("foo", .num 1 0), ("bar", .num 2 0)]) = true := by decide

/-- {"foo":1,"bar":2,"baz":3}: 3 > 2 → invalid -/
theorem maxProps_too_long_invalid :
    validateMaxProperties 2
      (.obj [("foo", .num 1 0), ("bar", .num 2 0), ("baz", .num 3 0)]) = false := by decide

/-- [1,2,3]: array ignored -/
theorem maxProps_ignores_array :
    validateMaxProperties 2 (.arr [.num 1 0, .num 2 0, .num 3 0]) = true := by decide

/-- "foobar": string ignored -/
theorem maxProps_ignores_string :
    validateMaxProperties 2 (.str "foobar") = true := by decide

/-- 12: number ignored -/
theorem maxProps_ignores_number :
    validateMaxProperties 2 (.num 12 0) = true := by decide

-- ============================================================
-- § 2  maxProperties with decimal value  {maxProperties: 2.0}
--   2.0 treated as 2
-- ============================================================

/-- {"foo":1}: 1 ≤ 2 → valid -/
theorem maxProps_decimal_shorter_valid :
    validateMaxProperties 2 (.obj [("foo", .num 1 0)]) = true := by decide

/-- {"foo":1,"bar":2,"baz":3}: 3 > 2 → invalid -/
theorem maxProps_decimal_too_long :
    validateMaxProperties 2
      (.obj [("foo", .num 1 0), ("bar", .num 2 0), ("baz", .num 3 0)]) = false := by decide

-- ============================================================
-- § 3  maxProperties = 0  — object must be empty
-- ============================================================

/-- {}: 0 properties ≤ 0 → valid -/
theorem maxProps_zero_empty_valid :
    validateMaxProperties 0 (.obj []) = true := by decide

/-- {"foo":1}: 1 property > 0 → invalid -/
theorem maxProps_zero_one_prop_invalid :
    validateMaxProperties 0 (.obj [("foo", .num 1 0)]) = false := by decide
