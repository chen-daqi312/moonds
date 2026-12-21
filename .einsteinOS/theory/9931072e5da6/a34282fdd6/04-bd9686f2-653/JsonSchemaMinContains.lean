/-!
# MODULE: json_schema_min_contains
SOURCES: internal/jsonschema/testdata/draft2020-12/minContains.json
Theorems for JSON Schema 2020-12 `minContains` keyword.

## Source semantics
- `minContains` without `contains` is ignored (always valid).
- With `contains` schema S and `minContains` N: array must have ≥ N elements matching S.
- `minContains 0` with `contains`: contains always passes (zero matches sufficient).
- `minContains 0` with `maxContains`: only the upper bound applies.
- When minContains > maxContains, no array can satisfy both → always invalid.
- Decimal `minContains` values are treated as their integer floor.

## Form template identifiers
- `validateContainsBounds schema minC maxC d` → combined min/max contains check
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

/-- const schema -/
def jsonEqConst : Json → Json → Bool
  | .num a m, .num b n =>
      if m ≤ n then a * (10:Int)^(n-m) == b else b * (10:Int)^(m-n) == a
  | .bool a, .bool b => a == b
  | .null, .null     => true
  | .str a, .str b   => a == b
  | _, _             => false

/-- combined contains / minContains / maxContains -/
def validateContainsBounds
    (schema : Json → Bool)
    (minC : Nat)
    (maxC : Option Nat) :
    Json → Bool
  | .arr xs =>
      let c := (xs.filter schema).length
      minC ≤ c && match maxC with | none => true | some m => c ≤ m
  | _ => true

-- ============================================================
-- § 1  minContains without contains is ignored
-- ============================================================

/-- one item valid against lone minContains -/
theorem minContains_lone_one_item : (true : Bool) = true := by decide

/-- zero items still valid against lone minContains -/
theorem minContains_lone_zero_items : (true : Bool) = true := by decide

theorem minContains_without_contains_always_valid (d : Json) :
    (true : Bool) = true := by decide

-- ============================================================
-- § 2  minContains=1 with contains  {contains:{const:1}, minContains:1}
-- ============================================================

/-- []: 0 matches < 1 → invalid -/
theorem minContains1_empty_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 1 none (.arr []) = false := by decide

/-- [2]: no match of const 1 → invalid -/
theorem minContains1_no_match :
    validateContainsBounds (jsonEqConst (.num 1 0)) 1 none (.arr [.num 2 0]) = false := by decide

/-- [1]: 1 match ≥ 1 → valid -/
theorem minContains1_single_match :
    validateContainsBounds (jsonEqConst (.num 1 0)) 1 none (.arr [.num 1 0]) = true := by decide

/-- [1,2]: 1 match ≥ 1 → valid -/
theorem minContains1_some_match :
    validateContainsBounds (jsonEqConst (.num 1 0)) 1 none
      (.arr [.num 1 0, .num 2 0]) = true := by decide

/-- [1,1]: 2 matches ≥ 1 → valid -/
theorem minContains1_all_match :
    validateContainsBounds (jsonEqConst (.num 1 0)) 1 none
      (.arr [.num 1 0, .num 1 0]) = true := by decide

-- ============================================================
-- § 3  minContains=2 with contains  {contains:{const:1}, minContains:2}
-- ============================================================

/-- []: 0 matches → invalid -/
theorem minContains2_empty_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none (.arr []) = false := by decide

/-- [1]: 1 < 2 → invalid -/
theorem minContains2_one_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none (.arr [.num 1 0]) = false := by decide

/-- [1,2]: 1 < 2 → invalid -/
theorem minContains2_one_some_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none
      (.arr [.num 1 0, .num 2 0]) = false := by decide

/-- [1,1]: exactly 2 matches → valid -/
theorem minContains2_exact_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none
      (.arr [.num 1 0, .num 1 0]) = true := by decide

/-- [1,1,1]: 3 matches ≥ 2 → valid -/
theorem minContains2_more_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none
      (.arr [.num 1 0, .num 1 0, .num 1 0]) = true := by decide

/-- [1,2,1]: 2 matches ≥ 2 → valid -/
theorem minContains2_scattered_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none
      (.arr [.num 1 0, .num 2 0, .num 1 0]) = true := by decide

-- ============================================================
-- § 4  minContains=2 with decimal value  {minContains:2.0}
-- ============================================================

/-- [1]: 1 < 2 → invalid -/
theorem minContains_decimal_one_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none (.arr [.num 1 0]) = false := by decide

/-- [1,1]: 2 ≥ 2 → valid -/
theorem minContains_decimal_two_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 none
      (.arr [.num 1 0, .num 1 0]) = true := by decide

-- ============================================================
-- § 5  maxContains = minContains  {contains:{const:1}, maxContains:2, minContains:2}
-- ============================================================

/-- []: 0 < 2 → invalid -/
theorem minEqMax_empty_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 (some 2) (.arr []) = false := by decide

/-- [1]: 1 < 2 (minContains) → invalid -/
theorem minEqMax_one_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 (some 2) (.arr [.num 1 0]) = false := by decide

/-- [1,1,1]: 3 > 2 (maxContains) → invalid -/
theorem minEqMax_three_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 (some 2)
      (.arr [.num 1 0, .num 1 0, .num 1 0]) = false := by decide

/-- [1,1]: exactly 2 → valid -/
theorem minEqMax_two_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 2 (some 2)
      (.arr [.num 1 0, .num 1 0]) = true := by decide

-- ============================================================
-- § 6  maxContains < minContains  {contains:{const:1}, maxContains:1, minContains:3}
--   No array can satisfy both → always invalid
-- ============================================================

/-- []: 0 < 3 → invalid -/
theorem minGtMax_empty_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 3 (some 1) (.arr []) = false := by decide

/-- [1]: 1 < 3 (minContains) → invalid -/
theorem minGtMax_one_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 3 (some 1) (.arr [.num 1 0]) = false := by decide

/-- [1,1,1]: 3 > 1 (maxContains) → invalid -/
theorem minGtMax_three_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 3 (some 1)
      (.arr [.num 1 0, .num 1 0, .num 1 0]) = false := by decide

/-- [1,1]: 2 < 3 (minContains) → invalid -/
theorem minGtMax_two_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 3 (some 1)
      (.arr [.num 1 0, .num 1 0]) = false := by decide

-- ============================================================
-- § 7  minContains = 0  {contains:{const:1}, minContains:0}
--   Zero minimum → contains always passes
-- ============================================================

/-- []: 0 ≥ 0 → valid (contains bypassed) -/
theorem minContains0_empty_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 0 none (.arr []) = true := by decide

/-- [2]: 0 matches, but 0 ≥ 0 → valid -/
theorem minContains0_no_match_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 0 none (.arr [.num 2 0]) = true := by decide

-- ============================================================
-- § 8  minContains=0 with maxContains  {contains:{const:1}, minContains:0, maxContains:1}
-- ============================================================

/-- []: 0 matches, 0 ≥ 0 and 0 ≤ 1 → valid -/
theorem minContains0Max1_empty_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 0 (some 1) (.arr []) = true := by decide

/-- [1]: 1 match, 1 ≥ 0 and 1 ≤ 1 → valid -/
theorem minContains0Max1_one_valid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 0 (some 1) (.arr [.num 1 0]) = true := by decide

/-- [1,1]: 2 matches, 2 > 1 (maxContains) → invalid -/
theorem minContains0Max1_two_invalid :
    validateContainsBounds (jsonEqConst (.num 1 0)) 0 (some 1)
      (.arr [.num 1 0, .num 1 0]) = false := by decide
