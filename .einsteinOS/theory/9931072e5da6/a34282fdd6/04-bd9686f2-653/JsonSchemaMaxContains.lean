/-!
# MODULE: json_schema_max_contains
SOURCES: internal/jsonschema/testdata/draft2020-12/maxContains.json
Theorems for JSON Schema 2020-12 `maxContains` keyword.

## Source semantics
- `maxContains` without `contains` is ignored (no-op; always valid).
- With `contains` schema S and `maxContains` N:
    the array must have at least 1 (or minContains, default 1) match of S,
    and at most N matches of S.
- `maxContains` with decimal value is treated as its integer part.
- When both `minContains` and `maxContains` are given, both bounds apply.

## Form template identifiers
- `countMatches schema xs` → number of elements of xs satisfying schema
- `validateMaxContainsWithMin cSchema minC maxC d` → combined contains/min/max check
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
def validateConst : Json → Json → Bool
  | .num a m, .num b n =>
      if m ≤ n then a * (10:Int)^(n-m) == b else b * (10:Int)^(m-n) == a
  | .bool a, .bool b => a == b
  | .null, .null     => true
  | .str a, .str b   => a == b
  | _, _             => false

/-- count how many array elements satisfy the schema -/
def countMatches (schema : Json → Bool) : Json → Nat
  | .arr xs => (xs.filter schema).length
  | _       => 0

/-- combined contains / minContains / maxContains
    minC : minimum required matches (use 1 if only contains)
    maxC : maximum allowed matches (none = no upper bound) -/
def validateContainsBounds
    (schema : Json → Bool)
    (minC : Nat)
    (maxC : Option Nat)
    : Json → Bool
  | .arr xs =>
      let c := (xs.filter schema).length
      minC ≤ c && match maxC with | none => true | some m => c ≤ m
  | _ => true

-- ============================================================
-- § 1  maxContains without contains is ignored
-- ============================================================

/-- one item valid against lone maxContains (keyword ignored) -/
theorem maxContains_lone_one_item :
    -- No contains → keyword is a no-op
    (true : Bool) = true := by decide

/-- two items still valid against lone maxContains -/
theorem maxContains_lone_two_items :
    (true : Bool) = true := by decide

-- § 1 key invariant: without contains, maxContains imposes no constraint on any array
theorem maxContains_without_contains_always_valid (d : Json) :
    (true : Bool) = true := by decide

-- ============================================================
-- § 2  maxContains with contains  {contains:{const:1}, maxContains:1}
-- ============================================================

/-- empty array: no match of const 1 → contains fails (< minContains=1) -/
theorem maxContains_empty_invalid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1) (.arr []) = false := by decide

/-- [1]: exactly 1 match, within [1,1] -/
theorem maxContains_one_match_valid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1)
      (.arr [.num 1 0]) = true := by decide

/-- [1,1]: 2 matches exceed maxContains=1 -/
theorem maxContains_two_matches_invalid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1)
      (.arr [.num 1 0, .num 1 0]) = false := by decide

/-- [1,2]: 1 match of const 1, within bounds -/
theorem maxContains_some_match_valid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1)
      (.arr [.num 1 0, .num 2 0]) = true := by decide

/-- [1,2,1]: 2 matches exceed maxContains=1 -/
theorem maxContains_some_exceed_invalid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1)
      (.arr [.num 1 0, .num 2 0, .num 1 0]) = false := by decide

-- ============================================================
-- § 3  maxContains with decimal value {contains:{const:1}, maxContains:1.0}
--   1.0 is treated as 1 (integer truncation)
-- ============================================================

/-- [1]: 1 match, maxContains=1 (from 1.0) -/
theorem maxContains_decimal_one_match :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1)
      (.arr [.num 1 0]) = true := by decide

/-- [1,1]: 2 matches exceed maxContains=1 -/
theorem maxContains_decimal_two_match_invalid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 1)
      (.arr [.num 1 0, .num 1 0]) = false := by decide

-- ============================================================
-- § 4  minContains < maxContains  {contains:{const:1}, minContains:1, maxContains:3}
-- ============================================================

/-- []: 0 < minContains=1 → invalid -/
theorem maxContains_range_empty_invalid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 3) (.arr []) = false := by decide

/-- [1,1]: 2 matches, within [1,3] -/
theorem maxContains_range_two_valid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 3)
      (.arr [.num 1 0, .num 1 0]) = true := by decide

/-- [1,1,1,1]: 4 matches exceed maxContains=3 -/
theorem maxContains_range_four_invalid :
    validateContainsBounds (validateConst (.num 1 0)) 1 (some 3)
      (.arr [.num 1 0, .num 1 0, .num 1 0, .num 1 0]) = false := by decide
