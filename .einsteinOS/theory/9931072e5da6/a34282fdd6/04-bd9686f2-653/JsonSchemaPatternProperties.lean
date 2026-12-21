/-!
# MODULE: json_schema_pattern_properties
SOURCES: internal/jsonschema/testdata/draft2020-12/patternProperties.json
Theorems for JSON Schema 2020-12 `patternProperties` keyword.

## Source semantics
- `patternProperties` maps regex patterns to schemas.
- For each object property whose key matches at least one pattern,
  the property value must satisfy the corresponding schema.
- Patterns are unanchored: a match anywhere in the key string suffices.
- Non-object instances are ignored.
- Multiple patterns can match the same key; each matching schema applies.
- Patterns are case-sensitive.
- `true` as a property schema accepts any value; `false` rejects all values.

## Form template identifiers
- `matchFdotO s` → key s contains 'f' followed by any char then 'o'
- `matchAstar s` → always true (a* matches any string unanchored)
- `matchAAAstar s` → key contains 2+ consecutive 'a's
- `matchTwoDigits s` → key contains 2+ consecutive digit characters
- `matchXUnderscore s` → key contains the substring "X_"
- `matchFdot s` → key contains 'f'
- `matchBdot s` → key contains 'b'
- `matchBarSuffix s` → key ends with "bar"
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

/-- maximum: d ≤ cap -/
def validateMaximum (capN : Int) (capD : Nat) : Json → Bool
  | .num n e =>
      if e ≤ capD then n * (10:Int)^(capD-e) ≤ capN
      else             n ≤ capN * (10:Int)^(e-capD)
  | _ => true

-- ============================================================
-- Pattern matchers (simplified ECMAScript unanchored regex)
-- ============================================================

/-- f.*o : contains 'f' followed eventually by 'o' -/
def matchFdotO (s : String) : Bool :=
  let chars := s.toList
  let rec go : List Char → Bool
    | [] => false
    | 'f' :: rest => rest.any (· == 'o')
    | _ :: rest   => go rest
  go chars

/-- a* : zero-or-more a's unanchored — always matches any string -/
def matchAstar (_ : String) : Bool := true

/-- aaa* = aa(a*): contains 2+ consecutive 'a's -/
def matchAAAstar (s : String) : Bool :=
  let chars := s.toList
  let rec go : List Char → Bool
    | 'a' :: 'a' :: _ => true
    | _ :: rest        => go rest
    | []               => false
  go chars

/-- [0-9]{2,}: contains a run of ≥ 2 digits -/
def matchTwoDigits (s : String) : Bool :=
  let chars := s.toList
  let rec go : List Char → Nat → Bool
    | [], n       => n ≥ 2
    | c :: rest, n =>
        if c.isDigit then
          let n' := n + 1
          if n' ≥ 2 then true else go rest n'
        else go rest 0
  go chars 0

/-- X_ : contains the two-character substring "X_" -/
def matchXUnderscore (s : String) : Bool :=
  let chars := s.toList
  let rec go : List Char → Bool
    | 'X' :: '_' :: _ => true
    | _ :: rest        => go rest
    | []               => false
  go chars

/-- f.* : contains 'f' (unanchored, so just any 'f') -/
def matchFdot (s : String) : Bool := s.toList.any (· == 'f')

/-- b.* : contains 'b' -/
def matchBdot (s : String) : Bool := s.toList.any (· == 'b')

/-- ^.*bar$ : ends with "bar" -/
def matchBarSuffix (s : String) : Bool :=
  let chars := s.toList
  let n := chars.length
  n ≥ 3 &&
  chars.drop (n - 3) == ['b', 'a', 'r']

/-- General patternProperties validator:
    for each data property (k, v), every pattern that matches k must have its schema pass. -/
def validatePatternProps
    (patterns : List ((String → Bool) × (Json → Bool)))
    : Json → Bool
  | .obj pairs =>
      pairs.all fun (k, v) =>
        patterns.all fun (pat, schema) =>
          if pat k then schema v else true
  | _ => true

-- ============================================================
-- § 1  patternProperties validates properties matching f.*o
-- ============================================================

/-- {"foo":1}: "foo" matches f.*o, 1 is integer → valid -/
theorem patprop_f_dot_o_single_valid :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.obj [("foo", .num 1 0)]) = true := by decide

/-- {"foo":1,"foooooo":2}: both keys match, both integers → valid -/
theorem patprop_f_dot_o_multi_valid :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.obj [("foo", .num 1 0), ("foooooo", .num 2 0)]) = true := by decide

/-- {"foo":"bar","fooooo":2}: "foo" matches but "bar" is not integer → invalid -/
theorem patprop_f_dot_o_single_invalid :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.obj [("foo", .str "bar"), ("fooooo", .num 2 0)]) = false := by decide

/-- {"foo":"bar","foooooo":"baz"}: both invalid -/
theorem patprop_f_dot_o_multi_invalid :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.obj [("foo", .str "bar"), ("foooooo", .str "baz")]) = false := by decide

/-- ["foo"]: array ignored -/
theorem patprop_f_dot_o_ignores_array :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.arr [.str "foo"]) = true := by decide

/-- "foo": string ignored -/
theorem patprop_f_dot_o_ignores_string :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.str "foo") = true := by decide

/-- 12: number ignored -/
theorem patprop_f_dot_o_ignores_number :
    validatePatternProps [(matchFdotO, typeCheck "integer")]
      (.num 12 0) = true := by decide

-- ============================================================
-- § 2  multiple simultaneous patternProperties  a* and aaa*
-- ============================================================

/-- {"a":21}: "a" matches a* (integer ok), doesn't match aaa* (1 a) → valid -/
theorem patprop_multi_a21_valid :
    validatePatternProps
      [(matchAstar, typeCheck "integer"),
       (matchAAAstar, validateMaximum 20 0)]
      (.obj [("a", .num 21 0)]) = true := by decide

/-- {"aaaa":18}: matches both; integer ok, 18≤20 ok → valid -/
theorem patprop_multi_aaaa18_valid :
    validatePatternProps
      [(matchAstar, typeCheck "integer"),
       (matchAAAstar, validateMaximum 20 0)]
      (.obj [("aaaa", .num 18 0)]) = true := by decide

/-- {"a":21,"aaaa":18}: "a" and "aaaa" both pass their constraints → valid -/
theorem patprop_multi_a21_aaaa18_valid :
    validatePatternProps
      [(matchAstar, typeCheck "integer"),
       (matchAAAstar, validateMaximum 20 0)]
      (.obj [("a", .num 21 0), ("aaaa", .num 18 0)]) = true := by decide

/-- {"a":"bar"}: "a" matches a*, "bar" is not integer → invalid -/
theorem patprop_multi_a_string_invalid :
    validatePatternProps
      [(matchAstar, typeCheck "integer"),
       (matchAAAstar, validateMaximum 20 0)]
      (.obj [("a", .str "bar")]) = false := by decide

/-- {"aaaa":31}: "aaaa" matches aaa*, 31>20 → invalid -/
theorem patprop_multi_aaaa31_invalid :
    validatePatternProps
      [(matchAstar, typeCheck "integer"),
       (matchAAAstar, validateMaximum 20 0)]
      (.obj [("aaaa", .num 31 0)]) = false := by decide

/-- {"aaa":"foo","aaaa":31}: "aaa" is non-integer, "aaaa" exceeds 20 → invalid -/
theorem patprop_multi_both_invalid :
    validatePatternProps
      [(matchAstar, typeCheck "integer"),
       (matchAAAstar, validateMaximum 20 0)]
      (.obj [("aaa", .str "foo"), ("aaaa", .num 31 0)]) = false := by decide

-- ============================================================
-- § 3  regexes not anchored, case sensitive  ([0-9]{2,} and X_)
-- ============================================================

/-- {"answer 1":"42"}: "answer 1" has only 1 digit run → no pattern match → valid -/
theorem patprop_case_nonrecognized :
    validatePatternProps
      [(matchTwoDigits, typeCheck "boolean"),
       (matchXUnderscore, typeCheck "string")]
      (.obj [("answer 1", .str "42")]) = true := by decide

/-- {"a31b":null}: "a31b" contains "31" (2 digits) → must be boolean, null is not → invalid -/
theorem patprop_case_recognized_invalid :
    validatePatternProps
      [(matchTwoDigits, typeCheck "boolean"),
       (matchXUnderscore, typeCheck "string")]
      (.obj [("a31b", .null)]) = false := by decide

/-- {"a_x_3":3}: "a_x_3" lowercase x → X_ not matched, single digit → no match → valid -/
theorem patprop_case_sensitive_lower :
    validatePatternProps
      [(matchTwoDigits, typeCheck "boolean"),
       (matchXUnderscore, typeCheck "string")]
      (.obj [("a_x_3", .num 3 0)]) = true := by decide

/-- {"a_X_3":3}: "a_X_3" contains "X_" → must be string, 3 is not → invalid -/
theorem patprop_case_sensitive_upper :
    validatePatternProps
      [(matchTwoDigits, typeCheck "boolean"),
       (matchXUnderscore, typeCheck "string")]
      (.obj [("a_X_3", .num 3 0)]) = false := by decide

-- ============================================================
-- § 4  patternProperties with boolean schemas  f.* → true,  b.* → false
-- ============================================================

/-- {"foo":1}: "foo" matches f.* → true (always valid) → valid -/
theorem patprop_bool_foo_valid :
    validatePatternProps
      [(matchFdot, fun _ => true),
       (matchBdot, fun _ => false)]
      (.obj [("foo", .num 1 0)]) = true := by decide

/-- {"bar":2}: "bar" matches b.* → false (always invalid) → invalid -/
theorem patprop_bool_bar_invalid :
    validatePatternProps
      [(matchFdot, fun _ => true),
       (matchBdot, fun _ => false)]
      (.obj [("bar", .num 2 0)]) = false := by decide

/-- {"foo":1,"bar":2}: bar matches false → invalid -/
theorem patprop_bool_both_invalid :
    validatePatternProps
      [(matchFdot, fun _ => true),
       (matchBdot, fun _ => false)]
      (.obj [("foo", .num 1 0), ("bar", .num 2 0)]) = false := by decide

/-- {"foobar":1}: matches both f.* (true) and b.* (false) → invalid -/
theorem patprop_bool_foobar_invalid :
    validatePatternProps
      [(matchFdot, fun _ => true),
       (matchBdot, fun _ => false)]
      (.obj [("foobar", .num 1 0)]) = false := by decide

/-- {}: no properties → vacuously valid -/
theorem patprop_bool_empty_valid :
    validatePatternProps
      [(matchFdot, fun _ => true),
       (matchBdot, fun _ => false)]
      (.obj []) = true := by decide

-- ============================================================
-- § 5  patternProperties with null valued instance properties
-- ============================================================

/-- {"foobar":null}: "foobar" ends with "bar" → type null check -/
theorem patprop_null_value :
    validatePatternProps
      [(matchBarSuffix, typeCheck "null")]
      (.obj [("foobar", .null)]) = true := by decide
