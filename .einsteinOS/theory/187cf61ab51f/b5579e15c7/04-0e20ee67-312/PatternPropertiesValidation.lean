/-!
# MODULE: pattern_properties_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/patternProperties.json
Formalises draft 2020-12 `patternProperties`: each member whose name matches a regex must satisfy every matching subschema.

## Source semantics
- Regexes are ECMA-262, unanchored and case-sensitive; non-matching members are ignored.
- A member matching several patterns must satisfy all of them.
- Non-objects are ignored; boolean subschemas accept/reject matching members; null values are ordinary values.

## Form template identifiers
JV → json_value (C++ variant: null/bool/number/string/array/object); Num → exact_decimal (m / 10^e);
Sch → schema node (tru/fls boolean schema, kws keyword object, one ctor per keyword);
ev → schema_validator::evaluate (returns validity + evaluated-property annotations);
valid → schema_validator::validate; Defs → $defs table; Re/Re.test → ecma_regex::search;
jeq → json_equal; Ty.has → type_matches; sib* → sibling-keyword lookup within one schema object.
Sch.patternProperties → kw_pattern_properties; Re.test → ecma_regex::search (unanchored).
Each `-- § gN` section is one test group of the source file; `gN_spec` states the group's
description sentence (the conjunction of its cases) and `gN_tM` states each test sentence.
-/

namespace EinsteinOS.JsonSchema.Draft2020.PatternPropertiesValidation

-- § core model (self-contained, no imports): JSON values, exact decimals, ECMA-subset regex, 2020-12 validator

/-- Exact decimal number `m / 10^e`; JSON numbers such as `1.5`, `1e-8`, `1e308` are represented without rounding. -/
structure Num where
  m : Int
  e : Nat

/-- `10^e` as an integer. -/
def pow10 (e : Nat) : Int := ((10 ^ e : Nat) : Int)
/-- Numeric `≤` by cross-multiplication (both denominators positive). -/
def Num.le (a b : Num) : Bool := decide (a.m * pow10 b.e ≤ b.m * pow10 a.e)
/-- Numeric `<`. -/
def Num.lt (a b : Num) : Bool := decide (a.m * pow10 b.e < b.m * pow10 a.e)
/-- Numeric equality by value (so `1` and `1.0` are equal, as JSON Schema requires). -/
def Num.eq (a b : Num) : Bool := a.m * pow10 b.e == b.m * pow10 a.e
/-- A number is an integer when its fractional part is zero (`1.0` is an integer). -/
def Num.isInt (a : Num) : Bool := a.m % pow10 a.e == 0
/-- `a` is a multiple of `d` iff `a / d` is an integer, computed exactly (no float overflow). -/
def Num.multipleOf (a d : Num) : Bool :=
  let den := d.m * pow10 a.e
  den != 0 && (a.m * pow10 d.e) % den == 0
/-- A natural count seen as a number. -/
def Num.ofNat (n : Nat) : Num := ⟨n, 0⟩

/-- The regex subset used by the suite: literal, `.`, class range, concatenation, Kleene star, `^`, `$`. -/
inductive Re where
  | chr : Char → Re
  | dot : Re
  | range : Char → Char → Re
  | seq : Re → Re → Re
  | star : Re → Re
  | bol : Re
  | eol : Re

/-- Backtracking matcher: all remainders after matching `r` at the front of `s`; `n` is the full
input length (so `^` can recognise the start). -/
def rm : Nat → Re → Nat → List Char → List (List Char)
  | 0, _, _, _ => []
  | _+1, .chr c, _, s => match s with
    | x :: t => if x == c then [t] else []
    | [] => []
  | _+1, .dot, _, s => match s with
    | x :: t => if x == '\n' then [] else [t]
    | [] => []
  | _+1, .range lo hi, _, s => match s with
    | x :: t => if decide (lo ≤ x) && decide (x ≤ hi) then [t] else []
    | [] => []
  | f+1, .seq a b, n, s => (rm f a n s).flatMap (rm f b n)
  | f+1, .star a, n, s =>
      s :: ((rm f a n s).filter (fun t => decide (t.length < s.length))).flatMap (rm f (.star a) n)
  | _+1, .bol, n, s => if s.length == n then [s] else []
  | _+1, .eol, _, s => if s.isEmpty then [s] else []

/-- All suffixes of a list (the candidate match start positions). -/
def suffixes : List Char → List (List Char)
  | [] => [[]]
  | x :: t => (x :: t) :: suffixes t

/-- ECMA-262 `RegExp.test`: unanchored search; case-sensitive. -/
def Re.test (r : Re) (str : String) : Bool :=
  let s := str.toList
  (suffixes s).any (fun t => !(rm 64 r s.length t).isEmpty)

/-- `r+`. -/
def Re.plus (r : Re) : Re := .seq r (.star r)

/-- JSON instance values. -/
inductive JV where
  | null : JV
  | bool : Bool → JV
  | num : Num → JV
  | str : String → JV
  | arr : List JV → JV
  | obj : List (String × JV) → JV

/-- JSON equality (used by `const`/`enum`): numbers by value, objects order-insensitive. -/
def jeq : Nat → JV → JV → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num a, .num b => a.eq b
  | _+1, .str a, .str b => a == b
  | f+1, .arr a, .arr b => a.length == b.length && (a.zip b).all (fun p => jeq f p.1 p.2)
  | f+1, .obj a, .obj b => a.length == b.length &&
      a.all (fun p => match b.lookup p.1 with
        | some y => jeq f p.2 y
        | none => false)
  | _+1, _, _ => false

/-- JSON Schema primitive type names. -/
inductive Ty where
  | null | boolean | number | integer | string | array | object

/-- `type` membership; `integer` accepts any number with zero fractional part. -/
def Ty.has : Ty → JV → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .number, .num _ => true
  | .integer, .num n => n.isInt
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- Schemas: boolean schemas, keyword objects (`kws`), and one constructor per keyword. -/
inductive Sch where
  | tru : Sch
  | fls : Sch
  | kws : List Sch → Sch
  | type : List Ty → Sch
  | const : JV → Sch
  | enum : List JV → Sch
  | ifS : Sch → Sch
  | thenS : Sch → Sch
  | elseS : Sch → Sch
  | allOf : List Sch → Sch
  | anyOf : List Sch → Sch
  | oneOf : List Sch → Sch
  | not : Sch → Sch
  | items : Sch → Sch
  | prefixItems : List Sch → Sch
  | contains : Sch → Sch
  | minContains : Num → Sch
  | maxContains : Num → Sch
  | maxProperties : Num → Sch
  | required : List String → Sch
  | properties : List (String × Sch) → Sch
  | patternProperties : List (Re × Sch) → Sch
  | additionalProperties : Sch → Sch
  | propertyNames : Sch → Sch
  | unevaluatedProperties : Sch → Sch
  | minimum : Num → Sch
  | maximum : Num → Sch
  | exclusiveMaximum : Num → Sch
  | multipleOf : Num → Sch
  | minLength : Nat → Sch
  | maxLength : Nat → Sch
  | minItems : Nat → Sch
  | maxItems : Nat → Sch
  | pattern : Re → Sch
  | ref : String → Sch
  | comment : String → Sch

/-- Sibling lookups (keyword adjacency within one schema object). -/
def sibThen : List Sch → Option Sch
  | [] => none | .thenS s :: _ => some s | _ :: t => sibThen t
def sibElse : List Sch → Option Sch
  | [] => none | .elseS s :: _ => some s | _ :: t => sibElse t
def sibPrefixLen : List Sch → Nat
  | [] => 0 | .prefixItems l :: _ => l.length | _ :: t => sibPrefixLen t
def sibMinContains : List Sch → Num
  | [] => ⟨1, 0⟩ | .minContains n :: _ => n | _ :: t => sibMinContains t
def sibMaxContains : List Sch → Option Num
  | [] => none | .maxContains n :: _ => some n | _ :: t => sibMaxContains t
def sibPropNames : List Sch → List String
  | [] => [] | .properties l :: _ => l.map (·.1) | _ :: t => sibPropNames t
def sibPatterns : List Sch → List Re
  | [] => [] | .patternProperties l :: _ => l.map (·.1) | _ :: t => sibPatterns t
def sibUneval : List Sch → Option Sch
  | [] => none | .unevaluatedProperties s :: _ => some s | _ :: t => sibUneval t

/-- Named `$defs` (a `$ref` of `#/$defs/x` resolves to entry `x`). -/
abbrev Defs := List (String × Sch)

/-- Evaluation: validity plus the property-name annotations produced (used by
`unevaluatedProperties`). `sib` is the enclosing keyword object; fuel bounds nesting. -/
def ev : Nat → Defs → List Sch → Sch → JV → Bool × List String
  | 0, _, _, _, _ => (false, [])
  | _+1, _, _, .tru, _ => (true, [])
  | _+1, _, _, .fls, _ => (false, [])
  | f+1, d, _, .kws l, v =>
      let rs := l.map (fun k => ev f d l k v)
      let ann := rs.flatMap (·.2)
      let uOk := match sibUneval l, v with
        | some s, .obj ps => ps.all (fun p => ann.contains p.1 || (ev f d [] s p.2).1)
        | _, _ => true
      let uAnn := match sibUneval l, v with
        | some _, .obj ps => ps.map (·.1)
        | _, _ => []
      (rs.all (·.1) && uOk, ann ++ uAnn)
  | _+1, _, _, .type ts, v => (ts.any (fun t => t.has v), [])
  | _+1, _, _, .const c, v => (jeq 64 c v, [])
  | _+1, _, _, .enum cs, v => (cs.any (fun c => jeq 64 c v), [])
  | f+1, d, sib, .ifS c, v =>
      let r := ev f d [] c v
      let br := if r.1 then sibThen sib else sibElse sib
      match br with
      | some b => let rb := ev f d [] b v
                  (rb.1, (if r.1 then r.2 else []) ++ rb.2)
      | none => (true, if r.1 then r.2 else [])
  | _+1, _, _, .thenS _, _ => (true, [])
  | _+1, _, _, .elseS _, _ => (true, [])
  | f+1, d, _, .allOf l, v =>
      let rs := l.map (fun s => ev f d [] s v)
      (rs.all (·.1), rs.flatMap (·.2))
  | f+1, d, _, .anyOf l, v =>
      let rs := l.map (fun s => ev f d [] s v)
      (rs.any (·.1), (rs.filter (·.1)).flatMap (·.2))
  | f+1, d, _, .oneOf l, v =>
      let rs := l.map (fun s => ev f d [] s v)
      ((rs.filter (·.1)).length == 1, (rs.filter (·.1)).flatMap (·.2))
  | f+1, d, _, .not s, v => (!(ev f d [] s v).1, [])
  | f+1, d, sib, .items s, v => match v with
      | .arr xs => ((xs.drop (sibPrefixLen sib)).all (fun x => (ev f d [] s x).1), [])
      | _ => (true, [])
  | f+1, d, _, .prefixItems l, v => match v with
      | .arr xs => ((l.zip xs).all (fun p => (ev f d [] p.1 p.2).1), [])
      | _ => (true, [])
  | f+1, d, sib, .contains s, v => match v with
      | .arr xs =>
          let c := (xs.filter (fun x => (ev f d [] s x).1)).length
          ((sibMinContains sib).le (Num.ofNat c) &&
            (match sibMaxContains sib with
             | some mx => (Num.ofNat c).le mx
             | none => true), [])
      | _ => (true, [])
  | _+1, _, _, .minContains _, _ => (true, [])
  | _+1, _, _, .maxContains _, _ => (true, [])
  | _+1, _, _, .maxProperties n, v => match v with
      | .obj ps => ((Num.ofNat ps.length).le n, [])
      | _ => (true, [])
  | _+1, _, _, .required ks, v => match v with
      | .obj ps => (ks.all (fun k => ps.any (fun p => p.1 == k)), [])
      | _ => (true, [])
  | f+1, d, _, .properties l, v => match v with
      | .obj ps =>
          let hit := ps.filter (fun p => l.any (fun q => q.1 == p.1))
          (hit.all (fun p => l.all (fun q => q.1 != p.1 || (ev f d [] q.2 p.2).1)), hit.map (·.1))
      | _ => (true, [])
  | f+1, d, _, .patternProperties l, v => match v with
      | .obj ps =>
          let hit := ps.filter (fun p => l.any (fun q => q.1.test p.1))
          (hit.all (fun p => l.all (fun q => !q.1.test p.1 || (ev f d [] q.2 p.2).1)), hit.map (·.1))
      | _ => (true, [])
  | f+1, d, sib, .additionalProperties s, v => match v with
      | .obj ps =>
          let extra := ps.filter (fun p =>
            !(sibPropNames sib).contains p.1 && !(sibPatterns sib).any (fun r => r.test p.1))
          (extra.all (fun p => (ev f d [] s p.2).1), extra.map (·.1))
      | _ => (true, [])
  | f+1, d, _, .propertyNames s, v => match v with
      | .obj ps => (ps.all (fun p => (ev f d [] s (.str p.1)).1), [])
      | _ => (true, [])
  | _+1, _, _, .unevaluatedProperties _, _ => (true, [])
  | _+1, _, _, .minimum n, v => match v with
      | .num x => (n.le x, []) | _ => (true, [])
  | _+1, _, _, .maximum n, v => match v with
      | .num x => (x.le n, []) | _ => (true, [])
  | _+1, _, _, .exclusiveMaximum n, v => match v with
      | .num x => (x.lt n, []) | _ => (true, [])
  | _+1, _, _, .multipleOf n, v => match v with
      | .num x => (x.multipleOf n, []) | _ => (true, [])
  | _+1, _, _, .minLength n, v => match v with
      | .str s => (decide (n ≤ s.length), []) | _ => (true, [])
  | _+1, _, _, .maxLength n, v => match v with
      | .str s => (decide (s.length ≤ n), []) | _ => (true, [])
  | _+1, _, _, .minItems n, v => match v with
      | .arr xs => (decide (n ≤ xs.length), []) | _ => (true, [])
  | _+1, _, _, .maxItems n, v => match v with
      | .arr xs => (decide (xs.length ≤ n), []) | _ => (true, [])
  | _+1, _, _, .pattern r, v => match v with
      | .str s => (r.test s, []) | _ => (true, [])
  | f+1, d, _, .ref name, v => match d.lookup name with
      | some s => ev f d [] s v
      | none => (false, [])
  | _+1, _, _, .comment _, _ => (true, [])

/-- Top-level validity of instance `v` against root schema `s` with `$defs` `d`. -/
def valid (d : Defs) (s : Sch) (v : JV) : Bool := (ev 64 d [] s v).1


-- § g1: patternProperties validates properties matching a regex

/-- Schema of group 1: patternProperties validates properties matching a regex -/
def g1_schema : Sch :=
  (.kws [(.patternProperties [((.seq (.chr 'f') (.seq (.star .dot) (.chr 'o'))), (.kws [(.type [.integer])]))])])

/-- `$defs` of group 1. -/
def g1_defs : Defs :=
  []

/-- a single valid match is valid (expected: valid) -/
theorem g1_t1_a_single_valid_match_is_valid :
    valid g1_defs g1_schema
      (.obj [("foo", (.num ⟨1, 0⟩))]) = true := by
  decide

/-- multiple valid matches is valid (expected: valid) -/
theorem g1_t2_multiple_valid_matches_is_valid :
    valid g1_defs g1_schema
      (.obj [("foo", (.num ⟨1, 0⟩)), ("foooooo", (.num ⟨2, 0⟩))]) = true := by
  decide

/-- a single invalid match is invalid (expected: invalid) -/
theorem g1_t3_a_single_invalid_match_is_invalid :
    valid g1_defs g1_schema
      (.obj [("foo", (.str "bar")), ("fooooo", (.num ⟨2, 0⟩))]) = false := by
  decide

/-- multiple invalid matches is invalid (expected: invalid) -/
theorem g1_t4_multiple_invalid_matches_is_invalid :
    valid g1_defs g1_schema
      (.obj [("foo", (.str "bar")), ("foooooo", (.str "baz"))]) = false := by
  decide

/-- ignores arrays (expected: valid) -/
theorem g1_t5_ignores_arrays :
    valid g1_defs g1_schema
      (.arr [(.str "foo")]) = true := by
  decide

/-- ignores strings (expected: valid) -/
theorem g1_t6_ignores_strings :
    valid g1_defs g1_schema
      (.str "foo") = true := by
  decide

/-- ignores other non-objects (expected: valid) -/
theorem g1_t7_ignores_other_non_objects :
    valid g1_defs g1_schema
      (.num ⟨12, 0⟩) = true := by
  decide

/-- patternProperties validates properties matching a regex — every case of this group holds together. -/
theorem g1_spec :
    valid g1_defs g1_schema (.obj [("foo", (.num ⟨1, 0⟩))]) = true ∧
    valid g1_defs g1_schema (.obj [("foo", (.num ⟨1, 0⟩)), ("foooooo", (.num ⟨2, 0⟩))]) = true ∧
    valid g1_defs g1_schema (.obj [("foo", (.str "bar")), ("fooooo", (.num ⟨2, 0⟩))]) = false ∧
    valid g1_defs g1_schema (.obj [("foo", (.str "bar")), ("foooooo", (.str "baz"))]) = false ∧
    valid g1_defs g1_schema (.arr [(.str "foo")]) = true ∧
    valid g1_defs g1_schema (.str "foo") = true ∧
    valid g1_defs g1_schema (.num ⟨12, 0⟩) = true :=
  ⟨g1_t1_a_single_valid_match_is_valid, g1_t2_multiple_valid_matches_is_valid, g1_t3_a_single_invalid_match_is_invalid, g1_t4_multiple_invalid_matches_is_invalid, g1_t5_ignores_arrays, g1_t6_ignores_strings, g1_t7_ignores_other_non_objects⟩

-- § g2: multiple simultaneous patternProperties are validated

/-- Schema of group 2: multiple simultaneous patternProperties are validated -/
def g2_schema : Sch :=
  (.kws [(.patternProperties [((.star (.chr 'a')), (.kws [(.type [.integer])])), ((.seq (.chr 'a') (.seq (.chr 'a') (.star (.chr 'a')))), (.kws [(.maximum ⟨20, 0⟩)]))])])

/-- `$defs` of group 2. -/
def g2_defs : Defs :=
  []

/-- a single valid match is valid (expected: valid) -/
theorem g2_t1_a_single_valid_match_is_valid :
    valid g2_defs g2_schema
      (.obj [("a", (.num ⟨21, 0⟩))]) = true := by
  decide

/-- a simultaneous match is valid (expected: valid) -/
theorem g2_t2_a_simultaneous_match_is_valid :
    valid g2_defs g2_schema
      (.obj [("aaaa", (.num ⟨18, 0⟩))]) = true := by
  decide

/-- multiple matches is valid (expected: valid) -/
theorem g2_t3_multiple_matches_is_valid :
    valid g2_defs g2_schema
      (.obj [("a", (.num ⟨21, 0⟩)), ("aaaa", (.num ⟨18, 0⟩))]) = true := by
  decide

/-- an invalid due to one is invalid (expected: invalid) -/
theorem g2_t4_an_invalid_due_to_one_is_invalid :
    valid g2_defs g2_schema
      (.obj [("a", (.str "bar"))]) = false := by
  decide

/-- an invalid due to the other is invalid (expected: invalid) -/
theorem g2_t5_an_invalid_due_to_the_other_is_invalid :
    valid g2_defs g2_schema
      (.obj [("aaaa", (.num ⟨31, 0⟩))]) = false := by
  decide

/-- an invalid due to both is invalid (expected: invalid) -/
theorem g2_t6_an_invalid_due_to_both_is_invalid :
    valid g2_defs g2_schema
      (.obj [("aaa", (.str "foo")), ("aaaa", (.num ⟨31, 0⟩))]) = false := by
  decide

/-- multiple simultaneous patternProperties are validated — every case of this group holds together. -/
theorem g2_spec :
    valid g2_defs g2_schema (.obj [("a", (.num ⟨21, 0⟩))]) = true ∧
    valid g2_defs g2_schema (.obj [("aaaa", (.num ⟨18, 0⟩))]) = true ∧
    valid g2_defs g2_schema (.obj [("a", (.num ⟨21, 0⟩)), ("aaaa", (.num ⟨18, 0⟩))]) = true ∧
    valid g2_defs g2_schema (.obj [("a", (.str "bar"))]) = false ∧
    valid g2_defs g2_schema (.obj [("aaaa", (.num ⟨31, 0⟩))]) = false ∧
    valid g2_defs g2_schema (.obj [("aaa", (.str "foo")), ("aaaa", (.num ⟨31, 0⟩))]) = false :=
  ⟨g2_t1_a_single_valid_match_is_valid, g2_t2_a_simultaneous_match_is_valid, g2_t3_multiple_matches_is_valid, g2_t4_an_invalid_due_to_one_is_invalid, g2_t5_an_invalid_due_to_the_other_is_invalid, g2_t6_an_invalid_due_to_both_is_invalid⟩

-- § g3: regexes are not anchored by default and are case sensitive

/-- Schema of group 3: regexes are not anchored by default and are case sensitive -/
def g3_schema : Sch :=
  (.kws [(.patternProperties [((.seq (.range '0' '9') (.seq (.range '0' '9') (.star (.range '0' '9')))), (.kws [(.type [.boolean])])), ((.seq (.chr 'X') (.chr '_')), (.kws [(.type [.string])]))])])

/-- `$defs` of group 3. -/
def g3_defs : Defs :=
  []

/-- non recognized members are ignored (expected: valid) -/
theorem g3_t1_non_recognized_members_are_ignored :
    valid g3_defs g3_schema
      (.obj [("answer 1", (.str "42"))]) = true := by
  decide

/-- recognized members are accounted for (expected: invalid) -/
theorem g3_t2_recognized_members_are_accounted_for :
    valid g3_defs g3_schema
      (.obj [("a31b", .null)]) = false := by
  decide

/-- regexes are case sensitive (expected: valid) -/
theorem g3_t3_regexes_are_case_sensitive :
    valid g3_defs g3_schema
      (.obj [("a_x_3", (.num ⟨3, 0⟩))]) = true := by
  decide

/-- regexes are case sensitive, 2 (expected: invalid) -/
theorem g3_t4_regexes_are_case_sensitive_2 :
    valid g3_defs g3_schema
      (.obj [("a_X_3", (.num ⟨3, 0⟩))]) = false := by
  decide

/-- regexes are not anchored by default and are case sensitive — every case of this group holds together. -/
theorem g3_spec :
    valid g3_defs g3_schema (.obj [("answer 1", (.str "42"))]) = true ∧
    valid g3_defs g3_schema (.obj [("a31b", .null)]) = false ∧
    valid g3_defs g3_schema (.obj [("a_x_3", (.num ⟨3, 0⟩))]) = true ∧
    valid g3_defs g3_schema (.obj [("a_X_3", (.num ⟨3, 0⟩))]) = false :=
  ⟨g3_t1_non_recognized_members_are_ignored, g3_t2_recognized_members_are_accounted_for, g3_t3_regexes_are_case_sensitive, g3_t4_regexes_are_case_sensitive_2⟩

-- § g4: patternProperties with boolean schemas

/-- Schema of group 4: patternProperties with boolean schemas -/
def g4_schema : Sch :=
  (.kws [(.patternProperties [((.seq (.chr 'f') (.star .dot)), .tru), ((.seq (.chr 'b') (.star .dot)), .fls)])])

/-- `$defs` of group 4. -/
def g4_defs : Defs :=
  []

/-- object with property matching schema true is valid (expected: valid) -/
theorem g4_t1_object_with_property_matching_schema_true_is_val :
    valid g4_defs g4_schema
      (.obj [("foo", (.num ⟨1, 0⟩))]) = true := by
  decide

/-- object with property matching schema false is invalid (expected: invalid) -/
theorem g4_t2_object_with_property_matching_schema_false_is_in :
    valid g4_defs g4_schema
      (.obj [("bar", (.num ⟨2, 0⟩))]) = false := by
  decide

/-- object with both properties is invalid (expected: invalid) -/
theorem g4_t3_object_with_both_properties_is_invalid :
    valid g4_defs g4_schema
      (.obj [("foo", (.num ⟨1, 0⟩)), ("bar", (.num ⟨2, 0⟩))]) = false := by
  decide

/-- object with a property matching both true and false is invalid (expected: invalid) -/
theorem g4_t4_object_with_a_property_matching_both_true_and_fa :
    valid g4_defs g4_schema
      (.obj [("foobar", (.num ⟨1, 0⟩))]) = false := by
  decide

/-- empty object is valid (expected: valid) -/
theorem g4_t5_empty_object_is_valid :
    valid g4_defs g4_schema
      (.obj []) = true := by
  decide

/-- patternProperties with boolean schemas — every case of this group holds together. -/
theorem g4_spec :
    valid g4_defs g4_schema (.obj [("foo", (.num ⟨1, 0⟩))]) = true ∧
    valid g4_defs g4_schema (.obj [("bar", (.num ⟨2, 0⟩))]) = false ∧
    valid g4_defs g4_schema (.obj [("foo", (.num ⟨1, 0⟩)), ("bar", (.num ⟨2, 0⟩))]) = false ∧
    valid g4_defs g4_schema (.obj [("foobar", (.num ⟨1, 0⟩))]) = false ∧
    valid g4_defs g4_schema (.obj []) = true :=
  ⟨g4_t1_object_with_property_matching_schema_true_is_val, g4_t2_object_with_property_matching_schema_false_is_in, g4_t3_object_with_both_properties_is_invalid, g4_t4_object_with_a_property_matching_both_true_and_fa, g4_t5_empty_object_is_valid⟩

-- § g5: patternProperties with null valued instance properties

/-- Schema of group 5: patternProperties with null valued instance properties -/
def g5_schema : Sch :=
  (.kws [(.patternProperties [((.seq .bol (.seq (.star .dot) (.seq (.chr 'b') (.seq (.chr 'a') (.seq (.chr 'r') .eol))))), (.kws [(.type [.null])]))])])

/-- `$defs` of group 5. -/
def g5_defs : Defs :=
  []

/-- allows null values (expected: valid) -/
theorem g5_t1_allows_null_values :
    valid g5_defs g5_schema
      (.obj [("foobar", .null)]) = true := by
  decide

/-- patternProperties with null valued instance properties — every case of this group holds together. -/
theorem g5_spec :
    valid g5_defs g5_schema (.obj [("foobar", .null)]) = true :=
  g5_t1_allows_null_values

end EinsteinOS.JsonSchema.Draft2020.PatternPropertiesValidation
