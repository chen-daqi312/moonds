/-!
# MODULE: min_contains_bound
SOURCES: internal/jsonschema/testdata/draft2020-12/minContains.json
Formalises draft 2020-12 `minContains`: a lower bound (default 1) on elements matching `contains`, combined with `maxContains`.

## Source semantics
- `minContains` without `contains` is ignored.
- With `contains`, the matching count must be ≥ minContains and, when present, ≤ maxContains.
- `minContains: 0` makes `contains` always pass unless `maxContains` is exceeded.
- When maxContains < minContains, no array is valid; decimal bounds with zero fraction are integers.

## Form template identifiers
JV → json_value (C++ variant: null/bool/number/string/array/object); Num → exact_decimal (m / 10^e);
Sch → schema node (tru/fls boolean schema, kws keyword object, one ctor per keyword);
ev → schema_validator::evaluate (returns validity + evaluated-property annotations);
valid → schema_validator::validate; Defs → $defs table; Re/Re.test → ecma_regex::search;
jeq → json_equal; Ty.has → type_matches; sib* → sibling-keyword lookup within one schema object.
Sch.contains/minContains/maxContains → kw_contains; sibMinContains default 1.
Each `-- § gN` section is one test group of the source file; `gN_spec` states the group's
description sentence (the conjunction of its cases) and `gN_tM` states each test sentence.
-/

namespace EinsteinOS.JsonSchema.Draft2020.MinContainsBound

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


-- § g1: minContains without contains is ignored

/-- Schema of group 1: minContains without contains is ignored -/
def g1_schema : Sch :=
  (.kws [(.minContains ⟨1, 0⟩)])

/-- `$defs` of group 1. -/
def g1_defs : Defs :=
  []

/-- one item valid against lone minContains (expected: valid) -/
theorem g1_t1_one_item_valid_against_lone_mincontains :
    valid g1_defs g1_schema
      (.arr [(.num ⟨1, 0⟩)]) = true := by
  decide

/-- zero items still valid against lone minContains (expected: valid) -/
theorem g1_t2_zero_items_still_valid_against_lone_mincontains :
    valid g1_defs g1_schema
      (.arr []) = true := by
  decide

/-- minContains without contains is ignored — every case of this group holds together. -/
theorem g1_spec :
    valid g1_defs g1_schema (.arr [(.num ⟨1, 0⟩)]) = true ∧
    valid g1_defs g1_schema (.arr []) = true :=
  ⟨g1_t1_one_item_valid_against_lone_mincontains, g1_t2_zero_items_still_valid_against_lone_mincontains⟩

-- § g2: minContains=1 with contains

/-- Schema of group 2: minContains=1 with contains -/
def g2_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.minContains ⟨1, 0⟩)])

/-- `$defs` of group 2. -/
def g2_defs : Defs :=
  []

/-- empty data (expected: invalid) -/
theorem g2_t1_empty_data :
    valid g2_defs g2_schema
      (.arr []) = false := by
  decide

/-- no elements match (expected: invalid) -/
theorem g2_t2_no_elements_match :
    valid g2_defs g2_schema
      (.arr [(.num ⟨2, 0⟩)]) = false := by
  decide

/-- single element matches, valid minContains (expected: valid) -/
theorem g2_t3_single_element_matches_valid_mincontains :
    valid g2_defs g2_schema
      (.arr [(.num ⟨1, 0⟩)]) = true := by
  decide

/-- some elements match, valid minContains (expected: valid) -/
theorem g2_t4_some_elements_match_valid_mincontains :
    valid g2_defs g2_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩)]) = true := by
  decide

/-- all elements match, valid minContains (expected: valid) -/
theorem g2_t5_all_elements_match_valid_mincontains :
    valid g2_defs g2_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true := by
  decide

/-- minContains=1 with contains — every case of this group holds together. -/
theorem g2_spec :
    valid g2_defs g2_schema (.arr []) = false ∧
    valid g2_defs g2_schema (.arr [(.num ⟨2, 0⟩)]) = false ∧
    valid g2_defs g2_schema (.arr [(.num ⟨1, 0⟩)]) = true ∧
    valid g2_defs g2_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩)]) = true ∧
    valid g2_defs g2_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true :=
  ⟨g2_t1_empty_data, g2_t2_no_elements_match, g2_t3_single_element_matches_valid_mincontains, g2_t4_some_elements_match_valid_mincontains, g2_t5_all_elements_match_valid_mincontains⟩

-- § g3: minContains=2 with contains

/-- Schema of group 3: minContains=2 with contains -/
def g3_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.minContains ⟨2, 0⟩)])

/-- `$defs` of group 3. -/
def g3_defs : Defs :=
  []

/-- empty data (expected: invalid) -/
theorem g3_t1_empty_data :
    valid g3_defs g3_schema
      (.arr []) = false := by
  decide

/-- all elements match, invalid minContains (expected: invalid) -/
theorem g3_t2_all_elements_match_invalid_mincontains :
    valid g3_defs g3_schema
      (.arr [(.num ⟨1, 0⟩)]) = false := by
  decide

/-- some elements match, invalid minContains (expected: invalid) -/
theorem g3_t3_some_elements_match_invalid_mincontains :
    valid g3_defs g3_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩)]) = false := by
  decide

/-- all elements match, valid minContains (exactly as needed) (expected: valid) -/
theorem g3_t4_all_elements_match_valid_mincontains_exactly_as :
    valid g3_defs g3_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true := by
  decide

/-- all elements match, valid minContains (more than needed) (expected: valid) -/
theorem g3_t5_all_elements_match_valid_mincontains_more_than_n :
    valid g3_defs g3_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true := by
  decide

/-- some elements match, valid minContains (expected: valid) -/
theorem g3_t6_some_elements_match_valid_mincontains :
    valid g3_defs g3_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨1, 0⟩)]) = true := by
  decide

/-- minContains=2 with contains — every case of this group holds together. -/
theorem g3_spec :
    valid g3_defs g3_schema (.arr []) = false ∧
    valid g3_defs g3_schema (.arr [(.num ⟨1, 0⟩)]) = false ∧
    valid g3_defs g3_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩)]) = false ∧
    valid g3_defs g3_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true ∧
    valid g3_defs g3_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true ∧
    valid g3_defs g3_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨1, 0⟩)]) = true :=
  ⟨g3_t1_empty_data, g3_t2_all_elements_match_invalid_mincontains, g3_t3_some_elements_match_invalid_mincontains, g3_t4_all_elements_match_valid_mincontains_exactly_as, g3_t5_all_elements_match_valid_mincontains_more_than_n, g3_t6_some_elements_match_valid_mincontains⟩

-- § g4: minContains=2 with contains with a decimal value

/-- Schema of group 4: minContains=2 with contains with a decimal value -/
def g4_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.minContains ⟨20, 1⟩)])

/-- `$defs` of group 4. -/
def g4_defs : Defs :=
  []

/-- one element matches, invalid minContains (expected: invalid) -/
theorem g4_t1_one_element_matches_invalid_mincontains :
    valid g4_defs g4_schema
      (.arr [(.num ⟨1, 0⟩)]) = false := by
  decide

/-- both elements match, valid minContains (expected: valid) -/
theorem g4_t2_both_elements_match_valid_mincontains :
    valid g4_defs g4_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true := by
  decide

/-- minContains=2 with contains with a decimal value — every case of this group holds together. -/
theorem g4_spec :
    valid g4_defs g4_schema (.arr [(.num ⟨1, 0⟩)]) = false ∧
    valid g4_defs g4_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true :=
  ⟨g4_t1_one_element_matches_invalid_mincontains, g4_t2_both_elements_match_valid_mincontains⟩

-- § g5: maxContains = minContains

/-- Schema of group 5: maxContains = minContains -/
def g5_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.maxContains ⟨2, 0⟩), (.minContains ⟨2, 0⟩)])

/-- `$defs` of group 5. -/
def g5_defs : Defs :=
  []

/-- empty data (expected: invalid) -/
theorem g5_t1_empty_data :
    valid g5_defs g5_schema
      (.arr []) = false := by
  decide

/-- all elements match, invalid minContains (expected: invalid) -/
theorem g5_t2_all_elements_match_invalid_mincontains :
    valid g5_defs g5_schema
      (.arr [(.num ⟨1, 0⟩)]) = false := by
  decide

/-- all elements match, invalid maxContains (expected: invalid) -/
theorem g5_t3_all_elements_match_invalid_maxcontains :
    valid g5_defs g5_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false := by
  decide

/-- all elements match, valid maxContains and minContains (expected: valid) -/
theorem g5_t4_all_elements_match_valid_maxcontains_and_mincont :
    valid g5_defs g5_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true := by
  decide

/-- maxContains = minContains — every case of this group holds together. -/
theorem g5_spec :
    valid g5_defs g5_schema (.arr []) = false ∧
    valid g5_defs g5_schema (.arr [(.num ⟨1, 0⟩)]) = false ∧
    valid g5_defs g5_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false ∧
    valid g5_defs g5_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = true :=
  ⟨g5_t1_empty_data, g5_t2_all_elements_match_invalid_mincontains, g5_t3_all_elements_match_invalid_maxcontains, g5_t4_all_elements_match_valid_maxcontains_and_mincont⟩

-- § g6: maxContains < minContains

/-- Schema of group 6: maxContains < minContains -/
def g6_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.maxContains ⟨1, 0⟩), (.minContains ⟨3, 0⟩)])

/-- `$defs` of group 6. -/
def g6_defs : Defs :=
  []

/-- empty data (expected: invalid) -/
theorem g6_t1_empty_data :
    valid g6_defs g6_schema
      (.arr []) = false := by
  decide

/-- invalid minContains (expected: invalid) -/
theorem g6_t2_invalid_mincontains :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩)]) = false := by
  decide

/-- invalid maxContains (expected: invalid) -/
theorem g6_t3_invalid_maxcontains :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false := by
  decide

/-- invalid maxContains and minContains (expected: invalid) -/
theorem g6_t4_invalid_maxcontains_and_mincontains :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false := by
  decide

/-- maxContains < minContains — every case of this group holds together. -/
theorem g6_spec :
    valid g6_defs g6_schema (.arr []) = false ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩)]) = false ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false :=
  ⟨g6_t1_empty_data, g6_t2_invalid_mincontains, g6_t3_invalid_maxcontains, g6_t4_invalid_maxcontains_and_mincontains⟩

-- § g7: minContains = 0

/-- Schema of group 7: minContains = 0 -/
def g7_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.minContains ⟨0, 0⟩)])

/-- `$defs` of group 7. -/
def g7_defs : Defs :=
  []

/-- empty data (expected: valid) -/
theorem g7_t1_empty_data :
    valid g7_defs g7_schema
      (.arr []) = true := by
  decide

/-- minContains = 0 makes contains always pass (expected: valid) -/
theorem g7_t2_mincontains_0_makes_contains_always_pass :
    valid g7_defs g7_schema
      (.arr [(.num ⟨2, 0⟩)]) = true := by
  decide

/-- minContains = 0 — every case of this group holds together. -/
theorem g7_spec :
    valid g7_defs g7_schema (.arr []) = true ∧
    valid g7_defs g7_schema (.arr [(.num ⟨2, 0⟩)]) = true :=
  ⟨g7_t1_empty_data, g7_t2_mincontains_0_makes_contains_always_pass⟩

-- § g8: minContains = 0 with maxContains

/-- Schema of group 8: minContains = 0 with maxContains -/
def g8_schema : Sch :=
  (.kws [(.contains (.kws [(.const (.num ⟨1, 0⟩))])), (.minContains ⟨0, 0⟩), (.maxContains ⟨1, 0⟩)])

/-- `$defs` of group 8. -/
def g8_defs : Defs :=
  []

/-- empty data (expected: valid) -/
theorem g8_t1_empty_data :
    valid g8_defs g8_schema
      (.arr []) = true := by
  decide

/-- not more than maxContains (expected: valid) -/
theorem g8_t2_not_more_than_maxcontains :
    valid g8_defs g8_schema
      (.arr [(.num ⟨1, 0⟩)]) = true := by
  decide

/-- too many (expected: invalid) -/
theorem g8_t3_too_many :
    valid g8_defs g8_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false := by
  decide

/-- minContains = 0 with maxContains — every case of this group holds together. -/
theorem g8_spec :
    valid g8_defs g8_schema (.arr []) = true ∧
    valid g8_defs g8_schema (.arr [(.num ⟨1, 0⟩)]) = true ∧
    valid g8_defs g8_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨1, 0⟩)]) = false :=
  ⟨g8_t1_empty_data, g8_t2_not_more_than_maxcontains, g8_t3_too_many⟩

end EinsteinOS.JsonSchema.Draft2020.MinContainsBound
