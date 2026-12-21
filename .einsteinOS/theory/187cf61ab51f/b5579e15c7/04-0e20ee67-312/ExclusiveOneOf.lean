/-!
# MODULE: exclusive_one_of
SOURCES: internal/jsonschema/testdata/draft2020-12/oneOf.json
Formalises draft 2020-12 `oneOf`: valid iff exactly one subschema is valid.

## Source semantics
- Exactly one valid branch → valid; zero or more than one → invalid.
- Sibling keywords (e.g. `type`) apply in addition to `oneOf`.
- Boolean branches count as always/never valid; `{}` is always valid; nested `oneOf` composes.

## Form template identifiers
JV → json_value (C++ variant: null/bool/number/string/array/object); Num → exact_decimal (m / 10^e);
Sch → schema node (tru/fls boolean schema, kws keyword object, one ctor per keyword);
ev → schema_validator::evaluate (returns validity + evaluated-property annotations);
valid → schema_validator::validate; Defs → $defs table; Re/Re.test → ecma_regex::search;
jeq → json_equal; Ty.has → type_matches; sib* → sibling-keyword lookup within one schema object.
Sch.oneOf → kw_one_of (count of valid branches == 1).
Each `-- § gN` section is one test group of the source file; `gN_spec` states the group's
description sentence (the conjunction of its cases) and `gN_tM` states each test sentence.
-/

namespace EinsteinOS.JsonSchema.Draft2020.ExclusiveOneOf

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


-- § g1: oneOf

/-- Schema of group 1: oneOf -/
def g1_schema : Sch :=
  (.kws [(.oneOf [(.kws [(.type [.integer])]), (.kws [(.minimum ⟨2, 0⟩)])])])

/-- `$defs` of group 1. -/
def g1_defs : Defs :=
  []

/-- first oneOf valid (expected: valid) -/
theorem g1_t1_first_oneof_valid :
    valid g1_defs g1_schema
      (.num ⟨1, 0⟩) = true := by
  decide

/-- second oneOf valid (expected: valid) -/
theorem g1_t2_second_oneof_valid :
    valid g1_defs g1_schema
      (.num ⟨25, 1⟩) = true := by
  decide

/-- both oneOf valid (expected: invalid) -/
theorem g1_t3_both_oneof_valid :
    valid g1_defs g1_schema
      (.num ⟨3, 0⟩) = false := by
  decide

/-- neither oneOf valid (expected: invalid) -/
theorem g1_t4_neither_oneof_valid :
    valid g1_defs g1_schema
      (.num ⟨15, 1⟩) = false := by
  decide

/-- oneOf — every case of this group holds together. -/
theorem g1_spec :
    valid g1_defs g1_schema (.num ⟨1, 0⟩) = true ∧
    valid g1_defs g1_schema (.num ⟨25, 1⟩) = true ∧
    valid g1_defs g1_schema (.num ⟨3, 0⟩) = false ∧
    valid g1_defs g1_schema (.num ⟨15, 1⟩) = false :=
  ⟨g1_t1_first_oneof_valid, g1_t2_second_oneof_valid, g1_t3_both_oneof_valid, g1_t4_neither_oneof_valid⟩

-- § g2: oneOf with base schema

/-- Schema of group 2: oneOf with base schema -/
def g2_schema : Sch :=
  (.kws [(.type [.string]), (.oneOf [(.kws [(.minLength 2)]), (.kws [(.maxLength 4)])])])

/-- `$defs` of group 2. -/
def g2_defs : Defs :=
  []

/-- mismatch base schema (expected: invalid) -/
theorem g2_t1_mismatch_base_schema :
    valid g2_defs g2_schema
      (.num ⟨3, 0⟩) = false := by
  decide

/-- one oneOf valid (expected: valid) -/
theorem g2_t2_one_oneof_valid :
    valid g2_defs g2_schema
      (.str "foobar") = true := by
  decide

/-- both oneOf valid (expected: invalid) -/
theorem g2_t3_both_oneof_valid :
    valid g2_defs g2_schema
      (.str "foo") = false := by
  decide

/-- oneOf with base schema — every case of this group holds together. -/
theorem g2_spec :
    valid g2_defs g2_schema (.num ⟨3, 0⟩) = false ∧
    valid g2_defs g2_schema (.str "foobar") = true ∧
    valid g2_defs g2_schema (.str "foo") = false :=
  ⟨g2_t1_mismatch_base_schema, g2_t2_one_oneof_valid, g2_t3_both_oneof_valid⟩

-- § g3: oneOf with boolean schemas, all true

/-- Schema of group 3: oneOf with boolean schemas, all true -/
def g3_schema : Sch :=
  (.kws [(.oneOf [.tru, .tru, .tru])])

/-- `$defs` of group 3. -/
def g3_defs : Defs :=
  []

/-- any value is invalid (expected: invalid) -/
theorem g3_t1_any_value_is_invalid :
    valid g3_defs g3_schema
      (.str "foo") = false := by
  decide

/-- oneOf with boolean schemas, all true — every case of this group holds together. -/
theorem g3_spec :
    valid g3_defs g3_schema (.str "foo") = false :=
  g3_t1_any_value_is_invalid

-- § g4: oneOf with boolean schemas, one true

/-- Schema of group 4: oneOf with boolean schemas, one true -/
def g4_schema : Sch :=
  (.kws [(.oneOf [.tru, .fls, .fls])])

/-- `$defs` of group 4. -/
def g4_defs : Defs :=
  []

/-- any value is valid (expected: valid) -/
theorem g4_t1_any_value_is_valid :
    valid g4_defs g4_schema
      (.str "foo") = true := by
  decide

/-- oneOf with boolean schemas, one true — every case of this group holds together. -/
theorem g4_spec :
    valid g4_defs g4_schema (.str "foo") = true :=
  g4_t1_any_value_is_valid

-- § g5: oneOf with boolean schemas, more than one true

/-- Schema of group 5: oneOf with boolean schemas, more than one true -/
def g5_schema : Sch :=
  (.kws [(.oneOf [.tru, .tru, .fls])])

/-- `$defs` of group 5. -/
def g5_defs : Defs :=
  []

/-- any value is invalid (expected: invalid) -/
theorem g5_t1_any_value_is_invalid :
    valid g5_defs g5_schema
      (.str "foo") = false := by
  decide

/-- oneOf with boolean schemas, more than one true — every case of this group holds together. -/
theorem g5_spec :
    valid g5_defs g5_schema (.str "foo") = false :=
  g5_t1_any_value_is_invalid

-- § g6: oneOf with boolean schemas, all false

/-- Schema of group 6: oneOf with boolean schemas, all false -/
def g6_schema : Sch :=
  (.kws [(.oneOf [.fls, .fls, .fls])])

/-- `$defs` of group 6. -/
def g6_defs : Defs :=
  []

/-- any value is invalid (expected: invalid) -/
theorem g6_t1_any_value_is_invalid :
    valid g6_defs g6_schema
      (.str "foo") = false := by
  decide

/-- oneOf with boolean schemas, all false — every case of this group holds together. -/
theorem g6_spec :
    valid g6_defs g6_schema (.str "foo") = false :=
  g6_t1_any_value_is_invalid

-- § g7: oneOf complex types

/-- Schema of group 7: oneOf complex types -/
def g7_schema : Sch :=
  (.kws [(.oneOf [(.kws [(.properties [("bar", (.kws [(.type [.integer])]))]), (.required ["bar"])]), (.kws [(.properties [("foo", (.kws [(.type [.string])]))]), (.required ["foo"])])])])

/-- `$defs` of group 7. -/
def g7_defs : Defs :=
  []

/-- first oneOf valid (complex) (expected: valid) -/
theorem g7_t1_first_oneof_valid_complex :
    valid g7_defs g7_schema
      (.obj [("bar", (.num ⟨2, 0⟩))]) = true := by
  decide

/-- second oneOf valid (complex) (expected: valid) -/
theorem g7_t2_second_oneof_valid_complex :
    valid g7_defs g7_schema
      (.obj [("foo", (.str "baz"))]) = true := by
  decide

/-- both oneOf valid (complex) (expected: invalid) -/
theorem g7_t3_both_oneof_valid_complex :
    valid g7_defs g7_schema
      (.obj [("foo", (.str "baz")), ("bar", (.num ⟨2, 0⟩))]) = false := by
  decide

/-- neither oneOf valid (complex) (expected: invalid) -/
theorem g7_t4_neither_oneof_valid_complex :
    valid g7_defs g7_schema
      (.obj [("foo", (.num ⟨2, 0⟩)), ("bar", (.str "quux"))]) = false := by
  decide

/-- oneOf complex types — every case of this group holds together. -/
theorem g7_spec :
    valid g7_defs g7_schema (.obj [("bar", (.num ⟨2, 0⟩))]) = true ∧
    valid g7_defs g7_schema (.obj [("foo", (.str "baz"))]) = true ∧
    valid g7_defs g7_schema (.obj [("foo", (.str "baz")), ("bar", (.num ⟨2, 0⟩))]) = false ∧
    valid g7_defs g7_schema (.obj [("foo", (.num ⟨2, 0⟩)), ("bar", (.str "quux"))]) = false :=
  ⟨g7_t1_first_oneof_valid_complex, g7_t2_second_oneof_valid_complex, g7_t3_both_oneof_valid_complex, g7_t4_neither_oneof_valid_complex⟩

-- § g8: oneOf with empty schema

/-- Schema of group 8: oneOf with empty schema -/
def g8_schema : Sch :=
  (.kws [(.oneOf [(.kws [(.type [.number])]), (.kws [])])])

/-- `$defs` of group 8. -/
def g8_defs : Defs :=
  []

/-- one valid - valid (expected: valid) -/
theorem g8_t1_one_valid_valid :
    valid g8_defs g8_schema
      (.str "foo") = true := by
  decide

/-- both valid - invalid (expected: invalid) -/
theorem g8_t2_both_valid_invalid :
    valid g8_defs g8_schema
      (.num ⟨123, 0⟩) = false := by
  decide

/-- oneOf with empty schema — every case of this group holds together. -/
theorem g8_spec :
    valid g8_defs g8_schema (.str "foo") = true ∧
    valid g8_defs g8_schema (.num ⟨123, 0⟩) = false :=
  ⟨g8_t1_one_valid_valid, g8_t2_both_valid_invalid⟩

-- § g9: oneOf with required

/-- Schema of group 9: oneOf with required -/
def g9_schema : Sch :=
  (.kws [(.type [.object]), (.oneOf [(.kws [(.required ["foo", "bar"])]), (.kws [(.required ["foo", "baz"])])])])

/-- `$defs` of group 9. -/
def g9_defs : Defs :=
  []

/-- both invalid - invalid (expected: invalid) -/
theorem g9_t1_both_invalid_invalid :
    valid g9_defs g9_schema
      (.obj [("bar", (.num ⟨2, 0⟩))]) = false := by
  decide

/-- first valid - valid (expected: valid) -/
theorem g9_t2_first_valid_valid :
    valid g9_defs g9_schema
      (.obj [("foo", (.num ⟨1, 0⟩)), ("bar", (.num ⟨2, 0⟩))]) = true := by
  decide

/-- second valid - valid (expected: valid) -/
theorem g9_t3_second_valid_valid :
    valid g9_defs g9_schema
      (.obj [("foo", (.num ⟨1, 0⟩)), ("baz", (.num ⟨3, 0⟩))]) = true := by
  decide

/-- both valid - invalid (expected: invalid) -/
theorem g9_t4_both_valid_invalid :
    valid g9_defs g9_schema
      (.obj [("foo", (.num ⟨1, 0⟩)), ("bar", (.num ⟨2, 0⟩)), ("baz", (.num ⟨3, 0⟩))]) = false := by
  decide

/-- oneOf with required — every case of this group holds together. -/
theorem g9_spec :
    valid g9_defs g9_schema (.obj [("bar", (.num ⟨2, 0⟩))]) = false ∧
    valid g9_defs g9_schema (.obj [("foo", (.num ⟨1, 0⟩)), ("bar", (.num ⟨2, 0⟩))]) = true ∧
    valid g9_defs g9_schema (.obj [("foo", (.num ⟨1, 0⟩)), ("baz", (.num ⟨3, 0⟩))]) = true ∧
    valid g9_defs g9_schema (.obj [("foo", (.num ⟨1, 0⟩)), ("bar", (.num ⟨2, 0⟩)), ("baz", (.num ⟨3, 0⟩))]) = false :=
  ⟨g9_t1_both_invalid_invalid, g9_t2_first_valid_valid, g9_t3_second_valid_valid, g9_t4_both_valid_invalid⟩

-- § g10: oneOf with missing optional property

/-- Schema of group 10: oneOf with missing optional property -/
def g10_schema : Sch :=
  (.kws [(.oneOf [(.kws [(.properties [("bar", .tru), ("baz", .tru)]), (.required ["bar"])]), (.kws [(.properties [("foo", .tru)]), (.required ["foo"])])])])

/-- `$defs` of group 10. -/
def g10_defs : Defs :=
  []

/-- first oneOf valid (expected: valid) -/
theorem g10_t1_first_oneof_valid :
    valid g10_defs g10_schema
      (.obj [("bar", (.num ⟨8, 0⟩))]) = true := by
  decide

/-- second oneOf valid (expected: valid) -/
theorem g10_t2_second_oneof_valid :
    valid g10_defs g10_schema
      (.obj [("foo", (.str "foo"))]) = true := by
  decide

/-- both oneOf valid (expected: invalid) -/
theorem g10_t3_both_oneof_valid :
    valid g10_defs g10_schema
      (.obj [("foo", (.str "foo")), ("bar", (.num ⟨8, 0⟩))]) = false := by
  decide

/-- neither oneOf valid (expected: invalid) -/
theorem g10_t4_neither_oneof_valid :
    valid g10_defs g10_schema
      (.obj [("baz", (.str "quux"))]) = false := by
  decide

/-- oneOf with missing optional property — every case of this group holds together. -/
theorem g10_spec :
    valid g10_defs g10_schema (.obj [("bar", (.num ⟨8, 0⟩))]) = true ∧
    valid g10_defs g10_schema (.obj [("foo", (.str "foo"))]) = true ∧
    valid g10_defs g10_schema (.obj [("foo", (.str "foo")), ("bar", (.num ⟨8, 0⟩))]) = false ∧
    valid g10_defs g10_schema (.obj [("baz", (.str "quux"))]) = false :=
  ⟨g10_t1_first_oneof_valid, g10_t2_second_oneof_valid, g10_t3_both_oneof_valid, g10_t4_neither_oneof_valid⟩

-- § g11: nested oneOf, to check validation semantics

/-- Schema of group 11: nested oneOf, to check validation semantics -/
def g11_schema : Sch :=
  (.kws [(.oneOf [(.kws [(.oneOf [(.kws [(.type [.null])])])])])])

/-- `$defs` of group 11. -/
def g11_defs : Defs :=
  []

/-- null is valid (expected: valid) -/
theorem g11_t1_null_is_valid :
    valid g11_defs g11_schema
      .null = true := by
  decide

/-- anything non-null is invalid (expected: invalid) -/
theorem g11_t2_anything_non_null_is_invalid :
    valid g11_defs g11_schema
      (.num ⟨123, 0⟩) = false := by
  decide

/-- nested oneOf, to check validation semantics — every case of this group holds together. -/
theorem g11_spec :
    valid g11_defs g11_schema .null = true ∧
    valid g11_defs g11_schema (.num ⟨123, 0⟩) = false :=
  ⟨g11_t1_null_is_valid, g11_t2_anything_non_null_is_invalid⟩

end EinsteinOS.JsonSchema.Draft2020.ExclusiveOneOf
