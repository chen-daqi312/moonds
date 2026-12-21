/-!
# MODULE: array_items_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/items.json
Formalises draft 2020-12 `items` (with `prefixItems` interaction, boolean schemas, `$ref`/`$defs` nesting): each test sentence is a decided theorem.

## Source semantics
- `items` validates every array element at index ≥ the sibling `prefixItems` length; non-arrays (including JS pseudo-arrays) are ignored.
- `items: true` accepts any array; `items: false` rejects any non-empty array beyond the prefix.
- Only the `prefixItems` of the same schema object shifts the start index; one inside `allOf` does not.
- `$ref: #/$defs/x` resolves against the root `$defs`; nested arrays are validated recursively.

## Form template identifiers
JV → json_value (C++ variant: null/bool/number/string/array/object); Num → exact_decimal (m / 10^e);
Sch → schema node (tru/fls boolean schema, kws keyword object, one ctor per keyword);
ev → schema_validator::evaluate (returns validity + evaluated-property annotations);
valid → schema_validator::validate; Defs → $defs table; Re/Re.test → ecma_regex::search;
jeq → json_equal; Ty.has → type_matches; sib* → sibling-keyword lookup within one schema object.
Sch.items → kw_items; sibPrefixLen → prefix offset; Sch.ref + Defs → ref_resolver.
Each `-- § gN` section is one test group of the source file; `gN_spec` states the group's
description sentence (the conjunction of its cases) and `gN_tM` states each test sentence.
-/

namespace EinsteinOS.JsonSchema.Draft2020.ArrayItemsValidation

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


-- § g1: a schema given for items

/-- Schema of group 1: a schema given for items -/
def g1_schema : Sch :=
  (.kws [(.items (.kws [(.type [.integer])]))])

/-- `$defs` of group 1. -/
def g1_defs : Defs :=
  []

/-- valid items (expected: valid) -/
theorem g1_t1_valid_items :
    valid g1_defs g1_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩)]) = true := by
  decide

/-- wrong type of items (expected: invalid) -/
theorem g1_t2_wrong_type_of_items :
    valid g1_defs g1_schema
      (.arr [(.num ⟨1, 0⟩), (.str "x")]) = false := by
  decide

/-- ignores non-arrays (expected: valid) -/
theorem g1_t3_ignores_non_arrays :
    valid g1_defs g1_schema
      (.obj [("foo", (.str "bar"))]) = true := by
  decide

/-- JavaScript pseudo-array is valid (expected: valid) -/
theorem g1_t4_javascript_pseudo_array_is_valid :
    valid g1_defs g1_schema
      (.obj [("0", (.str "invalid")), ("length", (.num ⟨1, 0⟩))]) = true := by
  decide

/-- a schema given for items — every case of this group holds together. -/
theorem g1_spec :
    valid g1_defs g1_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩)]) = true ∧
    valid g1_defs g1_schema (.arr [(.num ⟨1, 0⟩), (.str "x")]) = false ∧
    valid g1_defs g1_schema (.obj [("foo", (.str "bar"))]) = true ∧
    valid g1_defs g1_schema (.obj [("0", (.str "invalid")), ("length", (.num ⟨1, 0⟩))]) = true :=
  ⟨g1_t1_valid_items, g1_t2_wrong_type_of_items, g1_t3_ignores_non_arrays, g1_t4_javascript_pseudo_array_is_valid⟩

-- § g2: items with boolean schema (true)

/-- Schema of group 2: items with boolean schema (true) -/
def g2_schema : Sch :=
  (.kws [(.items .tru)])

/-- `$defs` of group 2. -/
def g2_defs : Defs :=
  []

/-- any array is valid (expected: valid) -/
theorem g2_t1_any_array_is_valid :
    valid g2_defs g2_schema
      (.arr [(.num ⟨1, 0⟩), (.str "foo"), (.bool true)]) = true := by
  decide

/-- empty array is valid (expected: valid) -/
theorem g2_t2_empty_array_is_valid :
    valid g2_defs g2_schema
      (.arr []) = true := by
  decide

/-- items with boolean schema (true) — every case of this group holds together. -/
theorem g2_spec :
    valid g2_defs g2_schema (.arr [(.num ⟨1, 0⟩), (.str "foo"), (.bool true)]) = true ∧
    valid g2_defs g2_schema (.arr []) = true :=
  ⟨g2_t1_any_array_is_valid, g2_t2_empty_array_is_valid⟩

-- § g3: items with boolean schema (false)

/-- Schema of group 3: items with boolean schema (false) -/
def g3_schema : Sch :=
  (.kws [(.items .fls)])

/-- `$defs` of group 3. -/
def g3_defs : Defs :=
  []

/-- any non-empty array is invalid (expected: invalid) -/
theorem g3_t1_any_non_empty_array_is_invalid :
    valid g3_defs g3_schema
      (.arr [(.num ⟨1, 0⟩), (.str "foo"), (.bool true)]) = false := by
  decide

/-- empty array is valid (expected: valid) -/
theorem g3_t2_empty_array_is_valid :
    valid g3_defs g3_schema
      (.arr []) = true := by
  decide

/-- items with boolean schema (false) — every case of this group holds together. -/
theorem g3_spec :
    valid g3_defs g3_schema (.arr [(.num ⟨1, 0⟩), (.str "foo"), (.bool true)]) = false ∧
    valid g3_defs g3_schema (.arr []) = true :=
  ⟨g3_t1_any_non_empty_array_is_invalid, g3_t2_empty_array_is_valid⟩

-- § g4: items and subitems

/-- Schema of group 4: items and subitems -/
def g4_schema : Sch :=
  (.kws [(.type [.array]), (.items .fls), (.prefixItems [(.kws [(.ref "item")]), (.kws [(.ref "item")]), (.kws [(.ref "item")])])])

/-- `$defs` of group 4. -/
def g4_defs : Defs :=
  [("item", (.kws [(.type [.array]), (.items .fls), (.prefixItems [(.kws [(.ref "sub-item")]), (.kws [(.ref "sub-item")])])])), ("sub-item", (.kws [(.type [.object]), (.required ["foo"])]))]

/-- valid items (expected: valid) -/
theorem g4_t1_valid_items :
    valid g4_defs g4_schema
      (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = true := by
  decide

/-- too many items (expected: invalid) -/
theorem g4_t2_too_many_items :
    valid g4_defs g4_schema
      (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by
  decide

/-- too many sub-items (expected: invalid) -/
theorem g4_t3_too_many_sub_items :
    valid g4_defs g4_schema
      (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by
  decide

/-- wrong item (expected: invalid) -/
theorem g4_t4_wrong_item :
    valid g4_defs g4_schema
      (.arr [(.obj [("foo", .null)]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by
  decide

/-- wrong sub-item (expected: invalid) -/
theorem g4_t5_wrong_sub_item :
    valid g4_defs g4_schema
      (.arr [(.arr [(.obj []), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by
  decide

/-- fewer items is valid (expected: valid) -/
theorem g4_t6_fewer_items_is_valid :
    valid g4_defs g4_schema
      (.arr [(.arr [(.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)])])]) = true := by
  decide

/-- items and subitems — every case of this group holds together. -/
theorem g4_spec :
    valid g4_defs g4_schema (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = true ∧
    valid g4_defs g4_schema (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false ∧
    valid g4_defs g4_schema (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false ∧
    valid g4_defs g4_schema (.arr [(.obj [("foo", .null)]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false ∧
    valid g4_defs g4_schema (.arr [(.arr [(.obj []), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false ∧
    valid g4_defs g4_schema (.arr [(.arr [(.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)])])]) = true :=
  ⟨g4_t1_valid_items, g4_t2_too_many_items, g4_t3_too_many_sub_items, g4_t4_wrong_item, g4_t5_wrong_sub_item, g4_t6_fewer_items_is_valid⟩

-- § g5: nested items

/-- Schema of group 5: nested items -/
def g5_schema : Sch :=
  (.kws [(.type [.array]), (.items (.kws [(.type [.array]), (.items (.kws [(.type [.array]), (.items (.kws [(.type [.array]), (.items (.kws [(.type [.number])]))]))]))]))])

/-- `$defs` of group 5. -/
def g5_defs : Defs :=
  []

/-- valid nested array (expected: valid) -/
theorem g5_t1_valid_nested_array :
    valid g5_defs g5_schema
      (.arr [(.arr [(.arr [(.arr [(.num ⟨1, 0⟩)])]), (.arr [(.arr [(.num ⟨2, 0⟩)]), (.arr [(.num ⟨3, 0⟩)])])]), (.arr [(.arr [(.arr [(.num ⟨4, 0⟩)]), (.arr [(.num ⟨5, 0⟩)]), (.arr [(.num ⟨6, 0⟩)])])])]) = true := by
  decide

/-- nested array with invalid type (expected: invalid) -/
theorem g5_t2_nested_array_with_invalid_type :
    valid g5_defs g5_schema
      (.arr [(.arr [(.arr [(.arr [(.str "1")])]), (.arr [(.arr [(.num ⟨2, 0⟩)]), (.arr [(.num ⟨3, 0⟩)])])]), (.arr [(.arr [(.arr [(.num ⟨4, 0⟩)]), (.arr [(.num ⟨5, 0⟩)]), (.arr [(.num ⟨6, 0⟩)])])])]) = false := by
  decide

/-- not deep enough (expected: invalid) -/
theorem g5_t3_not_deep_enough :
    valid g5_defs g5_schema
      (.arr [(.arr [(.arr [(.num ⟨1, 0⟩)]), (.arr [(.num ⟨2, 0⟩)]), (.arr [(.num ⟨3, 0⟩)])]), (.arr [(.arr [(.num ⟨4, 0⟩)]), (.arr [(.num ⟨5, 0⟩)]), (.arr [(.num ⟨6, 0⟩)])])]) = false := by
  decide

/-- nested items — every case of this group holds together. -/
theorem g5_spec :
    valid g5_defs g5_schema (.arr [(.arr [(.arr [(.arr [(.num ⟨1, 0⟩)])]), (.arr [(.arr [(.num ⟨2, 0⟩)]), (.arr [(.num ⟨3, 0⟩)])])]), (.arr [(.arr [(.arr [(.num ⟨4, 0⟩)]), (.arr [(.num ⟨5, 0⟩)]), (.arr [(.num ⟨6, 0⟩)])])])]) = true ∧
    valid g5_defs g5_schema (.arr [(.arr [(.arr [(.arr [(.str "1")])]), (.arr [(.arr [(.num ⟨2, 0⟩)]), (.arr [(.num ⟨3, 0⟩)])])]), (.arr [(.arr [(.arr [(.num ⟨4, 0⟩)]), (.arr [(.num ⟨5, 0⟩)]), (.arr [(.num ⟨6, 0⟩)])])])]) = false ∧
    valid g5_defs g5_schema (.arr [(.arr [(.arr [(.num ⟨1, 0⟩)]), (.arr [(.num ⟨2, 0⟩)]), (.arr [(.num ⟨3, 0⟩)])]), (.arr [(.arr [(.num ⟨4, 0⟩)]), (.arr [(.num ⟨5, 0⟩)]), (.arr [(.num ⟨6, 0⟩)])])]) = false :=
  ⟨g5_t1_valid_nested_array, g5_t2_nested_array_with_invalid_type, g5_t3_not_deep_enough⟩

-- § g6: prefixItems with no additional items allowed

/-- Schema of group 6: prefixItems with no additional items allowed -/
def g6_schema : Sch :=
  (.kws [(.prefixItems [(.kws []), (.kws []), (.kws [])]), (.items .fls)])

/-- `$defs` of group 6. -/
def g6_defs : Defs :=
  []

/-- empty array (expected: valid) -/
theorem g6_t1_empty_array :
    valid g6_defs g6_schema
      (.arr []) = true := by
  decide

/-- fewer number of items present (1) (expected: valid) -/
theorem g6_t2_fewer_number_of_items_present_1 :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩)]) = true := by
  decide

/-- fewer number of items present (2) (expected: valid) -/
theorem g6_t3_fewer_number_of_items_present_2 :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩)]) = true := by
  decide

/-- equal number of items present (expected: valid) -/
theorem g6_t4_equal_number_of_items_present :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩)]) = true := by
  decide

/-- additional items are not permitted (expected: invalid) -/
theorem g6_t5_additional_items_are_not_permitted :
    valid g6_defs g6_schema
      (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩), (.num ⟨4, 0⟩)]) = false := by
  decide

/-- prefixItems with no additional items allowed — every case of this group holds together. -/
theorem g6_spec :
    valid g6_defs g6_schema (.arr []) = true ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩)]) = true ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩)]) = true ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩)]) = true ∧
    valid g6_defs g6_schema (.arr [(.num ⟨1, 0⟩), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩), (.num ⟨4, 0⟩)]) = false :=
  ⟨g6_t1_empty_array, g6_t2_fewer_number_of_items_present_1, g6_t3_fewer_number_of_items_present_2, g6_t4_equal_number_of_items_present, g6_t5_additional_items_are_not_permitted⟩

-- § g7: items does not look in applicators, valid case

/-- Schema of group 7: items does not look in applicators, valid case -/
def g7_schema : Sch :=
  (.kws [(.allOf [(.kws [(.prefixItems [(.kws [(.minimum ⟨3, 0⟩)])])])]), (.items (.kws [(.minimum ⟨5, 0⟩)]))])

/-- `$defs` of group 7. -/
def g7_defs : Defs :=
  []

/-- prefixItems in allOf does not constrain items, invalid case (expected: invalid) -/
theorem g7_t1_prefixitems_in_allof_does_not_constrain_items_in :
    valid g7_defs g7_schema
      (.arr [(.num ⟨3, 0⟩), (.num ⟨5, 0⟩)]) = false := by
  decide

/-- prefixItems in allOf does not constrain items, valid case (expected: valid) -/
theorem g7_t2_prefixitems_in_allof_does_not_constrain_items_va :
    valid g7_defs g7_schema
      (.arr [(.num ⟨5, 0⟩), (.num ⟨5, 0⟩)]) = true := by
  decide

/-- items does not look in applicators, valid case — every case of this group holds together. -/
theorem g7_spec :
    valid g7_defs g7_schema (.arr [(.num ⟨3, 0⟩), (.num ⟨5, 0⟩)]) = false ∧
    valid g7_defs g7_schema (.arr [(.num ⟨5, 0⟩), (.num ⟨5, 0⟩)]) = true :=
  ⟨g7_t1_prefixitems_in_allof_does_not_constrain_items_in, g7_t2_prefixitems_in_allof_does_not_constrain_items_va⟩

-- § g8: prefixItems validation adjusts the starting index for items

/-- Schema of group 8: prefixItems validation adjusts the starting index for items -/
def g8_schema : Sch :=
  (.kws [(.prefixItems [(.kws [(.type [.string])])]), (.items (.kws [(.type [.integer])]))])

/-- `$defs` of group 8. -/
def g8_defs : Defs :=
  []

/-- valid items (expected: valid) -/
theorem g8_t1_valid_items :
    valid g8_defs g8_schema
      (.arr [(.str "x"), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩)]) = true := by
  decide

/-- wrong type of second item (expected: invalid) -/
theorem g8_t2_wrong_type_of_second_item :
    valid g8_defs g8_schema
      (.arr [(.str "x"), (.str "y")]) = false := by
  decide

/-- prefixItems validation adjusts the starting index for items — every case of this group holds together. -/
theorem g8_spec :
    valid g8_defs g8_schema (.arr [(.str "x"), (.num ⟨2, 0⟩), (.num ⟨3, 0⟩)]) = true ∧
    valid g8_defs g8_schema (.arr [(.str "x"), (.str "y")]) = false :=
  ⟨g8_t1_valid_items, g8_t2_wrong_type_of_second_item⟩

-- § g9: items with heterogeneous array

/-- Schema of group 9: items with heterogeneous array -/
def g9_schema : Sch :=
  (.kws [(.prefixItems [(.kws [])]), (.items .fls)])

/-- `$defs` of group 9. -/
def g9_defs : Defs :=
  []

/-- heterogeneous invalid instance (expected: invalid) -/
theorem g9_t1_heterogeneous_invalid_instance :
    valid g9_defs g9_schema
      (.arr [(.str "foo"), (.str "bar"), (.num ⟨37, 0⟩)]) = false := by
  decide

/-- valid instance (expected: valid) -/
theorem g9_t2_valid_instance :
    valid g9_defs g9_schema
      (.arr [.null]) = true := by
  decide

/-- items with heterogeneous array — every case of this group holds together. -/
theorem g9_spec :
    valid g9_defs g9_schema (.arr [(.str "foo"), (.str "bar"), (.num ⟨37, 0⟩)]) = false ∧
    valid g9_defs g9_schema (.arr [.null]) = true :=
  ⟨g9_t1_heterogeneous_invalid_instance, g9_t2_valid_instance⟩

-- § g10: items with null instance elements

/-- Schema of group 10: items with null instance elements -/
def g10_schema : Sch :=
  (.kws [(.items (.kws [(.type [.null])]))])

/-- `$defs` of group 10. -/
def g10_defs : Defs :=
  []

/-- allows null elements (expected: valid) -/
theorem g10_t1_allows_null_elements :
    valid g10_defs g10_schema
      (.arr [.null]) = true := by
  decide

/-- items with null instance elements — every case of this group holds together. -/
theorem g10_spec :
    valid g10_defs g10_schema (.arr [.null]) = true :=
  g10_t1_allows_null_elements

end EinsteinOS.JsonSchema.Draft2020.ArrayItemsValidation
