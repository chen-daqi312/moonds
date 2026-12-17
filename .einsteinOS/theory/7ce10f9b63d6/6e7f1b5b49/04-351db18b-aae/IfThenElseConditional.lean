/-!
# MODULE: if_then_else_conditional
SOURCES: internal/jsonschema/testdata/draft2020-12/if-then-else.json
Conditional application: the outcome of `if` selects whether `then` or `else` is applied; the three keywords act only as a group inside one schema object.

## Source semantics
- Without `if`, `then` and `else` are ignored and a lone `if` never fails. (`ite_without_if`)
- When the instance satisfies `if`, the result is `then` (with the annotations of `if`). (`ite_if_valid`)
- When the instance fails `if`, the result is `else`; `if`’s failure is never reported. (`ite_if_invalid`)
- Boolean schema `true` as `if` always selects `then`. (`ite_if_tt`)
- Boolean schema `false` as `if` always selects `else`. (`ite_if_ff`)
- An absent branch is vacuously valid. (`ite_absent_branch`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.IfThenElse
-- § Core model (shared, self-contained; identical in every module of this chunk)

/-- A JSON instance. Numbers are exact rationals `n / d` (`d > 0`), so `1`, `1.0` and `2/2`
    denote the same number and `1e308` is represented without rounding. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Integer literal helper. -/
abbrev JVal.int (n : Int) : JVal := .num n 1

mutual
/-- JSON equality: numbers by value, objects as unordered maps (equal size and every key of
    the left side present with an equal value on the right). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n d, .num m e => n * (e : Int) == m * (d : Int)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqL xs ys
  | .obj a, .obj b => a.length == b.length && jeqO a b
  | _, _ => false
/-- Pointwise list equality. -/
def jeqL : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqL xs ys
  | _, _ => false
/-- Every member of the left object appears, equal, in the right object. -/
def jeqO : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, b => (match jlookup k b with | some w => jeq v w | none => false) && jeqO r b
/-- Member lookup by key. -/
def jlookup (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k == k' then some v else jlookup k r
end

/-- JSON Schema primitive type names (`integer` is a number with zero fractional part). -/
inductive Ty where
  | null | boolean | integer | number | string | array | object

/-- Membership of an instance in a primitive type. -/
def Ty.has : Ty → JVal → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .integer, .num n d => n % (d : Int) == 0
  | .number, .num _ _ => true
  | .string, .str _ => true
  | .array, .arr _ => true
  | .object, .obj _ => true
  | _, _ => false

/-- ECMA-262 regular expressions restricted to the constructs used by the test-suite:
    literal characters, `.` (any char except line terminator), character ranges,
    concatenation, alternation and Kleene star. -/
inductive Re where
  | none | eps | chr (c : Char) | any | range (lo hi : Char)
  | cat (a b : Re) | alt (a b : Re) | star (a : Re)

/-- Smart concatenation (keeps derivatives small). -/
def Re.cat' : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .cat a b

/-- Smart alternation. -/
def Re.alt' : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => .alt a b

/-- Does the expression accept the empty word? -/
def Re.nullable : Re → Bool
  | .eps => true
  | .star _ => true
  | .cat a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | _ => false

/-- Brzozowski derivative. -/
def Re.deriv (c : Char) : Re → Re
  | .none => .none
  | .eps => .none
  | .chr x => if c == x then .eps else .none
  | .any => if c == '\n' || c == '\r' then .none else .eps
  | .range lo hi => if lo.toNat ≤ c.toNat && c.toNat ≤ hi.toNat then .eps else .none
  | .cat a b =>
      if a.nullable then Re.alt' (Re.cat' (a.deriv c) b) (b.deriv c) else Re.cat' (a.deriv c) b
  | .alt a b => Re.alt' (a.deriv c) (b.deriv c)
  | .star a => Re.cat' (a.deriv c) (.star a)

/-- Whole-word acceptance. -/
def Re.accepts (r : Re) (w : List Char) : Bool :=
  (w.foldl (fun r c => r.deriv c) r).nullable

/-- A `pattern`: JSON Schema regexes are **not anchored** unless `^` / `$` are written. -/
structure Pat where
  bol : Bool
  re : Re
  eol : Bool

/-- `.*` -/
abbrev Re.dotStar : Re := .star .any

/-- Unanchored search semantics of a pattern. -/
def Pat.test (p : Pat) (s : String) : Bool :=
  let r := if p.bol then p.re else Re.cat .dotStar p.re
  let r := if p.eol then r else Re.cat r .dotStar
  r.accepts s.toList

/-- A schema. A schema *object* is `all [k₁, …, kₙ]`, one entry per keyword (or keyword
    group: `if/then/else`, `prefixItems/items`, `contains/minContains/maxContains`,
    `properties/patternProperties/additionalProperties` are each one group because the
    specification makes those keywords interact). `allOf` is also `all`. Boolean schemas
    are `tt` / `ff`. `unevaluatedProperties` is listed last in its schema object. -/
inductive Schema where
  | tt | ff
  | all (ss : List Schema)
  | type (ts : List Ty)
  | const (v : JVal)
  | enum (vs : List JVal)
  | minimum (n : Int) (d : Nat)
  | maximum (n : Int) (d : Nat)
  | exclusiveMaximum (n : Int) (d : Nat)
  | multipleOf (n : Int) (d : Nat)
  | minLength (k : Nat)
  | maxLength (k : Nat)
  | pattern (p : Pat)
  | ite (i t e : Option Schema)
  | not (s : Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | items (pre : List Schema) (rest : Option Schema)
  | minItems (k : Nat)
  | maxItems (k : Nat)
  | contains (c : Option Schema) (minC maxC : Option Nat)
  | required (ks : List String)
  | maxProperties (k : Nat)
  | props (named : List (String × Schema)) (pats : List (Pat × Schema)) (addl : Option Schema)
  | propertyNames (s : Schema)
  | unevaluatedProperties (s : Schema)

/-- Count of instance-array elements satisfying a Boolean test. -/
def countB (f : JVal → Bool) : List JVal → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + countB f xs

mutual
/-- Validation with annotation collection. `ev s v acc` is `none` when `v` is invalid
    against `s`, otherwise `some acc'` where `acc'` extends `acc` with the property names
    of `v` that `s` evaluated (the annotation `unevaluatedProperties` consumes). -/
def ev : Schema → JVal → List String → Option (List String)
  | .tt, _, acc => some acc
  | .ff, _, _ => none
  | .all ss, v, acc => evAll ss v acc
  | .type ts, v, acc => if ts.any (·.has v) then some acc else none
  | .const c, v, acc => if jeq c v then some acc else none
  | .enum cs, v, acc => if cs.any (jeq · v) then some acc else none
  | .minimum qn qd, v, acc => match v with
      | .num n d => if qn * (d : Int) ≤ n * (qd : Int) then some acc else none
      | _ => some acc
  | .maximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) ≤ qn * (d : Int) then some acc else none
      | _ => some acc
  | .exclusiveMaximum qn qd, v, acc => match v with
      | .num n d => if n * (qd : Int) < qn * (d : Int) then some acc else none
      | _ => some acc
  | .multipleOf qn qd, v, acc => match v with
      | .num n d => if (n * (qd : Int)) % ((d : Int) * qn) == 0 then some acc else none
      | _ => some acc
  | .minLength k, v, acc => match v with
      | .str s => if k ≤ s.length then some acc else none
      | _ => some acc
  | .maxLength k, v, acc => match v with
      | .str s => if s.length ≤ k then some acc else none
      | _ => some acc
  | .pattern p, v, acc => match v with
      | .str s => if p.test s then some acc else none
      | _ => some acc
  | .ite i t e, v, acc => match i with
      | none => some acc
      | some i => match ev i v acc with
        | some acc' => evOpt t v acc'
        | none => evOpt e v acc
  | .not s, v, acc => match ev s v [] with
      | some _ => none
      | none => some acc
  | .anyOf ss, v, acc => let r := evCount ss v acc; if 1 ≤ r.1 then some r.2 else none
  | .oneOf ss, v, acc => let r := evCount ss v acc; if r.1 == 1 then some r.2 else none
  | .items pre rest, v, acc => match v with
      | .arr xs => let r := evPre pre xs
          if r.1 && evRest rest r.2 then some acc else none
      | _ => some acc
  | .minItems k, v, acc => match v with
      | .arr xs => if k ≤ xs.length then some acc else none
      | _ => some acc
  | .maxItems k, v, acc => match v with
      | .arr xs => if xs.length ≤ k then some acc else none
      | _ => some acc
  | .contains c mn mx, v, acc => match v with
      | .arr xs => match c with
        | none => some acc
        | some c => let n := countB (fun x => (ev c x []).isSome) xs
            if mn.getD 1 ≤ n && mx.all (n ≤ ·) then some acc else none
      | _ => some acc
  | .required ks, v, acc => match v with
      | .obj kvs => if ks.all (fun k => (jlookup k kvs).isSome) then some acc else none
      | _ => some acc
  | .maxProperties k, v, acc => match v with
      | .obj kvs => if kvs.length ≤ k then some acc else none
      | _ => some acc
  | .props named pats addl, v, acc => match v with
      | .obj kvs => kvs.foldl (fun st kv => match st with
          | none => none
          | some acc =>
            let a := evNamed named kv.1 kv.2
            let b := evPats pats kv.1 kv.2
            if a.isSome || b.isSome then
              (if a.getD true && b.getD true then some (kv.1 :: acc) else none)
            else if addl.isSome then
              (if (evOpt addl kv.2 []).isSome then some (kv.1 :: acc) else none)
            else some acc) (some acc)
      | _ => some acc
  | .propertyNames s, v, acc => match v with
      | .obj kvs => if kvs.all (fun kv => (ev s (.str kv.1) []).isSome) then some acc else none
      | _ => some acc
  | .unevaluatedProperties s, v, acc => match v with
      | .obj kvs =>
          if kvs.all (fun kv => acc.contains kv.1 || (ev s kv.2 []).isSome)
          then some (acc ++ kvs.map (·.1)) else none
      | _ => some acc
/-- Absent subschema is neutral. -/
def evOpt : Option Schema → JVal → List String → Option (List String)
  | none, _, acc => some acc
  | some s, v, acc => ev s v acc
/-- Conjunction, threading annotations left to right. -/
def evAll : List Schema → JVal → List String → Option (List String)
  | [], _, acc => some acc
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => evAll ss v acc'
      | none => none
/-- Number of succeeding subschemas, with annotations of every succeeding one. -/
def evCount : List Schema → JVal → List String → Nat × List String
  | [], _, acc => (0, acc)
  | s :: ss, v, acc => match ev s v acc with
      | some acc' => let r := evCount ss v acc'; (r.1 + 1, r.2)
      | none => evCount ss v acc
/-- `prefixItems`: positional validation; returns the elements past the prefix. -/
def evPre : List Schema → List JVal → Bool × List JVal
  | [], xs => (true, xs)
  | _ :: _, [] => (true, [])
  | s :: ss, x :: xs => let r := evPre ss xs; ((ev s x []).isSome && r.1, r.2)
/-- `items`: every element past the prefix. -/
def evRest : Option Schema → List JVal → Bool
  | none, _ => true
  | some s, xs => xs.all (fun x => (ev s x []).isSome)
/-- `properties` for one member: `none` = no entry with this name; `some ok` otherwise. -/
def evNamed : List (String × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (n, s) :: r, k, v =>
      let rest := evNamed r k v
      if n == k then some ((ev s v []).isSome && rest.getD true) else rest
/-- `patternProperties` for one member: every matching pattern's schema must hold. -/
def evPats : List (Pat × Schema) → String → JVal → Option Bool
  | [], _, _ => none
  | (p, s) :: r, k, v =>
      let rest := evPats r k v
      if p.test k then some ((ev s v []).isSome && rest.getD true) else rest
end

/-- Top-level validity. -/
def valid (s : Schema) (v : JVal) : Bool := (ev s v []).isSome

-- § Keyword semantics (one lemma per source-semantics sentence)
/-- Without `if`, `then` and `else` are ignored and a lone `if` never fails. -/
theorem ite_without_if (t e : Option Schema) (v : JVal) (acc : List String) :
    ev (.ite none t e) v acc = some acc := by simp [ev]

/-- When the instance satisfies `if`, the result is `then` (with the annotations of `if`). -/
theorem ite_if_valid (i : Schema) (t e : Option Schema) (v : JVal) (acc a : List String)
    (h : ev i v acc = some a) : ev (.ite (some i) t e) v acc = evOpt t v a := by simp [ev, h]

/-- When the instance fails `if`, the result is `else`; `if`’s failure is never reported. -/
theorem ite_if_invalid (i : Schema) (t e : Option Schema) (v : JVal) (acc : List String)
    (h : ev i v acc = none) : ev (.ite (some i) t e) v acc = evOpt e v acc := by simp [ev, h]

/-- Boolean schema `true` as `if` always selects `then`. -/
theorem ite_if_tt (t e : Option Schema) (v : JVal) (acc : List String) :
    ev (.ite (some .tt) t e) v acc = evOpt t v acc := by simp [ev]

/-- Boolean schema `false` as `if` always selects `else`. -/
theorem ite_if_ff (t e : Option Schema) (v : JVal) (acc : List String) :
    ev (.ite (some .ff) t e) v acc = evOpt e v acc := by simp [ev]

/-- An absent branch is vacuously valid. -/
theorem ite_absent_branch (i : Schema) (v : JVal) :
    valid (.ite (some i) none none) v = true := by
  unfold valid; cases h : ev i v [] <;> simp [ev, evOpt, h]

-- § Group 1: ignore if without then or else
/-- Schema of group 1, "ignore if without then or else".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"const": 0}}` -/
def schema_g1 : Schema :=
  (.all [.ite (some (.all [.const (.int 0)])) none none])

/-- "ignore if without then or else" — "valid when valid against lone if": instance `0` is valid. -/
theorem ite_g1_t1 :
    valid schema_g1 (.int 0) = true := by decide +kernel

/-- "ignore if without then or else" — "valid when invalid against lone if": instance `"hello"` is valid. -/
theorem ite_g1_t2 :
    valid schema_g1 (.str "hello") = true := by decide +kernel

-- § Group 2: ignore then without if
/-- Schema of group 2, "ignore then without if".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "then": {"const": 0}}` -/
def schema_g2 : Schema :=
  (.all [.ite none (some (.all [.const (.int 0)])) none])

/-- "ignore then without if" — "valid when valid against lone then": instance `0` is valid. -/
theorem ite_g2_t1 :
    valid schema_g2 (.int 0) = true := by decide +kernel

/-- "ignore then without if" — "valid when invalid against lone then": instance `"hello"` is valid. -/
theorem ite_g2_t2 :
    valid schema_g2 (.str "hello") = true := by decide +kernel

-- § Group 3: ignore else without if
/-- Schema of group 3, "ignore else without if".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "else": {"const": 0}}` -/
def schema_g3 : Schema :=
  (.all [.ite none none (some (.all [.const (.int 0)]))])

/-- "ignore else without if" — "valid when valid against lone else": instance `0` is valid. -/
theorem ite_g3_t1 :
    valid schema_g3 (.int 0) = true := by decide +kernel

/-- "ignore else without if" — "valid when invalid against lone else": instance `"hello"` is valid. -/
theorem ite_g3_t2 :
    valid schema_g3 (.str "hello") = true := by decide +kernel

-- § Group 4: if and then without else
/-- Schema of group 4, "if and then without else".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"exclusiveMaximum": 0}, "then": {"minimum": -10}}` -/
def schema_g4 : Schema :=
  (.all [.ite (some (.all [.exclusiveMaximum 0 1])) (some (.all [.minimum (-10) 1])) none])

/-- "if and then without else" — "valid through then": instance `-1` is valid. -/
theorem ite_g4_t1 :
    valid schema_g4 (.int (-1)) = true := by decide +kernel

/-- "if and then without else" — "invalid through then": instance `-100` is invalid. -/
theorem ite_g4_t2 :
    valid schema_g4 (.int (-100)) = false := by decide +kernel

/-- "if and then without else" — "valid when if test fails": instance `3` is valid. -/
theorem ite_g4_t3 :
    valid schema_g4 (.int 3) = true := by decide +kernel

-- § Group 5: if and else without then
/-- Schema of group 5, "if and else without then".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"exclusiveMaximum": 0}, "else": {"multipleOf": 2}}` -/
def schema_g5 : Schema :=
  (.all [.ite (some (.all [.exclusiveMaximum 0 1])) none (some (.all [.multipleOf 2 1]))])

/-- "if and else without then" — "valid when if test passes": instance `-1` is valid. -/
theorem ite_g5_t1 :
    valid schema_g5 (.int (-1)) = true := by decide +kernel

/-- "if and else without then" — "valid through else": instance `4` is valid. -/
theorem ite_g5_t2 :
    valid schema_g5 (.int 4) = true := by decide +kernel

/-- "if and else without then" — "invalid through else": instance `3` is invalid. -/
theorem ite_g5_t3 :
    valid schema_g5 (.int 3) = false := by decide +kernel

-- § Group 6: validate against correct branch, then vs else
/-- Schema of group 6, "validate against correct branch, then vs else".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": {"exclusiveMaximum": 0}, "then": {"minimum": -10}, "else": {"multipleOf": 2}}` -/
def schema_g6 : Schema :=
  (.all [.ite (some (.all [.exclusiveMaximum 0 1])) (some (.all [.minimum (-10) 1])) (some (.all [.multipleOf 2 1]))])

/-- "validate against correct branch, then vs else" — "valid through then": instance `-1` is valid. -/
theorem ite_g6_t1 :
    valid schema_g6 (.int (-1)) = true := by decide +kernel

/-- "validate against correct branch, then vs else" — "invalid through then": instance `-100` is invalid. -/
theorem ite_g6_t2 :
    valid schema_g6 (.int (-100)) = false := by decide +kernel

/-- "validate against correct branch, then vs else" — "valid through else": instance `4` is valid. -/
theorem ite_g6_t3 :
    valid schema_g6 (.int 4) = true := by decide +kernel

/-- "validate against correct branch, then vs else" — "invalid through else": instance `3` is invalid. -/
theorem ite_g6_t4 :
    valid schema_g6 (.int 3) = false := by decide +kernel

-- § Group 7: non-interference across combined schemas
/-- Schema of group 7, "non-interference across combined schemas".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "allOf": [{"if": {"exclusiveMaximum": 0}}, {"then": {"minimum": -10}}, {"else": {"multipleOf": 2}}]}` -/
def schema_g7 : Schema :=
  (.all [.all [(.all [.ite (some (.all [.exclusiveMaximum 0 1])) none none]), (.all [.ite none (some (.all [.minimum (-10) 1])) none]), (.all [.ite none none (some (.all [.multipleOf 2 1]))])]])

/-- "non-interference across combined schemas" — "valid, but would have been invalid through then": instance `-100` is valid. -/
theorem ite_g7_t1 :
    valid schema_g7 (.int (-100)) = true := by decide +kernel

/-- "non-interference across combined schemas" — "valid, but would have been invalid through else": instance `3` is valid. -/
theorem ite_g7_t2 :
    valid schema_g7 (.int 3) = true := by decide +kernel

-- § Group 8: if with boolean schema true
/-- Schema of group 8, "if with boolean schema true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": true, "then": {"const": "then"}, "else": {"const": "else"}}` -/
def schema_g8 : Schema :=
  (.all [.ite (some .tt) (some (.all [.const (.str "then")])) (some (.all [.const (.str "else")]))])

/-- "if with boolean schema true" — "boolean schema true in if always chooses the then path (valid)": instance `"then"` is valid. -/
theorem ite_g8_t1 :
    valid schema_g8 (.str "then") = true := by decide +kernel

/-- "if with boolean schema true" — "boolean schema true in if always chooses the then path (invalid)": instance `"else"` is invalid. -/
theorem ite_g8_t2 :
    valid schema_g8 (.str "else") = false := by decide +kernel

-- § Group 9: if with boolean schema false
/-- Schema of group 9, "if with boolean schema false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "if": false, "then": {"const": "then"}, "else": {"const": "else"}}` -/
def schema_g9 : Schema :=
  (.all [.ite (some .ff) (some (.all [.const (.str "then")])) (some (.all [.const (.str "else")]))])

/-- "if with boolean schema false" — "boolean schema false in if always chooses the else path (invalid)": instance `"then"` is invalid. -/
theorem ite_g9_t1 :
    valid schema_g9 (.str "then") = false := by decide +kernel

/-- "if with boolean schema false" — "boolean schema false in if always chooses the else path (valid)": instance `"else"` is valid. -/
theorem ite_g9_t2 :
    valid schema_g9 (.str "else") = true := by decide +kernel

-- § Group 10: if appears at the end when serialized (keyword processing sequence)
/-- Schema of group 10, "if appears at the end when serialized (keyword processing sequence)".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "then": {"const": "yes"}, "else": {"const": "other"}, "if": {"maxLength": 4}}` -/
def schema_g10 : Schema :=
  (.all [.ite (some (.all [.maxLength 4])) (some (.all [.const (.str "yes")])) (some (.all [.const (.str "other")]))])

/-- "if appears at the end when serialized (keyword processing sequence)" — "yes redirects to then and passes": instance `"yes"` is valid. -/
theorem ite_g10_t1 :
    valid schema_g10 (.str "yes") = true := by decide +kernel

/-- "if appears at the end when serialized (keyword processing sequence)" — "other redirects to else and passes": instance `"other"` is valid. -/
theorem ite_g10_t2 :
    valid schema_g10 (.str "other") = true := by decide +kernel

/-- "if appears at the end when serialized (keyword processing sequence)" — "no redirects to then and fails": instance `"no"` is invalid. -/
theorem ite_g10_t3 :
    valid schema_g10 (.str "no") = false := by decide +kernel

/-- "if appears at the end when serialized (keyword processing sequence)" — "invalid redirects to else and fails": instance `"invalid"` is invalid. -/
theorem ite_g10_t4 :
    valid schema_g10 (.str "invalid") = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.IfThenElse
