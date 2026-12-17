/-!
# MODULE: not_negation
SOURCES: internal/jsonschema/testdata/draft2020-12/not.json
`not` inverts validity of its subschema and discards its annotations, which are still computed internally (so `unevaluatedProperties` inside `not` sees them).

## Source semantics
- `not` inverts validity. (`not_invert`)
- `not: true` (or `{}`) forbids everything. (`not_tt`)
- `not: false` allows everything. (`not_ff`)
- Double negation restores the subschema. (`not_not`)
- `not` never adds annotations to its parent. (`not_keeps_acc`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.Not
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
/-- `not` inverts validity. -/
theorem not_invert (s : Schema) (v : JVal) : valid (.not s) v = !valid s v := by
  unfold valid; cases h : ev s v [] <;> simp [ev, h]

/-- `not: true` (or `{}`) forbids everything. -/
theorem not_tt (v : JVal) (acc : List String) : ev (.not .tt) v acc = none := by simp [ev]

/-- `not: false` allows everything. -/
theorem not_ff (v : JVal) (acc : List String) : ev (.not .ff) v acc = some acc := by simp [ev]

/-- Double negation restores the subschema. -/
theorem not_not (s : Schema) (v : JVal) : valid (.not (.not s)) v = valid s v := by
  rw [not_invert, not_invert]; simp

/-- `not` never adds annotations to its parent. -/
theorem not_keeps_acc (s : Schema) (v : JVal) (acc : List String) :
    ev (.not s) v acc = none ∨ ev (.not s) v acc = some acc := by
  cases h : ev s v [] <;> simp [ev, h]

-- § Group 1: not
/-- Schema of group 1, "not".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"type": "integer"}}` -/
def schema_g1 : Schema :=
  (.all [.not (.all [.type [.integer]])])

/-- "not" — "allowed": instance `"foo"` is valid. -/
theorem not_g1_t1 :
    valid schema_g1 (.str "foo") = true := by decide +kernel

/-- "not" — "disallowed": instance `1` is invalid. -/
theorem not_g1_t2 :
    valid schema_g1 (.int 1) = false := by decide +kernel

-- § Group 2: not multiple types
/-- Schema of group 2, "not multiple types".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"type": ["integer", "boolean"]}}` -/
def schema_g2 : Schema :=
  (.all [.not (.all [.type [.integer, .boolean]])])

/-- "not multiple types" — "valid": instance `"foo"` is valid. -/
theorem not_g2_t1 :
    valid schema_g2 (.str "foo") = true := by decide +kernel

/-- "not multiple types" — "mismatch": instance `1` is invalid. -/
theorem not_g2_t2 :
    valid schema_g2 (.int 1) = false := by decide +kernel

/-- "not multiple types" — "other mismatch": instance `true` is invalid. -/
theorem not_g2_t3 :
    valid schema_g2 (.bool true) = false := by decide +kernel

-- § Group 3: not more complex schema
/-- Schema of group 3, "not more complex schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"type": "object", "properties": {"foo": {"type": "string"}}}}` -/
def schema_g3 : Schema :=
  (.all [.not (.all [.type [.object], .props [("foo", (.all [.type [.string]]))] [] none])])

/-- "not more complex schema" — "match": instance `1` is valid. -/
theorem not_g3_t1 :
    valid schema_g3 (.int 1) = true := by decide +kernel

/-- "not more complex schema" — "other match": instance `{"foo": 1}` is valid. -/
theorem not_g3_t2 :
    valid schema_g3 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "not more complex schema" — "mismatch": instance `{"foo": "bar"}` is invalid. -/
theorem not_g3_t3 :
    valid schema_g3 (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

-- § Group 4: forbidden property
/-- Schema of group 4, "forbidden property".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"not": {}}}}` -/
def schema_g4 : Schema :=
  (.all [.props [("foo", (.all [.not (.all [])]))] [] none])

/-- "forbidden property" — "property present": instance `{"foo": 1, "bar": 2}` is invalid. -/
theorem not_g4_t1 :
    valid schema_g4 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = false := by decide +kernel

/-- "forbidden property" — "property absent": instance `{"bar": 1, "baz": 2}` is valid. -/
theorem not_g4_t2 :
    valid schema_g4 (.obj [("bar", (.int 1)), ("baz", (.int 2))]) = true := by decide +kernel

-- § Group 5: forbid everything with empty schema
/-- Schema of group 5, "forbid everything with empty schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {}}` -/
def schema_g5 : Schema :=
  (.all [.not (.all [])])

/-- "forbid everything with empty schema" — "number is invalid": instance `1` is invalid. -/
theorem not_g5_t1 :
    valid schema_g5 (.int 1) = false := by decide +kernel

/-- "forbid everything with empty schema" — "string is invalid": instance `"foo"` is invalid. -/
theorem not_g5_t2 :
    valid schema_g5 (.str "foo") = false := by decide +kernel

/-- "forbid everything with empty schema" — "boolean true is invalid": instance `true` is invalid. -/
theorem not_g5_t3 :
    valid schema_g5 (.bool true) = false := by decide +kernel

/-- "forbid everything with empty schema" — "boolean false is invalid": instance `false` is invalid. -/
theorem not_g5_t4 :
    valid schema_g5 (.bool false) = false := by decide +kernel

/-- "forbid everything with empty schema" — "null is invalid": instance `null` is invalid. -/
theorem not_g5_t5 :
    valid schema_g5 .null = false := by decide +kernel

/-- "forbid everything with empty schema" — "object is invalid": instance `{"foo": "bar"}` is invalid. -/
theorem not_g5_t6 :
    valid schema_g5 (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- "forbid everything with empty schema" — "empty object is invalid": instance `{}` is invalid. -/
theorem not_g5_t7 :
    valid schema_g5 (.obj []) = false := by decide +kernel

/-- "forbid everything with empty schema" — "array is invalid": instance `["foo"]` is invalid. -/
theorem not_g5_t8 :
    valid schema_g5 (.arr [(.str "foo")]) = false := by decide +kernel

/-- "forbid everything with empty schema" — "empty array is invalid": instance `[]` is invalid. -/
theorem not_g5_t9 :
    valid schema_g5 (.arr []) = false := by decide +kernel

-- § Group 6: forbid everything with boolean schema true
/-- Schema of group 6, "forbid everything with boolean schema true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": true}` -/
def schema_g6 : Schema :=
  (.all [.not .tt])

/-- "forbid everything with boolean schema true" — "number is invalid": instance `1` is invalid. -/
theorem not_g6_t1 :
    valid schema_g6 (.int 1) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "string is invalid": instance `"foo"` is invalid. -/
theorem not_g6_t2 :
    valid schema_g6 (.str "foo") = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "boolean true is invalid": instance `true` is invalid. -/
theorem not_g6_t3 :
    valid schema_g6 (.bool true) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "boolean false is invalid": instance `false` is invalid. -/
theorem not_g6_t4 :
    valid schema_g6 (.bool false) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "null is invalid": instance `null` is invalid. -/
theorem not_g6_t5 :
    valid schema_g6 .null = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "object is invalid": instance `{"foo": "bar"}` is invalid. -/
theorem not_g6_t6 :
    valid schema_g6 (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "empty object is invalid": instance `{}` is invalid. -/
theorem not_g6_t7 :
    valid schema_g6 (.obj []) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "array is invalid": instance `["foo"]` is invalid. -/
theorem not_g6_t8 :
    valid schema_g6 (.arr [(.str "foo")]) = false := by decide +kernel

/-- "forbid everything with boolean schema true" — "empty array is invalid": instance `[]` is invalid. -/
theorem not_g6_t9 :
    valid schema_g6 (.arr []) = false := by decide +kernel

-- § Group 7: allow everything with boolean schema false
/-- Schema of group 7, "allow everything with boolean schema false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": false}` -/
def schema_g7 : Schema :=
  (.all [.not .ff])

/-- "allow everything with boolean schema false" — "number is valid": instance `1` is valid. -/
theorem not_g7_t1 :
    valid schema_g7 (.int 1) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "string is valid": instance `"foo"` is valid. -/
theorem not_g7_t2 :
    valid schema_g7 (.str "foo") = true := by decide +kernel

/-- "allow everything with boolean schema false" — "boolean true is valid": instance `true` is valid. -/
theorem not_g7_t3 :
    valid schema_g7 (.bool true) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "boolean false is valid": instance `false` is valid. -/
theorem not_g7_t4 :
    valid schema_g7 (.bool false) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "null is valid": instance `null` is valid. -/
theorem not_g7_t5 :
    valid schema_g7 .null = true := by decide +kernel

/-- "allow everything with boolean schema false" — "object is valid": instance `{"foo": "bar"}` is valid. -/
theorem not_g7_t6 :
    valid schema_g7 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "empty object is valid": instance `{}` is valid. -/
theorem not_g7_t7 :
    valid schema_g7 (.obj []) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "array is valid": instance `["foo"]` is valid. -/
theorem not_g7_t8 :
    valid schema_g7 (.arr [(.str "foo")]) = true := by decide +kernel

/-- "allow everything with boolean schema false" — "empty array is valid": instance `[]` is valid. -/
theorem not_g7_t9 :
    valid schema_g7 (.arr []) = true := by decide +kernel

-- § Group 8: double negation
/-- Schema of group 8, "double negation".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"not": {}}}` -/
def schema_g8 : Schema :=
  (.all [.not (.all [.not (.all [])])])

/-- "double negation" — "any value is valid": instance `"foo"` is valid. -/
theorem not_g8_t1 :
    valid schema_g8 (.str "foo") = true := by decide +kernel

-- § Group 9: collect annotations inside a 'not', even if collection is disabled
/-- Schema of group 9, "collect annotations inside a 'not', even if collection is disabled".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "not": {"$comment": "this subschema must still produce annotations internally, even though the 'not' will ultimately discard them", "anyOf": [true, {"properties": {"foo": true}}], "unevaluatedProperties": false}}` -/
def schema_g9 : Schema :=
  (.all [.not (.all [.anyOf [.tt, (.all [.props [("foo", .tt)] [] none])], .unevaluatedProperties .ff])])

/-- "collect annotations inside a 'not', even if collection is disabled" — "unevaluated property": instance `{"bar": 1}` is valid. -/
theorem not_g9_t1 :
    valid schema_g9 (.obj [("bar", (.int 1))]) = true := by decide +kernel

/-- "collect annotations inside a 'not', even if collection is disabled" — "annotations are still collected inside a 'not'": instance `{"foo": 1}` is invalid. -/
theorem not_g9_t2 :
    valid schema_g9 (.obj [("foo", (.int 1))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.Not
