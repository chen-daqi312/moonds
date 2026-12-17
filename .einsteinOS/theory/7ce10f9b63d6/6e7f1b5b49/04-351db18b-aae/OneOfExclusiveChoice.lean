/-!
# MODULE: one_of_exclusive_choice
SOURCES: internal/jsonschema/testdata/draft2020-12/oneOf.json
`oneOf` holds when exactly one subschema validates the instance; it combines conjunctively with its sibling keywords.

## Source semantics
- A singleton `oneOf` is its only subschema. (`oneOf_single`)
- All-`false` subschemas give zero successes, hence `oneOf` fails. (`evCount_ff`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.OneOf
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
/-- A singleton `oneOf` is its only subschema. -/
theorem oneOf_single (s : Schema) (v : JVal) : valid (.oneOf [s]) v = valid s v := by
  unfold valid; cases h : ev s v [] <;> simp [ev, evCount, h]

/-- All-`false` subschemas give zero successes, hence `oneOf` fails. -/
theorem evCount_ff (n : Nat) (v : JVal) (acc : List String) :
    evCount (List.replicate n .ff) v acc = (0, acc) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, evCount, ev, ih]

-- § Group 1: oneOf
/-- Schema of group 1, "oneOf".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"type": "integer"}, {"minimum": 2}]}` -/
def schema_g1 : Schema :=
  (.all [.oneOf [(.all [.type [.integer]]), (.all [.minimum 2 1])]])

/-- "oneOf" — "first oneOf valid": instance `1` is valid. -/
theorem oneof_g1_t1 :
    valid schema_g1 (.int 1) = true := by decide +kernel

/-- "oneOf" — "second oneOf valid": instance `2.5` is valid. -/
theorem oneof_g1_t2 :
    valid schema_g1 (.num 5 2) = true := by decide +kernel

/-- "oneOf" — "both oneOf valid": instance `3` is invalid. -/
theorem oneof_g1_t3 :
    valid schema_g1 (.int 3) = false := by decide +kernel

/-- "oneOf" — "neither oneOf valid": instance `1.5` is invalid. -/
theorem oneof_g1_t4 :
    valid schema_g1 (.num 3 2) = false := by decide +kernel

-- § Group 2: oneOf with base schema
/-- Schema of group 2, "oneOf with base schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "string", "oneOf": [{"minLength": 2}, {"maxLength": 4}]}` -/
def schema_g2 : Schema :=
  (.all [.type [.string], .oneOf [(.all [.minLength 2]), (.all [.maxLength 4])]])

/-- "oneOf with base schema" — "mismatch base schema": instance `3` is invalid. -/
theorem oneof_g2_t1 :
    valid schema_g2 (.int 3) = false := by decide +kernel

/-- "oneOf with base schema" — "one oneOf valid": instance `"foobar"` is valid. -/
theorem oneof_g2_t2 :
    valid schema_g2 (.str "foobar") = true := by decide +kernel

/-- "oneOf with base schema" — "both oneOf valid": instance `"foo"` is invalid. -/
theorem oneof_g2_t3 :
    valid schema_g2 (.str "foo") = false := by decide +kernel

-- § Group 3: oneOf with boolean schemas, all true
/-- Schema of group 3, "oneOf with boolean schemas, all true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [true, true, true]}` -/
def schema_g3 : Schema :=
  (.all [.oneOf [.tt, .tt, .tt]])

/-- "oneOf with boolean schemas, all true" — "any value is invalid": instance `"foo"` is invalid. -/
theorem oneof_g3_t1 :
    valid schema_g3 (.str "foo") = false := by decide +kernel

-- § Group 4: oneOf with boolean schemas, one true
/-- Schema of group 4, "oneOf with boolean schemas, one true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [true, false, false]}` -/
def schema_g4 : Schema :=
  (.all [.oneOf [.tt, .ff, .ff]])

/-- "oneOf with boolean schemas, one true" — "any value is valid": instance `"foo"` is valid. -/
theorem oneof_g4_t1 :
    valid schema_g4 (.str "foo") = true := by decide +kernel

-- § Group 5: oneOf with boolean schemas, more than one true
/-- Schema of group 5, "oneOf with boolean schemas, more than one true".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [true, true, false]}` -/
def schema_g5 : Schema :=
  (.all [.oneOf [.tt, .tt, .ff]])

/-- "oneOf with boolean schemas, more than one true" — "any value is invalid": instance `"foo"` is invalid. -/
theorem oneof_g5_t1 :
    valid schema_g5 (.str "foo") = false := by decide +kernel

-- § Group 6: oneOf with boolean schemas, all false
/-- Schema of group 6, "oneOf with boolean schemas, all false".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [false, false, false]}` -/
def schema_g6 : Schema :=
  (.all [.oneOf [.ff, .ff, .ff]])

/-- "oneOf with boolean schemas, all false" — "any value is invalid": instance `"foo"` is invalid. -/
theorem oneof_g6_t1 :
    valid schema_g6 (.str "foo") = false := by decide +kernel

-- § Group 7: oneOf complex types
/-- Schema of group 7, "oneOf complex types".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"properties": {"bar": {"type": "integer"}}, "required": ["bar"]}, {"properties": {"foo": {"type": "string"}}, "required": ["foo"]}]}` -/
def schema_g7 : Schema :=
  (.all [.oneOf [(.all [.required ["bar"], .props [("bar", (.all [.type [.integer]]))] [] none]), (.all [.required ["foo"], .props [("foo", (.all [.type [.string]]))] [] none])]])

/-- "oneOf complex types" — "first oneOf valid (complex)": instance `{"bar": 2}` is valid. -/
theorem oneof_g7_t1 :
    valid schema_g7 (.obj [("bar", (.int 2))]) = true := by decide +kernel

/-- "oneOf complex types" — "second oneOf valid (complex)": instance `{"foo": "baz"}` is valid. -/
theorem oneof_g7_t2 :
    valid schema_g7 (.obj [("foo", (.str "baz"))]) = true := by decide +kernel

/-- "oneOf complex types" — "both oneOf valid (complex)": instance `{"foo": "baz", "bar": 2}` is invalid. -/
theorem oneof_g7_t3 :
    valid schema_g7 (.obj [("foo", (.str "baz")), ("bar", (.int 2))]) = false := by decide +kernel

/-- "oneOf complex types" — "neither oneOf valid (complex)": instance `{"foo": 2, "bar": "quux"}` is invalid. -/
theorem oneof_g7_t4 :
    valid schema_g7 (.obj [("foo", (.int 2)), ("bar", (.str "quux"))]) = false := by decide +kernel

-- § Group 8: oneOf with empty schema
/-- Schema of group 8, "oneOf with empty schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"type": "number"}, {}]}` -/
def schema_g8 : Schema :=
  (.all [.oneOf [(.all [.type [.number]]), (.all [])]])

/-- "oneOf with empty schema" — "one valid - valid": instance `"foo"` is valid. -/
theorem oneof_g8_t1 :
    valid schema_g8 (.str "foo") = true := by decide +kernel

/-- "oneOf with empty schema" — "both valid - invalid": instance `123` is invalid. -/
theorem oneof_g8_t2 :
    valid schema_g8 (.int 123) = false := by decide +kernel

-- § Group 9: oneOf with required
/-- Schema of group 9, "oneOf with required".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "object", "oneOf": [{"required": ["foo", "bar"]}, {"required": ["foo", "baz"]}]}` -/
def schema_g9 : Schema :=
  (.all [.type [.object], .oneOf [(.all [.required ["foo", "bar"]]), (.all [.required ["foo", "baz"]])]])

/-- "oneOf with required" — "both invalid - invalid": instance `{"bar": 2}` is invalid. -/
theorem oneof_g9_t1 :
    valid schema_g9 (.obj [("bar", (.int 2))]) = false := by decide +kernel

/-- "oneOf with required" — "first valid - valid": instance `{"foo": 1, "bar": 2}` is valid. -/
theorem oneof_g9_t2 :
    valid schema_g9 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = true := by decide +kernel

/-- "oneOf with required" — "second valid - valid": instance `{"foo": 1, "baz": 3}` is valid. -/
theorem oneof_g9_t3 :
    valid schema_g9 (.obj [("foo", (.int 1)), ("baz", (.int 3))]) = true := by decide +kernel

/-- "oneOf with required" — "both valid - invalid": instance `{"foo": 1, "bar": 2, "baz": 3}` is invalid. -/
theorem oneof_g9_t4 :
    valid schema_g9 (.obj [("foo", (.int 1)), ("bar", (.int 2)), ("baz", (.int 3))]) = false := by decide +kernel

-- § Group 10: oneOf with missing optional property
/-- Schema of group 10, "oneOf with missing optional property".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"properties": {"bar": true, "baz": true}, "required": ["bar"]}, {"properties": {"foo": true}, "required": ["foo"]}]}` -/
def schema_g10 : Schema :=
  (.all [.oneOf [(.all [.required ["bar"], .props [("bar", .tt), ("baz", .tt)] [] none]), (.all [.required ["foo"], .props [("foo", .tt)] [] none])]])

/-- "oneOf with missing optional property" — "first oneOf valid": instance `{"bar": 8}` is valid. -/
theorem oneof_g10_t1 :
    valid schema_g10 (.obj [("bar", (.int 8))]) = true := by decide +kernel

/-- "oneOf with missing optional property" — "second oneOf valid": instance `{"foo": "foo"}` is valid. -/
theorem oneof_g10_t2 :
    valid schema_g10 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- "oneOf with missing optional property" — "both oneOf valid": instance `{"foo": "foo", "bar": 8}` is invalid. -/
theorem oneof_g10_t3 :
    valid schema_g10 (.obj [("foo", (.str "foo")), ("bar", (.int 8))]) = false := by decide +kernel

/-- "oneOf with missing optional property" — "neither oneOf valid": instance `{"baz": "quux"}` is invalid. -/
theorem oneof_g10_t4 :
    valid schema_g10 (.obj [("baz", (.str "quux"))]) = false := by decide +kernel

-- § Group 11: nested oneOf, to check validation semantics
/-- Schema of group 11, "nested oneOf, to check validation semantics".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "oneOf": [{"oneOf": [{"type": "null"}]}]}` -/
def schema_g11 : Schema :=
  (.all [.oneOf [(.all [.oneOf [(.all [.type [.null]])]])]])

/-- "nested oneOf, to check validation semantics" — "null is valid": instance `null` is valid. -/
theorem oneof_g11_t1 :
    valid schema_g11 .null = true := by decide +kernel

/-- "nested oneOf, to check validation semantics" — "anything non-null is invalid": instance `123` is invalid. -/
theorem oneof_g11_t2 :
    valid schema_g11 (.int 123) = false := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.OneOf
