/-!
# MODULE: pattern_properties_regex
SOURCES: internal/jsonschema/testdata/draft2020-12/patternProperties.json
`patternProperties` applies a schema to each member whose name matches an unanchored, case-sensitive ECMA-262 regex; every matching pattern applies.

## Source semantics
- Regexes are not anchored by default. (`pattern_unanchored`)
- Regexes are case sensitive. (`pattern_case_sensitive`)
- Explicit `^…$` anchors are honoured. (`pattern_anchored_dollar`)
- With no pattern, no member is constrained. (`evPats_nil`)
- Non-objects are ignored. (`props_nonobj_arr`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.PatternProperties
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
/-- Regexes are not anchored by default. -/
theorem pattern_unanchored :
    (⟨false, .cat (.chr 'X') (.chr '_'), false⟩ : Pat).test "a_X_3" = true := by decide +kernel

/-- Regexes are case sensitive. -/
theorem pattern_case_sensitive :
    (⟨false, .cat (.chr 'X') (.chr '_'), false⟩ : Pat).test "a_x_3" = false := by decide +kernel

/-- Explicit `^…$` anchors are honoured. -/
theorem pattern_anchored_dollar :
    (⟨true, .cat .dotStar (.cat (.chr 'b') (.cat (.chr 'a') (.chr 'r'))), true⟩ : Pat).test "barfoo" = false := by decide +kernel

/-- With no pattern, no member is constrained. -/
theorem evPats_nil (k : String) (v : JVal) : evPats [] k v = none := by simp [evPats]

/-- Non-objects are ignored. -/
theorem props_nonobj_arr (n : List (String × Schema)) (p : List (Pat × Schema)) (a : Option Schema)
    (xs : List JVal) (acc : List String) : ev (.props n p a) (.arr xs) acc = some acc := by simp [ev]

-- § Group 1: patternProperties validates properties matching a regex
/-- Schema of group 1, "patternProperties validates properties matching a regex".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"f.*o": {"type": "integer"}}}` -/
def schema_g1 : Schema :=
  (.all [.props [] [(⟨false, .cat (.chr 'f') (.cat .dotStar (.chr 'o')), false⟩, (.all [.type [.integer]]))] none])

/-- "patternProperties validates properties matching a regex" — "a single valid match is valid": instance `{"foo": 1}` is valid. -/
theorem patp_g1_t1 :
    valid schema_g1 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "multiple valid matches is valid": instance `{"foo": 1, "foooooo": 2}` is valid. -/
theorem patp_g1_t2 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("foooooo", (.int 2))]) = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "a single invalid match is invalid": instance `{"foo": "bar", "fooooo": 2}` is invalid. -/
theorem patp_g1_t3 :
    valid schema_g1 (.obj [("foo", (.str "bar")), ("fooooo", (.int 2))]) = false := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "multiple invalid matches is invalid": instance `{"foo": "bar", "foooooo": "baz"}` is invalid. -/
theorem patp_g1_t4 :
    valid schema_g1 (.obj [("foo", (.str "bar")), ("foooooo", (.str "baz"))]) = false := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "ignores arrays": instance `["foo"]` is valid. -/
theorem patp_g1_t5 :
    valid schema_g1 (.arr [(.str "foo")]) = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "ignores strings": instance `"foo"` is valid. -/
theorem patp_g1_t6 :
    valid schema_g1 (.str "foo") = true := by decide +kernel

/-- "patternProperties validates properties matching a regex" — "ignores other non-objects": instance `12` is valid. -/
theorem patp_g1_t7 :
    valid schema_g1 (.int 12) = true := by decide +kernel

-- § Group 2: multiple simultaneous patternProperties are validated
/-- Schema of group 2, "multiple simultaneous patternProperties are validated".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"a*": {"type": "integer"}, "aaa*": {"maximum": 20}}}` -/
def schema_g2 : Schema :=
  (.all [.props [] [(⟨false, .star (.chr 'a'), false⟩, (.all [.type [.integer]])), (⟨false, .cat (.chr 'a') (.cat (.chr 'a') (.star (.chr 'a'))), false⟩, (.all [.maximum 20 1]))] none])

/-- "multiple simultaneous patternProperties are validated" — "a single valid match is valid": instance `{"a": 21}` is valid. -/
theorem patp_g2_t1 :
    valid schema_g2 (.obj [("a", (.int 21))]) = true := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "a simultaneous match is valid": instance `{"aaaa": 18}` is valid. -/
theorem patp_g2_t2 :
    valid schema_g2 (.obj [("aaaa", (.int 18))]) = true := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "multiple matches is valid": instance `{"a": 21, "aaaa": 18}` is valid. -/
theorem patp_g2_t3 :
    valid schema_g2 (.obj [("a", (.int 21)), ("aaaa", (.int 18))]) = true := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "an invalid due to one is invalid": instance `{"a": "bar"}` is invalid. -/
theorem patp_g2_t4 :
    valid schema_g2 (.obj [("a", (.str "bar"))]) = false := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "an invalid due to the other is invalid": instance `{"aaaa": 31}` is invalid. -/
theorem patp_g2_t5 :
    valid schema_g2 (.obj [("aaaa", (.int 31))]) = false := by decide +kernel

/-- "multiple simultaneous patternProperties are validated" — "an invalid due to both is invalid": instance `{"aaa": "foo", "aaaa": 31}` is invalid. -/
theorem patp_g2_t6 :
    valid schema_g2 (.obj [("aaa", (.str "foo")), ("aaaa", (.int 31))]) = false := by decide +kernel

-- § Group 3: regexes are not anchored by default and are case sensitive
/-- Schema of group 3, "regexes are not anchored by default and are case sensitive".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"[0-9]{2,}": {"type": "boolean"}, "X_": {"type": "string"}}}` -/
def schema_g3 : Schema :=
  (.all [.props [] [(⟨false, .cat (.range '0' '9') (.cat (.range '0' '9') (.star (.range '0' '9'))), false⟩, (.all [.type [.boolean]])), (⟨false, .cat (.chr 'X') (.chr '_'), false⟩, (.all [.type [.string]]))] none])

/-- "regexes are not anchored by default and are case sensitive" — "non recognized members are ignored": instance `{"answer 1": "42"}` is valid. -/
theorem patp_g3_t1 :
    valid schema_g3 (.obj [("answer 1", (.str "42"))]) = true := by decide +kernel

/-- "regexes are not anchored by default and are case sensitive" — "recognized members are accounted for": instance `{"a31b": null}` is invalid. -/
theorem patp_g3_t2 :
    valid schema_g3 (.obj [("a31b", .null)]) = false := by decide +kernel

/-- "regexes are not anchored by default and are case sensitive" — "regexes are case sensitive": instance `{"a_x_3": 3}` is valid. -/
theorem patp_g3_t3 :
    valid schema_g3 (.obj [("a_x_3", (.int 3))]) = true := by decide +kernel

/-- "regexes are not anchored by default and are case sensitive" — "regexes are case sensitive, 2": instance `{"a_X_3": 3}` is invalid. -/
theorem patp_g3_t4 :
    valid schema_g3 (.obj [("a_X_3", (.int 3))]) = false := by decide +kernel

-- § Group 4: patternProperties with boolean schemas
/-- Schema of group 4, "patternProperties with boolean schemas".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"f.*": true, "b.*": false}}` -/
def schema_g4 : Schema :=
  (.all [.props [] [(⟨false, .cat (.chr 'f') .dotStar, false⟩, .tt), (⟨false, .cat (.chr 'b') .dotStar, false⟩, .ff)] none])

/-- "patternProperties with boolean schemas" — "object with property matching schema true is valid": instance `{"foo": 1}` is valid. -/
theorem patp_g4_t1 :
    valid schema_g4 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "patternProperties with boolean schemas" — "object with property matching schema false is invalid": instance `{"bar": 2}` is invalid. -/
theorem patp_g4_t2 :
    valid schema_g4 (.obj [("bar", (.int 2))]) = false := by decide +kernel

/-- "patternProperties with boolean schemas" — "object with both properties is invalid": instance `{"foo": 1, "bar": 2}` is invalid. -/
theorem patp_g4_t3 :
    valid schema_g4 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = false := by decide +kernel

/-- "patternProperties with boolean schemas" — "object with a property matching both true and false is invalid": instance `{"foobar": 1}` is invalid. -/
theorem patp_g4_t4 :
    valid schema_g4 (.obj [("foobar", (.int 1))]) = false := by decide +kernel

/-- "patternProperties with boolean schemas" — "empty object is valid": instance `{}` is valid. -/
theorem patp_g4_t5 :
    valid schema_g4 (.obj []) = true := by decide +kernel

-- § Group 5: patternProperties with null valued instance properties
/-- Schema of group 5, "patternProperties with null valued instance properties".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "patternProperties": {"^.*bar$": {"type": "null"}}}` -/
def schema_g5 : Schema :=
  (.all [.props [] [(⟨true, .cat .dotStar (.cat (.chr 'b') (.cat (.chr 'a') (.chr 'r'))), true⟩, (.all [.type [.null]]))] none])

/-- "patternProperties with null valued instance properties" — "allows null values": instance `{"foobar": null}` is valid. -/
theorem patp_g5_t1 :
    valid schema_g5 (.obj [("foobar", .null)]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.PatternProperties
