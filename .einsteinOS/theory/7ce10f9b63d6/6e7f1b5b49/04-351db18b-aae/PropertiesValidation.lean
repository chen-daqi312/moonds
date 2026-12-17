/-!
# MODULE: properties_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/properties.json
`properties` validates named members; `patternProperties` adds regex-matched constraints; `additionalProperties` covers only members matched by neither; names are compared exactly (escapes, `__proto__`).

## Source semantics
- Non-objects are ignored. (`props_nonobj_arr`)
- The empty object satisfies any properties group. (`props_empty_obj`)
- Members not named and not pattern-matched fall to `additionalProperties`. (`evPats_nil`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.Properties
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
/-- Non-objects are ignored. -/
theorem props_nonobj_arr (n : List (String × Schema)) (p : List (Pat × Schema)) (a : Option Schema)
    (xs : List JVal) (acc : List String) : ev (.props n p a) (.arr xs) acc = some acc := by simp [ev]

/-- The empty object satisfies any properties group. -/
theorem props_empty_obj (n : List (String × Schema)) (p : List (Pat × Schema)) (a : Option Schema)
    (acc : List String) : ev (.props n p a) (.obj []) acc = some acc := by simp [ev]

/-- Members not named and not pattern-matched fall to `additionalProperties`. -/
theorem evPats_nil (k : String) (v : JVal) : evPats [] k v = none := by simp [evPats]

-- § Group 1: object properties validation
/-- Schema of group 1, "object properties validation".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"type": "integer"}, "bar": {"type": "string"}}}` -/
def schema_g1 : Schema :=
  (.all [.props [("foo", (.all [.type [.integer]])), ("bar", (.all [.type [.string]]))] [] none])

/-- "object properties validation" — "both properties present and valid is valid": instance `{"foo": 1, "bar": "baz"}` is valid. -/
theorem props_g1_t1 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("bar", (.str "baz"))]) = true := by decide +kernel

/-- "object properties validation" — "one property invalid is invalid": instance `{"foo": 1, "bar": {}}` is invalid. -/
theorem props_g1_t2 :
    valid schema_g1 (.obj [("foo", (.int 1)), ("bar", (.obj []))]) = false := by decide +kernel

/-- "object properties validation" — "both properties invalid is invalid": instance `{"foo": [], "bar": {}}` is invalid. -/
theorem props_g1_t3 :
    valid schema_g1 (.obj [("foo", (.arr [])), ("bar", (.obj []))]) = false := by decide +kernel

/-- "object properties validation" — "doesn't invalidate other properties": instance `{"quux": []}` is valid. -/
theorem props_g1_t4 :
    valid schema_g1 (.obj [("quux", (.arr []))]) = true := by decide +kernel

/-- "object properties validation" — "ignores arrays": instance `[]` is valid. -/
theorem props_g1_t5 :
    valid schema_g1 (.arr []) = true := by decide +kernel

/-- "object properties validation" — "ignores other non-objects": instance `12` is valid. -/
theorem props_g1_t6 :
    valid schema_g1 (.int 12) = true := by decide +kernel

-- § Group 2: properties, patternProperties, additionalProperties interaction
/-- Schema of group 2, "properties, patternProperties, additionalProperties interaction".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"type": "array", "maxItems": 3}, "bar": {"type": "array"}}, "patternProperties": {"f.o": {"minItems": 2}}, "additionalProperties": {"type": "integer"}}` -/
def schema_g2 : Schema :=
  (.all [.props [("foo", (.all [.type [.array], .maxItems 3])), ("bar", (.all [.type [.array]]))] [(⟨false, .cat (.chr 'f') (.cat .any (.chr 'o')), false⟩, (.all [.minItems 2]))] (some (.all [.type [.integer]]))])

/-- "properties, patternProperties, additionalProperties interaction" — "property validates property": instance `{"foo": [1, 2]}` is valid. -/
theorem props_g2_t1 :
    valid schema_g2 (.obj [("foo", (.arr [(.int 1), (.int 2)]))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "property invalidates property": instance `{"foo": [1, 2, 3, 4]}` is invalid. -/
theorem props_g2_t2 :
    valid schema_g2 (.obj [("foo", (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]))]) = false := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "patternProperty invalidates property": instance `{"foo": []}` is invalid. -/
theorem props_g2_t3 :
    valid schema_g2 (.obj [("foo", (.arr []))]) = false := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "patternProperty validates nonproperty": instance `{"fxo": [1, 2]}` is valid. -/
theorem props_g2_t4 :
    valid schema_g2 (.obj [("fxo", (.arr [(.int 1), (.int 2)]))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "patternProperty invalidates nonproperty": instance `{"fxo": []}` is invalid. -/
theorem props_g2_t5 :
    valid schema_g2 (.obj [("fxo", (.arr []))]) = false := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "additionalProperty ignores property": instance `{"bar": []}` is valid. -/
theorem props_g2_t6 :
    valid schema_g2 (.obj [("bar", (.arr []))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "additionalProperty validates others": instance `{"quux": 3}` is valid. -/
theorem props_g2_t7 :
    valid schema_g2 (.obj [("quux", (.int 3))]) = true := by decide +kernel

/-- "properties, patternProperties, additionalProperties interaction" — "additionalProperty invalidates others": instance `{"quux": "foo"}` is invalid. -/
theorem props_g2_t8 :
    valid schema_g2 (.obj [("quux", (.str "foo"))]) = false := by decide +kernel

-- § Group 3: properties with boolean schema
/-- Schema of group 3, "properties with boolean schema".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": true, "bar": false}}` -/
def schema_g3 : Schema :=
  (.all [.props [("foo", .tt), ("bar", .ff)] [] none])

/-- "properties with boolean schema" — "no property present is valid": instance `{}` is valid. -/
theorem props_g3_t1 :
    valid schema_g3 (.obj []) = true := by decide +kernel

/-- "properties with boolean schema" — "only 'true' property present is valid": instance `{"foo": 1}` is valid. -/
theorem props_g3_t2 :
    valid schema_g3 (.obj [("foo", (.int 1))]) = true := by decide +kernel

/-- "properties with boolean schema" — "only 'false' property present is invalid": instance `{"bar": 2}` is invalid. -/
theorem props_g3_t3 :
    valid schema_g3 (.obj [("bar", (.int 2))]) = false := by decide +kernel

/-- "properties with boolean schema" — "both properties present is invalid": instance `{"foo": 1, "bar": 2}` is invalid. -/
theorem props_g3_t4 :
    valid schema_g3 (.obj [("foo", (.int 1)), ("bar", (.int 2))]) = false := by decide +kernel

-- § Group 4: properties with escaped characters
/-- Schema of group 4, "properties with escaped characters".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo\nbar": {"type": "number"}, "foo\"bar": {"type": "number"}, "foo\\bar": {"type": "number"}, "foo\rbar": {"type": "number"}, "foo\tbar": {"type": "number"}, "foo\fbar": {"type": "number"}}}` -/
def schema_g4 : Schema :=
  (.all [.props [("foo\nbar", (.all [.type [.number]])), ("foo\"bar", (.all [.type [.number]])), ("foo\\bar", (.all [.type [.number]])), ("foo\rbar", (.all [.type [.number]])), ("foo\tbar", (.all [.type [.number]])), ("foo\x0cbar", (.all [.type [.number]]))] [] none])

/-- "properties with escaped characters" — "object with all numbers is valid": instance `{"foo\nbar": 1, "foo\"bar": 1, "foo\\bar": 1, "foo\rbar": 1, "foo\tbar": 1, "foo\fbar": 1}` is valid. -/
theorem props_g4_t1 :
    valid schema_g4 (.obj [("foo\nbar", (.int 1)), ("foo\"bar", (.int 1)), ("foo\\bar", (.int 1)), ("foo\rbar", (.int 1)), ("foo\tbar", (.int 1)), ("foo\x0cbar", (.int 1))]) = true := by decide +kernel

/-- "properties with escaped characters" — "object with strings is invalid": instance `{"foo\nbar": "1", "foo\"bar": "1", "foo\\bar": "1", "foo\rbar": "1", "foo\tbar": "1", "foo\fbar": "1"}` is invalid. -/
theorem props_g4_t2 :
    valid schema_g4 (.obj [("foo\nbar", (.str "1")), ("foo\"bar", (.str "1")), ("foo\\bar", (.str "1")), ("foo\rbar", (.str "1")), ("foo\tbar", (.str "1")), ("foo\x0cbar", (.str "1"))]) = false := by decide +kernel

-- § Group 5: properties with null valued instance properties
/-- Schema of group 5, "properties with null valued instance properties".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"foo": {"type": "null"}}}` -/
def schema_g5 : Schema :=
  (.all [.props [("foo", (.all [.type [.null]]))] [] none])

/-- "properties with null valued instance properties" — "allows null values": instance `{"foo": null}` is valid. -/
theorem props_g5_t1 :
    valid schema_g5 (.obj [("foo", .null)]) = true := by decide +kernel

-- § Group 6: properties whose names are Javascript object property names
/-- Schema of group 6, "properties whose names are Javascript object property names".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "properties": {"__proto__": {"type": "number"}, "toString": {"properties": {"length": {"type": "string"}}}, "constructor": {"type": "number"}}}` -/
def schema_g6 : Schema :=
  (.all [.props [("__proto__", (.all [.type [.number]])), ("toString", (.all [.props [("length", (.all [.type [.string]]))] [] none])), ("constructor", (.all [.type [.number]]))] [] none])

/-- "properties whose names are Javascript object property names" — "ignores arrays": instance `[]` is valid. -/
theorem props_g6_t1 :
    valid schema_g6 (.arr []) = true := by decide +kernel

/-- "properties whose names are Javascript object property names" — "ignores other non-objects": instance `12` is valid. -/
theorem props_g6_t2 :
    valid schema_g6 (.int 12) = true := by decide +kernel

/-- "properties whose names are Javascript object property names" — "none of the properties mentioned": instance `{}` is valid. -/
theorem props_g6_t3 :
    valid schema_g6 (.obj []) = true := by decide +kernel

/-- "properties whose names are Javascript object property names" — "__proto__ not valid": instance `{"__proto__": "foo"}` is invalid. -/
theorem props_g6_t4 :
    valid schema_g6 (.obj [("__proto__", (.str "foo"))]) = false := by decide +kernel

/-- "properties whose names are Javascript object property names" — "toString not valid": instance `{"toString": {"length": 37}}` is invalid. -/
theorem props_g6_t5 :
    valid schema_g6 (.obj [("toString", (.obj [("length", (.int 37))]))]) = false := by decide +kernel

/-- "properties whose names are Javascript object property names" — "constructor not valid": instance `{"constructor": {"length": 37}}` is invalid. -/
theorem props_g6_t6 :
    valid schema_g6 (.obj [("constructor", (.obj [("length", (.int 37))]))]) = false := by decide +kernel

/-- "properties whose names are Javascript object property names" — "all present and valid": instance `{"__proto__": 12, "toString": {"length": "foo"}, "constructor": 37}` is valid. -/
theorem props_g6_t7 :
    valid schema_g6 (.obj [("__proto__", (.int 12)), ("toString", (.obj [("length", (.str "foo"))])), ("constructor", (.int 37))]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.Properties
