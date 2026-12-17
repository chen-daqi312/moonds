/-!
# MODULE: array_items_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/items.json
`items` applies one schema to every array element after those covered by the sibling `prefixItems`; non-arrays are ignored.

## Source semantics
- `items` ignores every non-array instance (including JS pseudo-arrays). (`items_ignores_nonarray`)
- `items: true` accepts every array. (`items_true`)
- `items: false` accepts exactly the empty array (no extra elements allowed). (`items_false`)
- Without `items`, elements beyond `prefixItems` are unconstrained. (`evRest_none`)

## Form template identifiers
- `JVal` (null | bool | num n d | str | arr | obj) → `json::Value` instance tree; numbers kept as exact rationals.
- `Schema` → `jsonschema::Schema` compiled node; `Schema.all` = a schema object (keyword list) or `allOf`.
- `ev s v acc` → `Validator::evaluate(schema, instance, annotations&)`; `none` ↔ error, `some acc'` ↔ ok + evaluated-property annotations.
- `valid s v` → `Validator::is_valid(schema, instance)`.
- `jeq` → `json::equal`; `Ty.has` → `json::has_type`; `Pat.test` → `regex::search` (unanchored ECMA-262).
- `schema_gN` / `<prefix>_gN_tM` → test-suite group N, case M (generated C++ test `TEST(<file>, gN_tM)`).
-/
namespace EinsteinOS.JsonSchema.Draft2020.Items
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
/-- `items` ignores every non-array instance (including JS pseudo-arrays). -/
theorem items_ignores_nonarray (pre : List Schema) (rest : Option Schema) (v : JVal)
    (h : ∀ xs, v ≠ .arr xs) (acc : List String) : ev (.items pre rest) v acc = some acc := by
  cases v <;> simp_all [ev]

/-- `items: true` accepts every array. -/
theorem items_true (xs : List JVal) : valid (.items [] (some .tt)) (.arr xs) = true := by
  simp [valid, ev, evPre, evRest]

/-- `items: false` accepts exactly the empty array (no extra elements allowed). -/
theorem items_false (xs : List JVal) : valid (.items [] (some .ff)) (.arr xs) = xs.isEmpty := by
  cases xs <;> simp [valid, ev, evPre, evRest]

/-- Without `items`, elements beyond `prefixItems` are unconstrained. -/
theorem evRest_none (xs : List JVal) : evRest none xs = true := by simp [evRest]

-- § Group 1: a schema given for items
/-- Schema of group 1, "a schema given for items".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": {"type": "integer"}}` -/
def schema_g1 : Schema :=
  (.all [.items [] (some (.all [.type [.integer]]))])

/-- "a schema given for items" — "valid items": instance `[1, 2, 3]` is valid. -/
theorem items_g1_t1 :
    valid schema_g1 (.arr [(.int 1), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "a schema given for items" — "wrong type of items": instance `[1, "x"]` is invalid. -/
theorem items_g1_t2 :
    valid schema_g1 (.arr [(.int 1), (.str "x")]) = false := by decide +kernel

/-- "a schema given for items" — "ignores non-arrays": instance `{"foo": "bar"}` is valid. -/
theorem items_g1_t3 :
    valid schema_g1 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- "a schema given for items" — "JavaScript pseudo-array is valid": instance `{"0": "invalid", "length": 1}` is valid. -/
theorem items_g1_t4 :
    valid schema_g1 (.obj [("0", (.str "invalid")), ("length", (.int 1))]) = true := by decide +kernel

-- § Group 2: items with boolean schema (true)
/-- Schema of group 2, "items with boolean schema (true)".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": true}` -/
def schema_g2 : Schema :=
  (.all [.items [] (some .tt)])

/-- "items with boolean schema (true)" — "any array is valid": instance `[1, "foo", true]` is valid. -/
theorem items_g2_t1 :
    valid schema_g2 (.arr [(.int 1), (.str "foo"), (.bool true)]) = true := by decide +kernel

/-- "items with boolean schema (true)" — "empty array is valid": instance `[]` is valid. -/
theorem items_g2_t2 :
    valid schema_g2 (.arr []) = true := by decide +kernel

-- § Group 3: items with boolean schema (false)
/-- Schema of group 3, "items with boolean schema (false)".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": false}` -/
def schema_g3 : Schema :=
  (.all [.items [] (some .ff)])

/-- "items with boolean schema (false)" — "any non-empty array is invalid": instance `[1, "foo", true]` is invalid. -/
theorem items_g3_t1 :
    valid schema_g3 (.arr [(.int 1), (.str "foo"), (.bool true)]) = false := by decide +kernel

/-- "items with boolean schema (false)" — "empty array is valid": instance `[]` is valid. -/
theorem items_g3_t2 :
    valid schema_g3 (.arr []) = true := by decide +kernel

-- § Group 4: items and subitems
/-- Schema of group 4, "items and subitems".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "$defs": {"item": {"type": "array", "items": false, "prefixItems": [{"$ref": "#/$defs/sub-item"}, {"$ref": "#/$defs/sub-item"}]}, "sub-item": {"type": "object", "required": ["foo"]}}, "type": "array", "items": false, "prefixItems": [{"$ref": "#/$defs/item"}, {"$ref": "#/$defs/item"}, {"$ref": "#/$defs/item"}]}` -/
def schema_g4 : Schema :=
  (.all [.type [.array], .items [(.all [.type [.array], .items [(.all [.type [.object], .required ["foo"]]), (.all [.type [.object], .required ["foo"]])] (some .ff)]), (.all [.type [.array], .items [(.all [.type [.object], .required ["foo"]]), (.all [.type [.object], .required ["foo"]])] (some .ff)]), (.all [.type [.array], .items [(.all [.type [.object], .required ["foo"]]), (.all [.type [.object], .required ["foo"]])] (some .ff)])] (some .ff)])

/-- "items and subitems" — "valid items": instance `[[{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is valid. -/
theorem items_g4_t1 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = true := by decide +kernel

/-- "items and subitems" — "too many items": instance `[[{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t2 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "too many sub-items": instance `[[{"foo": null}, {"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t3 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "wrong item": instance `[{"foo": null}, [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t4 :
    valid schema_g4 (.arr [(.obj [("foo", .null)]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "wrong sub-item": instance `[[{}, {"foo": null}], [{"foo": null}, {"foo": null}], [{"foo": null}, {"foo": null}]]` is invalid. -/
theorem items_g4_t5 :
    valid schema_g4 (.arr [(.arr [(.obj []), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)]), (.obj [("foo", .null)])])]) = false := by decide +kernel

/-- "items and subitems" — "fewer items is valid": instance `[[{"foo": null}], [{"foo": null}]]` is valid. -/
theorem items_g4_t6 :
    valid schema_g4 (.arr [(.arr [(.obj [("foo", .null)])]), (.arr [(.obj [("foo", .null)])])]) = true := by decide +kernel

-- § Group 5: nested items
/-- Schema of group 5, "nested items".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "type": "array", "items": {"type": "array", "items": {"type": "array", "items": {"type": "array", "items": {"type": "number"}}}}}` -/
def schema_g5 : Schema :=
  (.all [.type [.array], .items [] (some (.all [.type [.array], .items [] (some (.all [.type [.array], .items [] (some (.all [.type [.array], .items [] (some (.all [.type [.number]]))]))]))]))])

/-- "nested items" — "valid nested array": instance `[[[[1]], [[2], [3]]], [[[4], [5], [6]]]]` is valid. -/
theorem items_g5_t1 :
    valid schema_g5 (.arr [(.arr [(.arr [(.arr [(.int 1)])]), (.arr [(.arr [(.int 2)]), (.arr [(.int 3)])])]), (.arr [(.arr [(.arr [(.int 4)]), (.arr [(.int 5)]), (.arr [(.int 6)])])])]) = true := by decide +kernel

/-- "nested items" — "nested array with invalid type": instance `[[[["1"]], [[2], [3]]], [[[4], [5], [6]]]]` is invalid. -/
theorem items_g5_t2 :
    valid schema_g5 (.arr [(.arr [(.arr [(.arr [(.str "1")])]), (.arr [(.arr [(.int 2)]), (.arr [(.int 3)])])]), (.arr [(.arr [(.arr [(.int 4)]), (.arr [(.int 5)]), (.arr [(.int 6)])])])]) = false := by decide +kernel

/-- "nested items" — "not deep enough": instance `[[[1], [2], [3]], [[4], [5], [6]]]` is invalid. -/
theorem items_g5_t3 :
    valid schema_g5 (.arr [(.arr [(.arr [(.int 1)]), (.arr [(.int 2)]), (.arr [(.int 3)])]), (.arr [(.arr [(.int 4)]), (.arr [(.int 5)]), (.arr [(.int 6)])])]) = false := by decide +kernel

-- § Group 6: prefixItems with no additional items allowed
/-- Schema of group 6, "prefixItems with no additional items allowed".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{}, {}, {}], "items": false}` -/
def schema_g6 : Schema :=
  (.all [.items [(.all []), (.all []), (.all [])] (some .ff)])

/-- "prefixItems with no additional items allowed" — "empty array": instance `[]` is valid. -/
theorem items_g6_t1 :
    valid schema_g6 (.arr []) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "fewer number of items present (1)": instance `[1]` is valid. -/
theorem items_g6_t2 :
    valid schema_g6 (.arr [(.int 1)]) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "fewer number of items present (2)": instance `[1, 2]` is valid. -/
theorem items_g6_t3 :
    valid schema_g6 (.arr [(.int 1), (.int 2)]) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "equal number of items present": instance `[1, 2, 3]` is valid. -/
theorem items_g6_t4 :
    valid schema_g6 (.arr [(.int 1), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "prefixItems with no additional items allowed" — "additional items are not permitted": instance `[1, 2, 3, 4]` is invalid. -/
theorem items_g6_t5 :
    valid schema_g6 (.arr [(.int 1), (.int 2), (.int 3), (.int 4)]) = false := by decide +kernel

-- § Group 7: items does not look in applicators, valid case
/-- Schema of group 7, "items does not look in applicators, valid case".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "allOf": [{"prefixItems": [{"minimum": 3}]}], "items": {"minimum": 5}}` -/
def schema_g7 : Schema :=
  (.all [.all [(.all [.items [(.all [.minimum 3 1])] none])], .items [] (some (.all [.minimum 5 1]))])

/-- "items does not look in applicators, valid case" — "prefixItems in allOf does not constrain items, invalid case": instance `[3, 5]` is invalid. -/
theorem items_g7_t1 :
    valid schema_g7 (.arr [(.int 3), (.int 5)]) = false := by decide +kernel

/-- "items does not look in applicators, valid case" — "prefixItems in allOf does not constrain items, valid case": instance `[5, 5]` is valid. -/
theorem items_g7_t2 :
    valid schema_g7 (.arr [(.int 5), (.int 5)]) = true := by decide +kernel

-- § Group 8: prefixItems validation adjusts the starting index for items
/-- Schema of group 8, "prefixItems validation adjusts the starting index for items".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{"type": "string"}], "items": {"type": "integer"}}` -/
def schema_g8 : Schema :=
  (.all [.items [(.all [.type [.string]])] (some (.all [.type [.integer]]))])

/-- "prefixItems validation adjusts the starting index for items" — "valid items": instance `["x", 2, 3]` is valid. -/
theorem items_g8_t1 :
    valid schema_g8 (.arr [(.str "x"), (.int 2), (.int 3)]) = true := by decide +kernel

/-- "prefixItems validation adjusts the starting index for items" — "wrong type of second item": instance `["x", "y"]` is invalid. -/
theorem items_g8_t2 :
    valid schema_g8 (.arr [(.str "x"), (.str "y")]) = false := by decide +kernel

-- § Group 9: items with heterogeneous array
/-- Schema of group 9, "items with heterogeneous array".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "prefixItems": [{}], "items": false}` -/
def schema_g9 : Schema :=
  (.all [.items [(.all [])] (some .ff)])

/-- "items with heterogeneous array" — "heterogeneous invalid instance": instance `["foo", "bar", 37]` is invalid. -/
theorem items_g9_t1 :
    valid schema_g9 (.arr [(.str "foo"), (.str "bar"), (.int 37)]) = false := by decide +kernel

/-- "items with heterogeneous array" — "valid instance": instance `[null]` is valid. -/
theorem items_g9_t2 :
    valid schema_g9 (.arr [.null]) = true := by decide +kernel

-- § Group 10: items with null instance elements
/-- Schema of group 10, "items with null instance elements".
    Source: `{"$schema": "https://json-schema.org/draft/2020-12/schema", "items": {"type": "null"}}` -/
def schema_g10 : Schema :=
  (.all [.items [] (some (.all [.type [.null]]))])

/-- "items with null instance elements" — "allows null elements": instance `[null]` is valid. -/
theorem items_g10_t1 :
    valid schema_g10 (.arr [.null]) = true := by decide +kernel

end EinsteinOS.JsonSchema.Draft2020.Items
