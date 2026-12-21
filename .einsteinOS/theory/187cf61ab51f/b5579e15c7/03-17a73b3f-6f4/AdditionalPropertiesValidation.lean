/-!
# MODULE: additional_properties_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/additionalProperties.json
Formal theory of `additionalProperties`: which object members count as additional and how they are validated.

## Source semantics
- `additionalProperties` applies only to members whose name is neither listed in a sibling
  `properties` nor matched by a sibling `patternProperties` (patterns `^lit` = anchored prefix).
- `false` forbids every additional member; a schema value validates each additional member.
- Applicators in `allOf` or `dependentSchemas` are invisible to it (siblings only, spec 10.2).
- Absent keyword behaves like the empty schema; non-objects are ignored.
Every test case of the file is one theorem `verdict g<N> data = some valid`, proved by kernel
evaluation of the model. `some false` means a genuine validation failure; fuel exhaustion and
unresolved references give `none`, so a proof of `some false` cannot come from either.
Numbers are exact decimals, so `1 = 1.0` and `-2 = -2.0`; JSON kinds never mix (`false ≠ 0`).

## Form template identifiers
- JSON-Schema-Test-Suite group `schema` → `g<N> : Doc` (node table, node 0 = root, remotes appended)
- test `data` → `J` value; test `valid` → `verdict g<N> data = some true/false`
- Go `Schema.Resolve` (`$id` base, `$anchor`, JSON pointer) → `baseOf`, `ptrOf`, `resolve`, `lookup`
- Go `Resolved.Validate` → `validate` / `eval` (fuel-bounded; `Res.stuck` never counts as a verdict)
- annotation tracking for unevaluated keywords → `Res.ok ann`
- `additionalProperties` → `Kw.additionalProperties`, sibling test → `covered`, regex → `patMatch`

-/

namespace EinsteinOS.JsonSchema.AdditionalPropertiesValidation

-- § Core model: JSON values, exact decimal numbers, schema node tables

/-- A JSON number as an exact decimal `m · 10^(-e)`; `1` and `1.0` are different
representations of the same value. -/
structure Num where
  m : Int
  e : Nat
deriving DecidableEq

/-- `10^n` as an integer. -/
def pow10 (n : Nat) : Int := Int.ofNat (10 ^ n)

/-- Numeric equality across representations (`1 = 1.0`, `-2 = -2.0`). -/
def Num.eqv (a b : Num) : Bool := a.m * pow10 b.e == b.m * pow10 a.e

/-- Numeric order `a ≤ b`. -/
def Num.le (a b : Num) : Bool := decide (a.m * pow10 b.e ≤ b.m * pow10 a.e)

/-- A number is an integer when its fractional part is zero (`1.0` is an integer). -/
def Num.isInt (a : Num) : Bool := a.m % pow10 a.e == 0

/-- `a` is a multiple of `d`: `a / d` is an integer. -/
def Num.multipleOf (a d : Num) : Bool := (a.m * pow10 d.e) % (d.m * pow10 a.e) == 0

/-- JSON instances. Objects are association lists with unique keys. -/
inductive J where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | arr (xs : List J)
  | obj (kvs : List (String × J))

mutual
/-- Structural JSON equality: numbers compare by value, objects ignore key order,
`false ≠ 0` and `true ≠ 1` because the kinds differ. -/
def J.beq : J → J → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a.eqv b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => J.beqList xs ys
  | .obj a, .obj b => a.length == b.length && J.objSub a b
  | _, _ => false
/-- Pointwise equality of arrays (same length, same order). -/
def J.beqList : List J → List J → Bool
  | [], [] => true
  | x :: xs, y :: ys => J.beq x y && J.beqList xs ys
  | _, _ => false
/-- Every member of the first object appears with an equal value in the second. -/
def J.objSub : List (String × J) → List (String × J) → Bool
  | [], _ => true
  | (k, v) :: rest, b =>
    (match b.lookup k with
     | some w => J.beq v w
     | none => false) && J.objSub rest b
end

/-- The primitive types of the `type` keyword. -/
inductive Ty where
  | null | boolean | object | array | number | string | integer
deriving DecidableEq

/-- Schema keywords. Subschemas are referenced by their index in the node table. -/
inductive Kw where
  | type (t : Ty)
  | const (v : J)
  | enum (vs : List J)
  | maximum (n : Num)
  | minimum (n : Num)
  | multipleOf (n : Num)
  | maxLength (n : Nat)
  | minLength (n : Nat)
  | minProperties (n : Nat)
  | required (ks : List String)
  | properties (ps : List (String × Nat))
  | patternProperties (ps : List (String × Nat))
  | additionalProperties (s : Nat)
  | propertyNames (s : Nat)
  | dependentRequired (d : List (String × List String))
  | dependentSchemas (d : List (String × Nat))
  | allOf (ss : List Nat)
  | anyOf (ss : List Nat)
  | oneOf (ss : List Nat)
  | not (s : Nat)
  | ifThenElse (i : Nat) (t : Option Nat) (e : Option Nat)
  | items (s : Nat)
  | contains (s : Nat)
  | ref (u : String)
  | dynamicRef (u : String)
  | unevaluatedProperties (s : Nat)
  | annotation (name : String) (v : J)

/-- One schema node: its place in the document tree (`parent`, pointer segment
`seg`), its identifiers, and either a boolean schema or a keyword list. -/
structure Node where
  parent : Option Nat := none
  seg : String := ""
  id : Option String := none
  anchor : Option String := none
  dynAnchor : Option String := none
  boolSchema : Option Bool := none
  kws : List Kw := []

/-- A compiled schema document: node `0` is the root; remote documents follow. -/
abbrev Doc := List Node

/-- URIs and fragments as character lists. -/
abbrev U := List Char

/-- `n`-th element. -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => nth as n

-- § URI resolution

/-- Base URI used for a root schema without `$id`. -/
def rootBase : U := "urn:x-root".toList

/-- The URI without its fragment. -/
def U.noFrag (u : U) : U := u.takeWhile (· != '#')

/-- The fragment of a URI (text after `#`). -/
def U.frag (u : U) : U := (u.dropWhile (· != '#')).drop 1

/-- The directory part of a URI (up to and including the last `/`). -/
def U.dir (u : U) : U := (u.noFrag.reverse.dropWhile (· != '/')).reverse

/-- RFC 3986 reference resolution, restricted to the forms used by the suite:
fragment-only, absolute (has a scheme), and path-relative references. -/
def resolve (base ref : U) : U :=
  if ref.head? == some '#' then base.noFrag ++ ref
  else if ref.contains ':' then ref
  else base.dir ++ ref

/-- Base URI of node `i`: the nearest enclosing `$id`, resolved against its parent's base. -/
def baseOf (doc : Doc) : Nat → Nat → U
  | 0, _ => rootBase
  | f + 1, i =>
    match nth doc i with
    | none => rootBase
    | some n =>
      let pb := match n.parent with
        | some p => baseOf doc f p
        | none => rootBase
      match n.id with
      | some id => resolve pb id.toList
      | none => pb

/-- JSON pointer of node `i` inside its schema resource (empty at a resource root). -/
def ptrOf (doc : Doc) : Nat → Nat → U
  | 0, _ => []
  | f + 1, i =>
    match nth doc i with
    | none => []
    | some n =>
      if n.id.isSome then []
      else match n.parent with
        | some p => ptrOf doc f p ++ n.seg.toList
        | none => []

/-- Find the node identified by an absolute URI: a JSON-pointer fragment (or none)
selects by location, a plain-name fragment selects by `$anchor` or `$dynamicAnchor`. -/
def lookup (doc : Doc) (u : U) : Option Nat :=
  let b := u.noFrag
  let fr := u.frag
  (List.range doc.length).find? fun i =>
    match nth doc i with
    | none => false
    | some n =>
      baseOf doc (doc.length + 1) i == b &&
      (if fr.isEmpty || fr.head? == some '/' then ptrOf doc (doc.length + 1) i == fr
       else (n.anchor.map String.toList == some fr || n.dynAnchor.map String.toList == some fr))

/-- Find the `$dynamicAnchor` named `name` declared in the resource with base `b`. -/
def lookupDyn (doc : Doc) (b name : U) : Option Nat :=
  (List.range doc.length).find? fun i =>
    match nth doc i with
    | none => false
    | some n => baseOf doc (doc.length + 1) i == b && n.dynAnchor.map String.toList == some name

-- § Evaluation

/-- Evaluation outcome: valid with the property names it evaluated (annotations
for `unevaluatedProperties`), invalid, or stuck (fuel exhausted / unresolved reference). -/
inductive Res where
  | ok (ann : List String)
  | bad
  | stuck

/-- Conjunction of results, collecting annotations. -/
def Res.all : List Res → Res
  | [] => .ok []
  | r :: rs =>
    match r, Res.all rs with
    | .stuck, _ => .stuck
    | _, .stuck => .stuck
    | .ok a, .ok b => .ok (a ++ b)
    | _, _ => .bad

/-- Annotations of the valid results among `rs`. -/
def Res.oks : List Res → List String
  | [] => []
  | .ok a :: rs => a ++ Res.oks rs
  | _ :: rs => Res.oks rs

/-- Some result is stuck. -/
def Res.anyStuck : List Res → Bool
  | [] => false
  | .stuck :: _ => true
  | _ :: rs => Res.anyStuck rs

/-- Number of valid results. -/
def Res.countOk : List Res → Nat
  | [] => 0
  | .ok _ :: rs => Res.countOk rs + 1
  | _ :: rs => Res.countOk rs

/-- Replace the annotations of a valid result. -/
def Res.setAnn (r : Res) (a : List String) : Res :=
  match r with
  | .ok _ => .ok a
  | r => r

/-- Add annotations to a valid result. -/
def Res.addAnn (r : Res) (a : List String) : Res :=
  match r with
  | .ok b => .ok (a ++ b)
  | r => r

/-- The verdict of a result: `some true` valid, `some false` invalid, `none` stuck. -/
def Res.verdict : Res → Option Bool
  | .ok _ => some true
  | .bad => some false
  | .stuck => none

/-- Boolean to result. -/
def Res.ofBool (b : Bool) : Res := if b then .ok [] else .bad

/-- `type` keyword check (`integer` accepts any number with zero fractional part). -/
def typeOk : Ty → J → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .object, .obj _ => true
  | .array, .arr _ => true
  | .number, .num _ => true
  | .string, .str _ => true
  | .integer, .num n => n.isInt
  | _, _ => false

/-- Substring test on character lists. -/
def infixB (p : U) : U → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || infixB p cs

/-- Regex model for `patternProperties`: patterns `^lit` are anchored literal
prefixes, other patterns are unanchored literals. -/
def patMatch (p k : String) : Bool :=
  match p.toList with
  | '^' :: lit => lit.isPrefixOf k.toList
  | lit => infixB lit k.toList

/-- Property `k` is covered by a sibling `properties` or `patternProperties`. -/
def covered (n : Node) (k : String) : Bool :=
  n.kws.any fun
    | .properties ps => ps.any (·.1 == k)
    | .patternProperties ps => ps.any (patMatch ·.1 k)
    | _ => false

/-- The key list of an object. -/
def keys (kvs : List (String × J)) : List String := kvs.map (·.1)

/-- One keyword of node `i` applied to instance `x`; `rec` evaluates a subschema
in the given dynamic scope. -/
def kwEval (doc : Doc) (rec : List U → Nat → J → Res) (sc : List U) (i : Nat) (n : Node)
    (x : J) : Kw → Res
  | .type t => Res.ofBool (typeOk t x)
  | .const v => Res.ofBool (J.beq v x)
  | .enum vs => Res.ofBool (vs.any (J.beq · x))
  | .maximum b => match x with | .num a => Res.ofBool (a.le b) | _ => .ok []
  | .minimum b => match x with | .num a => Res.ofBool (b.le a) | _ => .ok []
  | .multipleOf d => match x with | .num a => Res.ofBool (a.multipleOf d) | _ => .ok []
  | .maxLength l => match x with | .str s => Res.ofBool (decide (s.length ≤ l)) | _ => .ok []
  | .minLength l => match x with | .str s => Res.ofBool (decide (l ≤ s.length)) | _ => .ok []
  | .minProperties l => match x with
    | .obj kvs => Res.ofBool (decide (l ≤ kvs.length)) | _ => .ok []
  | .required ks => match x with
    | .obj kvs => Res.ofBool (ks.all (keys kvs).contains) | _ => .ok []
  | .properties ps => match x with
    | .obj kvs => Res.all (kvs.map fun (k, v) =>
        match ps.lookup k with
        | some s => (rec sc s v).setAnn [k]
        | none => .ok [])
    | _ => .ok []
  | .patternProperties ps => match x with
    | .obj kvs => Res.all (kvs.map fun (k, v) =>
        Res.all (ps.map fun (p, s) => if patMatch p k then (rec sc s v).setAnn [k] else .ok []))
    | _ => .ok []
  | .additionalProperties s => match x with
    | .obj kvs => Res.all (kvs.map fun (k, v) =>
        if covered n k then .ok [] else (rec sc s v).setAnn [k])
    | _ => .ok []
  | .propertyNames s => match x with
    | .obj kvs => (Res.all (kvs.map fun (k, _) => rec sc s (.str k))).setAnn []
    | _ => .ok []
  | .dependentRequired d => match x with
    | .obj kvs => Res.ofBool (d.all fun (k, rs) =>
        !(keys kvs).contains k || rs.all (keys kvs).contains)
    | _ => .ok []
  | .dependentSchemas d => match x with
    | .obj kvs => Res.all (d.map fun (k, s) => if (keys kvs).contains k then rec sc s x else .ok [])
    | _ => .ok []
  | .allOf ss => Res.all (ss.map (rec sc · x))
  | .anyOf ss =>
    let rs := ss.map (rec sc · x)
    if Res.anyStuck rs then .stuck
    else if Res.countOk rs == 0 then .bad else .ok (Res.oks rs)
  | .oneOf ss =>
    let rs := ss.map (rec sc · x)
    if Res.anyStuck rs then .stuck
    else if Res.countOk rs == 1 then .ok (Res.oks rs) else .bad
  | .not s => match rec sc s x with
    | .ok _ => .bad
    | .bad => .ok []
    | .stuck => .stuck
  | .ifThenElse c t e => match rec sc c x with
    | .ok a => match t with
      | some t => (rec sc t x).addAnn a
      | none => .ok a
    | .bad => match e with
      | some e => rec sc e x
      | none => .ok []
    | .stuck => .stuck
  | .items s => match x with
    | .arr xs => (Res.all (xs.map (rec sc s))).setAnn []
    | _ => .ok []
  | .contains s => match x with
    | .arr xs =>
      let rs := xs.map (rec sc s)
      if Res.anyStuck rs then .stuck else Res.ofBool (Res.countOk rs != 0)
    | _ => .ok []
  | .ref u =>
    match lookup doc (resolve (baseOf doc (doc.length + 1) i) u.toList) with
    | some j => rec sc j x
    | none => .stuck
  | .dynamicRef u =>
    let r := resolve (baseOf doc (doc.length + 1) i) u.toList
    match lookup doc r with
    | none => .stuck
    | some j =>
      let fr := U.frag r
      let bookend := !fr.isEmpty && fr.head? != some '/' &&
        (match nth doc j with
         | some m => m.dynAnchor.map String.toList == some fr
         | none => false)
      let tgt := if bookend then (sc.findSome? (lookupDyn doc · fr)).getD j else j
      rec sc tgt x
  | .unevaluatedProperties _ => .ok []
  | .annotation _ _ => .ok []

/-- After the other keywords of a node succeed with annotations `ann`,
`unevaluatedProperties` validates every property none of them evaluated. -/
def unevalEval (rec : List U → Nat → J → Res) (sc : List U) (ann : List String) (x : J) :
    Kw → Res
  | .unevaluatedProperties s => match x with
    | .obj kvs => Res.all (kvs.map fun (k, v) =>
        if ann.contains k then .ok [] else (rec sc s v).setAnn [k])
    | _ => .ok []
  | _ => .ok []

/-- Evaluate node `i` against `x` in dynamic scope `sc` (outermost resource first),
with `fuel` bounding the evaluation depth. -/
def eval (doc : Doc) : Nat → List U → Nat → J → Res
  | 0, _, _, _ => .stuck
  | f + 1, sc, i, x =>
    match nth doc i with
    | none => .stuck
    | some n =>
      let b := baseOf doc (doc.length + 1) i
      let sc' := if sc.getLast? == some b then sc else sc ++ [b]
      match n.boolSchema with
      | some true => .ok []
      | some false => .bad
      | none =>
        match Res.all (n.kws.map (kwEval doc (eval doc f) sc' i n x)) with
        | .ok ann => (Res.all (n.kws.map (unevalEval (eval doc f) sc' ann x))).addAnn ann
        | r => r

/-- Validate instance `x` against the root (node `0`) of `doc`. -/
def validate (doc : Doc) (x : J) : Res := eval doc 64 [] 0 x

/-- The verdict a test case expects: `some true` valid, `some false` invalid. -/
def verdict (doc : Doc) (x : J) : Option Bool := (validate doc x).verdict

-- § Group 1: additionalProperties being false does not allow other properties
/-- Schema of group 1, “additionalProperties being false does not allow other properties”, compiled to a node table (node 0 is the root). Specification core 10.3.2.3: “The value of "additionalProperties" MUST be a valid JSON Schema. Boolean "false" forbids everything.”. -/
def g1 : Doc := [
    /- 0 -/ { kws := [.properties [("foo", 1), ("bar", 2)], .patternProperties [("^v", 3)], .additionalProperties 4] },
    /- 1 -/ { parent := some 0, seg := "/properties/foo" },
    /- 2 -/ { parent := some 0, seg := "/properties/bar" },
    /- 3 -/ { parent := some 0, seg := "/patternProperties/^v" },
    /- 4 -/ { parent := some 0, seg := "/additionalProperties", boolSchema := some false }]

/-- additionalProperties being false does not allow other properties — no additional properties is valid: the instance is valid. -/
theorem g1_t1_no_additional_properties_is_valid :
    verdict g1 (.obj [("foo", .num ⟨1, 0⟩)]) = some true := by
  decide +kernel

/-- additionalProperties being false does not allow other properties — an additional property is invalid: the instance is invalid. -/
theorem g1_t2_an_additional_property_is_invalid :
    verdict g1 (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩), ("quux", .str "boom")]) = some false := by
  decide +kernel

/-- additionalProperties being false does not allow other properties — ignores arrays: the instance is valid. -/
theorem g1_t3_ignores_arrays :
    verdict g1 (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = some true := by
  decide +kernel

/-- additionalProperties being false does not allow other properties — ignores strings: the instance is valid. -/
theorem g1_t4_ignores_strings :
    verdict g1 (.str "foobarbaz") = some true := by
  decide +kernel

/-- additionalProperties being false does not allow other properties — ignores other non-objects: the instance is valid. -/
theorem g1_t5_ignores_other_non_objects :
    verdict g1 (.num ⟨12, 0⟩) = some true := by
  decide +kernel

/-- additionalProperties being false does not allow other properties — patternProperties are not additional properties: the instance is valid. -/
theorem g1_t6_patternproperties_are_not_additional_properties :
    verdict g1 (.obj [("foo", .num ⟨1, 0⟩), ("vroom", .num ⟨2, 0⟩)]) = some true := by
  decide +kernel

/-- additionalProperties being false does not allow other properties: every non-object instance is valid (the object keywords ignore it). -/
theorem g1_ignores_every_non_object :
    ∀ x : J, (∀ kvs, x ≠ .obj kvs) → verdict g1 x = some true := by
  intro x h
  cases x with
  | obj kvs => exact absurd rfl (h kvs)
  | _ => rfl

-- § Group 2: non-ASCII pattern with additionalProperties
/-- Schema of group 2, “non-ASCII pattern with additionalProperties”, compiled to a node table (node 0 is the root). Specification core 10.3.2.3. -/
def g2 : Doc := [
    /- 0 -/ { kws := [.patternProperties [("^á", 1)], .additionalProperties 2] },
    /- 1 -/ { parent := some 0, seg := "/patternProperties/^á" },
    /- 2 -/ { parent := some 0, seg := "/additionalProperties", boolSchema := some false }]

/-- non-ASCII pattern with additionalProperties — matching the pattern is valid: the instance is valid. -/
theorem g2_t1_matching_the_pattern_is_valid :
    verdict g2 (.obj [("ármányos", .num ⟨2, 0⟩)]) = some true := by
  decide +kernel

/-- non-ASCII pattern with additionalProperties — not matching the pattern is invalid: the instance is invalid. -/
theorem g2_t2_not_matching_the_pattern_is_invalid :
    verdict g2 (.obj [("élmény", .num ⟨2, 0⟩)]) = some false := by
  decide +kernel

-- § Group 3: additionalProperties with schema
/-- Schema of group 3, “additionalProperties with schema”, compiled to a node table (node 0 is the root). Specification core 10.3.2.3: “The value of "additionalProperties" MUST be a valid JSON Schema.”. -/
def g3 : Doc := [
    /- 0 -/ { kws := [.properties [("foo", 1), ("bar", 2)], .additionalProperties 3] },
    /- 1 -/ { parent := some 0, seg := "/properties/foo" },
    /- 2 -/ { parent := some 0, seg := "/properties/bar" },
    /- 3 -/ { parent := some 0, seg := "/additionalProperties", kws := [.type .boolean] }]

/-- additionalProperties with schema — no additional properties is valid: the instance is valid. -/
theorem g3_t1_no_additional_properties_is_valid :
    verdict g3 (.obj [("foo", .num ⟨1, 0⟩)]) = some true := by
  decide +kernel

/-- additionalProperties with schema — an additional valid property is valid: the instance is valid. -/
theorem g3_t2_an_additional_valid_property_is_valid :
    verdict g3 (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩), ("quux", .bool true)]) = some true := by
  decide +kernel

/-- additionalProperties with schema — an additional invalid property is invalid: the instance is invalid. -/
theorem g3_t3_an_additional_invalid_property_is_invalid :
    verdict g3 (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩), ("quux", .num ⟨12, 0⟩)]) = some false := by
  decide +kernel

-- § Group 4: additionalProperties can exist by itself
/-- Schema of group 4, “additionalProperties can exist by itself”, compiled to a node table (node 0 is the root). Specification core 10.3.2.3: “With no other applicator applying to object instances. This validates all the instance values irrespective of their property names”. -/
def g4 : Doc := [
    /- 0 -/ { kws := [.additionalProperties 1] },
    /- 1 -/ { parent := some 0, seg := "/additionalProperties", kws := [.type .boolean] }]

/-- additionalProperties can exist by itself — an additional valid property is valid: the instance is valid. -/
theorem g4_t1_an_additional_valid_property_is_valid :
    verdict g4 (.obj [("foo", .bool true)]) = some true := by
  decide +kernel

/-- additionalProperties can exist by itself — an additional invalid property is invalid: the instance is invalid. -/
theorem g4_t2_an_additional_invalid_property_is_invalid :
    verdict g4 (.obj [("foo", .num ⟨1, 0⟩)]) = some false := by
  decide +kernel

-- § Group 5: additionalProperties are allowed by default
/-- Schema of group 5, “additionalProperties are allowed by default”, compiled to a node table (node 0 is the root). Specification core 10.3.2.3: “Omitting this keyword has the same assertion behavior as an empty schema.”. -/
def g5 : Doc := [
    /- 0 -/ { kws := [.properties [("foo", 1), ("bar", 2)]] },
    /- 1 -/ { parent := some 0, seg := "/properties/foo" },
    /- 2 -/ { parent := some 0, seg := "/properties/bar" }]

/-- additionalProperties are allowed by default — additional properties are allowed: the instance is valid. -/
theorem g5_t1_additional_properties_are_allowed :
    verdict g5 (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩), ("quux", .bool true)]) = some true := by
  decide +kernel

-- § Group 6: additionalProperties does not look in applicators
/-- Schema of group 6, “additionalProperties does not look in applicators”, compiled to a node table (node 0 is the root). Specification core 10.2: “Subschemas of applicator keywords evaluate the instance completely independently such that the results of one such subschema MUST NOT impact the results of sibling subschemas.”. -/
def g6 : Doc := [
    /- 0 -/ { kws := [.allOf [1], .additionalProperties 3] },
    /- 1 -/ { parent := some 0, seg := "/allOf/0", kws := [.properties [("foo", 2)]] },
    /- 2 -/ { parent := some 1, seg := "/properties/foo" },
    /- 3 -/ { parent := some 0, seg := "/additionalProperties", kws := [.type .boolean] }]

/-- additionalProperties does not look in applicators — properties defined in allOf are not examined: the instance is invalid. -/
theorem g6_t1_properties_defined_in_allof_are_not_examined :
    verdict g6 (.obj [("foo", .num ⟨1, 0⟩), ("bar", .bool true)]) = some false := by
  decide +kernel

-- § Group 7: additionalProperties with null valued instance properties
/-- Schema of group 7, “additionalProperties with null valued instance properties”, compiled to a node table (node 0 is the root). Specification core 10.3.2.3. -/
def g7 : Doc := [
    /- 0 -/ { kws := [.additionalProperties 1] },
    /- 1 -/ { parent := some 0, seg := "/additionalProperties", kws := [.type .null] }]

/-- additionalProperties with null valued instance properties — allows null values: the instance is valid. -/
theorem g7_t1_allows_null_values :
    verdict g7 (.obj [("foo", .null)]) = some true := by
  decide +kernel

-- § Group 8: additionalProperties with propertyNames
/-- Schema of group 8, “additionalProperties with propertyNames”, compiled to a node table (node 0 is the root). -/
def g8 : Doc := [
    /- 0 -/ { kws := [.propertyNames 1, .additionalProperties 2] },
    /- 1 -/ { parent := some 0, seg := "/propertyNames", kws := [.maxLength 5] },
    /- 2 -/ { parent := some 0, seg := "/additionalProperties", kws := [.type .number] }]

/-- additionalProperties with propertyNames — Valid against both keywords: the instance is valid. -/
theorem g8_t1_valid_against_both_keywords :
    verdict g8 (.obj [("apple", .num ⟨4, 0⟩)]) = some true := by
  decide +kernel

/-- additionalProperties with propertyNames — Valid against propertyNames, but not additionalProperties: the instance is invalid. -/
theorem g8_t2_valid_against_propertynames_but_not_additionalproperties :
    verdict g8 (.obj [("fig", .num ⟨2, 0⟩), ("pear", .str "available")]) = some false := by
  decide +kernel

-- § Group 9: dependentSchemas with additionalProperties
/-- Schema of group 9, “dependentSchemas with additionalProperties”, compiled to a node table (node 0 is the root). -/
def g9 : Doc := [
    /- 0 -/ { kws := [.properties [("foo2", 1)], .dependentSchemas [("foo", 2), ("foo2", 3)], .additionalProperties 5] },
    /- 1 -/ { parent := some 0, seg := "/properties/foo2" },
    /- 2 -/ { parent := some 0, seg := "/dependentSchemas/foo" },
    /- 3 -/ { parent := some 0, seg := "/dependentSchemas/foo2", kws := [.properties [("bar", 4)]] },
    /- 4 -/ { parent := some 3, seg := "/properties/bar" },
    /- 5 -/ { parent := some 0, seg := "/additionalProperties", boolSchema := some false }]

/-- dependentSchemas with additionalProperties — additionalProperties doesn't consider dependentSchemas: the instance is invalid. -/
theorem g9_t1_additionalproperties_doesn_t_consider_dependentschemas :
    verdict g9 (.obj [("foo", .str "")]) = some false := by
  decide +kernel

/-- dependentSchemas with additionalProperties — additionalProperties can't see bar: the instance is invalid. -/
theorem g9_t2_additionalproperties_can_t_see_bar :
    verdict g9 (.obj [("bar", .str "")]) = some false := by
  decide +kernel

/-- dependentSchemas with additionalProperties — additionalProperties can't see bar even when foo2 is present: the instance is invalid. -/
theorem g9_t3_additionalproperties_can_t_see_bar_even_when_foo2_is_present :
    verdict g9 (.obj [("foo2", .str ""), ("bar", .str "")]) = some false := by
  decide +kernel

end EinsteinOS.JsonSchema.AdditionalPropertiesValidation
