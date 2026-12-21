/-!
# MODULE: dynamic_ref_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/dynamicRef.json
Formal theory of `$dynamicRef`/`$dynamicAnchor`: dynamic-scope resolution of references, including remote documents and `unevaluatedProperties`.

## Source semantics
- `$dynamicRef` first resolves like `$ref`. If the target carries a `$dynamicAnchor` with the
  fragment's name (the bookend), the reference is re-targeted to the first resource in the dynamic
  scope (outermost first) that declares that `$dynamicAnchor`; otherwise it behaves like `$ref`.
- The dynamic scope is the stack of schema resources entered during evaluation; leaving a
  subschema (e.g. `if`) pops it. `$anchor` with the same name never participates.
- JSON-pointer fragments make `$dynamicRef` static. Boolean targets are followed.
- `unevaluatedProperties` sees properties evaluated through `$ref`, `$dynamicRef` and siblings.
- Remote documents (`tree.json`, `extendible-dynamic-ref.json`, `detached-dynamicref.json`)
  are read from `internal/jsonschema/testdata/remotes/draft2020-12/` and appended to the table.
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
- `$dynamicRef` → `Kw.dynamicRef`, `$dynamicAnchor` → `Node.dynAnchor`, dynamic scope → `sc : List U`, scope search → `lookupDyn`
- `unevaluatedProperties` → `Kw.unevaluatedProperties` / `unevalEval`

-/

namespace EinsteinOS.JsonSchema.DynamicRefResolution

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

-- § Group 1: A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 1, “A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor”, compiled to a node table (node 0 is the root). -/
def g1 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamicRef-dynamicAnchor-same-schema/root", kws := [.type .array, .items 1] },
    /- 1 -/ { parent := some 0, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 2 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] }]

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: the instance is valid. -/
theorem g1_t1_an_array_of_strings_is_valid :
    verdict g1 (.arr [.str "foo", .str "bar"]) = some true := by
  decide +kernel

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: the instance is invalid. -/
theorem g1_t2_an_array_containing_non_strings_is_invalid :
    verdict g1 (.arr [.str "foo", .num ⟨42, 0⟩]) = some false := by
  decide +kernel

-- § Group 2: A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 2, “A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor”, compiled to a node table (node 0 is the root). -/
def g2 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamicRef-anchor-same-schema/root", kws := [.type .array, .items 1] },
    /- 1 -/ { parent := some 0, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 2 -/ { parent := some 0, seg := "/$defs/foo", anchor := some "items", kws := [.type .string] }]

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: the instance is valid. -/
theorem g2_t1_an_array_of_strings_is_valid :
    verdict g2 (.arr [.str "foo", .str "bar"]) = some true := by
  decide +kernel

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: the instance is invalid. -/
theorem g2_t2_an_array_containing_non_strings_is_invalid :
    verdict g2 (.arr [.str "foo", .num ⟨42, 0⟩]) = some false := by
  decide +kernel

-- § Group 3: A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 3, “A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor”, compiled to a node table (node 0 is the root). -/
def g3 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/ref-dynamicAnchor-same-schema/root", kws := [.type .array, .items 1] },
    /- 1 -/ { parent := some 0, seg := "/items", kws := [.ref "#items"] },
    /- 2 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] }]

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: the instance is valid. -/
theorem g3_t1_an_array_of_strings_is_valid :
    verdict g3 (.arr [.str "foo", .str "bar"]) = some true := by
  decide +kernel

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: the instance is invalid. -/
theorem g3_t2_an_array_containing_non_strings_is_invalid :
    verdict g3 (.arr [.str "foo", .num ⟨42, 0⟩]) = some false := by
  decide +kernel

-- § Group 4: A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated
/-- Schema of group 4, “A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated”, compiled to a node table (node 0 is the root). -/
def g4 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/typical-dynamic-resolution/root", kws := [.ref "list"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] },
    /- 2 -/ { parent := some 0, seg := "/$defs/list", id := some "list", kws := [.type .array, .items 3] },
    /- 3 -/ { parent := some 2, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 4 -/ { parent := some 2, seg := "/$defs/items", dynAnchor := some "items" }]

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array of strings is valid: the instance is valid. -/
theorem g4_t1_an_array_of_strings_is_valid :
    verdict g4 (.arr [.str "foo", .str "bar"]) = some true := by
  decide +kernel

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array containing non-strings is invalid: the instance is invalid. -/
theorem g4_t2_an_array_containing_non_strings_is_invalid :
    verdict g4 (.arr [.str "foo", .num ⟨42, 0⟩]) = some false := by
  decide +kernel

-- § Group 5: A $dynamicRef without anchor in fragment behaves identical to $ref
/-- Schema of group 5, “A $dynamicRef without anchor in fragment behaves identical to $ref”, compiled to a node table (node 0 is the root). -/
def g5 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamicRef-without-anchor/root", kws := [.ref "list"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] },
    /- 2 -/ { parent := some 0, seg := "/$defs/list", id := some "list", kws := [.type .array, .items 3] },
    /- 3 -/ { parent := some 2, seg := "/items", kws := [.dynamicRef "#/$defs/items"] },
    /- 4 -/ { parent := some 2, seg := "/$defs/items", dynAnchor := some "items", kws := [.type .number] }]

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of strings is invalid: the instance is invalid. -/
theorem g5_t1_an_array_of_strings_is_invalid :
    verdict g5 (.arr [.str "foo", .str "bar"]) = some false := by
  decide +kernel

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of numbers is valid: the instance is valid. -/
theorem g5_t2_an_array_of_numbers_is_valid :
    verdict g5 (.arr [.num ⟨24, 0⟩, .num ⟨42, 0⟩]) = some true := by
  decide +kernel

-- § Group 6: A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution
/-- Schema of group 6, “A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution”, compiled to a node table (node 0 is the root). -/
def g6 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamic-resolution-with-intermediate-scopes/root", kws := [.ref "intermediate-scope"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] },
    /- 2 -/ { parent := some 0, seg := "/$defs/intermediate-scope", id := some "intermediate-scope", kws := [.ref "list"] },
    /- 3 -/ { parent := some 0, seg := "/$defs/list", id := some "list", kws := [.type .array, .items 4] },
    /- 4 -/ { parent := some 3, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 5 -/ { parent := some 3, seg := "/$defs/items", dynAnchor := some "items" }]

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array of strings is valid: the instance is valid. -/
theorem g6_t1_an_array_of_strings_is_valid :
    verdict g6 (.arr [.str "foo", .str "bar"]) = some true := by
  decide +kernel

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array containing non-strings is invalid: the instance is invalid. -/
theorem g6_t2_an_array_containing_non_strings_is_invalid :
    verdict g6 (.arr [.str "foo", .num ⟨42, 0⟩]) = some false := by
  decide +kernel

-- § Group 7: An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution
/-- Schema of group 7, “An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution”, compiled to a node table (node 0 is the root). -/
def g7 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamic-resolution-ignores-anchors/root", kws := [.ref "list"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/foo", anchor := some "items", kws := [.type .string] },
    /- 2 -/ { parent := some 0, seg := "/$defs/list", id := some "list", kws := [.type .array, .items 3] },
    /- 3 -/ { parent := some 2, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 4 -/ { parent := some 2, seg := "/$defs/items", dynAnchor := some "items" }]

/-- An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution — Any array is valid: the instance is valid. -/
theorem g7_t1_any_array_is_valid :
    verdict g7 (.arr [.str "foo", .num ⟨42, 0⟩]) = some true := by
  decide +kernel

-- § Group 8: A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor
/-- Schema of group 8, “A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor”, compiled to a node table (node 0 is the root). -/
def g8 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamic-resolution-without-bookend/root", kws := [.ref "list"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] },
    /- 2 -/ { parent := some 0, seg := "/$defs/list", id := some "list", kws := [.type .array, .items 3] },
    /- 3 -/ { parent := some 2, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 4 -/ { parent := some 2, seg := "/$defs/items", anchor := some "items" }]

/-- A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid: the instance is valid. -/
theorem g8_t1_any_array_is_valid :
    verdict g8 (.arr [.str "foo", .num ⟨42, 0⟩]) = some true := by
  decide +kernel

-- § Group 9: A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor
/-- Schema of group 9, “A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor”, compiled to a node table (node 0 is the root). -/
def g9 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/unmatched-dynamic-anchor/root", kws := [.ref "list"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/foo", dynAnchor := some "items", kws := [.type .string] },
    /- 2 -/ { parent := some 0, seg := "/$defs/list", id := some "list", kws := [.type .array, .items 3] },
    /- 3 -/ { parent := some 2, seg := "/items", kws := [.dynamicRef "#items"] },
    /- 4 -/ { parent := some 2, seg := "/$defs/items", anchor := some "items", dynAnchor := some "foo" }]

/-- A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid: the instance is valid. -/
theorem g9_t1_any_array_is_valid :
    verdict g9 (.arr [.str "foo", .num ⟨42, 0⟩]) = some true := by
  decide +kernel

-- § Group 10: A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope
/-- Schema of group 10, “A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope”, compiled to a node table (node 0 is the root). -/
def g10 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/relative-dynamic-reference/root", dynAnchor := some "meta", kws := [.type .object, .properties [("foo", 1)], .ref "extended"] },
    /- 1 -/ { parent := some 0, seg := "/properties/foo", kws := [.const (.str "pass")] },
    /- 2 -/ { parent := some 0, seg := "/$defs/extended", id := some "extended", dynAnchor := some "meta", kws := [.type .object, .properties [("bar", 3)]] },
    /- 3 -/ { parent := some 2, seg := "/properties/bar", kws := [.ref "bar"] },
    /- 4 -/ { parent := some 0, seg := "/$defs/bar", id := some "bar", kws := [.type .object, .properties [("baz", 5)]] },
    /- 5 -/ { parent := some 4, seg := "/properties/baz", kws := [.dynamicRef "extended#meta"] }]

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is valid against the root: the instance is valid. -/
theorem g10_t1_the_recursive_part_is_valid_against_the_root :
    verdict g10 (.obj [("foo", .str "pass"), ("bar", .obj [("baz", .obj [("foo", .str "pass")])])]) = some true := by
  decide +kernel

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is not valid against the root: the instance is invalid. -/
theorem g10_t2_the_recursive_part_is_not_valid_against_the_root :
    verdict g10 (.obj [("foo", .str "pass"), ("bar", .obj [("baz", .obj [("foo", .str "fail")])])]) = some false := by
  decide +kernel

-- § Group 11: A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor
/-- Schema of group 11, “A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor”, compiled to a node table (node 0 is the root). -/
def g11 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/relative-dynamic-reference-without-bookend/root", dynAnchor := some "meta", kws := [.type .object, .properties [("foo", 1)], .ref "extended"] },
    /- 1 -/ { parent := some 0, seg := "/properties/foo", kws := [.const (.str "pass")] },
    /- 2 -/ { parent := some 0, seg := "/$defs/extended", id := some "extended", anchor := some "meta", kws := [.type .object, .properties [("bar", 3)]] },
    /- 3 -/ { parent := some 2, seg := "/properties/bar", kws := [.ref "bar"] },
    /- 4 -/ { parent := some 0, seg := "/$defs/bar", id := some "bar", kws := [.type .object, .properties [("baz", 5)]] },
    /- 5 -/ { parent := some 4, seg := "/properties/baz", kws := [.dynamicRef "extended#meta"] }]

/-- A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor — The recursive part doesn't need to validate against the root: the instance is valid. -/
theorem g11_t1_the_recursive_part_doesn_t_need_to_validate_against_the_root :
    verdict g11 (.obj [("foo", .str "pass"), ("bar", .obj [("baz", .obj [("foo", .str "fail")])])]) = some true := by
  decide +kernel

-- § Group 12: multiple dynamic paths to the $dynamicRef keyword
/-- Schema of group 12, “multiple dynamic paths to the $dynamicRef keyword”, compiled to a node table (node 0 is the root). -/
def g12 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamic-ref-with-multiple-paths/main", kws := [.ifThenElse 1 (some 3) (some 4)] },
    /- 1 -/ { parent := some 0, seg := "/if", kws := [.properties [("kindOfList", 2)], .required ["kindOfList"]] },
    /- 2 -/ { parent := some 1, seg := "/properties/kindOfList", kws := [.const (.str "numbers")] },
    /- 3 -/ { parent := some 0, seg := "/then", kws := [.ref "numberList"] },
    /- 4 -/ { parent := some 0, seg := "/else", kws := [.ref "stringList"] },
    /- 5 -/ { parent := some 0, seg := "/$defs/genericList", id := some "genericList", kws := [.properties [("list", 6)]] },
    /- 6 -/ { parent := some 5, seg := "/properties/list", kws := [.items 7] },
    /- 7 -/ { parent := some 6, seg := "/items", kws := [.dynamicRef "#itemType"] },
    /- 8 -/ { parent := some 5, seg := "/$defs/defaultItemType", dynAnchor := some "itemType" },
    /- 9 -/ { parent := some 0, seg := "/$defs/numberList", id := some "numberList", kws := [.ref "genericList"] },
    /- 10 -/ { parent := some 9, seg := "/$defs/itemType", dynAnchor := some "itemType", kws := [.type .number] },
    /- 11 -/ { parent := some 0, seg := "/$defs/stringList", id := some "stringList", kws := [.ref "genericList"] },
    /- 12 -/ { parent := some 11, seg := "/$defs/itemType", dynAnchor := some "itemType", kws := [.type .string] }]

/-- multiple dynamic paths to the $dynamicRef keyword — number list with number values: the instance is valid. -/
theorem g12_t1_number_list_with_number_values :
    verdict g12 (.obj [("kindOfList", .str "numbers"), ("list", .arr [.num ⟨11, 1⟩])]) = some true := by
  decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — number list with string values: the instance is invalid. -/
theorem g12_t2_number_list_with_string_values :
    verdict g12 (.obj [("kindOfList", .str "numbers"), ("list", .arr [.str "foo"])]) = some false := by
  decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with number values: the instance is invalid. -/
theorem g12_t3_string_list_with_number_values :
    verdict g12 (.obj [("kindOfList", .str "strings"), ("list", .arr [.num ⟨11, 1⟩])]) = some false := by
  decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with string values: the instance is valid. -/
theorem g12_t4_string_list_with_string_values :
    verdict g12 (.obj [("kindOfList", .str "strings"), ("list", .arr [.str "foo"])]) = some true := by
  decide +kernel

-- § Group 13: after leaving a dynamic scope, it is not used by a $dynamicRef
/-- Schema of group 13, “after leaving a dynamic scope, it is not used by a $dynamicRef”, compiled to a node table (node 0 is the root). -/
def g13 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamic-ref-leaving-dynamic-scope/main", kws := [.ifThenElse 1 (some 3) none] },
    /- 1 -/ { parent := some 0, seg := "/if", id := some "first_scope" },
    /- 2 -/ { parent := some 1, seg := "/$defs/thingy", dynAnchor := some "thingy", kws := [.type .number] },
    /- 3 -/ { parent := some 0, seg := "/then", id := some "second_scope", kws := [.ref "start"] },
    /- 4 -/ { parent := some 3, seg := "/$defs/thingy", dynAnchor := some "thingy", kws := [.type .null] },
    /- 5 -/ { parent := some 0, seg := "/$defs/start", id := some "start", kws := [.dynamicRef "inner_scope#thingy"] },
    /- 6 -/ { parent := some 0, seg := "/$defs/thingy", id := some "inner_scope", dynAnchor := some "thingy", kws := [.type .string] }]

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — string matches /$defs/thingy, but the $dynamicRef does not stop here: the instance is invalid. -/
theorem g13_t1_string_matches_defs_thingy_but_the_dynamicref_does_not_stop :
    verdict g13 (.str "a string") = some false := by
  decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — first_scope is not in dynamic scope for the $dynamicRef: the instance is invalid. -/
theorem g13_t2_first_scope_is_not_in_dynamic_scope_for_the_dynamicref :
    verdict g13 (.num ⟨42, 0⟩) = some false := by
  decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — /then/$defs/thingy is the final stop for the $dynamicRef: the instance is valid. -/
theorem g13_t3_then_defs_thingy_is_the_final_stop_for_the_dynamicref :
    verdict g13 .null = some true := by
  decide +kernel

-- § Group 14: strict-tree schema, guards against misspelled properties
/-- Schema of group 14, “strict-tree schema, guards against misspelled properties”, compiled to a node table (node 0 is the root). Remote documents loaded after the root: internal/jsonschema/testdata/remotes/draft2020-12/tree.json. -/
def g14 : Doc := [
    /- 0 -/ { id := some "http://localhost:1234/draft2020-12/strict-tree.json", dynAnchor := some "node", kws := [.ref "tree.json", .unevaluatedProperties 1] },
    /- 1 -/ { parent := some 0, seg := "/unevaluatedProperties", boolSchema := some false },
    /- 2 -/ { id := some "http://localhost:1234/draft2020-12/tree.json", dynAnchor := some "node", kws := [.type .object, .properties [("data", 3), ("children", 4)]] },
    /- 3 -/ { parent := some 2, seg := "/properties/data", boolSchema := some true },
    /- 4 -/ { parent := some 2, seg := "/properties/children", kws := [.type .array, .items 5] },
    /- 5 -/ { parent := some 4, seg := "/items", kws := [.dynamicRef "#node"] }]

/-- strict-tree schema, guards against misspelled properties — instance with misspelled field: the instance is invalid. -/
theorem g14_t1_instance_with_misspelled_field :
    verdict g14 (.obj [("children", .arr [.obj [("daat", .num ⟨1, 0⟩)]])]) = some false := by
  decide +kernel

/-- strict-tree schema, guards against misspelled properties — instance with correct field: the instance is valid. -/
theorem g14_t2_instance_with_correct_field :
    verdict g14 (.obj [("children", .arr [.obj [("data", .num ⟨1, 0⟩)]])]) = some true := by
  decide +kernel

-- § Group 15: tests for implementation dynamic anchor and reference link
/-- Schema of group 15, “tests for implementation dynamic anchor and reference link”, compiled to a node table (node 0 is the root). Remote documents loaded after the root: internal/jsonschema/testdata/remotes/draft2020-12/extendible-dynamic-ref.json. -/
def g15 : Doc := [
    /- 0 -/ { id := some "http://localhost:1234/draft2020-12/strict-extendible.json", kws := [.ref "extendible-dynamic-ref.json"] },
    /- 1 -/ { parent := some 0, seg := "/$defs/elements", dynAnchor := some "elements", kws := [.properties [("a", 2)], .required ["a"], .additionalProperties 3] },
    /- 2 -/ { parent := some 1, seg := "/properties/a", boolSchema := some true },
    /- 3 -/ { parent := some 1, seg := "/additionalProperties", boolSchema := some false },
    /- 4 -/ { id := some "http://localhost:1234/draft2020-12/extendible-dynamic-ref.json", kws := [.type .object, .properties [("elements", 5)], .required ["elements"], .additionalProperties 7] },
    /- 5 -/ { parent := some 4, seg := "/properties/elements", kws := [.type .array, .items 6] },
    /- 6 -/ { parent := some 5, seg := "/items", kws := [.dynamicRef "#elements"] },
    /- 7 -/ { parent := some 4, seg := "/additionalProperties", boolSchema := some false },
    /- 8 -/ { parent := some 4, seg := "/$defs/elements", dynAnchor := some "elements" }]

/-- tests for implementation dynamic anchor and reference link — incorrect parent schema: the instance is invalid. -/
theorem g15_t1_incorrect_parent_schema :
    verdict g15 (.obj [("a", .bool true)]) = some false := by
  decide +kernel

/-- tests for implementation dynamic anchor and reference link — incorrect extended schema: the instance is invalid. -/
theorem g15_t2_incorrect_extended_schema :
    verdict g15 (.obj [("elements", .arr [.obj [("b", .num ⟨1, 0⟩)]])]) = some false := by
  decide +kernel

/-- tests for implementation dynamic anchor and reference link — correct extended schema: the instance is valid. -/
theorem g15_t3_correct_extended_schema :
    verdict g15 (.obj [("elements", .arr [.obj [("a", .num ⟨1, 0⟩)]])]) = some true := by
  decide +kernel

-- § Group 16: $ref and $dynamicAnchor are independent of order - $defs first
/-- Schema of group 16, “$ref and $dynamicAnchor are independent of order - $defs first”, compiled to a node table (node 0 is the root). Remote documents loaded after the root: internal/jsonschema/testdata/remotes/draft2020-12/extendible-dynamic-ref.json. -/
def g16 : Doc := [
    /- 0 -/ { id := some "http://localhost:1234/draft2020-12/strict-extendible-allof-defs-first.json", kws := [.allOf [1, 2]] },
    /- 1 -/ { parent := some 0, seg := "/allOf/0", kws := [.ref "extendible-dynamic-ref.json"] },
    /- 2 -/ { parent := some 0, seg := "/allOf/1" },
    /- 3 -/ { parent := some 2, seg := "/$defs/elements", dynAnchor := some "elements", kws := [.properties [("a", 4)], .required ["a"], .additionalProperties 5] },
    /- 4 -/ { parent := some 3, seg := "/properties/a", boolSchema := some true },
    /- 5 -/ { parent := some 3, seg := "/additionalProperties", boolSchema := some false },
    /- 6 -/ { id := some "http://localhost:1234/draft2020-12/extendible-dynamic-ref.json", kws := [.type .object, .properties [("elements", 7)], .required ["elements"], .additionalProperties 9] },
    /- 7 -/ { parent := some 6, seg := "/properties/elements", kws := [.type .array, .items 8] },
    /- 8 -/ { parent := some 7, seg := "/items", kws := [.dynamicRef "#elements"] },
    /- 9 -/ { parent := some 6, seg := "/additionalProperties", boolSchema := some false },
    /- 10 -/ { parent := some 6, seg := "/$defs/elements", dynAnchor := some "elements" }]

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect parent schema: the instance is invalid. -/
theorem g16_t1_incorrect_parent_schema :
    verdict g16 (.obj [("a", .bool true)]) = some false := by
  decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect extended schema: the instance is invalid. -/
theorem g16_t2_incorrect_extended_schema :
    verdict g16 (.obj [("elements", .arr [.obj [("b", .num ⟨1, 0⟩)]])]) = some false := by
  decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — correct extended schema: the instance is valid. -/
theorem g16_t3_correct_extended_schema :
    verdict g16 (.obj [("elements", .arr [.obj [("a", .num ⟨1, 0⟩)]])]) = some true := by
  decide +kernel

-- § Group 17: $ref and $dynamicAnchor are independent of order - $ref first
/-- Schema of group 17, “$ref and $dynamicAnchor are independent of order - $ref first”, compiled to a node table (node 0 is the root). Remote documents loaded after the root: internal/jsonschema/testdata/remotes/draft2020-12/extendible-dynamic-ref.json. -/
def g17 : Doc := [
    /- 0 -/ { id := some "http://localhost:1234/draft2020-12/strict-extendible-allof-ref-first.json", kws := [.allOf [1, 5]] },
    /- 1 -/ { parent := some 0, seg := "/allOf/0" },
    /- 2 -/ { parent := some 1, seg := "/$defs/elements", dynAnchor := some "elements", kws := [.properties [("a", 3)], .required ["a"], .additionalProperties 4] },
    /- 3 -/ { parent := some 2, seg := "/properties/a", boolSchema := some true },
    /- 4 -/ { parent := some 2, seg := "/additionalProperties", boolSchema := some false },
    /- 5 -/ { parent := some 0, seg := "/allOf/1", kws := [.ref "extendible-dynamic-ref.json"] },
    /- 6 -/ { id := some "http://localhost:1234/draft2020-12/extendible-dynamic-ref.json", kws := [.type .object, .properties [("elements", 7)], .required ["elements"], .additionalProperties 9] },
    /- 7 -/ { parent := some 6, seg := "/properties/elements", kws := [.type .array, .items 8] },
    /- 8 -/ { parent := some 7, seg := "/items", kws := [.dynamicRef "#elements"] },
    /- 9 -/ { parent := some 6, seg := "/additionalProperties", boolSchema := some false },
    /- 10 -/ { parent := some 6, seg := "/$defs/elements", dynAnchor := some "elements" }]

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect parent schema: the instance is invalid. -/
theorem g17_t1_incorrect_parent_schema :
    verdict g17 (.obj [("a", .bool true)]) = some false := by
  decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect extended schema: the instance is invalid. -/
theorem g17_t2_incorrect_extended_schema :
    verdict g17 (.obj [("elements", .arr [.obj [("b", .num ⟨1, 0⟩)]])]) = some false := by
  decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — correct extended schema: the instance is valid. -/
theorem g17_t3_correct_extended_schema :
    verdict g17 (.obj [("elements", .arr [.obj [("a", .num ⟨1, 0⟩)]])]) = some true := by
  decide +kernel

-- § Group 18: $ref to $dynamicRef finds detached $dynamicAnchor
/-- Schema of group 18, “$ref to $dynamicRef finds detached $dynamicAnchor”, compiled to a node table (node 0 is the root). Remote documents loaded after the root: internal/jsonschema/testdata/remotes/draft2020-12/detached-dynamicref.json. -/
def g18 : Doc := [
    /- 0 -/ { kws := [.ref "http://localhost:1234/draft2020-12/detached-dynamicref.json#/$defs/foo"] },
    /- 1 -/ { id := some "http://localhost:1234/draft2020-12/detached-dynamicref.json" },
    /- 2 -/ { parent := some 1, seg := "/$defs/foo", kws := [.dynamicRef "#detached"] },
    /- 3 -/ { parent := some 1, seg := "/$defs/detached", dynAnchor := some "detached", kws := [.type .integer] }]

/-- $ref to $dynamicRef finds detached $dynamicAnchor — number is valid: the instance is valid. -/
theorem g18_t1_number_is_valid :
    verdict g18 (.num ⟨1, 0⟩) = some true := by
  decide +kernel

/-- $ref to $dynamicRef finds detached $dynamicAnchor — non-number is invalid: the instance is invalid. -/
theorem g18_t2_non_number_is_invalid :
    verdict g18 (.str "a") = some false := by
  decide +kernel

-- § Group 19: $dynamicRef points to a boolean schema
/-- Schema of group 19, “$dynamicRef points to a boolean schema”, compiled to a node table (node 0 is the root). -/
def g19 : Doc := [
    /- 0 -/ { kws := [.properties [("true", 3), ("false", 4)]] },
    /- 1 -/ { parent := some 0, seg := "/$defs/true", boolSchema := some true },
    /- 2 -/ { parent := some 0, seg := "/$defs/false", boolSchema := some false },
    /- 3 -/ { parent := some 0, seg := "/properties/true", kws := [.dynamicRef "#/$defs/true"] },
    /- 4 -/ { parent := some 0, seg := "/properties/false", kws := [.dynamicRef "#/$defs/false"] }]

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a true schema: the instance is valid. -/
theorem g19_t1_follow_dynamicref_to_a_true_schema :
    verdict g19 (.obj [("true", .num ⟨1, 0⟩)]) = some true := by
  decide +kernel

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a false schema: the instance is invalid. -/
theorem g19_t2_follow_dynamicref_to_a_false_schema :
    verdict g19 (.obj [("false", .num ⟨1, 0⟩)]) = some false := by
  decide +kernel

-- § Group 20: $dynamicRef skips over intermediate resources - direct reference
/-- Schema of group 20, “$dynamicRef skips over intermediate resources - direct reference”, compiled to a node table (node 0 is the root). -/
def g20 : Doc := [
    /- 0 -/ { id := some "https://test.json-schema.org/dynamic-ref-skips-intermediate-resource/main", kws := [.type .object, .properties [("bar-item", 1)]] },
    /- 1 -/ { parent := some 0, seg := "/properties/bar-item", kws := [.ref "item"] },
    /- 2 -/ { parent := some 0, seg := "/$defs/bar", id := some "bar", kws := [.type .array, .items 3] },
    /- 3 -/ { parent := some 2, seg := "/items", kws := [.ref "item"] },
    /- 4 -/ { parent := some 2, seg := "/$defs/item", id := some "item", kws := [.type .object, .properties [("content", 5)]] },
    /- 5 -/ { parent := some 4, seg := "/properties/content", kws := [.dynamicRef "#content"] },
    /- 6 -/ { parent := some 4, seg := "/$defs/defaultContent", dynAnchor := some "content", kws := [.type .integer] },
    /- 7 -/ { parent := some 2, seg := "/$defs/content", dynAnchor := some "content", kws := [.type .string] }]

/-- $dynamicRef skips over intermediate resources - direct reference — integer property passes: the instance is valid. -/
theorem g20_t1_integer_property_passes :
    verdict g20 (.obj [("bar-item", .obj [("content", .num ⟨42, 0⟩)])]) = some true := by
  decide +kernel

/-- $dynamicRef skips over intermediate resources - direct reference — string property fails: the instance is invalid. -/
theorem g20_t2_string_property_fails :
    verdict g20 (.obj [("bar-item", .obj [("content", .str "value")])]) = some false := by
  decide +kernel

end EinsteinOS.JsonSchema.DynamicRefResolution
