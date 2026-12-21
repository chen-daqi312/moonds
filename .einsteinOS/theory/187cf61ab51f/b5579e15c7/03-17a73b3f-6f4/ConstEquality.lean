/-!
# MODULE: const_equality
SOURCES: internal/jsonschema/testdata/draft2020-12/const.json
Formal theory of `const`: an instance is valid exactly when it equals the constant under JSON equality.

## Source semantics
- JSON equality: numbers by mathematical value (`1 = 1.0`, `-2 = -2.0`, exact up to
  9007199254740992), objects ignore member order, arrays are ordered, booleans never equal numbers,
  strings compare code point by code point (including NUL).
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
- `const` → `Kw.const`, JSON equality → `J.beq` / `Num.eqv`

-/

namespace EinsteinOS.JsonSchema.ConstEquality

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

-- § Group 1: const validation
/-- Schema of group 1, “const validation”, compiled to a node table (node 0 is the root). -/
def g1 : Doc := [
    /- 0 -/ { kws := [.const (.num ⟨2, 0⟩)] }]

/-- const validation — same value is valid: the instance is valid. -/
theorem g1_t1_same_value_is_valid :
    verdict g1 (.num ⟨2, 0⟩) = some true := by
  decide +kernel

/-- const validation — another value is invalid: the instance is invalid. -/
theorem g1_t2_another_value_is_invalid :
    verdict g1 (.num ⟨5, 0⟩) = some false := by
  decide +kernel

/-- const validation — another type is invalid: the instance is invalid. -/
theorem g1_t3_another_type_is_invalid :
    verdict g1 (.str "a") = some false := by
  decide +kernel

-- § Group 2: const with object
/-- Schema of group 2, “const with object”, compiled to a node table (node 0 is the root). -/
def g2 : Doc := [
    /- 0 -/ { kws := [.const (.obj [("foo", .str "bar"), ("baz", .str "bax")])] }]

/-- const with object — same object is valid: the instance is valid. -/
theorem g2_t1_same_object_is_valid :
    verdict g2 (.obj [("foo", .str "bar"), ("baz", .str "bax")]) = some true := by
  decide +kernel

/-- const with object — same object with different property order is valid: the instance is valid. -/
theorem g2_t2_same_object_with_different_property_order_is_valid :
    verdict g2 (.obj [("baz", .str "bax"), ("foo", .str "bar")]) = some true := by
  decide +kernel

/-- const with object — another object is invalid: the instance is invalid. -/
theorem g2_t3_another_object_is_invalid :
    verdict g2 (.obj [("foo", .str "bar")]) = some false := by
  decide +kernel

/-- const with object — another type is invalid: the instance is invalid. -/
theorem g2_t4_another_type_is_invalid :
    verdict g2 (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩]) = some false := by
  decide +kernel

-- § Group 3: const with array
/-- Schema of group 3, “const with array”, compiled to a node table (node 0 is the root). -/
def g3 : Doc := [
    /- 0 -/ { kws := [.const (.arr [.obj [("foo", .str "bar")]])] }]

/-- const with array — same array is valid: the instance is valid. -/
theorem g3_t1_same_array_is_valid :
    verdict g3 (.arr [.obj [("foo", .str "bar")]]) = some true := by
  decide +kernel

/-- const with array — another array item is invalid: the instance is invalid. -/
theorem g3_t2_another_array_item_is_invalid :
    verdict g3 (.arr [.num ⟨2, 0⟩]) = some false := by
  decide +kernel

/-- const with array — array with additional items is invalid: the instance is invalid. -/
theorem g3_t3_array_with_additional_items_is_invalid :
    verdict g3 (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = some false := by
  decide +kernel

-- § Group 4: const with null
/-- Schema of group 4, “const with null”, compiled to a node table (node 0 is the root). -/
def g4 : Doc := [
    /- 0 -/ { kws := [.const .null] }]

/-- const with null — null is valid: the instance is valid. -/
theorem g4_t1_null_is_valid :
    verdict g4 .null = some true := by
  decide +kernel

/-- const with null — not null is invalid: the instance is invalid. -/
theorem g4_t2_not_null_is_invalid :
    verdict g4 (.num ⟨0, 0⟩) = some false := by
  decide +kernel

-- § Group 5: const with false does not match 0
/-- Schema of group 5, “const with false does not match 0”, compiled to a node table (node 0 is the root). -/
def g5 : Doc := [
    /- 0 -/ { kws := [.const (.bool false)] }]

/-- const with false does not match 0 — false is valid: the instance is valid. -/
theorem g5_t1_false_is_valid :
    verdict g5 (.bool false) = some true := by
  decide +kernel

/-- const with false does not match 0 — integer zero is invalid: the instance is invalid. -/
theorem g5_t2_integer_zero_is_invalid :
    verdict g5 (.num ⟨0, 0⟩) = some false := by
  decide +kernel

/-- const with false does not match 0 — float zero is invalid: the instance is invalid. -/
theorem g5_t3_float_zero_is_invalid :
    verdict g5 (.num ⟨0, 1⟩) = some false := by
  decide +kernel

-- § Group 6: const with true does not match 1
/-- Schema of group 6, “const with true does not match 1”, compiled to a node table (node 0 is the root). -/
def g6 : Doc := [
    /- 0 -/ { kws := [.const (.bool true)] }]

/-- const with true does not match 1 — true is valid: the instance is valid. -/
theorem g6_t1_true_is_valid :
    verdict g6 (.bool true) = some true := by
  decide +kernel

/-- const with true does not match 1 — integer one is invalid: the instance is invalid. -/
theorem g6_t2_integer_one_is_invalid :
    verdict g6 (.num ⟨1, 0⟩) = some false := by
  decide +kernel

/-- const with true does not match 1 — float one is invalid: the instance is invalid. -/
theorem g6_t3_float_one_is_invalid :
    verdict g6 (.num ⟨10, 1⟩) = some false := by
  decide +kernel

-- § Group 7: const with [false] does not match [0]
/-- Schema of group 7, “const with [false] does not match [0]”, compiled to a node table (node 0 is the root). -/
def g7 : Doc := [
    /- 0 -/ { kws := [.const (.arr [.bool false])] }]

/-- const with [false] does not match [0] — [false] is valid: the instance is valid. -/
theorem g7_t1_false_is_valid :
    verdict g7 (.arr [.bool false]) = some true := by
  decide +kernel

/-- const with [false] does not match [0] — [0] is invalid: the instance is invalid. -/
theorem g7_t2_0_is_invalid :
    verdict g7 (.arr [.num ⟨0, 0⟩]) = some false := by
  decide +kernel

/-- const with [false] does not match [0] — [0.0] is invalid: the instance is invalid. -/
theorem g7_t3_0_0_is_invalid :
    verdict g7 (.arr [.num ⟨0, 1⟩]) = some false := by
  decide +kernel

-- § Group 8: const with [true] does not match [1]
/-- Schema of group 8, “const with [true] does not match [1]”, compiled to a node table (node 0 is the root). -/
def g8 : Doc := [
    /- 0 -/ { kws := [.const (.arr [.bool true])] }]

/-- const with [true] does not match [1] — [true] is valid: the instance is valid. -/
theorem g8_t1_true_is_valid :
    verdict g8 (.arr [.bool true]) = some true := by
  decide +kernel

/-- const with [true] does not match [1] — [1] is invalid: the instance is invalid. -/
theorem g8_t2_1_is_invalid :
    verdict g8 (.arr [.num ⟨1, 0⟩]) = some false := by
  decide +kernel

/-- const with [true] does not match [1] — [1.0] is invalid: the instance is invalid. -/
theorem g8_t3_1_0_is_invalid :
    verdict g8 (.arr [.num ⟨10, 1⟩]) = some false := by
  decide +kernel

-- § Group 9: const with {"a": false} does not match {"a": 0}
/-- Schema of group 9, “const with {"a": false} does not match {"a": 0}”, compiled to a node table (node 0 is the root). -/
def g9 : Doc := [
    /- 0 -/ { kws := [.const (.obj [("a", .bool false)])] }]

/-- const with {"a": false} does not match {"a": 0} — {"a": false} is valid: the instance is valid. -/
theorem g9_t1_a_false_is_valid :
    verdict g9 (.obj [("a", .bool false)]) = some true := by
  decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": 0} is invalid: the instance is invalid. -/
theorem g9_t2_a_0_is_invalid :
    verdict g9 (.obj [("a", .num ⟨0, 0⟩)]) = some false := by
  decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": 0.0} is invalid: the instance is invalid. -/
theorem g9_t3_a_0_0_is_invalid :
    verdict g9 (.obj [("a", .num ⟨0, 1⟩)]) = some false := by
  decide +kernel

-- § Group 10: const with {"a": true} does not match {"a": 1}
/-- Schema of group 10, “const with {"a": true} does not match {"a": 1}”, compiled to a node table (node 0 is the root). -/
def g10 : Doc := [
    /- 0 -/ { kws := [.const (.obj [("a", .bool true)])] }]

/-- const with {"a": true} does not match {"a": 1} — {"a": true} is valid: the instance is valid. -/
theorem g10_t1_a_true_is_valid :
    verdict g10 (.obj [("a", .bool true)]) = some true := by
  decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": 1} is invalid: the instance is invalid. -/
theorem g10_t2_a_1_is_invalid :
    verdict g10 (.obj [("a", .num ⟨1, 0⟩)]) = some false := by
  decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": 1.0} is invalid: the instance is invalid. -/
theorem g10_t3_a_1_0_is_invalid :
    verdict g10 (.obj [("a", .num ⟨10, 1⟩)]) = some false := by
  decide +kernel

-- § Group 11: const with 0 does not match other zero-like types
/-- Schema of group 11, “const with 0 does not match other zero-like types”, compiled to a node table (node 0 is the root). -/
def g11 : Doc := [
    /- 0 -/ { kws := [.const (.num ⟨0, 0⟩)] }]

/-- const with 0 does not match other zero-like types — false is invalid: the instance is invalid. -/
theorem g11_t1_false_is_invalid :
    verdict g11 (.bool false) = some false := by
  decide +kernel

/-- const with 0 does not match other zero-like types — integer zero is valid: the instance is valid. -/
theorem g11_t2_integer_zero_is_valid :
    verdict g11 (.num ⟨0, 0⟩) = some true := by
  decide +kernel

/-- const with 0 does not match other zero-like types — float zero is valid: the instance is valid. -/
theorem g11_t3_float_zero_is_valid :
    verdict g11 (.num ⟨0, 1⟩) = some true := by
  decide +kernel

/-- const with 0 does not match other zero-like types — empty object is invalid: the instance is invalid. -/
theorem g11_t4_empty_object_is_invalid :
    verdict g11 (.obj []) = some false := by
  decide +kernel

/-- const with 0 does not match other zero-like types — empty array is invalid: the instance is invalid. -/
theorem g11_t5_empty_array_is_invalid :
    verdict g11 (.arr []) = some false := by
  decide +kernel

/-- const with 0 does not match other zero-like types — empty string is invalid: the instance is invalid. -/
theorem g11_t6_empty_string_is_invalid :
    verdict g11 (.str "") = some false := by
  decide +kernel

-- § Group 12: const with 1 does not match true
/-- Schema of group 12, “const with 1 does not match true”, compiled to a node table (node 0 is the root). -/
def g12 : Doc := [
    /- 0 -/ { kws := [.const (.num ⟨1, 0⟩)] }]

/-- const with 1 does not match true — true is invalid: the instance is invalid. -/
theorem g12_t1_true_is_invalid :
    verdict g12 (.bool true) = some false := by
  decide +kernel

/-- const with 1 does not match true — integer one is valid: the instance is valid. -/
theorem g12_t2_integer_one_is_valid :
    verdict g12 (.num ⟨1, 0⟩) = some true := by
  decide +kernel

/-- const with 1 does not match true — float one is valid: the instance is valid. -/
theorem g12_t3_float_one_is_valid :
    verdict g12 (.num ⟨10, 1⟩) = some true := by
  decide +kernel

-- § Group 13: const with -2.0 matches integer and float types
/-- Schema of group 13, “const with -2.0 matches integer and float types”, compiled to a node table (node 0 is the root). -/
def g13 : Doc := [
    /- 0 -/ { kws := [.const (.num ⟨-20, 1⟩)] }]

/-- const with -2.0 matches integer and float types — integer -2 is valid: the instance is valid. -/
theorem g13_t1_integer_2_is_valid :
    verdict g13 (.num ⟨-2, 0⟩) = some true := by
  decide +kernel

/-- const with -2.0 matches integer and float types — integer 2 is invalid: the instance is invalid. -/
theorem g13_t2_integer_2_is_invalid :
    verdict g13 (.num ⟨2, 0⟩) = some false := by
  decide +kernel

/-- const with -2.0 matches integer and float types — float -2.0 is valid: the instance is valid. -/
theorem g13_t3_float_2_0_is_valid :
    verdict g13 (.num ⟨-20, 1⟩) = some true := by
  decide +kernel

/-- const with -2.0 matches integer and float types — float 2.0 is invalid: the instance is invalid. -/
theorem g13_t4_float_2_0_is_invalid :
    verdict g13 (.num ⟨20, 1⟩) = some false := by
  decide +kernel

/-- const with -2.0 matches integer and float types — float -2.00001 is invalid: the instance is invalid. -/
theorem g13_t5_float_2_00001_is_invalid :
    verdict g13 (.num ⟨-200001, 5⟩) = some false := by
  decide +kernel

-- § Group 14: float and integers are equal up to 64-bit representation limits
/-- Schema of group 14, “float and integers are equal up to 64-bit representation limits”, compiled to a node table (node 0 is the root). -/
def g14 : Doc := [
    /- 0 -/ { kws := [.const (.num ⟨9007199254740992, 0⟩)] }]

/-- float and integers are equal up to 64-bit representation limits — integer is valid: the instance is valid. -/
theorem g14_t1_integer_is_valid :
    verdict g14 (.num ⟨9007199254740992, 0⟩) = some true := by
  decide +kernel

/-- float and integers are equal up to 64-bit representation limits — integer minus one is invalid: the instance is invalid. -/
theorem g14_t2_integer_minus_one_is_invalid :
    verdict g14 (.num ⟨9007199254740991, 0⟩) = some false := by
  decide +kernel

/-- float and integers are equal up to 64-bit representation limits — float is valid: the instance is valid. -/
theorem g14_t3_float_is_valid :
    verdict g14 (.num ⟨90071992547409920, 1⟩) = some true := by
  decide +kernel

/-- float and integers are equal up to 64-bit representation limits — float minus one is invalid: the instance is invalid. -/
theorem g14_t4_float_minus_one_is_invalid :
    verdict g14 (.num ⟨90071992547409910, 1⟩) = some false := by
  decide +kernel

-- § Group 15: nul characters in strings
/-- Schema of group 15, “nul characters in strings”, compiled to a node table (node 0 is the root). -/
def g15 : Doc := [
    /- 0 -/ { kws := [.const (.str "hello\x00there")] }]

/-- nul characters in strings — match string with nul: the instance is valid. -/
theorem g15_t1_match_string_with_nul :
    verdict g15 (.str "hello\x00there") = some true := by
  decide +kernel

/-- nul characters in strings — do not match string lacking nul: the instance is invalid. -/
theorem g15_t2_do_not_match_string_lacking_nul :
    verdict g15 (.str "hellothere") = some false := by
  decide +kernel

end EinsteinOS.JsonSchema.ConstEquality
