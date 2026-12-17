/-!
# MODULE: dynamic_ref_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/dynamicRef.json
Formalizes `$dynamicRef`/`$dynamicAnchor` dynamic-scope resolution (with `$ref`, `$id`, JSON pointers and `unevaluatedProperties`) and proves every case of the suite file.

## Source semantics
`$dynamicRef` first resolves like `$ref`; only when its fragment is a plain name and the statically resolved target carries a `$dynamicAnchor` of that name (the bookend) is it re-resolved to the outermost schema resource in the dynamic scope (the resources entered along the evaluation path) declaring that dynamic anchor; leaving a scope removes it; `$anchor` never participates; pointer fragments behave like `$ref`; the targets may be boolean schemas or detached remote subschemas.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.DynamicRefResolution

-- § JSON instance model
/-- A JSON value. Numbers are exact rationals `n / d` (`d > 0`), so `1` and `1.0`
are different literals (`num 1 1`, `num 10 10`) that denote the same number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json
/-- Member lookup in an object's key/value list (first occurrence wins). -/
def get? : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, v) :: r, key => if k == key then some v else get? r key
/-- `j.field k` is the value of member `k` of object `j`, if any. -/
def field (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => get? kvs key
  | _ => none
end Json

/-- Default fuel bound for every recursive function of the model. -/
def F : Nat := 64

/-- Deep JSON equality of the 2020-12 spec: numbers compare by mathematical value,
booleans never equal numbers, arrays compare element-wise, objects ignore member order. -/
def jsonEq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num n1 d1, .num n2 d2 => n1 * (d2 : Int) == n2 * (d1 : Int)
  | _+1, .str a, .str b => a == b
  | f+1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all (fun p => jsonEq f p.1 p.2)
  | f+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun kv => match Json.get? b kv.1 with
                         | some v => jsonEq f kv.2 v
                         | none => false)
  | _+1, _, _ => false

/-- `n / d` is an integer. -/
def isIntNum (n : Int) (d : Nat) : Bool := n % (d : Int) == 0

/-- The JSON type predicate of keyword `type` (an integer-valued float is an integer). -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n d => t == "number" || (t == "integer" && isIntNum n d)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

-- § Strings, patterns and URIs (all on `List Char`)
/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefix p s
/-- `p` occurs somewhere in `s`. -/
def occurs (p : List Char) : List Char → Bool
  | [] => isPrefix p []
  | c :: s => isPrefix p (c :: s) || occurs p s
/-- Regular-expression subset used by `patternProperties`: `^lit` anchors a literal
prefix, any other pattern is an unanchored literal search. -/
def patMatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: lit => isPrefix lit key.toList
  | lit => occurs lit key.toList
/-- Split at the first `#`: (URI without fragment, fragment without `#`). -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let p := splitHash r; (c :: p.1, p.2)
/-- Directory part of a URI: everything up to and including the last `/`. -/
def dirOf (u : List Char) : List Char := (u.reverse.dropWhile (· != '/')).reverse
/-- Absolute URI reference. -/
def isAbs (r : List Char) : Bool :=
  isPrefix "http://".toList r || isPrefix "https://".toList r || isPrefix "urn:".toList r
/-- RFC 3986 reference resolution restricted to the forms in the suite:
absolute, fragment-only, and relative path. -/
def resolve (base ref : List Char) : List Char :=
  if isAbs ref then ref
  else match ref with
    | '#' :: _ => (splitHash base).1 ++ ref
    | _ => dirOf (splitHash base).1 ++ ref
/-- Split a JSON-pointer body on `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss
/-- Follow a JSON pointer through object members. -/
def pointer : List (List Char) → Json → Option Json
  | [], j => some j
  | seg :: r, .obj kvs => match kvs.find? (fun kv => kv.1.toList == seg) with
    | some kv => pointer r kv.2
    | none => none
  | _ :: _, _ => none

-- § Schema index: resources, anchors, dynamic anchors
/-- An index entry. `kind` 0 = schema resource (`$id`), 1 = anchor
(`$anchor` or `$dynamicAnchor`), 2 = dynamic anchor (`$dynamicAnchor`). -/
structure Entry where
  kind : Nat
  uri : List Char
  base : List Char
  sch : Json

/-- String value of a keyword. -/
def strOf : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Immediate subschemas of a schema object, by applicator keyword. -/
def subschemas (s : Json) : List Json :=
  let objVals := fun (k : String) => match s.field k with
    | some (.obj kvs) => kvs.map (·.2)
    | _ => []
  let arrVals := fun (k : String) => match s.field k with
    | some (.arr xs) => xs
    | _ => []
  let one := fun (k : String) => match s.field k with
    | some j => [j]
    | none => []
  objVals "properties" ++ objVals "patternProperties" ++ objVals "$defs" ++
  objVals "dependentSchemas" ++ arrVals "allOf" ++ arrVals "anyOf" ++ arrVals "oneOf" ++
  one "items" ++ one "contains" ++ one "additionalProperties" ++ one "not" ++
  one "if" ++ one "then" ++ one "else" ++ one "propertyNames" ++
  one "unevaluatedProperties"

/-- Base URI of a schema evaluated under base `b`: `$id` resolved against `b`. -/
def baseOf (b : List Char) (s : Json) : List Char :=
  match strOf (s.field "$id") with
  | some id => resolve b id.toList
  | none => b

/-- Index every resource, anchor and dynamic anchor below `s`. -/
def index : Nat → List Char → Json → List Entry
  | 0, _, _ => []
  | f+1, b, s =>
    let b' := baseOf b s
    let res := match s.field "$id" with
      | some _ => [⟨0, b', b', s⟩]
      | none => []
    let anc := match strOf (s.field "$anchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    let dyn := match strOf (s.field "$dynamicAnchor") with
      | some a => [⟨1, b' ++ '#' :: a.toList, b', s⟩, ⟨2, b' ++ '#' :: a.toList, b', s⟩]
      | none => []
    res ++ anc ++ dyn ++ (subschemas s).flatMap (fun c => index f b' c)

/-- First index entry of a kind at a URI. -/
def findKind (k : Nat) (u : List Char) (ix : List Entry) : Option Entry :=
  ix.find? (fun e => e.kind == k && e.uri == u)

/-- Static (`$ref`) resolution of an absolute URI to (base, schema). -/
def lookup (ix : List Entry) (uri : List Char) : Option (List Char × Json) :=
  let p := splitHash uri
  match p.2 with
  | [] => (findKind 0 p.1 ix).map (fun e => (e.base, e.sch))
  | '/' :: rest => match findKind 0 p.1 ix with
    | some e => (pointer (splitSlash rest) e.sch).map (fun j => (p.1, j))
    | none => none
  | _ => (findKind 1 uri ix).map (fun e => (e.base, e.sch))

/-- `$dynamicRef` resolution: resolve statically; if the fragment is a plain name
and the static target carries a matching `$dynamicAnchor` (the bookend), use the
outermost resource of the dynamic scope that has that dynamic anchor. -/
def dynResolve (ix : List Entry) (scope : List (List Char)) (base : List Char)
    (ref : String) : Option (List Char × Json) :=
  let uri := resolve base ref.toList
  let frag := (splitHash uri).2
  match lookup ix uri with
  | none => none
  | some tgt =>
    let isName := match frag with
      | [] => false
      | '/' :: _ => false
      | _ => true
    if isName && (findKind 2 uri ix).isSome then
      match scope.findSome? (fun r => findKind 2 (r ++ '#' :: frag) ix) with
      | some e => some (e.base, e.sch)
      | none => some tgt
    else some tgt

-- § Evaluation with property annotations
/-- Result of evaluating a schema: `none` = invalid, `some ps` = valid, with `ps`
the instance property names evaluated (the annotation read by `unevaluatedProperties`). -/
abbrev Ann := Option (List String)

/-- Conjunction of results, concatenating annotations. -/
def seqA : List Ann → Ann
  | [] => some []
  | a :: r => match a, seqA r with
    | some x, some y => some (x ++ y)
    | _, _ => none

/-- Numeric comparison `a/b ≤ c/d`. -/
def numLe (a : Int) (b : Nat) (c : Int) (d : Nat) : Bool := decide (a * (d : Int) ≤ c * (b : Int))

/-- Keywords that assert on the instance without applying subschemas. -/
def assertions (s i : Json) : Bool :=
  let typeOk := match strOf (s.field "type") with
    | some t => hasType t i
    | none => true
  let constOk := match s.field "const" with
    | some c => jsonEq F c i
    | none => true
  let enumOk := match s.field "enum" with
    | some (.arr xs) => xs.any (fun x => jsonEq F x i)
    | _ => true
  let numOk := match i with
    | .num n d =>
      (match s.field "minimum" with
        | some (.num m e) => numLe m e n d
        | _ => true) &&
      (match s.field "maximum" with
        | some (.num m e) => numLe n d m e
        | _ => true) &&
      (match s.field "multipleOf" with
        | some (.num m e) => (n * (e : Int)) % ((d : Int) * m) == 0
        | _ => true)
    | _ => true
  let strOk := match i with
    | .str t =>
      (match s.field "maxLength" with
        | some (.num m 1) => decide ((t.length : Int) ≤ m)
        | _ => true) &&
      (match s.field "minLength" with
        | some (.num m 1) => decide (m ≤ (t.length : Int))
        | _ => true)
    | _ => true
  let objOk := match i with
    | .obj kvs =>
      let has := fun (k : Json) => match k with
        | .str k => (Json.get? kvs k).isSome
        | _ => false
      (match s.field "minProperties" with
        | some (.num m 1) => decide (m ≤ (kvs.length : Int))
        | _ => true) &&
      (match s.field "required" with
        | some (.arr ks) => ks.all has
        | _ => true) &&
      (match s.field "dependentRequired" with
        | some (.obj deps) => deps.all (fun d =>
            !(Json.get? kvs d.1).isSome ||
            match d.2 with
            | .arr ks => ks.all has
            | _ => true)
        | _ => true)
    | _ => true
  typeOk && constOk && enumOk && numOk && strOk && objOk

/-- Evaluate schema `s` on instance `i` under dynamic scope `sc` (resource URIs,
outermost first) and base URI `b`. Applicators combine their subresults; boolean
schemas are total/empty; `unevaluatedProperties` runs last over the keys no other
keyword (including in-place subschemas) evaluated. -/
def eval (ix : List Entry) : Nat → List (List Char) → List Char → Json → Json → Ann
  | 0, _, _, _, _ => none
  | _+1, _, _, .bool b, _ => if b then some [] else none
  | f+1, sc0, b0, .obj skv, i =>
    let s := Json.obj skv
    let b := baseOf b0 s
    let sc := match s.field "$id" with
      | some _ => sc0 ++ [b]
      | none => sc0
    let sub := fun (t j : Json) => eval ix f sc b t j
    let follow := fun (tgt : Option (List Char × Json)) => match tgt with
      | some (tb, ts) => eval ix f (sc ++ [tb]) tb ts i
      | none => none
    if !(assertions s i) then none else
    let ikv : List (String × Json) := match i with
      | .obj kvs => kvs
      | _ => []
    let props : List (String × Json) := match s.field "properties" with
      | some (.obj ps) => ps
      | _ => []
    let pats : List (String × Json) := match s.field "patternProperties" with
      | some (.obj ps) => ps
      | _ => []
    let rProps : Ann := seqA (ikv.map (fun kv => match Json.get? props kv.1 with
      | some t => (sub t kv.2).map (fun _ => [kv.1])
      | none => some []))
    let rPats : Ann := seqA (ikv.map (fun kv =>
      seqA (pats.map (fun pt => if patMatch pt.1 kv.1 then
        (sub pt.2 kv.2).map (fun _ => [kv.1]) else some []))))
    let rAdd : Ann := match s.field "additionalProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if (Json.get? props kv.1).isSome || pats.any (fun pt => patMatch pt.1 kv.1)
          then some [] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some []
    let rNames : Ann := match s.field "propertyNames" with
      | some t => (seqA (ikv.map (fun kv => sub t (.str kv.1)))).map (fun _ => [])
      | none => some []
    let rDep : Ann := match s.field "dependentSchemas" with
      | some (.obj ds) => seqA (ds.map (fun d =>
          if (Json.get? ikv d.1).isSome then sub d.2 i else some []))
      | _ => some []
    let rAll : Ann := match s.field "allOf" with
      | some (.arr ts) => seqA (ts.map (fun t => sub t i))
      | _ => some []
    let rAny : Ann := match s.field "anyOf" with
      | some (.arr ts) =>
        let rs := ts.filterMap (fun t => sub t i)
        if rs.isEmpty then none else some rs.flatten
      | _ => some []
    let rOne : Ann := match s.field "oneOf" with
      | some (.arr ts) => match ts.filterMap (fun t => sub t i) with
        | [r] => some r
        | _ => none
      | _ => some []
    let rNot : Ann := match s.field "not" with
      | some t => match sub t i with
        | some _ => none
        | none => some []
      | none => some []
    let rIf : Ann := match s.field "if" with
      | some t => match sub t i with
        | some a => (match s.field "then" with
            | some u => sub u i
            | none => some []).map (a ++ ·)
        | none => match s.field "else" with
            | some u => sub u i
            | none => some []
      | none => some []
    let rItems : Ann := match s.field "items", i with
      | some t, .arr xs => (seqA (xs.map (sub t))).map (fun _ => [])
      | _, _ => some []
    let rContains : Ann := match s.field "contains", i with
      | some t, .arr xs => if xs.any (fun x => (sub t x).isSome) then some [] else none
      | _, _ => some []
    let rRef : Ann := match strOf (s.field "$ref") with
      | some r => follow (lookup ix (resolve b r.toList))
      | none => some []
    let rDyn : Ann := match strOf (s.field "$dynamicRef") with
      | some r => follow (dynResolve ix sc b r)
      | none => some []
    match seqA [rProps, rPats, rAdd, rNames, rDep, rAll, rAny, rOne, rNot, rIf,
                rItems, rContains, rRef, rDyn] with
    | none => none
    | some ev => match s.field "unevaluatedProperties" with
      | some t => seqA (ikv.map (fun kv =>
          if ev.contains kv.1 then some [kv.1] else (sub t kv.2).map (fun _ => [kv.1])))
      | none => some ev
  | _+1, _, _, _, _ => none

/-- Base URI given to a root schema that declares no `$id`. -/
def rootBase : List Char := "urn:root".toList

/-- Validate instance `i` against root schema `s`, with remote documents
`remotes` (retrieval URI, document) available to references. -/
def validateWith (remotes : List (String × Json)) (s i : Json) : Bool :=
  let docs := (rootBase, s) :: remotes.map (fun d => (d.1.toList, d.2))
  let ix := docs.flatMap (fun d => ⟨0, d.1, d.1, d.2⟩ :: index F d.1 d.2)
  (eval ix F [rootBase] rootBase s i).isSome

/-- Validate with no remote documents. -/
def validate (s i : Json) : Bool := validateWith [] s i

-- § General laws of the model
/-- Boolean schema `false` rejects every instance (“Boolean false forbids everything”). -/
theorem false_schema_rejects (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool false) i = none := rfl

/-- Boolean schema `true` accepts every instance and evaluates no properties. -/
theorem true_schema_accepts (ix : List Entry) (f : Nat) (sc : List (List Char))
    (b : List Char) (i : Json) : eval ix (f+1) sc b (.bool true) i = some [] := rfl


-- § Remote documents (testdata/remotes, served at http://localhost:1234/)
/-- The remote schema documents referenced by this file, keyed by retrieval URI. -/
def remotes : List (String × Json) := [
  ("http://localhost:1234/draft2020-12/tree.json",
    (.obj [("description", (.str "tree schema, extensible")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/tree.json")), ("$dynamicAnchor", (.str "node")), ("type", (.str "object")), ("properties", (.obj [("data", (.bool true)), ("children", (.obj [("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#node"))]))]))]))])),
  ("http://localhost:1234/draft2020-12/extendible-dynamic-ref.json",
    (.obj [("description", (.str "extendible array")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/extendible-dynamic-ref.json")), ("type", (.str "object")), ("properties", (.obj [("elements", (.obj [("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#elements"))]))]))])), ("required", (.arr [(.str "elements")])), ("additionalProperties", (.bool false)), ("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements"))]))]))])),
  ("http://localhost:1234/draft2020-12/detached-dynamicref.json",
    (.obj [("$id", (.str "http://localhost:1234/draft2020-12/detached-dynamicref.json")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("foo", (.obj [("$dynamicRef", (.str "#detached"))])), ("detached", (.obj [("$dynamicAnchor", (.str "detached")), ("type", (.str "integer"))]))]))]))]


-- § A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 1: A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamicRef-dynamicAnchor-same-schema/root")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))]))]))])

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: instance is valid. -/
theorem g01_t01_an_array_of_strings_is_valid :
    validateWith remotes g01_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: instance is invalid. -/
theorem g01_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g01_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 2: A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamicRef-anchor-same-schema/root")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("foo", (.obj [("$anchor", (.str "items")), ("type", (.str "string"))]))]))])

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: instance is valid. -/
theorem g02_t01_an_array_of_strings_is_valid :
    validateWith remotes g02_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: instance is invalid. -/
theorem g02_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g02_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor
/-- Schema of group 3: A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/ref-dynamicAnchor-same-schema/root")), ("type", (.str "array")), ("items", (.obj [("$ref", (.str "#items"))])), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))]))]))])

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid: instance is valid. -/
theorem g03_t01_an_array_of_strings_is_valid :
    validateWith remotes g03_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid: instance is invalid. -/
theorem g03_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g03_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated
/-- Schema of group 4: A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/typical-dynamic-resolution/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items"))]))]))]))]))])

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array of strings is valid: instance is valid. -/
theorem g04_t01_an_array_of_strings_is_valid :
    validateWith remotes g04_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array containing non-strings is invalid: instance is invalid. -/
theorem g04_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g04_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § A $dynamicRef without anchor in fragment behaves identical to $ref
/-- Schema of group 5: A $dynamicRef without anchor in fragment behaves identical to $ref -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamicRef-without-anchor/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#/$defs/items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items")), ("type", (.str "number"))]))]))]))]))])

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of strings is invalid: instance is invalid. -/
theorem g05_t01_an_array_of_strings_is_invalid :
    validateWith remotes g05_schema
      (.arr [(.str "foo"), (.str "bar")]) = false := by decide +kernel

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of numbers is valid: instance is valid. -/
theorem g05_t02_an_array_of_numbers_is_valid :
    validateWith remotes g05_schema
      (.arr [(.num (24) 1), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution
/-- Schema of group 6: A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-resolution-with-intermediate-scopes/root")), ("$ref", (.str "intermediate-scope")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("intermediate-scope", (.obj [("$id", (.str "intermediate-scope")), ("$ref", (.str "list"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items"))]))]))]))]))])

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array of strings is valid: instance is valid. -/
theorem g06_t01_an_array_of_strings_is_valid :
    validateWith remotes g06_schema
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array containing non-strings is invalid: instance is invalid. -/
theorem g06_t02_an_array_containing_non_strings_is_invalid :
    validateWith remotes g06_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = false := by decide +kernel


-- § An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution
/-- Schema of group 7: An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-resolution-ignores-anchors/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$anchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "items"))]))]))]))]))])

/-- An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution — Any array is valid: instance is valid. -/
theorem g07_t01_any_array_is_valid :
    validateWith remotes g07_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor
/-- Schema of group 8: A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-resolution-without-bookend/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to give the reference somewhere to resolve to when it behaves like $ref")), ("$anchor", (.str "items"))]))]))]))]))])

/-- A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid: instance is valid. -/
theorem g08_t01_any_array_is_valid :
    validateWith remotes g08_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor
/-- Schema of group 9: A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor -/
def g09_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/unmatched-dynamic-anchor/root")), ("$ref", (.str "list")), ("$defs", (.obj [("foo", (.obj [("$dynamicAnchor", (.str "items")), ("type", (.str "string"))])), ("list", (.obj [("$id", (.str "list")), ("type", (.str "array")), ("items", (.obj [("$dynamicRef", (.str "#items"))])), ("$defs", (.obj [("items", (.obj [("$comment", (.str "This is only needed to give the reference somewhere to resolve to when it behaves like $ref")), ("$anchor", (.str "items")), ("$dynamicAnchor", (.str "foo"))]))]))]))]))])

/-- A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid: instance is valid. -/
theorem g09_t01_any_array_is_valid :
    validateWith remotes g09_schema
      (.arr [(.str "foo"), (.num (42) 1)]) = true := by decide +kernel


-- § A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope
/-- Schema of group 10: A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope -/
def g10_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/relative-dynamic-reference/root")), ("$dynamicAnchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("const", (.str "pass"))]))])), ("$ref", (.str "extended")), ("$defs", (.obj [("extended", (.obj [("$id", (.str "extended")), ("$dynamicAnchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("bar", (.obj [("$ref", (.str "bar"))]))]))])), ("bar", (.obj [("$id", (.str "bar")), ("type", (.str "object")), ("properties", (.obj [("baz", (.obj [("$dynamicRef", (.str "extended#meta"))]))]))]))]))])

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is valid against the root: instance is valid. -/
theorem g10_t01_the_recursive_part_is_valid_against_the_root :
    validateWith remotes g10_schema
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "pass"))]))]))]) = true := by decide +kernel

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is not valid against the root: instance is invalid. -/
theorem g10_t02_the_recursive_part_is_not_valid_against_the_root :
    validateWith remotes g10_schema
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]) = false := by decide +kernel


-- § A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor
/-- Schema of group 11: A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor -/
def g11_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/relative-dynamic-reference-without-bookend/root")), ("$dynamicAnchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("const", (.str "pass"))]))])), ("$ref", (.str "extended")), ("$defs", (.obj [("extended", (.obj [("$id", (.str "extended")), ("$anchor", (.str "meta")), ("type", (.str "object")), ("properties", (.obj [("bar", (.obj [("$ref", (.str "bar"))]))]))])), ("bar", (.obj [("$id", (.str "bar")), ("type", (.str "object")), ("properties", (.obj [("baz", (.obj [("$dynamicRef", (.str "extended#meta"))]))]))]))]))])

/-- A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor — The recursive part doesn't need to validate against the root: instance is valid. -/
theorem g11_t01_the_recursive_part_doesn_t_need_to_validate_against_the_root :
    validateWith remotes g11_schema
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]) = true := by decide +kernel


-- § multiple dynamic paths to the $dynamicRef keyword
/-- Schema of group 12: multiple dynamic paths to the $dynamicRef keyword -/
def g12_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-ref-with-multiple-paths/main")), ("if", (.obj [("properties", (.obj [("kindOfList", (.obj [("const", (.str "numbers"))]))])), ("required", (.arr [(.str "kindOfList")]))])), ("then", (.obj [("$ref", (.str "numberList"))])), ("else", (.obj [("$ref", (.str "stringList"))])), ("$defs", (.obj [("genericList", (.obj [("$id", (.str "genericList")), ("properties", (.obj [("list", (.obj [("items", (.obj [("$dynamicRef", (.str "#itemType"))]))]))])), ("$defs", (.obj [("defaultItemType", (.obj [("$comment", (.str "Only needed to satisfy bookending requirement")), ("$dynamicAnchor", (.str "itemType"))]))]))])), ("numberList", (.obj [("$id", (.str "numberList")), ("$defs", (.obj [("itemType", (.obj [("$dynamicAnchor", (.str "itemType")), ("type", (.str "number"))]))])), ("$ref", (.str "genericList"))])), ("stringList", (.obj [("$id", (.str "stringList")), ("$defs", (.obj [("itemType", (.obj [("$dynamicAnchor", (.str "itemType")), ("type", (.str "string"))]))])), ("$ref", (.str "genericList"))]))]))])

/-- multiple dynamic paths to the $dynamicRef keyword — number list with number values: instance is valid. -/
theorem g12_t01_number_list_with_number_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.num (11) 10)]))]) = true := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — number list with string values: instance is invalid. -/
theorem g12_t02_number_list_with_string_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.str "foo")]))]) = false := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with number values: instance is invalid. -/
theorem g12_t03_string_list_with_number_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.num (11) 10)]))]) = false := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with string values: instance is valid. -/
theorem g12_t04_string_list_with_string_values :
    validateWith remotes g12_schema
      (.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.str "foo")]))]) = true := by decide +kernel


-- § after leaving a dynamic scope, it is not used by a $dynamicRef
/-- Schema of group 13: after leaving a dynamic scope, it is not used by a $dynamicRef -/
def g13_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-ref-leaving-dynamic-scope/main")), ("if", (.obj [("$id", (.str "first_scope")), ("$defs", (.obj [("thingy", (.obj [("$comment", (.str "this is first_scope#thingy")), ("$dynamicAnchor", (.str "thingy")), ("type", (.str "number"))]))]))])), ("then", (.obj [("$id", (.str "second_scope")), ("$ref", (.str "start")), ("$defs", (.obj [("thingy", (.obj [("$comment", (.str "this is second_scope#thingy, the final destination of the $dynamicRef")), ("$dynamicAnchor", (.str "thingy")), ("type", (.str "null"))]))]))])), ("$defs", (.obj [("start", (.obj [("$comment", (.str "this is the landing spot from $ref")), ("$id", (.str "start")), ("$dynamicRef", (.str "inner_scope#thingy"))])), ("thingy", (.obj [("$comment", (.str "this is the first stop for the $dynamicRef")), ("$id", (.str "inner_scope")), ("$dynamicAnchor", (.str "thingy")), ("type", (.str "string"))]))]))])

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — string matches /$defs/thingy, but the $dynamicRef does not stop here: instance is invalid. -/
theorem g13_t01_string_matches_defs_thingy_but_the_dynamicref_does_not_stop :
    validateWith remotes g13_schema
      (.str "a string") = false := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — first_scope is not in dynamic scope for the $dynamicRef: instance is invalid. -/
theorem g13_t02_first_scope_is_not_in_dynamic_scope_for_the_dynamicref :
    validateWith remotes g13_schema
      (.num (42) 1) = false := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — /then/$defs/thingy is the final stop for the $dynamicRef: instance is valid. -/
theorem g13_t03_then_defs_thingy_is_the_final_stop_for_the_dynamicref :
    validateWith remotes g13_schema
      .null = true := by decide +kernel


-- § strict-tree schema, guards against misspelled properties
/-- Schema of group 14: strict-tree schema, guards against misspelled properties -/
def g14_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-tree.json")), ("$dynamicAnchor", (.str "node")), ("$ref", (.str "tree.json")), ("unevaluatedProperties", (.bool false))])

/-- strict-tree schema, guards against misspelled properties — instance with misspelled field: instance is invalid. -/
theorem g14_t01_instance_with_misspelled_field :
    validateWith remotes g14_schema
      (.obj [("children", (.arr [(.obj [("daat", (.num (1) 1))])]))]) = false := by decide +kernel

/-- strict-tree schema, guards against misspelled properties — instance with correct field: instance is valid. -/
theorem g14_t02_instance_with_correct_field :
    validateWith remotes g14_schema
      (.obj [("children", (.arr [(.obj [("data", (.num (1) 1))])]))]) = true := by decide +kernel


-- § tests for implementation dynamic anchor and reference link
/-- Schema of group 15: tests for implementation dynamic anchor and reference link -/
def g15_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-extendible.json")), ("$ref", (.str "extendible-dynamic-ref.json")), ("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements")), ("properties", (.obj [("a", (.bool true))])), ("required", (.arr [(.str "a")])), ("additionalProperties", (.bool false))]))]))])

/-- tests for implementation dynamic anchor and reference link — incorrect parent schema: instance is invalid. -/
theorem g15_t01_incorrect_parent_schema :
    validateWith remotes g15_schema
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — incorrect extended schema: instance is invalid. -/
theorem g15_t02_incorrect_extended_schema :
    validateWith remotes g15_schema
      (.obj [("elements", (.arr [(.obj [("b", (.num (1) 1))])]))]) = false := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — correct extended schema: instance is valid. -/
theorem g15_t03_correct_extended_schema :
    validateWith remotes g15_schema
      (.obj [("elements", (.arr [(.obj [("a", (.num (1) 1))])]))]) = true := by decide +kernel


-- § $ref and $dynamicAnchor are independent of order - $defs first
/-- Schema of group 16: $ref and $dynamicAnchor are independent of order - $defs first -/
def g16_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-extendible-allof-defs-first.json")), ("allOf", (.arr [(.obj [("$ref", (.str "extendible-dynamic-ref.json"))]), (.obj [("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements")), ("properties", (.obj [("a", (.bool true))])), ("required", (.arr [(.str "a")])), ("additionalProperties", (.bool false))]))]))])]))])

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect parent schema: instance is invalid. -/
theorem g16_t01_incorrect_parent_schema :
    validateWith remotes g16_schema
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect extended schema: instance is invalid. -/
theorem g16_t02_incorrect_extended_schema :
    validateWith remotes g16_schema
      (.obj [("elements", (.arr [(.obj [("b", (.num (1) 1))])]))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — correct extended schema: instance is valid. -/
theorem g16_t03_correct_extended_schema :
    validateWith remotes g16_schema
      (.obj [("elements", (.arr [(.obj [("a", (.num (1) 1))])]))]) = true := by decide +kernel


-- § $ref and $dynamicAnchor are independent of order - $ref first
/-- Schema of group 17: $ref and $dynamicAnchor are independent of order - $ref first -/
def g17_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/strict-extendible-allof-ref-first.json")), ("allOf", (.arr [(.obj [("$defs", (.obj [("elements", (.obj [("$dynamicAnchor", (.str "elements")), ("properties", (.obj [("a", (.bool true))])), ("required", (.arr [(.str "a")])), ("additionalProperties", (.bool false))]))]))]), (.obj [("$ref", (.str "extendible-dynamic-ref.json"))])]))])

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect parent schema: instance is invalid. -/
theorem g17_t01_incorrect_parent_schema :
    validateWith remotes g17_schema
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect extended schema: instance is invalid. -/
theorem g17_t02_incorrect_extended_schema :
    validateWith remotes g17_schema
      (.obj [("elements", (.arr [(.obj [("b", (.num (1) 1))])]))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — correct extended schema: instance is valid. -/
theorem g17_t03_correct_extended_schema :
    validateWith remotes g17_schema
      (.obj [("elements", (.arr [(.obj [("a", (.num (1) 1))])]))]) = true := by decide +kernel


-- § $ref to $dynamicRef finds detached $dynamicAnchor
/-- Schema of group 18: $ref to $dynamicRef finds detached $dynamicAnchor -/
def g18_schema : Json :=
  (.obj [("$ref", (.str "http://localhost:1234/draft2020-12/detached-dynamicref.json#/$defs/foo"))])

/-- $ref to $dynamicRef finds detached $dynamicAnchor — number is valid: instance is valid. -/
theorem g18_t01_number_is_valid :
    validateWith remotes g18_schema
      (.num (1) 1) = true := by decide +kernel

/-- $ref to $dynamicRef finds detached $dynamicAnchor — non-number is invalid: instance is invalid. -/
theorem g18_t02_non_number_is_invalid :
    validateWith remotes g18_schema
      (.str "a") = false := by decide +kernel


-- § $dynamicRef points to a boolean schema
/-- Schema of group 19: $dynamicRef points to a boolean schema -/
def g19_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("true", (.bool true)), ("false", (.bool false))])), ("properties", (.obj [("true", (.obj [("$dynamicRef", (.str "#/$defs/true"))])), ("false", (.obj [("$dynamicRef", (.str "#/$defs/false"))]))]))])

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a true schema: instance is valid. -/
theorem g19_t01_follow_dynamicref_to_a_true_schema :
    validateWith remotes g19_schema
      (.obj [("true", (.num (1) 1))]) = true := by decide +kernel

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a false schema: instance is invalid. -/
theorem g19_t02_follow_dynamicref_to_a_false_schema :
    validateWith remotes g19_schema
      (.obj [("false", (.num (1) 1))]) = false := by decide +kernel


-- § $dynamicRef skips over intermediate resources - direct reference
/-- Schema of group 20: $dynamicRef skips over intermediate resources - direct reference -/
def g20_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://test.json-schema.org/dynamic-ref-skips-intermediate-resource/main")), ("type", (.str "object")), ("properties", (.obj [("bar-item", (.obj [("$ref", (.str "item"))]))])), ("$defs", (.obj [("bar", (.obj [("$id", (.str "bar")), ("type", (.str "array")), ("items", (.obj [("$ref", (.str "item"))])), ("$defs", (.obj [("item", (.obj [("$id", (.str "item")), ("type", (.str "object")), ("properties", (.obj [("content", (.obj [("$dynamicRef", (.str "#content"))]))])), ("$defs", (.obj [("defaultContent", (.obj [("$dynamicAnchor", (.str "content")), ("type", (.str "integer"))]))]))])), ("content", (.obj [("$dynamicAnchor", (.str "content")), ("type", (.str "string"))]))]))]))]))])

/-- $dynamicRef skips over intermediate resources - direct reference — integer property passes: instance is valid. -/
theorem g20_t01_integer_property_passes :
    validateWith remotes g20_schema
      (.obj [("bar-item", (.obj [("content", (.num (42) 1))]))]) = true := by decide +kernel

/-- $dynamicRef skips over intermediate resources - direct reference — string property fails: instance is invalid. -/
theorem g20_t02_string_property_fails :
    validateWith remotes g20_schema
      (.obj [("bar-item", (.obj [("content", (.str "value"))]))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.DynamicRefResolution
