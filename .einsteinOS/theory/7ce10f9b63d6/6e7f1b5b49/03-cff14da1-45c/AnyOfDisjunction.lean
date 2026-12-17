/-!
# MODULE: any_of_disjunction
SOURCES: internal/jsonschema/testdata/draft2020-12/anyOf.json
Formalizes `anyOf` as disjunction of subschema results and proves every case of the suite file.

## Source semantics
An instance is valid against `anyOf` iff at least one subschema accepts it (sibling keywords still apply); boolean subschemas behave as true/false; an empty subschema makes `anyOf` accept everything; nested `anyOf` composes.

## Form template identifiers
Go `(*Resolved).Validate` → `validate`/`validateWith`; Go `(*state).validate` → `eval`; Go `annotations` (evaluated properties) → `Ann`, `(*annotations).merge` → `seqA`; Go `Schema` (decoded JSON object) → `Json` read through `Json.field`; Go `jsonNumber` (*big.Rat) → `Json.num n d`; Go `jsonType` → `hasType`; Go `equalValue` → `jsonEq`; Go `resolveURIs` → `index`/`Entry`; Go `(*resolver).resolveRef` → `resolve` + `lookup`; Go `(*state).resolveDynamicRef` → `dynResolve`; test case (schema, data, valid) → theorem `gNN_tMM_<description>` stating `validate gNN_schema data = valid`.
-/

namespace EinsteinOS.JsonSchema.AnyOfDisjunction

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


-- § anyOf
/-- Schema of group 1: anyOf -/
def g01_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("type", (.str "integer"))]), (.obj [("minimum", (.num (2) 1))])]))])

/-- anyOf — first anyOf valid: instance is valid. -/
theorem g01_t01_first_anyof_valid :
    validate g01_schema
      (.num (1) 1) = true := by decide +kernel

/-- anyOf — second anyOf valid: instance is valid. -/
theorem g01_t02_second_anyof_valid :
    validate g01_schema
      (.num (25) 10) = true := by decide +kernel

/-- anyOf — both anyOf valid: instance is valid. -/
theorem g01_t03_both_anyof_valid :
    validate g01_schema
      (.num (3) 1) = true := by decide +kernel

/-- anyOf — neither anyOf valid: instance is invalid. -/
theorem g01_t04_neither_anyof_valid :
    validate g01_schema
      (.num (15) 10) = false := by decide +kernel


-- § anyOf with base schema
/-- Schema of group 2: anyOf with base schema -/
def g02_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "string")), ("anyOf", (.arr [(.obj [("maxLength", (.num (2) 1))]), (.obj [("minLength", (.num (4) 1))])]))])

/-- anyOf with base schema — mismatch base schema: instance is invalid. -/
theorem g02_t01_mismatch_base_schema :
    validate g02_schema
      (.num (3) 1) = false := by decide +kernel

/-- anyOf with base schema — one anyOf valid: instance is valid. -/
theorem g02_t02_one_anyof_valid :
    validate g02_schema
      (.str "foobar") = true := by decide +kernel

/-- anyOf with base schema — both anyOf invalid: instance is invalid. -/
theorem g02_t03_both_anyof_invalid :
    validate g02_schema
      (.str "foo") = false := by decide +kernel


-- § anyOf with boolean schemas, all true
/-- Schema of group 3: anyOf with boolean schemas, all true -/
def g03_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.bool true), (.bool true)]))])

/-- anyOf with boolean schemas, all true — any value is valid: instance is valid. -/
theorem g03_t01_any_value_is_valid :
    validate g03_schema
      (.str "foo") = true := by decide +kernel


-- § anyOf with boolean schemas, some true
/-- Schema of group 4: anyOf with boolean schemas, some true -/
def g04_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.bool true), (.bool false)]))])

/-- anyOf with boolean schemas, some true — any value is valid: instance is valid. -/
theorem g04_t01_any_value_is_valid :
    validate g04_schema
      (.str "foo") = true := by decide +kernel


-- § anyOf with boolean schemas, all false
/-- Schema of group 5: anyOf with boolean schemas, all false -/
def g05_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.bool false), (.bool false)]))])

/-- anyOf with boolean schemas, all false — any value is invalid: instance is invalid. -/
theorem g05_t01_any_value_is_invalid :
    validate g05_schema
      (.str "foo") = false := by decide +kernel


-- § anyOf complex types
/-- Schema of group 6: anyOf complex types -/
def g06_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("properties", (.obj [("bar", (.obj [("type", (.str "integer"))]))])), ("required", (.arr [(.str "bar")]))]), (.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "foo")]))])]))])

/-- anyOf complex types — first anyOf valid (complex): instance is valid. -/
theorem g06_t01_first_anyof_valid_complex :
    validate g06_schema
      (.obj [("bar", (.num (2) 1))]) = true := by decide +kernel

/-- anyOf complex types — second anyOf valid (complex): instance is valid. -/
theorem g06_t02_second_anyof_valid_complex :
    validate g06_schema
      (.obj [("foo", (.str "baz"))]) = true := by decide +kernel

/-- anyOf complex types — both anyOf valid (complex): instance is valid. -/
theorem g06_t03_both_anyof_valid_complex :
    validate g06_schema
      (.obj [("foo", (.str "baz")), ("bar", (.num (2) 1))]) = true := by decide +kernel

/-- anyOf complex types — neither anyOf valid (complex): instance is invalid. -/
theorem g06_t04_neither_anyof_valid_complex :
    validate g06_schema
      (.obj [("foo", (.num (2) 1)), ("bar", (.str "quux"))]) = false := by decide +kernel


-- § anyOf with one empty schema
/-- Schema of group 7: anyOf with one empty schema -/
def g07_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("type", (.str "number"))]), (.obj [])]))])

/-- anyOf with one empty schema — string is valid: instance is valid. -/
theorem g07_t01_string_is_valid :
    validate g07_schema
      (.str "foo") = true := by decide +kernel

/-- anyOf with one empty schema — number is valid: instance is valid. -/
theorem g07_t02_number_is_valid :
    validate g07_schema
      (.num (123) 1) = true := by decide +kernel


-- § nested anyOf, to check validation semantics
/-- Schema of group 8: nested anyOf, to check validation semantics -/
def g08_schema : Json :=
  (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("anyOf", (.arr [(.obj [("anyOf", (.arr [(.obj [("type", (.str "null"))])]))])]))])

/-- nested anyOf, to check validation semantics — null is valid: instance is valid. -/
theorem g08_t01_null_is_valid :
    validate g08_schema
      .null = true := by decide +kernel

/-- nested anyOf, to check validation semantics — anything non-null is invalid: instance is invalid. -/
theorem g08_t02_anything_non_null_is_invalid :
    validate g08_schema
      (.num (123) 1) = false := by decide +kernel

end EinsteinOS.JsonSchema.AnyOfDisjunction
