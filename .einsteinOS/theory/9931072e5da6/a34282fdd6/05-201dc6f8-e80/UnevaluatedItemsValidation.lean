/-!
# MODULE: unevaluated_items_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedItems.json, internal/jsonschema/validate.go, internal/jsonschema/annotations.go, internal/jsonschema/util.go, internal/jsonschema/resolve.go, internal/jsonschema/json_pointer.go
Formal model of `unevaluatedItems`: array items not evaluated by `prefixItems`, `items`, `contains` or by in-place applicators of the same schema object must match the subschema. Every test sentence of unevaluatedItems.json is a theorem.

## Source semantics
With no other keyword every item is unevaluated (`g1_t1_with_unevaluated_items`, `g2_t2_with_invalid_unevaluated_items`).
`items` evaluates all items, so `unevaluatedItems` then does not apply (`g3_t0_unevaluateditems_doesn_t_apply`, `g6_t0_valid_under_items`).
`prefixItems` evaluates only the items it covers (`g4_t1_with_unevaluated_items`).
Annotations from `allOf`, `anyOf`, `oneOf` and `if`/`then`/`else` subschemas that pass are counted (`g7_t0_with_no_unevaluated_items`, `g11_t2_when_two_schemas_match_and_has_no_unevaluated_items`, `g12_t0_with_no_unevaluated_items`, `g14_t0_when_if_matches_and_it_has_no_unevaluated_items`).
Annotations under `not` are always discarded (`g13_t0_with_unevaluated_items`).
`$ref` and `$dynamicRef` targets contribute their annotations, whatever the keyword order (`g16_t0_with_no_unevaluated_items`, `g17_t0_with_no_unevaluated_items`, `g18_t1_with_unevaluated_items`).
A sibling subschema cannot see a cousin's annotations (`g19_t0_always_fails`).
An uncle schema evaluating the same location does not count (`g20_t1_uncle_keyword_evaluation_is_not_significant`).
`contains` evaluates exactly the items that match it (`g21_t0_second_item_is_evaluated_by_contains`, `g21_t2_contains_passes_second_item_is_not_evaluated`, `g22_t0_5_not_evaluated_passes_unevaluateditems`).
Instances that are not arrays are ignored (`g24_t0_ignores_booleans`, `g24_t3_ignores_objects`).
A passing `if` contributes its annotations even without `then` or `else`, and a failing one contributes none (`g26_t0_valid_in_case_if_is_evaluated`, `g26_t1_invalid_in_case_if_is_evaluated`).

## Form template identifiers
J ↦ JsonValue (Go: reflect.Value / any) ; jeq ↦ json_equal (Go: Equal)
ev ↦ Validator::validate (Go: state.validate) ; Ann ↦ Annotations (Go: annotations)
Ann.u ↦ Annotations::merge (Go: annotations.merge) ; asserts ↦ Validator::checkAssertions
valid ↦ ResolvedSchema::validate (Go: Resolved.Validate) ; docs ↦ RemoteLoader (Go: loadRemote)
resolveL ↦ Uri::resolve (Go: url.URL.ResolveReference) ; applyId ↦ Schema::baseUri
collect / registry ↦ ResourceRegistry::build (Go: resolveURIs) ; lookup ↦ ResourceRegistry::resolveRef (Go: resolver.resolveRef)
nav ↦ JsonPointer::dereference (Go: dereferenceJSONPointer) ; ptrTokens / unTilde ↦ JsonPointer::parse (Go: parseJSONPointer / unescapeJSONPointerSegment)
findAnchor ↦ ResourceRegistry::findAnchor (Go: base.anchors) ; push ↦ ValidationStack::push (Go: st.stack)
Ann.items ↦ Annotations::evaluatedItems (Go: annotations.evaluatedIndexes / endIndex)
-/

namespace EinsteinOS.Theory.UnevaluatedItemsValidation

-- § JSON values

/-- A JSON value. A number `num m e` is the exact decimal `m / 10^e`, so `1`, `1.0` and `1.00`
are distinct terms with the same mathematical value (Go: `jsonNumber` returns a `*big.Rat`). -/
inductive J where
  | null : J
  | bool : Bool → J
  | num : Int → Nat → J
  | str : String → J
  | arr : List J → J
  | obj : List (String × J) → J

/-- Fuel used by every bounded recursion in this module. -/
def F : Nat := 64

/-- `10^e` as an integer. -/
def pow10 : Nat → Int
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- Member lookup in an object (`property` in validate.go). -/
def getK (k : String) : List (String × J) → Option J
  | [] => none
  | (k', v) :: r => if k' == k then some v else getK k r

/-- Member lookup by a key given as a character list (decoded JSON-pointer token). -/
def getKL (k : List Char) : List (String × J) → Option J
  | [] => none
  | (k', v) :: r => if k'.toList == k then some v else getKL k r

/-- Does the object have member `k`? -/
def hasK (k : String) (kvs : List (String × J)) : Bool := (getK k kvs).isSome

/-- Mathematical equality of two decimals. -/
def numEq (m1 : Int) (e1 : Nat) (m2 : Int) (e2 : Nat) : Bool := m1 * pow10 e2 == m2 * pow10 e1

/-- `m1/10^e1 ≤ m2/10^e2`. -/
def numLe (m1 : Int) (e1 : Nat) (m2 : Int) (e2 : Nat) : Bool := decide (m1 * pow10 e2 ≤ m2 * pow10 e1)

/-- A decimal is an integer iff its fractional part is zero (`1.0` is an integer). -/
def isInt (m : Int) (e : Nat) : Bool := m % pow10 e == 0

/-- JSON equality (`Equal` in util.go): numbers by value, objects ignoring member order,
booleans never equal to numbers. -/
def jeq : Nat → J → J → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .num m1 e1, .num m2 e2 => numEq m1 e1 m2 e2
  | _ + 1, .str a, .str b => a == b
  | n + 1, .arr xs, .arr ys => xs.length == ys.length && (List.zip xs ys).all (fun p => jeq n p.1 p.2)
  | n + 1, .obj a, .obj b =>
      a.length == b.length && a.all (fun p => match getK p.1 b with
        | some w => jeq n p.2 w
        | none => false)
  | _ + 1, _, _ => false

/-- No two elements are equal (`uniqueItems: true`). -/
def noDup : List J → Bool
  | [] => true
  | a :: r => !(r.any (jeq F a)) && noDup r

-- § Patterns

/-- Pattern atoms: a literal character, optionally followed by `+`. -/
def parseAtoms : List Char → List (Char × Bool)
  | [] => []
  | c :: '+' :: r => (c, true) :: parseAtoms r
  | c :: r => (c, false) :: parseAtoms r

/-- Backtracking match of atoms against a character list; `e` demands the end of input. -/
def mAt : Nat → List (Char × Bool) → List Char → Bool → Bool
  | 0, _, _, _ => false
  | _ + 1, [], s, e => !e || s.isEmpty
  | n + 1, (c, false) :: as, d :: s, e => c == d && mAt n as s e
  | n + 1, (c, true) :: as, d :: s, e => c == d && (mAt n as s e || mAt n ((c, true) :: as) s e)
  | _ + 1, _ :: _, [], _ => false

/-- Every suffix of a list, longest first, ending with `[]`. -/
def suffixes : List Char → List (List Char)
  | [] => [[]]
  | c :: r => (c :: r) :: suffixes r

/-- The ECMA-262 subset used by these schemas: literals, `+`, and the anchors `^` and `$`.
An unanchored pattern may match anywhere in the string. -/
def rxMatch (p : String) (s : String) : Bool :=
  let cs0 := p.toList
  let st := cs0.head? == some '^'
  let cs1 := if st then cs0.tail else cs0
  let en := cs1.getLast? == some '$'
  let atoms := parseAtoms (if en then cs1.dropLast else cs1)
  let inp := s.toList
  let f := inp.length + atoms.length + 2
  if st then mAt f atoms inp en else (suffixes inp).any (fun t => mAt f atoms t en)

-- § URI references

/-- The URI without its fragment. -/
def stripFrag : List Char → List Char
  | [] => []
  | '#' :: _ => []
  | c :: r => c :: stripFrag r

/-- The fragment of a URI (text after `#`), empty if none. -/
def fragOf : List Char → List Char
  | [] => []
  | '#' :: r => r
  | _ :: r => fragOf r

/-- After the first character: does a `:` come before any `/`, `?` or `#`? -/
def schemeRest : List Char → Bool
  | [] => false
  | ':' :: _ => true
  | c :: r => if c == '/' || c == '?' || c == '#' then false else schemeRest r

/-- An absolute URI starts with a non-empty scheme followed by `:`. -/
def hasScheme : List Char → Bool
  | [] => false
  | c :: r => c != ':' && c != '/' && c != '?' && c != '#' && schemeRest r

/-- `scheme://authority` of a base URI. -/
def authPrefix : List Char → List Char
  | [] => []
  | ':' :: '/' :: '/' :: r => ':' :: '/' :: '/' :: r.takeWhile (· != '/')
  | c :: r => c :: authPrefix r

/-- The base URI up to and including its last `/` (RFC 3986 §5.2.3 merge). -/
def dirOf (b : List Char) : List Char := ((b.reverse).dropWhile (· != '/')).reverse

/-- Remove leading `./` segments. -/
def dropDot : List Char → List Char
  | '.' :: '/' :: r => dropDot r
  | r => r

/-- Resolve a URI reference against a base (RFC 3986 §5.2 subset used by `resolveURIs`). -/
def resolveL (b r : List Char) : List Char :=
  match r with
  | [] => stripFrag b
  | '#' :: _ => stripFrag b ++ r
  | '/' :: _ => authPrefix (stripFrag b) ++ r
  | _ => if hasScheme r then r else dirOf (stripFrag b) ++ dropDot r

-- § JSON pointers

/-- Value of a hexadecimal digit. -/
def hexv (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 55 else 0

/-- Percent-decoding of a URI fragment. -/
def pctDecode : List Char → List Char
  | '%' :: a :: b :: r => Char.ofNat (16 * hexv a + hexv b) :: pctDecode r
  | c :: r => c :: pctDecode r
  | [] => []

/-- `unescapeJSONPointerSegment`: `~0` is `~`, `~1` is `/`. -/
def unTilde : List Char → List Char
  | '~' :: '0' :: r => '~' :: unTilde r
  | '~' :: '1' :: r => '/' :: unTilde r
  | c :: r => c :: unTilde r
  | [] => []

/-- Split on `/`, keeping empty tokens. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | '/' :: r => [] :: splitSlash r
  | c :: r => match splitSlash r with
    | t :: ts => (c :: t) :: ts
    | [] => [[c]]

/-- `parseJSONPointer` applied to a percent-decoded fragment. -/
def ptrTokens (frag : List Char) : List (List Char) :=
  match pctDecode frag with
  | '/' :: r => (splitSlash r).map unTilde
  | _ => []

/-- Decimal array index. -/
def parseNatAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: r, acc => if '0' ≤ c ∧ c ≤ '9' then parseNatAux r (10 * acc + (c.toNat - 48)) else none

/-- Decimal array index (must be non-empty). -/
def parseNat (t : List Char) : Option Nat := if t.isEmpty then none else parseNatAux t 0

-- § Schema resources

/-- The base URI inside a schema: its `$id` resolved against the enclosing base. -/
def applyId (b : List Char) : J → List Char
  | .obj kvs => match getK "$id" kvs with
    | some (.str i) => stripFrag (resolveL b i.toList)
    | _ => b
  | _ => b

/-- `dereferenceJSONPointer`: walk tokens from a node; returns the parent base and the node. -/
def nav : List (List Char) → List Char → J → Option (List Char × J)
  | [], pb, j => some (pb, j)
  | t :: ts, pb, .obj kvs => match getKL t kvs with
    | some c => nav ts (applyId pb (.obj kvs)) c
    | none => none
  | t :: ts, pb, .arr xs => match parseNat t with
    | some i => match xs[i]? with
      | some c => nav ts pb c
      | none => none
    | none => none
  | _ :: _, _, _ => none

/-- Keywords whose values are data, not subschemas. -/
def skipKey (k : String) : Bool := k == "enum" || k == "const"

/-- A registry entry: absolute URI, base of the parent, schema node. -/
abbrev Entry := List Char × List Char × J

/-- `resolveURIs`: every subschema carrying `$id`, under its resolved absolute URI. -/
def collect : Nat → List Char → J → List Entry
  | 0, _, _ => []
  | n + 1, pb, .obj kvs =>
      let b := applyId pb (.obj kvs)
      (if hasK "$id" kvs then [(b, pb, .obj kvs)] else []) ++
        kvs.flatMap (fun p => if skipKey p.1 then [] else collect n b p.2)
  | n + 1, pb, .arr xs => xs.flatMap (collect n pb)
  | _ + 1, _, _ => []

/-- Registry of documents given by retrieval URI (the root schema is retrieved at `""`). -/
def registry (docs : List (String × J)) : List Entry :=
  docs.flatMap (fun d => (d.1.toList, d.1.toList, d.2) :: collect F d.1.toList d.2)

/-- Is member `key` the string `nm`? -/
def anchorIs (key : String) (kvs : List (String × J)) (nm : List Char) : Bool :=
  match getK key kvs with
  | some (.str a) => a.toList == nm
  | _ => false

/-- Search a resource for `$anchor`/`$dynamicAnchor` `nm`, not entering embedded resources. -/
def findAnchor : Nat → Bool → List Char → Bool → List Char → J → Option (List Char × J)
  | 0, _, _, _, _, _ => none
  | n + 1, dyn, nm, root, pb, .obj kvs =>
      if !root && hasK "$id" kvs then none
      else if (!dyn && anchorIs "$anchor" kvs nm) || anchorIs "$dynamicAnchor" kvs nm then some (pb, .obj kvs)
      else
        let b := applyId pb (.obj kvs)
        kvs.findSome? (fun p => if skipKey p.1 then none else findAnchor n dyn nm false b p.2)
  | n + 1, dyn, nm, _, pb, .arr xs => xs.findSome? (findAnchor n dyn nm false pb)
  | _ + 1, _, _, _, _, _ => none

/-- Resource lookup by absolute URI without fragment. -/
def findDoc (reg : List Entry) (d : List Char) : Option (List Char × J) :=
  reg.findSome? (fun e => if e.1 == d then some e.2 else none)

/-- `resolveRef`: absolute URI with optional pointer or anchor fragment to a schema node. -/
def lookup (reg : List Entry) (u : List Char) (dyn : Bool) : Option (List Char × J) :=
  match findDoc reg (stripFrag u) with
  | none => none
  | some (pb, j) => match fragOf u with
    | [] => some (pb, j)
    | '/' :: r => nav (ptrTokens ('/' :: r)) pb j
    | f => findAnchor F dyn f true pb j

-- § Annotations

/-- Evaluated property names and evaluated item indices (`annotations` in annotations.go). -/
structure Ann where
  props : List String := []
  items : List Nat := []

/-- `annotations.merge`. -/
def Ann.u (a b : Ann) : Ann := ⟨a.props ++ b.props, a.items ++ b.items⟩

/-- Both results must succeed; their annotations are merged. -/
def andA : Option Ann → Option Ann → Option Ann
  | some a, some b => some (a.u b)
  | _, _ => none

/-- Conjunction over a list. -/
def allA {α : Type} (f : α → Option Ann) : List α → Option Ann
  | [] => some {}
  | a :: r => andA (f a) (allA f r)

/-- Conjunction over a sequence of results. -/
def seqA : List (Option Ann) → Option Ann
  | [] => some {}
  | a :: r => andA a (seqA r)

/-- Merge of a list of annotations. -/
def unionA : List Ann → Ann
  | [] => {}
  | a :: r => a.u (unionA r)

/-- Array elements paired with their indices. -/
def idx : List J → Nat → List (Nat × J)
  | [], _ => []
  | x :: r, i => (i, x) :: idx r (i + 1)

-- § Assertions

/-- `type` for one type name; `integer` accepts numbers with zero fraction. -/
def tyOk (t : String) : J → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num m e => t == "number" || (t == "integer" && isInt m e)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

/-- The assertion keywords of one schema object, which collect no annotations. -/
def asserts (ks : List (String × J)) (x : J) : Bool :=
  (match getK "type" ks with
    | some (.str t) => tyOk t x
    | some (.arr ts) => ts.any (fun t => match t with | .str t => tyOk t x | _ => false)
    | _ => true) &&
  (match getK "const" ks with | some c => jeq F c x | none => true) &&
  (match getK "enum" ks with | some (.arr vs) => vs.any (fun v => jeq F v x) | _ => true) &&
  (match x with
    | .str s =>
      (match getK "maxLength" ks with
        | some (.num m e) => decide ((s.length : Int) * pow10 e ≤ m) | _ => true) &&
      (match getK "minLength" ks with
        | some (.num m e) => decide (m ≤ (s.length : Int) * pow10 e) | _ => true) &&
      (match getK "pattern" ks with | some (.str p) => rxMatch p s | _ => true)
    | .num m e =>
      (match getK "maximum" ks with | some (.num m2 e2) => numLe m e m2 e2 | _ => true) &&
      (match getK "minimum" ks with | some (.num m2 e2) => numLe m2 e2 m e | _ => true) &&
      (match getK "multipleOf" ks with
        | some (.num m2 e2) => m2 == 0 || (m * pow10 e2) % (m2 * pow10 e) == 0 | _ => true)
    | .arr xs =>
      (match getK "maxItems" ks with
        | some (.num m e) => decide ((xs.length : Int) * pow10 e ≤ m) | _ => true) &&
      (match getK "uniqueItems" ks with | some (.bool true) => noDup xs | _ => true)
    | .obj kvs =>
      (match getK "required" ks with
        | some (.arr rs) => rs.all (fun r => match r with | .str k => hasK k kvs | _ => true)
        | _ => true)
    | _ => true)

-- § Validation

/-- Push a resource base on the dynamic scope (the `st.stack` of validate.go). -/
def push (sc : List (List Char)) (b : List Char) : List (List Char) :=
  if sc.getLast? == some b then sc else sc ++ [b]

/-- `state.validate`: `none` is failure; `some a` is success with annotations `a` for the
current instance location. `pb` is the parent base, `sc` the dynamic scope (outermost first).
All keywords except `unevaluatedProperties`/`unevaluatedItems` are evaluated first; those two
see the merged annotations of the same schema object, including in-place applicators. -/
def ev (reg : List Entry) : Nat → List Char → List (List Char) → J → J → Option Ann
  | 0, _, _, _, _ => none
  | _ + 1, _, _, .bool true, _ => some {}
  | _ + 1, _, _, .bool false, _ => none
  | n + 1, pb, sc0, .obj ks, x =>
    let b := applyId pb (.obj ks)
    let sc := push sc0 b
    let sub := fun (t y : J) => ev reg n b sc t y
    let goRef := fun (r : Option (List Char × J)) => match r with
      | some (tpb, t) => ev reg n tpb sc t x
      | none => none
    let refA := match getK "$ref" ks with
      | some (.str r) => goRef (lookup reg (resolveL b r.toList) false)
      | _ => some {}
    let dynA := match getK "$dynamicRef" ks with
      | some (.str r) =>
        let u := resolveL b r.toList
        let st := lookup reg u false
        let fr := fragOf u
        let bookend := match st with
          | some (_, .obj tk) => anchorIs "$dynamicAnchor" tk fr
          | _ => false
        if bookend then
          match sc.findSome? (fun s => lookup reg (s ++ '#' :: fr) true) with
          | some t => goRef (some t)
          | none => goRef st
        else goRef st
      | _ => some {}
    let listOf := fun (k : String) => match getK k ks with
      | some (.arr ss) => ss
      | _ => []
    let allOfA := allA (fun t => sub t x) (listOf "allOf")
    let anyOfA := match getK "anyOf" ks with
      | some (.arr ss) =>
        let rs := ss.filterMap (fun t => sub t x)
        if rs.isEmpty then none else some (unionA rs)
      | _ => some {}
    let oneOfA := match getK "oneOf" ks with
      | some (.arr ss) => match ss.filterMap (fun t => sub t x) with
        | [a] => some a
        | _ => none
      | _ => some {}
    let notA := match getK "not" ks with
      | some t => if (sub t x).isSome then none else some {}
      | none => some {}
    let ifA := match getK "if" ks with
      | some ti => match sub ti x with
        | some a => match getK "then" ks with
          | some tt => (sub tt x).map a.u
          | none => some a
        | none => match getK "else" ks with
          | some te => sub te x
          | none => some {}
      | none => some {}
    let objA := match x with
      | .obj xk =>
        let props := match getK "properties" ks with | some (.obj ps) => ps | _ => []
        let pats := match getK "patternProperties" ks with | some (.obj ps) => ps | _ => []
        let note := fun (k : String) (r : Option Ann) => r.map (fun _ => ({ props := [k] } : Ann))
        seqA [
          allA (fun p => match getK p.1 xk with
            | some v => note p.1 (sub p.2 v)
            | none => some {}) props,
          allA (fun kv => allA (fun pp =>
            if rxMatch pp.1 kv.1 then note kv.1 (sub pp.2 kv.2) else some {}) pats) xk,
          (match getK "additionalProperties" ks with
            | some t => allA (fun kv =>
                if hasK kv.1 props || pats.any (fun pp => rxMatch pp.1 kv.1) then some {}
                else note kv.1 (sub t kv.2)) xk
            | none => some {}),
          (match getK "propertyNames" ks with
            | some t => allA (fun kv => (sub t (.str kv.1)).map (fun _ => {})) xk
            | none => some {}),
          (match getK "dependentSchemas" ks with
            | some (.obj ds) => allA (fun d => if hasK d.1 xk then sub d.2 x else some {}) ds
            | _ => some {})]
      | _ => some {}
    let arrA := match x with
      | .arr xs =>
        let pre := listOf "prefixItems"
        let note := fun (i : Nat) (r : Option Ann) => r.map (fun _ => ({ items := [i] } : Ann))
        seqA [
          allA (fun iv => match pre[iv.1]? with
            | some t => note iv.1 (sub t iv.2)
            | none => some {}) (idx xs 0),
          (match getK "items" ks with
            | some t => allA (fun iv =>
                if pre.length ≤ iv.1 then note iv.1 (sub t iv.2) else some {}) (idx xs 0)
            | none => some {}),
          (match getK "contains" ks with
            | some t =>
              let hits := (idx xs 0).filter (fun iv => (sub t iv.2).isSome)
              if hits.isEmpty then none else some { items := hits.map (·.1) }
            | none => some {})]
      | _ => some {}
    let base := seqA [if asserts ks x then some {} else none,
      refA, dynA, allOfA, anyOfA, oneOfA, notA, ifA, objA, arrA]
    match base with
    | none => none
    | some a =>
      let up := match x, getK "unevaluatedProperties" ks with
        | .obj xk, some t => allA (fun kv =>
            if a.props.contains kv.1 then some {}
            else (sub t kv.2).map (fun _ => ({ props := [kv.1] } : Ann))) xk
        | _, _ => some {}
      let ui := match x, getK "unevaluatedItems" ks with
        | .arr xs, some t => allA (fun iv =>
            if a.items.contains iv.1 then some {}
            else (sub t iv.2).map (fun _ => ({ items := [iv.1] } : Ann))) (idx xs 0)
        | _, _ => some {}
      seqA [some a, up, ui]
  | _ + 1, _, _, _, _ => some {}

/-- `Resolved.Validate`: validate instance `x` against root schema `s`, with remote
documents `docs` given by retrieval URI (the test loader `loadRemote`). -/
def valid (docs : List (String × J)) (s x : J) : Bool :=
  (ev (registry (("", s) :: docs)) 200 [] [] s x).isSome

-- § General laws

/-- The boolean schema `true` accepts every instance and records no annotations. -/
theorem ev_true (reg : List Entry) (n : Nat) (pb : List Char) (sc : List (List Char)) (x : J) :
    ev reg (n + 1) pb sc (.bool true) x = some {} := rfl

/-- The boolean schema `false` rejects every instance. -/
theorem ev_false (reg : List Entry) (n : Nat) (pb : List Char) (sc : List (List Char)) (x : J) :
    ev reg (n + 1) pb sc (.bool false) x = none := rfl

/-- A reference that starts with `#` keeps the base document and replaces the fragment. -/
theorem resolve_fragment (b r : List Char) : resolveL b ('#' :: r) = stripFrag b ++ '#' :: r := rfl

/-- An empty reference denotes the base document itself. -/
theorem resolve_empty (b : List Char) : resolveL b [] = stripFrag b := rfl

/-- Decimal equality is by value: `1.0 = 1` and `1.00 = 1`. -/
theorem numEq_scaled : numEq 10 1 1 0 = true ∧ numEq 100 2 1 0 = true := by decide


-- § Remote documents

/-- The documents `loadRemote` can supply to this module's tests. -/
def docs : List (String × J) := []


-- § unevaluatedItems true

/-- Schema of the group "unevaluatedItems true". -/
def g0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.bool true))])

/-- unevaluatedItems true: with no unevaluated items (valid). -/
theorem g0_t0_with_no_unevaluated_items : valid docs g0 (.arr []) = true := by decide +kernel

/-- unevaluatedItems true: with unevaluated items (valid). -/
theorem g0_t1_with_unevaluated_items : valid docs g0 (.arr [(.str "foo")]) = true := by decide +kernel


-- § unevaluatedItems false

/-- Schema of the group "unevaluatedItems false". -/
def g1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems false: with no unevaluated items (valid). -/
theorem g1_t0_with_no_unevaluated_items : valid docs g1 (.arr []) = true := by decide +kernel

/-- unevaluatedItems false: with unevaluated items (invalid). -/
theorem g1_t1_with_unevaluated_items : valid docs g1 (.arr [(.str "foo")]) = false := by decide +kernel


-- § unevaluatedItems as schema

/-- Schema of the group "unevaluatedItems as schema". -/
def g2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.obj [("type", (.str "string"))]))])

/-- unevaluatedItems as schema: with no unevaluated items (valid). -/
theorem g2_t0_with_no_unevaluated_items : valid docs g2 (.arr []) = true := by decide +kernel

/-- unevaluatedItems as schema: with valid unevaluated items (valid). -/
theorem g2_t1_with_valid_unevaluated_items : valid docs g2 (.arr [(.str "foo")]) = true := by decide +kernel

/-- unevaluatedItems as schema: with invalid unevaluated items (invalid). -/
theorem g2_t2_with_invalid_unevaluated_items : valid docs g2 (.arr [(.num (42) 0)]) = false := by decide +kernel


-- § unevaluatedItems with uniform items

/-- Schema of the group "unevaluatedItems with uniform items". -/
def g3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("items", (.obj [("type", (.str "string"))])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with uniform items: unevaluatedItems doesn't apply (valid). -/
theorem g3_t0_unevaluateditems_doesn_t_apply : valid docs g3 (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel


-- § unevaluatedItems with tuple

/-- Schema of the group "unevaluatedItems with tuple". -/
def g4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with tuple: with no unevaluated items (valid). -/
theorem g4_t0_with_no_unevaluated_items : valid docs g4 (.arr [(.str "foo")]) = true := by decide +kernel

/-- unevaluatedItems with tuple: with unevaluated items (invalid). -/
theorem g4_t1_with_unevaluated_items : valid docs g4 (.arr [(.str "foo"), (.str "bar")]) = false := by decide +kernel


-- § unevaluatedItems with items and prefixItems

/-- Schema of the group "unevaluatedItems with items and prefixItems". -/
def g5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("items", (.bool true)), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with items and prefixItems: unevaluatedItems doesn't apply (valid). -/
theorem g5_t0_unevaluateditems_doesn_t_apply : valid docs g5 (.arr [(.str "foo"), (.num (42) 0)]) = true := by decide +kernel


-- § unevaluatedItems with items

/-- Schema of the group "unevaluatedItems with items". -/
def g6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("items", (.obj [("type", (.str "number"))])), ("unevaluatedItems", (.obj [("type", (.str "string"))]))])

/-- unevaluatedItems with items: valid under items (valid). -/
theorem g6_t0_valid_under_items : valid docs g6 (.arr [(.num (5) 0), (.num (6) 0), (.num (7) 0), (.num (8) 0)]) = true := by decide +kernel

/-- unevaluatedItems with items: invalid under items (invalid). -/
theorem g6_t1_invalid_under_items : valid docs g6 (.arr [(.str "foo"), (.str "bar"), (.str "baz")]) = false := by decide +kernel


-- § unevaluatedItems with nested tuple

/-- Schema of the group "unevaluatedItems with nested tuple". -/
def g7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("allOf", (.arr [(.obj [("prefixItems", (.arr [(.bool true), (.obj [("type", (.str "number"))])]))])])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with nested tuple: with no unevaluated items (valid). -/
theorem g7_t0_with_no_unevaluated_items : valid docs g7 (.arr [(.str "foo"), (.num (42) 0)]) = true := by decide +kernel

/-- unevaluatedItems with nested tuple: with unevaluated items (invalid). -/
theorem g7_t1_with_unevaluated_items : valid docs g7 (.arr [(.str "foo"), (.num (42) 0), (.bool true)]) = false := by decide +kernel


-- § unevaluatedItems with nested items

/-- Schema of the group "unevaluatedItems with nested items". -/
def g8 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.obj [("type", (.str "boolean"))])), ("anyOf", (.arr [(.obj [("items", (.obj [("type", (.str "string"))]))]), (.bool true)]))])

/-- unevaluatedItems with nested items: with only (valid) additional items (valid). -/
theorem g8_t0_with_only_valid_additional_items : valid docs g8 (.arr [(.bool true), (.bool false)]) = true := by decide +kernel

/-- unevaluatedItems with nested items: with no additional items (valid). -/
theorem g8_t1_with_no_additional_items : valid docs g8 (.arr [(.str "yes"), (.str "no")]) = true := by decide +kernel

/-- unevaluatedItems with nested items: with invalid additional item (invalid). -/
theorem g8_t2_with_invalid_additional_item : valid docs g8 (.arr [(.str "yes"), (.bool false)]) = false := by decide +kernel


-- § unevaluatedItems with nested prefixItems and items

/-- Schema of the group "unevaluatedItems with nested prefixItems and items". -/
def g9 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("items", (.bool true))])])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with nested prefixItems and items: with no additional items (valid). -/
theorem g9_t0_with_no_additional_items : valid docs g9 (.arr [(.str "foo")]) = true := by decide +kernel

/-- unevaluatedItems with nested prefixItems and items: with additional items (valid). -/
theorem g9_t1_with_additional_items : valid docs g9 (.arr [(.str "foo"), (.num (42) 0), (.bool true)]) = true := by decide +kernel


-- § unevaluatedItems with nested unevaluatedItems

/-- Schema of the group "unevaluatedItems with nested unevaluatedItems". -/
def g10 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("prefixItems", (.arr [(.obj [("type", (.str "string"))])]))]), (.obj [("unevaluatedItems", (.bool true))])])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with nested unevaluatedItems: with no additional items (valid). -/
theorem g10_t0_with_no_additional_items : valid docs g10 (.arr [(.str "foo")]) = true := by decide +kernel

/-- unevaluatedItems with nested unevaluatedItems: with additional items (valid). -/
theorem g10_t1_with_additional_items : valid docs g10 (.arr [(.str "foo"), (.num (42) 0), (.bool true)]) = true := by decide +kernel


-- § unevaluatedItems with anyOf

/-- Schema of the group "unevaluatedItems with anyOf". -/
def g11 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("const", (.str "foo"))])])), ("anyOf", (.arr [(.obj [("prefixItems", (.arr [(.bool true), (.obj [("const", (.str "bar"))])]))]), (.obj [("prefixItems", (.arr [(.bool true), (.bool true), (.obj [("const", (.str "baz"))])]))])])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with anyOf: when one schema matches and has no unevaluated items (valid). -/
theorem g11_t0_when_one_schema_matches_and_has_no_unevaluated_items : valid docs g11 (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- unevaluatedItems with anyOf: when one schema matches and has unevaluated items (invalid). -/
theorem g11_t1_when_one_schema_matches_and_has_unevaluated_items : valid docs g11 (.arr [(.str "foo"), (.str "bar"), (.num (42) 0)]) = false := by decide +kernel

/-- unevaluatedItems with anyOf: when two schemas match and has no unevaluated items (valid). -/
theorem g11_t2_when_two_schemas_match_and_has_no_unevaluated_items : valid docs g11 (.arr [(.str "foo"), (.str "bar"), (.str "baz")]) = true := by decide +kernel

/-- unevaluatedItems with anyOf: when two schemas match and has unevaluated items (invalid). -/
theorem g11_t3_when_two_schemas_match_and_has_unevaluated_items : valid docs g11 (.arr [(.str "foo"), (.str "bar"), (.str "baz"), (.num (42) 0)]) = false := by decide +kernel


-- § unevaluatedItems with oneOf

/-- Schema of the group "unevaluatedItems with oneOf". -/
def g12 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("const", (.str "foo"))])])), ("oneOf", (.arr [(.obj [("prefixItems", (.arr [(.bool true), (.obj [("const", (.str "bar"))])]))]), (.obj [("prefixItems", (.arr [(.bool true), (.obj [("const", (.str "baz"))])]))])])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with oneOf: with no unevaluated items (valid). -/
theorem g12_t0_with_no_unevaluated_items : valid docs g12 (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- unevaluatedItems with oneOf: with unevaluated items (invalid). -/
theorem g12_t1_with_unevaluated_items : valid docs g12 (.arr [(.str "foo"), (.str "bar"), (.num (42) 0)]) = false := by decide +kernel


-- § unevaluatedItems with not

/-- Schema of the group "unevaluatedItems with not". -/
def g13 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("const", (.str "foo"))])])), ("not", (.obj [("not", (.obj [("prefixItems", (.arr [(.bool true), (.obj [("const", (.str "bar"))])]))]))])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with not: with unevaluated items (invalid). -/
theorem g13_t0_with_unevaluated_items : valid docs g13 (.arr [(.str "foo"), (.str "bar")]) = false := by decide +kernel


-- § unevaluatedItems with if/then/else

/-- Schema of the group "unevaluatedItems with if/then/else". -/
def g14 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("const", (.str "foo"))])])), ("if", (.obj [("prefixItems", (.arr [(.bool true), (.obj [("const", (.str "bar"))])]))])), ("then", (.obj [("prefixItems", (.arr [(.bool true), (.bool true), (.obj [("const", (.str "then"))])]))])), ("else", (.obj [("prefixItems", (.arr [(.bool true), (.bool true), (.bool true), (.obj [("const", (.str "else"))])]))])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with if/then/else: when if matches and it has no unevaluated items (valid). -/
theorem g14_t0_when_if_matches_and_it_has_no_unevaluated_items : valid docs g14 (.arr [(.str "foo"), (.str "bar"), (.str "then")]) = true := by decide +kernel

/-- unevaluatedItems with if/then/else: when if matches and it has unevaluated items (invalid). -/
theorem g14_t1_when_if_matches_and_it_has_unevaluated_items : valid docs g14 (.arr [(.str "foo"), (.str "bar"), (.str "then"), (.str "else")]) = false := by decide +kernel

/-- unevaluatedItems with if/then/else: when if doesn't match and it has no unevaluated items (valid). -/
theorem g14_t2_when_if_doesn_t_match_and_it_has_no_unevaluated_items : valid docs g14 (.arr [(.str "foo"), (.num (42) 0), (.num (42) 0), (.str "else")]) = true := by decide +kernel

/-- unevaluatedItems with if/then/else: when if doesn't match and it has unevaluated items (invalid). -/
theorem g14_t3_when_if_doesn_t_match_and_it_has_unevaluated_items : valid docs g14 (.arr [(.str "foo"), (.num (42) 0), (.num (42) 0), (.str "else"), (.num (42) 0)]) = false := by decide +kernel


-- § unevaluatedItems with boolean schemas

/-- Schema of the group "unevaluatedItems with boolean schemas". -/
def g15 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.bool true)])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems with boolean schemas: with no unevaluated items (valid). -/
theorem g15_t0_with_no_unevaluated_items : valid docs g15 (.arr []) = true := by decide +kernel

/-- unevaluatedItems with boolean schemas: with unevaluated items (invalid). -/
theorem g15_t1_with_unevaluated_items : valid docs g15 (.arr [(.str "foo")]) = false := by decide +kernel


-- § unevaluatedItems with $ref

/-- Schema of the group "unevaluatedItems with $ref". -/
def g16 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "#/$defs/bar")), ("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("unevaluatedItems", (.bool false)), ("$defs", (.obj [("bar", (.obj [("prefixItems", (.arr [(.bool true), (.obj [("type", (.str "string"))])]))]))]))])

/-- unevaluatedItems with $ref: with no unevaluated items (valid). -/
theorem g16_t0_with_no_unevaluated_items : valid docs g16 (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- unevaluatedItems with $ref: with unevaluated items (invalid). -/
theorem g16_t1_with_unevaluated_items : valid docs g16 (.arr [(.str "foo"), (.str "bar"), (.str "baz")]) = false := by decide +kernel


-- § unevaluatedItems before $ref

/-- Schema of the group "unevaluatedItems before $ref". -/
def g17 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.bool false)), ("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("$ref", (.str "#/$defs/bar")), ("$defs", (.obj [("bar", (.obj [("prefixItems", (.arr [(.bool true), (.obj [("type", (.str "string"))])]))]))]))])

/-- unevaluatedItems before $ref: with no unevaluated items (valid). -/
theorem g17_t0_with_no_unevaluated_items : valid docs g17 (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- unevaluatedItems before $ref: with unevaluated items (invalid). -/
theorem g17_t1_with_unevaluated_items : valid docs g17 (.arr [(.str "foo"), (.str "bar"), (.str "baz")]) = false := by decide +kernel


-- § unevaluatedItems with $dynamicRef

/-- Schema of the group "unevaluatedItems with $dynamicRef". -/
def g18 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://example.com/unevaluated-items-with-dynamic-ref/derived")), ("$ref", (.str "./baseSchema")), ("$defs", (.obj [("derived", (.obj [("$dynamicAnchor", (.str "addons")), ("prefixItems", (.arr [(.bool true), (.obj [("type", (.str "string"))])]))])), ("baseSchema", (.obj [("$id", (.str "./baseSchema")), ("$comment", (.str "unevaluatedItems comes first so it's more likely to catch bugs with implementations that are sensitive to keyword ordering")), ("unevaluatedItems", (.bool false)), ("type", (.str "array")), ("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("$dynamicRef", (.str "#addons")), ("$defs", (.obj [("defaultAddons", (.obj [("$comment", (.str "Needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "addons"))]))]))]))]))])

/-- unevaluatedItems with $dynamicRef: with no unevaluated items (valid). -/
theorem g18_t0_with_no_unevaluated_items : valid docs g18 (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- unevaluatedItems with $dynamicRef: with unevaluated items (invalid). -/
theorem g18_t1_with_unevaluated_items : valid docs g18 (.arr [(.str "foo"), (.str "bar"), (.str "baz")]) = false := by decide +kernel


-- § unevaluatedItems can't see inside cousins

/-- Schema of the group "unevaluatedItems can't see inside cousins". -/
def g19 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("prefixItems", (.arr [(.bool true)]))]), (.obj [("unevaluatedItems", (.bool false))])]))])

/-- unevaluatedItems can't see inside cousins: always fails (invalid). -/
theorem g19_t0_always_fails : valid docs g19 (.arr [(.num (1) 0)]) = false := by decide +kernel


-- § item is evaluated in an uncle schema to unevaluatedItems

/-- Schema of the group "item is evaluated in an uncle schema to unevaluatedItems". -/
def g20 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [("prefixItems", (.arr [(.obj [("type", (.str "string"))])])), ("unevaluatedItems", (.bool false))]))])), ("anyOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj [("prefixItems", (.arr [(.bool true), (.obj [("type", (.str "string"))])]))]))]))])]))])

/-- item is evaluated in an uncle schema to unevaluatedItems: no extra items (valid). -/
theorem g20_t0_no_extra_items : valid docs g20 (.obj [("foo", (.arr [(.str "test")]))]) = true := by decide +kernel

/-- item is evaluated in an uncle schema to unevaluatedItems: uncle keyword evaluation is not significant (invalid). -/
theorem g20_t1_uncle_keyword_evaluation_is_not_significant : valid docs g20 (.obj [("foo", (.arr [(.str "test"), (.str "test")]))]) = false := by decide +kernel


-- § unevaluatedItems depends on adjacent contains

/-- Schema of the group "unevaluatedItems depends on adjacent contains". -/
def g21 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.bool true)])), ("contains", (.obj [("type", (.str "string"))])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems depends on adjacent contains: second item is evaluated by contains (valid). -/
theorem g21_t0_second_item_is_evaluated_by_contains : valid docs g21 (.arr [(.num (1) 0), (.str "foo")]) = true := by decide +kernel

/-- unevaluatedItems depends on adjacent contains: contains fails, second item is not evaluated (invalid). -/
theorem g21_t1_contains_fails_second_item_is_not_evaluated : valid docs g21 (.arr [(.num (1) 0), (.num (2) 0)]) = false := by decide +kernel

/-- unevaluatedItems depends on adjacent contains: contains passes, second item is not evaluated (invalid). -/
theorem g21_t2_contains_passes_second_item_is_not_evaluated : valid docs g21 (.arr [(.num (1) 0), (.num (2) 0), (.str "foo")]) = false := by decide +kernel


-- § unevaluatedItems depends on multiple nested contains

/-- Schema of the group "unevaluatedItems depends on multiple nested contains". -/
def g22 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("contains", (.obj [("multipleOf", (.num (2) 0))]))]), (.obj [("contains", (.obj [("multipleOf", (.num (3) 0))]))])])), ("unevaluatedItems", (.obj [("multipleOf", (.num (5) 0))]))])

/-- unevaluatedItems depends on multiple nested contains: 5 not evaluated, passes unevaluatedItems (valid). -/
theorem g22_t0_5_not_evaluated_passes_unevaluateditems : valid docs g22 (.arr [(.num (2) 0), (.num (3) 0), (.num (4) 0), (.num (5) 0), (.num (6) 0)]) = true := by decide +kernel

/-- unevaluatedItems depends on multiple nested contains: 7 not evaluated, fails unevaluatedItems (invalid). -/
theorem g22_t1_7_not_evaluated_fails_unevaluateditems : valid docs g22 (.arr [(.num (2) 0), (.num (3) 0), (.num (4) 0), (.num (7) 0), (.num (8) 0)]) = false := by decide +kernel


-- § unevaluatedItems and contains interact to control item dependency relationship

/-- Schema of the group "unevaluatedItems and contains interact to control item dependency relationship". -/
def g23 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("if", (.obj [("contains", (.obj [("const", (.str "a"))]))])), ("then", (.obj [("if", (.obj [("contains", (.obj [("const", (.str "b"))]))])), ("then", (.obj [("if", (.obj [("contains", (.obj [("const", (.str "c"))]))]))]))])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems and contains interact to control item dependency relationship: empty array is valid (valid). -/
theorem g23_t0_empty_array_is_valid : valid docs g23 (.arr []) = true := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: only a's are valid (valid). -/
theorem g23_t1_only_a_s_are_valid : valid docs g23 (.arr [(.str "a"), (.str "a")]) = true := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: a's and b's are valid (valid). -/
theorem g23_t2_a_s_and_b_s_are_valid : valid docs g23 (.arr [(.str "a"), (.str "b"), (.str "a"), (.str "b"), (.str "a")]) = true := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: a's, b's and c's are valid (valid). -/
theorem g23_t3_a_s_b_s_and_c_s_are_valid : valid docs g23 (.arr [(.str "c"), (.str "a"), (.str "c"), (.str "c"), (.str "b"), (.str "a")]) = true := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: only b's are invalid (invalid). -/
theorem g23_t4_only_b_s_are_invalid : valid docs g23 (.arr [(.str "b"), (.str "b")]) = false := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: only c's are invalid (invalid). -/
theorem g23_t5_only_c_s_are_invalid : valid docs g23 (.arr [(.str "c"), (.str "c")]) = false := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: only b's and c's are invalid (invalid). -/
theorem g23_t6_only_b_s_and_c_s_are_invalid : valid docs g23 (.arr [(.str "c"), (.str "b"), (.str "c"), (.str "b"), (.str "c")]) = false := by decide +kernel

/-- unevaluatedItems and contains interact to control item dependency relationship: only a's and c's are invalid (invalid). -/
theorem g23_t7_only_a_s_and_c_s_are_invalid : valid docs g23 (.arr [(.str "c"), (.str "a"), (.str "c"), (.str "a"), (.str "c")]) = false := by decide +kernel


-- § non-array instances are valid

/-- Schema of the group "non-array instances are valid". -/
def g24 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.bool false))])

/-- non-array instances are valid: ignores booleans (valid). -/
theorem g24_t0_ignores_booleans : valid docs g24 (.bool true) = true := by decide +kernel

/-- non-array instances are valid: ignores integers (valid). -/
theorem g24_t1_ignores_integers : valid docs g24 (.num (123) 0) = true := by decide +kernel

/-- non-array instances are valid: ignores floats (valid). -/
theorem g24_t2_ignores_floats : valid docs g24 (.num (10) 1) = true := by decide +kernel

/-- non-array instances are valid: ignores objects (valid). -/
theorem g24_t3_ignores_objects : valid docs g24 (.obj []) = true := by decide +kernel

/-- non-array instances are valid: ignores strings (valid). -/
theorem g24_t4_ignores_strings : valid docs g24 (.str "foo") = true := by decide +kernel

/-- non-array instances are valid: ignores null (valid). -/
theorem g24_t5_ignores_null : valid docs g24 .null = true := by decide +kernel


-- § unevaluatedItems with null instance elements

/-- Schema of the group "unevaluatedItems with null instance elements". -/
def g25 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedItems", (.obj [("type", (.str "null"))]))])

/-- unevaluatedItems with null instance elements: allows null elements (valid). -/
theorem g25_t0_allows_null_elements : valid docs g25 (.arr [.null]) = true := by decide +kernel


-- § unevaluatedItems can see annotations from if without then and else

/-- Schema of the group "unevaluatedItems can see annotations from if without then and else". -/
def g26 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("if", (.obj [("prefixItems", (.arr [(.obj [("const", (.str "a"))])]))])), ("unevaluatedItems", (.bool false))])

/-- unevaluatedItems can see annotations from if without then and else: valid in case if is evaluated (valid). -/
theorem g26_t0_valid_in_case_if_is_evaluated : valid docs g26 (.arr [(.str "a")]) = true := by decide +kernel

/-- unevaluatedItems can see annotations from if without then and else: invalid in case if is evaluated (invalid). -/
theorem g26_t1_invalid_in_case_if_is_evaluated : valid docs g26 (.arr [(.str "b")]) = false := by decide +kernel


end EinsteinOS.Theory.UnevaluatedItemsValidation
