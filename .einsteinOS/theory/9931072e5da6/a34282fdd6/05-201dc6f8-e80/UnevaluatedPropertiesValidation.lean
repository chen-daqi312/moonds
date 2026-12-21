/-!
# MODULE: unevaluated_properties_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedProperties.json, internal/jsonschema/validate.go, internal/jsonschema/annotations.go, internal/jsonschema/util.go, internal/jsonschema/resolve.go, internal/jsonschema/json_pointer.go
Formal model of `unevaluatedProperties`: object members not evaluated by `properties`, `patternProperties`, `additionalProperties` or in-place applicators of the same schema object must match the subschema. Every test sentence of unevaluatedProperties.json is a theorem.

## Source semantics
With no other keyword every member is unevaluated (`g2_t1_with_unevaluated_properties`, `g1_t2_with_invalid_unevaluated_properties`).
`properties`, `patternProperties` and `additionalProperties` mark the members they apply to (`g3_t1_with_unevaluated_properties`, `g4_t1_with_unevaluated_properties`, `g5_t1_with_additional_properties`).
Annotations from passing `allOf`, `anyOf`, `oneOf` and `if`/`then`/`else` subschemas are counted (`g6_t0_with_no_additional_properties`, `g10_t2_when_two_match_and_has_no_unevaluated_properties`, `g11_t0_with_no_unevaluated_properties`, `g13_t0_when_if_is_true_and_has_no_unevaluated_properties`).
A nested `unevaluatedProperties` marks every member as evaluated for the outer one (`g9_t1_with_nested_unevaluated_properties`, `g23_t1_with_nested_unevaluated_properties`).
Annotations under `not` are discarded (`g12_t0_with_unevaluated_properties`).
A passing `if` contributes its annotations even when `then` is absent (`g38_t0_valid_in_case_if_is_evaluated`, `g15_t0_when_if_is_true_and_has_no_unevaluated_properties`).
`dependentSchemas` contributes only when its trigger member is present (`g16_t1_with_unevaluated_properties`, `g39_t2_unevaluatedproperties_sees_bar_when_foo2_is_present`).
Cousin subschemas cannot see one another's annotations, in either order (`g21_t0_always_fails`, `g22_t0_always_fails`).
An uncle schema evaluating the same location does not count (`g29_t1_uncle_keyword_evaluation_is_not_significant`).
Recursion through `$ref` evaluates each level separately (`g32_t4_unevaluated_on_2nd_level_is_invalid`, `g32_t6_unevaluated_on_3rd_level_is_invalid`).
`propertyNames` does not mark members as evaluated (`g37_t1_string_property_is_invalid`).
Instances that are not objects are ignored (`g35_t0_ignores_booleans`, `g35_t3_ignores_arrays`).

## Form template identifiers
J ↦ JsonValue (Go: reflect.Value / any) ; jeq ↦ json_equal (Go: Equal)
ev ↦ Validator::validate (Go: state.validate) ; Ann ↦ Annotations (Go: annotations)
Ann.u ↦ Annotations::merge (Go: annotations.merge) ; asserts ↦ Validator::checkAssertions
valid ↦ ResolvedSchema::validate (Go: Resolved.Validate) ; docs ↦ RemoteLoader (Go: loadRemote)
resolveL ↦ Uri::resolve (Go: url.URL.ResolveReference) ; applyId ↦ Schema::baseUri
collect / registry ↦ ResourceRegistry::build (Go: resolveURIs) ; lookup ↦ ResourceRegistry::resolveRef (Go: resolver.resolveRef)
nav ↦ JsonPointer::dereference (Go: dereferenceJSONPointer) ; ptrTokens / unTilde ↦ JsonPointer::parse (Go: parseJSONPointer / unescapeJSONPointerSegment)
findAnchor ↦ ResourceRegistry::findAnchor (Go: base.anchors) ; push ↦ ValidationStack::push (Go: st.stack)
Ann.props ↦ Annotations::evaluatedProperties (Go: annotations.evaluatedProperties)
-/

namespace EinsteinOS.Theory.UnevaluatedPropertiesValidation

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


-- § unevaluatedProperties true

/-- Schema of the group "unevaluatedProperties true". -/
def g0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("unevaluatedProperties", (.bool true))])

/-- unevaluatedProperties true: with no unevaluated properties (valid). -/
theorem g0_t0_with_no_unevaluated_properties : valid docs g0 (.obj []) = true := by decide +kernel

/-- unevaluatedProperties true: with unevaluated properties (valid). -/
theorem g0_t1_with_unevaluated_properties : valid docs g0 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel


-- § unevaluatedProperties schema

/-- Schema of the group "unevaluatedProperties schema". -/
def g1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("unevaluatedProperties", (.obj [("type", (.str "string")), ("minLength", (.num (3) 0))]))])

/-- unevaluatedProperties schema: with no unevaluated properties (valid). -/
theorem g1_t0_with_no_unevaluated_properties : valid docs g1 (.obj []) = true := by decide +kernel

/-- unevaluatedProperties schema: with valid unevaluated properties (valid). -/
theorem g1_t1_with_valid_unevaluated_properties : valid docs g1 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties schema: with invalid unevaluated properties (invalid). -/
theorem g1_t2_with_invalid_unevaluated_properties : valid docs g1 (.obj [("foo", (.str "fo"))]) = false := by decide +kernel


-- § unevaluatedProperties false

/-- Schema of the group "unevaluatedProperties false". -/
def g2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties false: with no unevaluated properties (valid). -/
theorem g2_t0_with_no_unevaluated_properties : valid docs g2 (.obj []) = true := by decide +kernel

/-- unevaluatedProperties false: with unevaluated properties (invalid). -/
theorem g2_t1_with_unevaluated_properties : valid docs g2 (.obj [("foo", (.str "foo"))]) = false := by decide +kernel


-- § unevaluatedProperties with adjacent properties

/-- Schema of the group "unevaluatedProperties with adjacent properties". -/
def g3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with adjacent properties: with no unevaluated properties (valid). -/
theorem g3_t0_with_no_unevaluated_properties : valid docs g3 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties with adjacent properties: with unevaluated properties (invalid). -/
theorem g3_t1_with_unevaluated_properties : valid docs g3 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § unevaluatedProperties with adjacent patternProperties

/-- Schema of the group "unevaluatedProperties with adjacent patternProperties". -/
def g4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("patternProperties", (.obj [("^foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with adjacent patternProperties: with no unevaluated properties (valid). -/
theorem g4_t0_with_no_unevaluated_properties : valid docs g4 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties with adjacent patternProperties: with unevaluated properties (invalid). -/
theorem g4_t1_with_unevaluated_properties : valid docs g4 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § unevaluatedProperties with adjacent additionalProperties

/-- Schema of the group "unevaluatedProperties with adjacent additionalProperties". -/
def g5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("additionalProperties", (.bool true)), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with adjacent additionalProperties: with no additional properties (valid). -/
theorem g5_t0_with_no_additional_properties : valid docs g5 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties with adjacent additionalProperties: with additional properties (valid). -/
theorem g5_t1_with_additional_properties : valid docs g5 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel


-- § unevaluatedProperties with nested properties

/-- Schema of the group "unevaluatedProperties with nested properties". -/
def g6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with nested properties: with no additional properties (valid). -/
theorem g6_t0_with_no_additional_properties : valid docs g6 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with nested properties: with additional properties (invalid). -/
theorem g6_t1_with_additional_properties : valid docs g6 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties with nested patternProperties

/-- Schema of the group "unevaluatedProperties with nested patternProperties". -/
def g7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.obj [("patternProperties", (.obj [("^bar", (.obj [("type", (.str "string"))]))]))])])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with nested patternProperties: with no additional properties (valid). -/
theorem g7_t0_with_no_additional_properties : valid docs g7 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with nested patternProperties: with additional properties (invalid). -/
theorem g7_t1_with_additional_properties : valid docs g7 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties with nested additionalProperties

/-- Schema of the group "unevaluatedProperties with nested additionalProperties". -/
def g8 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.obj [("additionalProperties", (.bool true))])])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with nested additionalProperties: with no additional properties (valid). -/
theorem g8_t0_with_no_additional_properties : valid docs g8 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties with nested additionalProperties: with additional properties (valid). -/
theorem g8_t1_with_additional_properties : valid docs g8 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel


-- § unevaluatedProperties with nested unevaluatedProperties

/-- Schema of the group "unevaluatedProperties with nested unevaluatedProperties". -/
def g9 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.obj [("unevaluatedProperties", (.bool true))])])), ("unevaluatedProperties", (.obj [("type", (.str "string")), ("maxLength", (.num (2) 0))]))])

/-- unevaluatedProperties with nested unevaluatedProperties: with no nested unevaluated properties (valid). -/
theorem g9_t0_with_no_nested_unevaluated_properties : valid docs g9 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties with nested unevaluatedProperties: with nested unevaluated properties (valid). -/
theorem g9_t1_with_nested_unevaluated_properties : valid docs g9 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel


-- § unevaluatedProperties with anyOf

/-- Schema of the group "unevaluatedProperties with anyOf". -/
def g10 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("anyOf", (.arr [(.obj [("properties", (.obj [("bar", (.obj [("const", (.str "bar"))]))])), ("required", (.arr [(.str "bar")]))]), (.obj [("properties", (.obj [("baz", (.obj [("const", (.str "baz"))]))])), ("required", (.arr [(.str "baz")]))]), (.obj [("properties", (.obj [("quux", (.obj [("const", (.str "quux"))]))])), ("required", (.arr [(.str "quux")]))])])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with anyOf: when one matches and has no unevaluated properties (valid). -/
theorem g10_t0_when_one_matches_and_has_no_unevaluated_properties : valid docs g10 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with anyOf: when one matches and has unevaluated properties (invalid). -/
theorem g10_t1_when_one_matches_and_has_unevaluated_properties : valid docs g10 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "not-baz"))]) = false := by decide +kernel

/-- unevaluatedProperties with anyOf: when two match and has no unevaluated properties (valid). -/
theorem g10_t2_when_two_match_and_has_no_unevaluated_properties : valid docs g10 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = true := by decide +kernel

/-- unevaluatedProperties with anyOf: when two match and has unevaluated properties (invalid). -/
theorem g10_t3_when_two_match_and_has_unevaluated_properties : valid docs g10 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz")), ("quux", (.str "not-quux"))]) = false := by decide +kernel


-- § unevaluatedProperties with oneOf

/-- Schema of the group "unevaluatedProperties with oneOf". -/
def g11 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("oneOf", (.arr [(.obj [("properties", (.obj [("bar", (.obj [("const", (.str "bar"))]))])), ("required", (.arr [(.str "bar")]))]), (.obj [("properties", (.obj [("baz", (.obj [("const", (.str "baz"))]))])), ("required", (.arr [(.str "baz")]))])])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with oneOf: with no unevaluated properties (valid). -/
theorem g11_t0_with_no_unevaluated_properties : valid docs g11 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with oneOf: with unevaluated properties (invalid). -/
theorem g11_t1_with_unevaluated_properties : valid docs g11 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("quux", (.str "quux"))]) = false := by decide +kernel


-- § unevaluatedProperties with not

/-- Schema of the group "unevaluatedProperties with not". -/
def g12 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("not", (.obj [("not", (.obj [("properties", (.obj [("bar", (.obj [("const", (.str "bar"))]))])), ("required", (.arr [(.str "bar")]))]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with not: with unevaluated properties (invalid). -/
theorem g12_t0_with_unevaluated_properties : valid docs g12 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § unevaluatedProperties with if/then/else

/-- Schema of the group "unevaluatedProperties with if/then/else". -/
def g13 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("if", (.obj [("properties", (.obj [("foo", (.obj [("const", (.str "then"))]))])), ("required", (.arr [(.str "foo")]))])), ("then", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "bar")]))])), ("else", (.obj [("properties", (.obj [("baz", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "baz")]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with if/then/else: when if is true and has no unevaluated properties (valid). -/
theorem g13_t0_when_if_is_true_and_has_no_unevaluated_properties : valid docs g13 (.obj [("foo", (.str "then")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with if/then/else: when if is true and has unevaluated properties (invalid). -/
theorem g13_t1_when_if_is_true_and_has_unevaluated_properties : valid docs g13 (.obj [("foo", (.str "then")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel

/-- unevaluatedProperties with if/then/else: when if is false and has no unevaluated properties (valid). -/
theorem g13_t2_when_if_is_false_and_has_no_unevaluated_properties : valid docs g13 (.obj [("baz", (.str "baz"))]) = true := by decide +kernel

/-- unevaluatedProperties with if/then/else: when if is false and has unevaluated properties (invalid). -/
theorem g13_t3_when_if_is_false_and_has_unevaluated_properties : valid docs g13 (.obj [("foo", (.str "else")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties with if/then/else, then not defined

/-- Schema of the group "unevaluatedProperties with if/then/else, then not defined". -/
def g14 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("if", (.obj [("properties", (.obj [("foo", (.obj [("const", (.str "then"))]))])), ("required", (.arr [(.str "foo")]))])), ("else", (.obj [("properties", (.obj [("baz", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "baz")]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with if/then/else, then not defined: when if is true and has no unevaluated properties (invalid). -/
theorem g14_t0_when_if_is_true_and_has_no_unevaluated_properties : valid docs g14 (.obj [("foo", (.str "then")), ("bar", (.str "bar"))]) = false := by decide +kernel

/-- unevaluatedProperties with if/then/else, then not defined: when if is true and has unevaluated properties (invalid). -/
theorem g14_t1_when_if_is_true_and_has_unevaluated_properties : valid docs g14 (.obj [("foo", (.str "then")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel

/-- unevaluatedProperties with if/then/else, then not defined: when if is false and has no unevaluated properties (valid). -/
theorem g14_t2_when_if_is_false_and_has_no_unevaluated_properties : valid docs g14 (.obj [("baz", (.str "baz"))]) = true := by decide +kernel

/-- unevaluatedProperties with if/then/else, then not defined: when if is false and has unevaluated properties (invalid). -/
theorem g14_t3_when_if_is_false_and_has_unevaluated_properties : valid docs g14 (.obj [("foo", (.str "else")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties with if/then/else, else not defined

/-- Schema of the group "unevaluatedProperties with if/then/else, else not defined". -/
def g15 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("if", (.obj [("properties", (.obj [("foo", (.obj [("const", (.str "then"))]))])), ("required", (.arr [(.str "foo")]))])), ("then", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))])), ("required", (.arr [(.str "bar")]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with if/then/else, else not defined: when if is true and has no unevaluated properties (valid). -/
theorem g15_t0_when_if_is_true_and_has_no_unevaluated_properties : valid docs g15 (.obj [("foo", (.str "then")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with if/then/else, else not defined: when if is true and has unevaluated properties (invalid). -/
theorem g15_t1_when_if_is_true_and_has_unevaluated_properties : valid docs g15 (.obj [("foo", (.str "then")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel

/-- unevaluatedProperties with if/then/else, else not defined: when if is false and has no unevaluated properties (invalid). -/
theorem g15_t2_when_if_is_false_and_has_no_unevaluated_properties : valid docs g15 (.obj [("baz", (.str "baz"))]) = false := by decide +kernel

/-- unevaluatedProperties with if/then/else, else not defined: when if is false and has unevaluated properties (invalid). -/
theorem g15_t3_when_if_is_false_and_has_unevaluated_properties : valid docs g15 (.obj [("foo", (.str "else")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties with dependentSchemas

/-- Schema of the group "unevaluatedProperties with dependentSchemas". -/
def g16 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("dependentSchemas", (.obj [("foo", (.obj [("properties", (.obj [("bar", (.obj [("const", (.str "bar"))]))])), ("required", (.arr [(.str "bar")]))]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with dependentSchemas: with no unevaluated properties (valid). -/
theorem g16_t0_with_no_unevaluated_properties : valid docs g16 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with dependentSchemas: with unevaluated properties (invalid). -/
theorem g16_t1_with_unevaluated_properties : valid docs g16 (.obj [("bar", (.str "bar"))]) = false := by decide +kernel


-- § unevaluatedProperties with boolean schemas

/-- Schema of the group "unevaluatedProperties with boolean schemas". -/
def g17 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.bool true)])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties with boolean schemas: with no unevaluated properties (valid). -/
theorem g17_t0_with_no_unevaluated_properties : valid docs g17 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- unevaluatedProperties with boolean schemas: with unevaluated properties (invalid). -/
theorem g17_t1_with_unevaluated_properties : valid docs g17 (.obj [("bar", (.str "bar"))]) = false := by decide +kernel


-- § unevaluatedProperties with $ref

/-- Schema of the group "unevaluatedProperties with $ref". -/
def g18 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("$ref", (.str "#/$defs/bar")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool false)), ("$defs", (.obj [("bar", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))]))]))])

/-- unevaluatedProperties with $ref: with no unevaluated properties (valid). -/
theorem g18_t0_with_no_unevaluated_properties : valid docs g18 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with $ref: with unevaluated properties (invalid). -/
theorem g18_t1_with_unevaluated_properties : valid docs g18 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties before $ref

/-- Schema of the group "unevaluatedProperties before $ref". -/
def g19 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("unevaluatedProperties", (.bool false)), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("$ref", (.str "#/$defs/bar")), ("$defs", (.obj [("bar", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))]))]))])

/-- unevaluatedProperties before $ref: with no unevaluated properties (valid). -/
theorem g19_t0_with_no_unevaluated_properties : valid docs g19 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties before $ref: with unevaluated properties (invalid). -/
theorem g19_t1_with_unevaluated_properties : valid docs g19 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties with $dynamicRef

/-- Schema of the group "unevaluatedProperties with $dynamicRef". -/
def g20 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://example.com/unevaluated-properties-with-dynamic-ref/derived")), ("$ref", (.str "./baseSchema")), ("$defs", (.obj [("derived", (.obj [("$dynamicAnchor", (.str "addons")), ("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])), ("baseSchema", (.obj [("$id", (.str "./baseSchema")), ("$comment", (.str "unevaluatedProperties comes first so it's more likely to catch bugs with implementations that are sensitive to keyword ordering")), ("unevaluatedProperties", (.bool false)), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("$dynamicRef", (.str "#addons")), ("$defs", (.obj [("defaultAddons", (.obj [("$comment", (.str "Needed to satisfy the bookending requirement")), ("$dynamicAnchor", (.str "addons"))]))]))]))]))])

/-- unevaluatedProperties with $dynamicRef: with no unevaluated properties (valid). -/
theorem g20_t0_with_no_unevaluated_properties : valid docs g20 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel

/-- unevaluatedProperties with $dynamicRef: with unevaluated properties (invalid). -/
theorem g20_t1_with_unevaluated_properties : valid docs g20 (.obj [("foo", (.str "foo")), ("bar", (.str "bar")), ("baz", (.str "baz"))]) = false := by decide +kernel


-- § unevaluatedProperties can't see inside cousins

/-- Schema of the group "unevaluatedProperties can't see inside cousins". -/
def g21 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.bool true))]))]), (.obj [("unevaluatedProperties", (.bool false))])]))])

/-- unevaluatedProperties can't see inside cousins: always fails (invalid). -/
theorem g21_t0_always_fails : valid docs g21 (.obj [("foo", (.num (1) 0))]) = false := by decide +kernel


-- § unevaluatedProperties can't see inside cousins (reverse order)

/-- Schema of the group "unevaluatedProperties can't see inside cousins (reverse order)". -/
def g22 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("allOf", (.arr [(.obj [("unevaluatedProperties", (.bool false))]), (.obj [("properties", (.obj [("foo", (.bool true))]))])]))])

/-- unevaluatedProperties can't see inside cousins (reverse order): always fails (invalid). -/
theorem g22_t0_always_fails : valid docs g22 (.obj [("foo", (.num (1) 0))]) = false := by decide +kernel


-- § nested unevaluatedProperties, outer false, inner true, properties outside

/-- Schema of the group "nested unevaluatedProperties, outer false, inner true, properties outside". -/
def g23 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.obj [("unevaluatedProperties", (.bool true))])])), ("unevaluatedProperties", (.bool false))])

/-- nested unevaluatedProperties, outer false, inner true, properties outside: with no nested unevaluated properties (valid). -/
theorem g23_t0_with_no_nested_unevaluated_properties : valid docs g23 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- nested unevaluatedProperties, outer false, inner true, properties outside: with nested unevaluated properties (valid). -/
theorem g23_t1_with_nested_unevaluated_properties : valid docs g23 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel


-- § nested unevaluatedProperties, outer false, inner true, properties inside

/-- Schema of the group "nested unevaluatedProperties, outer false, inner true, properties inside". -/
def g24 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool true))])])), ("unevaluatedProperties", (.bool false))])

/-- nested unevaluatedProperties, outer false, inner true, properties inside: with no nested unevaluated properties (valid). -/
theorem g24_t0_with_no_nested_unevaluated_properties : valid docs g24 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- nested unevaluatedProperties, outer false, inner true, properties inside: with nested unevaluated properties (valid). -/
theorem g24_t1_with_nested_unevaluated_properties : valid docs g24 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = true := by decide +kernel


-- § nested unevaluatedProperties, outer true, inner false, properties outside

/-- Schema of the group "nested unevaluatedProperties, outer true, inner false, properties outside". -/
def g25 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("allOf", (.arr [(.obj [("unevaluatedProperties", (.bool false))])])), ("unevaluatedProperties", (.bool true))])

/-- nested unevaluatedProperties, outer true, inner false, properties outside: with no nested unevaluated properties (invalid). -/
theorem g25_t0_with_no_nested_unevaluated_properties : valid docs g25 (.obj [("foo", (.str "foo"))]) = false := by decide +kernel

/-- nested unevaluatedProperties, outer true, inner false, properties outside: with nested unevaluated properties (invalid). -/
theorem g25_t1_with_nested_unevaluated_properties : valid docs g25 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § nested unevaluatedProperties, outer true, inner false, properties inside

/-- Schema of the group "nested unevaluatedProperties, outer true, inner false, properties inside". -/
def g26 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool false))])])), ("unevaluatedProperties", (.bool true))])

/-- nested unevaluatedProperties, outer true, inner false, properties inside: with no nested unevaluated properties (valid). -/
theorem g26_t0_with_no_nested_unevaluated_properties : valid docs g26 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- nested unevaluatedProperties, outer true, inner false, properties inside: with nested unevaluated properties (invalid). -/
theorem g26_t1_with_nested_unevaluated_properties : valid docs g26 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § cousin unevaluatedProperties, true and false, true with properties

/-- Schema of the group "cousin unevaluatedProperties, true and false, true with properties". -/
def g27 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool true))]), (.obj [("unevaluatedProperties", (.bool false))])]))])

/-- cousin unevaluatedProperties, true and false, true with properties: with no nested unevaluated properties (invalid). -/
theorem g27_t0_with_no_nested_unevaluated_properties : valid docs g27 (.obj [("foo", (.str "foo"))]) = false := by decide +kernel

/-- cousin unevaluatedProperties, true and false, true with properties: with nested unevaluated properties (invalid). -/
theorem g27_t1_with_nested_unevaluated_properties : valid docs g27 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § cousin unevaluatedProperties, true and false, false with properties

/-- Schema of the group "cousin unevaluatedProperties, true and false, false with properties". -/
def g28 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("allOf", (.arr [(.obj [("unevaluatedProperties", (.bool true))]), (.obj [("properties", (.obj [("foo", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool false))])]))])

/-- cousin unevaluatedProperties, true and false, false with properties: with no nested unevaluated properties (valid). -/
theorem g28_t0_with_no_nested_unevaluated_properties : valid docs g28 (.obj [("foo", (.str "foo"))]) = true := by decide +kernel

/-- cousin unevaluatedProperties, true and false, false with properties: with nested unevaluated properties (invalid). -/
theorem g28_t1_with_nested_unevaluated_properties : valid docs g28 (.obj [("foo", (.str "foo")), ("bar", (.str "bar"))]) = false := by decide +kernel


-- § property is evaluated in an uncle schema to unevaluatedProperties

/-- Schema of the group "property is evaluated in an uncle schema to unevaluatedProperties". -/
def g29 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("type", (.str "object")), ("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))])), ("unevaluatedProperties", (.bool false))]))])), ("anyOf", (.arr [(.obj [("properties", (.obj [("foo", (.obj [("properties", (.obj [("faz", (.obj [("type", (.str "string"))]))]))]))]))])]))])

/-- property is evaluated in an uncle schema to unevaluatedProperties: no extra properties (valid). -/
theorem g29_t0_no_extra_properties : valid docs g29 (.obj [("foo", (.obj [("bar", (.str "test"))]))]) = true := by decide +kernel

/-- property is evaluated in an uncle schema to unevaluatedProperties: uncle keyword evaluation is not significant (invalid). -/
theorem g29_t1_uncle_keyword_evaluation_is_not_significant : valid docs g29 (.obj [("foo", (.obj [("bar", (.str "test")), ("faz", (.str "test"))]))]) = false := by decide +kernel


-- § in-place applicator siblings, allOf has unevaluated

/-- Schema of the group "in-place applicator siblings, allOf has unevaluated". -/
def g30 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.bool true))])), ("unevaluatedProperties", (.bool false))])])), ("anyOf", (.arr [(.obj [("properties", (.obj [("bar", (.bool true))]))])]))])

/-- in-place applicator siblings, allOf has unevaluated: base case: both properties present (invalid). -/
theorem g30_t0_base_case_both_properties_present : valid docs g30 (.obj [("foo", (.num (1) 0)), ("bar", (.num (1) 0))]) = false := by decide +kernel

/-- in-place applicator siblings, allOf has unevaluated: in place applicator siblings, bar is missing (valid). -/
theorem g30_t1_in_place_applicator_siblings_bar_is_missing : valid docs g30 (.obj [("foo", (.num (1) 0))]) = true := by decide +kernel

/-- in-place applicator siblings, allOf has unevaluated: in place applicator siblings, foo is missing (invalid). -/
theorem g30_t2_in_place_applicator_siblings_foo_is_missing : valid docs g30 (.obj [("bar", (.num (1) 0))]) = false := by decide +kernel


-- § in-place applicator siblings, anyOf has unevaluated

/-- Schema of the group "in-place applicator siblings, anyOf has unevaluated". -/
def g31 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("allOf", (.arr [(.obj [("properties", (.obj [("foo", (.bool true))]))])])), ("anyOf", (.arr [(.obj [("properties", (.obj [("bar", (.bool true))])), ("unevaluatedProperties", (.bool false))])]))])

/-- in-place applicator siblings, anyOf has unevaluated: base case: both properties present (invalid). -/
theorem g31_t0_base_case_both_properties_present : valid docs g31 (.obj [("foo", (.num (1) 0)), ("bar", (.num (1) 0))]) = false := by decide +kernel

/-- in-place applicator siblings, anyOf has unevaluated: in place applicator siblings, bar is missing (invalid). -/
theorem g31_t1_in_place_applicator_siblings_bar_is_missing : valid docs g31 (.obj [("foo", (.num (1) 0))]) = false := by decide +kernel

/-- in-place applicator siblings, anyOf has unevaluated: in place applicator siblings, foo is missing (valid). -/
theorem g31_t2_in_place_applicator_siblings_foo_is_missing : valid docs g31 (.obj [("bar", (.num (1) 0))]) = true := by decide +kernel


-- § unevaluatedProperties + single cyclic ref

/-- Schema of the group "unevaluatedProperties + single cyclic ref". -/
def g32 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("x", (.obj [("$ref", (.str "#"))]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties + single cyclic ref: Empty is valid (valid). -/
theorem g32_t0_empty_is_valid : valid docs g32 (.obj []) = true := by decide +kernel

/-- unevaluatedProperties + single cyclic ref: Single is valid (valid). -/
theorem g32_t1_single_is_valid : valid docs g32 (.obj [("x", (.obj []))]) = true := by decide +kernel

/-- unevaluatedProperties + single cyclic ref: Unevaluated on 1st level is invalid (invalid). -/
theorem g32_t2_unevaluated_on_1st_level_is_invalid : valid docs g32 (.obj [("x", (.obj [])), ("y", (.obj []))]) = false := by decide +kernel

/-- unevaluatedProperties + single cyclic ref: Nested is valid (valid). -/
theorem g32_t3_nested_is_valid : valid docs g32 (.obj [("x", (.obj [("x", (.obj []))]))]) = true := by decide +kernel

/-- unevaluatedProperties + single cyclic ref: Unevaluated on 2nd level is invalid (invalid). -/
theorem g32_t4_unevaluated_on_2nd_level_is_invalid : valid docs g32 (.obj [("x", (.obj [("x", (.obj [])), ("y", (.obj []))]))]) = false := by decide +kernel

/-- unevaluatedProperties + single cyclic ref: Deep nested is valid (valid). -/
theorem g32_t5_deep_nested_is_valid : valid docs g32 (.obj [("x", (.obj [("x", (.obj [("x", (.obj []))]))]))]) = true := by decide +kernel

/-- unevaluatedProperties + single cyclic ref: Unevaluated on 3rd level is invalid (invalid). -/
theorem g32_t6_unevaluated_on_3rd_level_is_invalid : valid docs g32 (.obj [("x", (.obj [("x", (.obj [("x", (.obj [])), ("y", (.obj []))]))]))]) = false := by decide +kernel


-- § unevaluatedProperties + ref inside allOf / oneOf

/-- Schema of the group "unevaluatedProperties + ref inside allOf / oneOf". -/
def g33 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("one", (.obj [("properties", (.obj [("a", (.bool true))]))])), ("two", (.obj [("required", (.arr [(.str "x")])), ("properties", (.obj [("x", (.bool true))]))]))])), ("allOf", (.arr [(.obj [("$ref", (.str "#/$defs/one"))]), (.obj [("properties", (.obj [("b", (.bool true))]))]), (.obj [("oneOf", (.arr [(.obj [("$ref", (.str "#/$defs/two"))]), (.obj [("required", (.arr [(.str "y")])), ("properties", (.obj [("y", (.bool true))]))])]))])])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties + ref inside allOf / oneOf: Empty is invalid (no x or y) (invalid). -/
theorem g33_t0_empty_is_invalid_no_x_or_y : valid docs g33 (.obj []) = false := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: a and b are invalid (no x or y) (invalid). -/
theorem g33_t1_a_and_b_are_invalid_no_x_or_y : valid docs g33 (.obj [("a", (.num (1) 0)), ("b", (.num (1) 0))]) = false := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: x and y are invalid (invalid). -/
theorem g33_t2_x_and_y_are_invalid : valid docs g33 (.obj [("x", (.num (1) 0)), ("y", (.num (1) 0))]) = false := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: a and x are valid (valid). -/
theorem g33_t3_a_and_x_are_valid : valid docs g33 (.obj [("a", (.num (1) 0)), ("x", (.num (1) 0))]) = true := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: a and y are valid (valid). -/
theorem g33_t4_a_and_y_are_valid : valid docs g33 (.obj [("a", (.num (1) 0)), ("y", (.num (1) 0))]) = true := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: a and b and x are valid (valid). -/
theorem g33_t5_a_and_b_and_x_are_valid : valid docs g33 (.obj [("a", (.num (1) 0)), ("b", (.num (1) 0)), ("x", (.num (1) 0))]) = true := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: a and b and y are valid (valid). -/
theorem g33_t6_a_and_b_and_y_are_valid : valid docs g33 (.obj [("a", (.num (1) 0)), ("b", (.num (1) 0)), ("y", (.num (1) 0))]) = true := by decide +kernel

/-- unevaluatedProperties + ref inside allOf / oneOf: a and b and x and y are invalid (invalid). -/
theorem g33_t7_a_and_b_and_x_and_y_are_invalid : valid docs g33 (.obj [("a", (.num (1) 0)), ("b", (.num (1) 0)), ("x", (.num (1) 0)), ("y", (.num (1) 0))]) = false := by decide +kernel


-- § dynamic evalation inside nested refs

/-- Schema of the group "dynamic evalation inside nested refs". -/
def g34 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("one", (.obj [("oneOf", (.arr [(.obj [("$ref", (.str "#/$defs/two"))]), (.obj [("required", (.arr [(.str "b")])), ("properties", (.obj [("b", (.bool true))]))]), (.obj [("required", (.arr [(.str "xx")])), ("patternProperties", (.obj [("x", (.bool true))]))]), (.obj [("required", (.arr [(.str "all")])), ("unevaluatedProperties", (.bool true))])]))])), ("two", (.obj [("oneOf", (.arr [(.obj [("required", (.arr [(.str "c")])), ("properties", (.obj [("c", (.bool true))]))]), (.obj [("required", (.arr [(.str "d")])), ("properties", (.obj [("d", (.bool true))]))])]))]))])), ("oneOf", (.arr [(.obj [("$ref", (.str "#/$defs/one"))]), (.obj [("required", (.arr [(.str "a")])), ("properties", (.obj [("a", (.bool true))]))])])), ("unevaluatedProperties", (.bool false))])

/-- dynamic evalation inside nested refs: Empty is invalid (invalid). -/
theorem g34_t0_empty_is_invalid : valid docs g34 (.obj []) = false := by decide +kernel

/-- dynamic evalation inside nested refs: a is valid (valid). -/
theorem g34_t1_a_is_valid : valid docs g34 (.obj [("a", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: b is valid (valid). -/
theorem g34_t2_b_is_valid : valid docs g34 (.obj [("b", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: c is valid (valid). -/
theorem g34_t3_c_is_valid : valid docs g34 (.obj [("c", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: d is valid (valid). -/
theorem g34_t4_d_is_valid : valid docs g34 (.obj [("d", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: a + b is invalid (invalid). -/
theorem g34_t5_a_b_is_invalid : valid docs g34 (.obj [("a", (.num (1) 0)), ("b", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: a + c is invalid (invalid). -/
theorem g34_t6_a_c_is_invalid : valid docs g34 (.obj [("a", (.num (1) 0)), ("c", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: a + d is invalid (invalid). -/
theorem g34_t7_a_d_is_invalid : valid docs g34 (.obj [("a", (.num (1) 0)), ("d", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: b + c is invalid (invalid). -/
theorem g34_t8_b_c_is_invalid : valid docs g34 (.obj [("b", (.num (1) 0)), ("c", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: b + d is invalid (invalid). -/
theorem g34_t9_b_d_is_invalid : valid docs g34 (.obj [("b", (.num (1) 0)), ("d", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: c + d is invalid (invalid). -/
theorem g34_t10_c_d_is_invalid : valid docs g34 (.obj [("c", (.num (1) 0)), ("d", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: xx is valid (valid). -/
theorem g34_t11_xx_is_valid : valid docs g34 (.obj [("xx", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: xx + foox is valid (valid). -/
theorem g34_t12_xx_foox_is_valid : valid docs g34 (.obj [("xx", (.num (1) 0)), ("foox", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: xx + foo is invalid (invalid). -/
theorem g34_t13_xx_foo_is_invalid : valid docs g34 (.obj [("xx", (.num (1) 0)), ("foo", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: xx + a is invalid (invalid). -/
theorem g34_t14_xx_a_is_invalid : valid docs g34 (.obj [("xx", (.num (1) 0)), ("a", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: xx + b is invalid (invalid). -/
theorem g34_t15_xx_b_is_invalid : valid docs g34 (.obj [("xx", (.num (1) 0)), ("b", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: xx + c is invalid (invalid). -/
theorem g34_t16_xx_c_is_invalid : valid docs g34 (.obj [("xx", (.num (1) 0)), ("c", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: xx + d is invalid (invalid). -/
theorem g34_t17_xx_d_is_invalid : valid docs g34 (.obj [("xx", (.num (1) 0)), ("d", (.num (1) 0))]) = false := by decide +kernel

/-- dynamic evalation inside nested refs: all is valid (valid). -/
theorem g34_t18_all_is_valid : valid docs g34 (.obj [("all", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: all + foo is valid (valid). -/
theorem g34_t19_all_foo_is_valid : valid docs g34 (.obj [("all", (.num (1) 0)), ("foo", (.num (1) 0))]) = true := by decide +kernel

/-- dynamic evalation inside nested refs: all + a is invalid (invalid). -/
theorem g34_t20_all_a_is_invalid : valid docs g34 (.obj [("all", (.num (1) 0)), ("a", (.num (1) 0))]) = false := by decide +kernel


-- § non-object instances are valid

/-- Schema of the group "non-object instances are valid". -/
def g35 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedProperties", (.bool false))])

/-- non-object instances are valid: ignores booleans (valid). -/
theorem g35_t0_ignores_booleans : valid docs g35 (.bool true) = true := by decide +kernel

/-- non-object instances are valid: ignores integers (valid). -/
theorem g35_t1_ignores_integers : valid docs g35 (.num (123) 0) = true := by decide +kernel

/-- non-object instances are valid: ignores floats (valid). -/
theorem g35_t2_ignores_floats : valid docs g35 (.num (10) 1) = true := by decide +kernel

/-- non-object instances are valid: ignores arrays (valid). -/
theorem g35_t3_ignores_arrays : valid docs g35 (.arr []) = true := by decide +kernel

/-- non-object instances are valid: ignores strings (valid). -/
theorem g35_t4_ignores_strings : valid docs g35 (.str "foo") = true := by decide +kernel

/-- non-object instances are valid: ignores null (valid). -/
theorem g35_t5_ignores_null : valid docs g35 .null = true := by decide +kernel


-- § unevaluatedProperties with null valued instance properties

/-- Schema of the group "unevaluatedProperties with null valued instance properties". -/
def g36 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("unevaluatedProperties", (.obj [("type", (.str "null"))]))])

/-- unevaluatedProperties with null valued instance properties: allows null valued properties (valid). -/
theorem g36_t0_allows_null_valued_properties : valid docs g36 (.obj [("foo", .null)]) = true := by decide +kernel


-- § unevaluatedProperties not affected by propertyNames

/-- Schema of the group "unevaluatedProperties not affected by propertyNames". -/
def g37 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("propertyNames", (.obj [("maxLength", (.num (1) 0))])), ("unevaluatedProperties", (.obj [("type", (.str "number"))]))])

/-- unevaluatedProperties not affected by propertyNames: allows only number properties (valid). -/
theorem g37_t0_allows_only_number_properties : valid docs g37 (.obj [("a", (.num (1) 0))]) = true := by decide +kernel

/-- unevaluatedProperties not affected by propertyNames: string property is invalid (invalid). -/
theorem g37_t1_string_property_is_invalid : valid docs g37 (.obj [("a", (.str "b"))]) = false := by decide +kernel


-- § unevaluatedProperties can see annotations from if without then and else

/-- Schema of the group "unevaluatedProperties can see annotations from if without then and else". -/
def g38 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("if", (.obj [("patternProperties", (.obj [("foo", (.obj [("type", (.str "string"))]))]))])), ("unevaluatedProperties", (.bool false))])

/-- unevaluatedProperties can see annotations from if without then and else: valid in case if is evaluated (valid). -/
theorem g38_t0_valid_in_case_if_is_evaluated : valid docs g38 (.obj [("foo", (.str "a"))]) = true := by decide +kernel

/-- unevaluatedProperties can see annotations from if without then and else: invalid in case if is evaluated (invalid). -/
theorem g38_t1_invalid_in_case_if_is_evaluated : valid docs g38 (.obj [("bar", (.str "a"))]) = false := by decide +kernel


-- § dependentSchemas with unevaluatedProperties

/-- Schema of the group "dependentSchemas with unevaluatedProperties". -/
def g39 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo2", (.obj []))])), ("dependentSchemas", (.obj [("foo", (.obj [])), ("foo2", (.obj [("properties", (.obj [("bar", (.obj []))]))]))])), ("unevaluatedProperties", (.bool false))])

/-- dependentSchemas with unevaluatedProperties: unevaluatedProperties doesn't consider dependentSchemas (invalid). -/
theorem g39_t0_unevaluatedproperties_doesn_t_consider_dependentschemas : valid docs g39 (.obj [("foo", (.str ""))]) = false := by decide +kernel

/-- dependentSchemas with unevaluatedProperties: unevaluatedProperties doesn't see bar when foo2 is absent (invalid). -/
theorem g39_t1_unevaluatedproperties_doesn_t_see_bar_when_foo2_is_absent : valid docs g39 (.obj [("bar", (.str ""))]) = false := by decide +kernel

/-- dependentSchemas with unevaluatedProperties: unevaluatedProperties sees bar when foo2 is present (valid). -/
theorem g39_t2_unevaluatedproperties_sees_bar_when_foo2_is_present : valid docs g39 (.obj [("foo2", (.str "")), ("bar", (.str ""))]) = true := by decide +kernel


end EinsteinOS.Theory.UnevaluatedPropertiesValidation
