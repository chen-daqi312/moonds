/-!
# MODULE: remote_ref_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/refRemote.json, internal/jsonschema/validate.go, internal/jsonschema/annotations.go, internal/jsonschema/util.go, internal/jsonschema/resolve.go, internal/jsonschema/json_pointer.go, internal/jsonschema/testdata/remotes/draft2020-12/integer.json, internal/jsonschema/testdata/remotes/draft2020-12/subSchemas.json, internal/jsonschema/testdata/remotes/draft2020-12/locationIndependentIdentifier.json, internal/jsonschema/testdata/remotes/draft2020-12/baseUriChange/folderInteger.json, internal/jsonschema/testdata/remotes/draft2020-12/baseUriChangeFolder/folderInteger.json, internal/jsonschema/testdata/remotes/draft2020-12/baseUriChangeFolderInSubschema/folderInteger.json, internal/jsonschema/testdata/remotes/draft2020-12/name-defs.json, internal/jsonschema/testdata/remotes/draft2020-12/ref-and-defs.json, internal/jsonschema/testdata/remotes/draft2020-12/nested/foo-ref-string.json, internal/jsonschema/testdata/remotes/draft2020-12/nested/string.json, internal/jsonschema/testdata/remotes/draft2020-12/detached-ref.json, internal/jsonschema/testdata/remotes/different-id-ref-string.json, internal/jsonschema/testdata/remotes/urn-ref-string.json, internal/jsonschema/testdata/remotes/nested-absolute-ref-to-string.json
Formal model of `$ref` to documents supplied by the loader: retrieval URIs, folder base changes, fragments and anchors inside remote documents, and remote documents whose `$id` differs from where they were retrieved. Every test sentence of refRemote.json is a theorem.

## Source semantics
A remote document is fetched by its retrieval URI and applied in full (`g0_t1_remote_ref_invalid`).
Pointer and anchor fragments are resolved inside the remote document (`g1_t1_remote_fragment_invalid`, `g2_t1_remote_anchor_invalid`).
A `$ref` inside a remote document resolves against that document's base (`g3_t1_ref_within_ref_invalid`).
A relative `$id` ending in `/` changes the folder for later relative references (`g4_t1_base_uri_change_ref_invalid`, `resolve_folder_id`, `resolve_in_folder`).
A folder `$id` in `$defs` is reachable with a pointer fragment (`g6_t1_string_is_invalid`, `resolve_folder_fragment`).
`#` inside a remote document refers to that document's root (`g7_t2_object_is_invalid`).
Remote documents without `$id` resolve their references against the retrieval URI (`g10_t0_number_is_invalid`, `resolve_retrieval_uri`).
A remote document whose `$id` differs from its retrieval URI is found under both (`g11_t0_number_is_invalid`, `g12_t0_number_is_invalid`, `registry_both_uris`).
Absolute `$id`s nested inside a remote document are registered (`g13_t0_number_is_invalid`).
A `$ref` chain inside a remote finds a detached `$anchor` (`g14_t1_non_number_is_invalid`).

## Form template identifiers
J ↦ JsonValue (Go: reflect.Value / any) ; jeq ↦ json_equal (Go: Equal)
ev ↦ Validator::validate (Go: state.validate) ; Ann ↦ Annotations (Go: annotations)
Ann.u ↦ Annotations::merge (Go: annotations.merge) ; asserts ↦ Validator::checkAssertions
valid ↦ ResolvedSchema::validate (Go: Resolved.Validate) ; docs ↦ RemoteLoader (Go: loadRemote)
resolveL ↦ Uri::resolve (Go: url.URL.ResolveReference) ; applyId ↦ Schema::baseUri
collect / registry ↦ ResourceRegistry::build (Go: resolveURIs) ; lookup ↦ ResourceRegistry::resolveRef (Go: resolver.resolveRef)
nav ↦ JsonPointer::dereference (Go: dereferenceJSONPointer) ; ptrTokens / unTilde ↦ JsonPointer::parse (Go: parseJSONPointer / unescapeJSONPointerSegment)
findAnchor ↦ ResourceRegistry::findAnchor (Go: base.anchors) ; push ↦ ValidationStack::push (Go: st.stack)
-/

namespace EinsteinOS.Theory.RemoteRefResolution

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

/-- `http://localhost:1234/draft2020-12/integer.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/integer.json`. -/
def remote0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "integer"))])

/-- `http://localhost:1234/draft2020-12/subSchemas.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/subSchemas.json`. -/
def remote1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("integer", (.obj [("type", (.str "integer"))])), ("refToInteger", (.obj [("$ref", (.str "#/$defs/integer"))]))]))])

/-- `http://localhost:1234/draft2020-12/locationIndependentIdentifier.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/locationIndependentIdentifier.json`. -/
def remote2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("refToInteger", (.obj [("$ref", (.str "#foo"))])), ("A", (.obj [("$anchor", (.str "foo")), ("type", (.str "integer"))]))]))])

/-- `http://localhost:1234/draft2020-12/baseUriChange/folderInteger.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/baseUriChange/folderInteger.json`. -/
def remote3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "integer"))])

/-- `http://localhost:1234/draft2020-12/baseUriChangeFolder/folderInteger.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/baseUriChangeFolder/folderInteger.json`. -/
def remote4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "integer"))])

/-- `http://localhost:1234/draft2020-12/baseUriChangeFolderInSubschema/folderInteger.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/baseUriChangeFolderInSubschema/folderInteger.json`. -/
def remote5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "integer"))])

/-- `http://localhost:1234/draft2020-12/name-defs.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/name-defs.json`. -/
def remote6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("orNull", (.obj [("anyOf", (.arr [(.obj [("type", (.str "null"))]), (.obj [("$ref", (.str "#"))])]))]))])), ("type", (.str "string"))])

/-- `http://localhost:1234/draft2020-12/ref-and-defs.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/ref-and-defs.json`. -/
def remote7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/ref-and-defs.json")), ("$defs", (.obj [("inner", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))]))])), ("$ref", (.str "#/$defs/inner"))])

/-- `http://localhost:1234/draft2020-12/nested/foo-ref-string.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/nested/foo-ref-string.json`. -/
def remote8 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "string.json"))]))]))])

/-- `http://localhost:1234/draft2020-12/nested/string.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/nested/string.json`. -/
def remote9 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "string"))])

/-- `http://localhost:1234/draft2020-12/detached-ref.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/draft2020-12/detached-ref.json`. -/
def remote10 : J := (.obj [("$id", (.str "http://localhost:1234/draft2020-12/detached-ref.json")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("foo", (.obj [("$ref", (.str "#detached"))])), ("detached", (.obj [("$anchor", (.str "detached")), ("type", (.str "integer"))]))]))])

/-- `http://localhost:1234/different-id-ref-string.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/different-id-ref-string.json`. -/
def remote11 : J := (.obj [("$id", (.str "http://localhost:1234/real-id-ref-string.json")), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))])), ("$ref", (.str "#/$defs/bar"))])

/-- `http://localhost:1234/urn-ref-string.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/urn-ref-string.json`. -/
def remote12 : J := (.obj [("$id", (.str "urn:uuid:feebdaed-ffff-0000-ffff-0000deadbeef")), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))])), ("$ref", (.str "#/$defs/bar"))])

/-- `http://localhost:1234/nested-absolute-ref-to-string.json`, loaded by `loadRemote` from `internal/jsonschema/testdata/remotes/nested-absolute-ref-to-string.json`. -/
def remote13 : J := (.obj [("$defs", (.obj [("bar", (.obj [("$id", (.str "http://localhost:1234/the-nested-id.json")), ("type", (.str "string"))]))])), ("$ref", (.str "http://localhost:1234/the-nested-id.json"))])

/-- The documents `loadRemote` can supply to this module's tests. -/
def docs : List (String × J) := [("http://localhost:1234/draft2020-12/integer.json", remote0), ("http://localhost:1234/draft2020-12/subSchemas.json", remote1), ("http://localhost:1234/draft2020-12/locationIndependentIdentifier.json", remote2), ("http://localhost:1234/draft2020-12/baseUriChange/folderInteger.json", remote3), ("http://localhost:1234/draft2020-12/baseUriChangeFolder/folderInteger.json", remote4), ("http://localhost:1234/draft2020-12/baseUriChangeFolderInSubschema/folderInteger.json", remote5), ("http://localhost:1234/draft2020-12/name-defs.json", remote6), ("http://localhost:1234/draft2020-12/ref-and-defs.json", remote7), ("http://localhost:1234/draft2020-12/nested/foo-ref-string.json", remote8), ("http://localhost:1234/draft2020-12/nested/string.json", remote9), ("http://localhost:1234/draft2020-12/detached-ref.json", remote10), ("http://localhost:1234/different-id-ref-string.json", remote11), ("http://localhost:1234/urn-ref-string.json", remote12), ("http://localhost:1234/nested-absolute-ref-to-string.json", remote13)]


-- § remote ref

/-- Schema of the group "remote ref". -/
def g0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/integer.json"))])

/-- remote ref: remote ref valid (valid). -/
theorem g0_t0_remote_ref_valid : valid docs g0 (.num (1) 0) = true := by decide +kernel

/-- remote ref: remote ref invalid (invalid). -/
theorem g0_t1_remote_ref_invalid : valid docs g0 (.str "a") = false := by decide +kernel


-- § fragment within remote ref

/-- Schema of the group "fragment within remote ref". -/
def g1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/subSchemas.json#/$defs/integer"))])

/-- fragment within remote ref: remote fragment valid (valid). -/
theorem g1_t0_remote_fragment_valid : valid docs g1 (.num (1) 0) = true := by decide +kernel

/-- fragment within remote ref: remote fragment invalid (invalid). -/
theorem g1_t1_remote_fragment_invalid : valid docs g1 (.str "a") = false := by decide +kernel


-- § anchor within remote ref

/-- Schema of the group "anchor within remote ref". -/
def g2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/locationIndependentIdentifier.json#foo"))])

/-- anchor within remote ref: remote anchor valid (valid). -/
theorem g2_t0_remote_anchor_valid : valid docs g2 (.num (1) 0) = true := by decide +kernel

/-- anchor within remote ref: remote anchor invalid (invalid). -/
theorem g2_t1_remote_anchor_invalid : valid docs g2 (.str "a") = false := by decide +kernel


-- § ref within remote ref

/-- Schema of the group "ref within remote ref". -/
def g3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/subSchemas.json#/$defs/refToInteger"))])

/-- ref within remote ref: ref within ref valid (valid). -/
theorem g3_t0_ref_within_ref_valid : valid docs g3 (.num (1) 0) = true := by decide +kernel

/-- ref within remote ref: ref within ref invalid (invalid). -/
theorem g3_t1_ref_within_ref_invalid : valid docs g3 (.str "a") = false := by decide +kernel


-- § base URI change

/-- Schema of the group "base URI change". -/
def g4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/")), ("items", (.obj [("$id", (.str "baseUriChange/")), ("items", (.obj [("$ref", (.str "folderInteger.json"))]))]))])

/-- base URI change: base URI change ref valid (valid). -/
theorem g4_t0_base_uri_change_ref_valid : valid docs g4 (.arr [(.arr [(.num (1) 0)])]) = true := by decide +kernel

/-- base URI change: base URI change ref invalid (invalid). -/
theorem g4_t1_base_uri_change_ref_invalid : valid docs g4 (.arr [(.arr [(.str "a")])]) = false := by decide +kernel


-- § base URI change - change folder

/-- Schema of the group "base URI change - change folder". -/
def g5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/scope_change_defs1.json")), ("type", (.str "object")), ("properties", (.obj [("list", (.obj [("$ref", (.str "baseUriChangeFolder/"))]))])), ("$defs", (.obj [("baz", (.obj [("$id", (.str "baseUriChangeFolder/")), ("type", (.str "array")), ("items", (.obj [("$ref", (.str "folderInteger.json"))]))]))]))])

/-- base URI change - change folder: number is valid (valid). -/
theorem g5_t0_number_is_valid : valid docs g5 (.obj [("list", (.arr [(.num (1) 0)]))]) = true := by decide +kernel

/-- base URI change - change folder: string is invalid (invalid). -/
theorem g5_t1_string_is_invalid : valid docs g5 (.obj [("list", (.arr [(.str "a")]))]) = false := by decide +kernel


-- § base URI change - change folder in subschema

/-- Schema of the group "base URI change - change folder in subschema". -/
def g6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/scope_change_defs2.json")), ("type", (.str "object")), ("properties", (.obj [("list", (.obj [("$ref", (.str "baseUriChangeFolderInSubschema/#/$defs/bar"))]))])), ("$defs", (.obj [("baz", (.obj [("$id", (.str "baseUriChangeFolderInSubschema/")), ("$defs", (.obj [("bar", (.obj [("type", (.str "array")), ("items", (.obj [("$ref", (.str "folderInteger.json"))]))]))]))]))]))])

/-- base URI change - change folder in subschema: number is valid (valid). -/
theorem g6_t0_number_is_valid : valid docs g6 (.obj [("list", (.arr [(.num (1) 0)]))]) = true := by decide +kernel

/-- base URI change - change folder in subschema: string is invalid (invalid). -/
theorem g6_t1_string_is_invalid : valid docs g6 (.obj [("list", (.arr [(.str "a")]))]) = false := by decide +kernel


-- § root ref in remote ref

/-- Schema of the group "root ref in remote ref". -/
def g7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/object")), ("type", (.str "object")), ("properties", (.obj [("name", (.obj [("$ref", (.str "name-defs.json#/$defs/orNull"))]))]))])

/-- root ref in remote ref: string is valid (valid). -/
theorem g7_t0_string_is_valid : valid docs g7 (.obj [("name", (.str "foo"))]) = true := by decide +kernel

/-- root ref in remote ref: null is valid (valid). -/
theorem g7_t1_null_is_valid : valid docs g7 (.obj [("name", .null)]) = true := by decide +kernel

/-- root ref in remote ref: object is invalid (invalid). -/
theorem g7_t2_object_is_invalid : valid docs g7 (.obj [("name", (.obj [("name", .null)]))]) = false := by decide +kernel


-- § remote ref with ref to defs

/-- Schema of the group "remote ref with ref to defs". -/
def g8 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/schema-remote-ref-ref-defs1.json")), ("$ref", (.str "ref-and-defs.json"))])

/-- remote ref with ref to defs: invalid (invalid). -/
theorem g8_t0_invalid : valid docs g8 (.obj [("bar", (.num (1) 0))]) = false := by decide +kernel

/-- remote ref with ref to defs: valid (valid). -/
theorem g8_t1_valid : valid docs g8 (.obj [("bar", (.str "a"))]) = true := by decide +kernel


-- § Location-independent identifier in remote ref

/-- Schema of the group "Location-independent identifier in remote ref". -/
def g9 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/locationIndependentIdentifier.json#/$defs/refToInteger"))])

/-- Location-independent identifier in remote ref: integer is valid (valid). -/
theorem g9_t0_integer_is_valid : valid docs g9 (.num (1) 0) = true := by decide +kernel

/-- Location-independent identifier in remote ref: string is invalid (invalid). -/
theorem g9_t1_string_is_invalid : valid docs g9 (.str "foo") = false := by decide +kernel


-- § retrieved nested refs resolve relative to their URI not $id

/-- Schema of the group "retrieved nested refs resolve relative to their URI not $id". -/
def g10 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/some-id")), ("properties", (.obj [("name", (.obj [("$ref", (.str "nested/foo-ref-string.json"))]))]))])

/-- retrieved nested refs resolve relative to their URI not $id: number is invalid (invalid). -/
theorem g10_t0_number_is_invalid : valid docs g10 (.obj [("name", (.obj [("foo", (.num (1) 0))]))]) = false := by decide +kernel

/-- retrieved nested refs resolve relative to their URI not $id: string is valid (valid). -/
theorem g10_t1_string_is_valid : valid docs g10 (.obj [("name", (.obj [("foo", (.str "a"))]))]) = true := by decide +kernel


-- § remote HTTP ref with different $id

/-- Schema of the group "remote HTTP ref with different $id". -/
def g11 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/different-id-ref-string.json"))])

/-- remote HTTP ref with different $id: number is invalid (invalid). -/
theorem g11_t0_number_is_invalid : valid docs g11 (.num (1) 0) = false := by decide +kernel

/-- remote HTTP ref with different $id: string is valid (valid). -/
theorem g11_t1_string_is_valid : valid docs g11 (.str "foo") = true := by decide +kernel


-- § remote HTTP ref with different URN $id

/-- Schema of the group "remote HTTP ref with different URN $id". -/
def g12 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/urn-ref-string.json"))])

/-- remote HTTP ref with different URN $id: number is invalid (invalid). -/
theorem g12_t0_number_is_invalid : valid docs g12 (.num (1) 0) = false := by decide +kernel

/-- remote HTTP ref with different URN $id: string is valid (valid). -/
theorem g12_t1_string_is_valid : valid docs g12 (.str "foo") = true := by decide +kernel


-- § remote HTTP ref with nested absolute ref

/-- Schema of the group "remote HTTP ref with nested absolute ref". -/
def g13 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/nested-absolute-ref-to-string.json"))])

/-- remote HTTP ref with nested absolute ref: number is invalid (invalid). -/
theorem g13_t0_number_is_invalid : valid docs g13 (.num (1) 0) = false := by decide +kernel

/-- remote HTTP ref with nested absolute ref: string is valid (valid). -/
theorem g13_t1_string_is_valid : valid docs g13 (.str "foo") = true := by decide +kernel


-- § $ref to $ref finds detached $anchor

/-- Schema of the group "$ref to $ref finds detached $anchor". -/
def g14 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://localhost:1234/draft2020-12/detached-ref.json#/$defs/foo"))])

/-- $ref to $ref finds detached $anchor: number is valid (valid). -/
theorem g14_t0_number_is_valid : valid docs g14 (.num (1) 0) = true := by decide +kernel

/-- $ref to $ref finds detached $anchor: non-number is invalid (invalid). -/
theorem g14_t1_non_number_is_invalid : valid docs g14 (.str "a") = false := by decide +kernel


-- § URI reference resolution

/-- A relative `$id` ending in `/` makes a new folder base. -/
theorem resolve_folder_id : resolveL "http://localhost:1234/draft2020-12/".toList "baseUriChange/".toList = "http://localhost:1234/draft2020-12/baseUriChange/".toList := by decide

/-- A file name resolves inside the changed folder. -/
theorem resolve_in_folder : resolveL "http://localhost:1234/draft2020-12/baseUriChange/".toList "folderInteger.json".toList = "http://localhost:1234/draft2020-12/baseUriChange/folderInteger.json".toList := by decide

/-- A reference to a folder with a pointer fragment keeps both parts. -/
theorem resolve_folder_fragment : resolveL "http://localhost:1234/draft2020-12/scope_change_defs2.json".toList "baseUriChangeFolderInSubschema/#/$defs/bar".toList = "http://localhost:1234/draft2020-12/baseUriChangeFolderInSubschema/#/$defs/bar".toList := by decide

/-- A document without `$id` resolves its references against its retrieval URI. -/
theorem resolve_retrieval_uri : resolveL "http://localhost:1234/draft2020-12/nested/foo-ref-string.json".toList "string.json".toList = "http://localhost:1234/draft2020-12/nested/string.json".toList := by decide

/-- A remote document with a different `$id` is reachable under both its retrieval URI and its `$id`. -/
theorem registry_both_uris : ((findDoc (registry docs) "http://localhost:1234/different-id-ref-string.json".toList).isSome && (findDoc (registry docs) "http://localhost:1234/real-id-ref-string.json".toList).isSome) = true := by decide +kernel


end EinsteinOS.Theory.RemoteRefResolution
