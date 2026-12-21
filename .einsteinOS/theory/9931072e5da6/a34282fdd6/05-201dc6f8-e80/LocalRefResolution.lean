/-!
# MODULE: local_ref_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/ref.json, internal/jsonschema/validate.go, internal/jsonschema/annotations.go, internal/jsonschema/util.go, internal/jsonschema/resolve.go, internal/jsonschema/json_pointer.go, internal/jsonschema/meta-schemas/draft2020-12/schema.json, internal/jsonschema/meta-schemas/draft2020-12/meta/core.json, internal/jsonschema/meta-schemas/draft2020-12/meta/applicator.json, internal/jsonschema/meta-schemas/draft2020-12/meta/unevaluated.json, internal/jsonschema/meta-schemas/draft2020-12/meta/validation.json, internal/jsonschema/meta-schemas/draft2020-12/meta/meta-data.json, internal/jsonschema/meta-schemas/draft2020-12/meta/format-annotation.json, internal/jsonschema/meta-schemas/draft2020-12/meta/content.json
Formal model of `$ref` resolution within one document set: base URIs from `$id`, JSON-pointer and anchor fragments, URNs, file URIs, and the metaschema as a remote. Every test sentence of ref.json is a theorem.

## Source semantics
`#` refers to the root and recursion through it validates nested instances (`g0_t1_recursive_match`, `g0_t3_recursive_mismatch`).
JSON-pointer fragments navigate objects by key and arrays by index (`g1_t0_match`, `g2_t1_mismatch_array`).
Pointer tokens are percent-decoded and then `~1`/`~0` unescaped (`g3_t3_slash_valid`, `ptr_tilde`, `ptr_slash`, `ptr_percent`, `ptr_quote`).
Empty pointer tokens select members named by the empty string (`g34_t1_non_number_is_invalid`, `ptr_empty_tokens`).
`$ref` is an applicator evaluated alongside its sibling keywords (`g5_t1_ref_valid_maxitems_invalid`).
A referenced schema is evaluated in its own scope and does not see sibling annotations (`g13_t0_referenced_subschema_doesn_t_see_annotations_from_properties`).
Values inside `enum` are data and their `$ref` members are never resolved (`g14_t0_do_not_evaluate_the_ref_inside_the_enum_matching_any_string`, `g14_t2_match_the_enum_exactly`).
A relative `$id` is resolved against the nearest enclosing base (`g17_t1_non_number_is_invalid`, `resolve_nearest_parent`).
`$id` is applied before `$ref` resolves (`g18_t1_data_is_invalid_against_first_definition`, `resolve_id_before_ref`).
Plain-name fragments resolve to `$anchor` in the same resource, not in embedded resources (`g19_t1_data_is_invalid_against_first_definition`).
URNs are absolute base URIs and fragments resolve against them (`g20_t1_invalid_under_the_urn_ided_schema`, `g24_t1_a_non_string_is_invalid`, `resolve_urn`, `resolve_urn_fragment`).
Subschemas under `if`, `then` and `else` with `$id` are addressable (`g28_t0_a_non_integer_is_invalid_due_to_the_ref`, `g29_t0_a_non_integer_is_invalid_due_to_the_ref`, `g30_t0_a_non_integer_is_invalid_due_to_the_ref`).
Absolute-path references keep only scheme and authority of the base (`g31_t1_an_integer_is_invalid`, `resolve_absolute_path`).
File URIs resolve pointer fragments on Unix and Windows paths (`g32_t1_non_number_is_invalid`, `g33_t1_non_number_is_invalid`, `resolve_file_windows`).
The metaschema is loaded as a remote and its references are followed (`g6_t1_remote_ref_invalid`).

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

namespace EinsteinOS.Theory.LocalRefResolution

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

/-- `https://json-schema.org/draft/2020-12/schema`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/schema.json`. -/
def remote0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/schema")), ("$vocabulary", (.obj [("https://json-schema.org/draft/2020-12/vocab/core", (.bool true)), ("https://json-schema.org/draft/2020-12/vocab/applicator", (.bool true)), ("https://json-schema.org/draft/2020-12/vocab/unevaluated", (.bool true)), ("https://json-schema.org/draft/2020-12/vocab/validation", (.bool true)), ("https://json-schema.org/draft/2020-12/vocab/meta-data", (.bool true)), ("https://json-schema.org/draft/2020-12/vocab/format-annotation", (.bool true)), ("https://json-schema.org/draft/2020-12/vocab/content", (.bool true))])), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Core and Validation specifications meta-schema")), ("allOf", (.arr [(.obj [("$ref", (.str "meta/core"))]), (.obj [("$ref", (.str "meta/applicator"))]), (.obj [("$ref", (.str "meta/unevaluated"))]), (.obj [("$ref", (.str "meta/validation"))]), (.obj [("$ref", (.str "meta/meta-data"))]), (.obj [("$ref", (.str "meta/format-annotation"))]), (.obj [("$ref", (.str "meta/content"))])])), ("type", (.arr [(.str "object"), (.str "boolean")])), ("$comment", (.str "This meta-schema also defines keywords that have appeared in previous drafts in order to prevent incompatible extensions as they remain in common use.")), ("properties", (.obj [("definitions", (.obj [("$comment", (.str "\"definitions\" has been replaced by \"$defs\".")), ("type", (.str "object")), ("additionalProperties", (.obj [("$dynamicRef", (.str "#meta"))])), ("deprecated", (.bool true)), ("default", (.obj []))])), ("dependencies", (.obj [("$comment", (.str "\"dependencies\" has been split and replaced by \"dependentSchemas\" and \"dependentRequired\" in order to serve their differing semantics.")), ("type", (.str "object")), ("additionalProperties", (.obj [("anyOf", (.arr [(.obj [("$dynamicRef", (.str "#meta"))]), (.obj [("$ref", (.str "meta/validation#/$defs/stringArray"))])]))])), ("deprecated", (.bool true)), ("default", (.obj []))])), ("$recursiveAnchor", (.obj [("$comment", (.str "\"$recursiveAnchor\" has been replaced by \"$dynamicAnchor\".")), ("$ref", (.str "meta/core#/$defs/anchorString")), ("deprecated", (.bool true))])), ("$recursiveRef", (.obj [("$comment", (.str "\"$recursiveRef\" has been replaced by \"$dynamicRef\".")), ("$ref", (.str "meta/core#/$defs/uriReferenceString")), ("deprecated", (.bool true))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/core`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/core.json`. -/
def remote1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/core")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Core vocabulary meta-schema")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("$id", (.obj [("$ref", (.str "#/$defs/uriReferenceString")), ("$comment", (.str "Non-empty fragments not allowed.")), ("pattern", (.str "^[^#]*#?$"))])), ("$schema", (.obj [("$ref", (.str "#/$defs/uriString"))])), ("$ref", (.obj [("$ref", (.str "#/$defs/uriReferenceString"))])), ("$anchor", (.obj [("$ref", (.str "#/$defs/anchorString"))])), ("$dynamicRef", (.obj [("$ref", (.str "#/$defs/uriReferenceString"))])), ("$dynamicAnchor", (.obj [("$ref", (.str "#/$defs/anchorString"))])), ("$vocabulary", (.obj [("type", (.str "object")), ("propertyNames", (.obj [("$ref", (.str "#/$defs/uriString"))])), ("additionalProperties", (.obj [("type", (.str "boolean"))]))])), ("$comment", (.obj [("type", (.str "string"))])), ("$defs", (.obj [("type", (.str "object")), ("additionalProperties", (.obj [("$dynamicRef", (.str "#meta"))]))]))])), ("$defs", (.obj [("anchorString", (.obj [("type", (.str "string")), ("pattern", (.str "^[A-Za-z_][-A-Za-z0-9._]*$"))])), ("uriString", (.obj [("type", (.str "string")), ("format", (.str "uri"))])), ("uriReferenceString", (.obj [("type", (.str "string")), ("format", (.str "uri-reference"))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/applicator`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/applicator.json`. -/
def remote2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/applicator")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Applicator vocabulary meta-schema")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("prefixItems", (.obj [("$ref", (.str "#/$defs/schemaArray"))])), ("items", (.obj [("$dynamicRef", (.str "#meta"))])), ("contains", (.obj [("$dynamicRef", (.str "#meta"))])), ("additionalProperties", (.obj [("$dynamicRef", (.str "#meta"))])), ("properties", (.obj [("type", (.str "object")), ("additionalProperties", (.obj [("$dynamicRef", (.str "#meta"))])), ("default", (.obj []))])), ("patternProperties", (.obj [("type", (.str "object")), ("additionalProperties", (.obj [("$dynamicRef", (.str "#meta"))])), ("propertyNames", (.obj [("format", (.str "regex"))])), ("default", (.obj []))])), ("dependentSchemas", (.obj [("type", (.str "object")), ("additionalProperties", (.obj [("$dynamicRef", (.str "#meta"))])), ("default", (.obj []))])), ("propertyNames", (.obj [("$dynamicRef", (.str "#meta"))])), ("if", (.obj [("$dynamicRef", (.str "#meta"))])), ("then", (.obj [("$dynamicRef", (.str "#meta"))])), ("else", (.obj [("$dynamicRef", (.str "#meta"))])), ("allOf", (.obj [("$ref", (.str "#/$defs/schemaArray"))])), ("anyOf", (.obj [("$ref", (.str "#/$defs/schemaArray"))])), ("oneOf", (.obj [("$ref", (.str "#/$defs/schemaArray"))])), ("not", (.obj [("$dynamicRef", (.str "#meta"))]))])), ("$defs", (.obj [("schemaArray", (.obj [("type", (.str "array")), ("minItems", (.num (1) 0)), ("items", (.obj [("$dynamicRef", (.str "#meta"))]))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/unevaluated`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/unevaluated.json`. -/
def remote3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/unevaluated")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Unevaluated applicator vocabulary meta-schema")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("unevaluatedItems", (.obj [("$dynamicRef", (.str "#meta"))])), ("unevaluatedProperties", (.obj [("$dynamicRef", (.str "#meta"))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/validation`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/validation.json`. -/
def remote4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/validation")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Validation vocabulary meta-schema")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("type", (.obj [("anyOf", (.arr [(.obj [("$ref", (.str "#/$defs/simpleTypes"))]), (.obj [("type", (.str "array")), ("items", (.obj [("$ref", (.str "#/$defs/simpleTypes"))])), ("minItems", (.num (1) 0)), ("uniqueItems", (.bool true))])]))])), ("const", (.bool true)), ("enum", (.obj [("type", (.str "array")), ("items", (.bool true))])), ("multipleOf", (.obj [("type", (.str "number")), ("exclusiveMinimum", (.num (0) 0))])), ("maximum", (.obj [("type", (.str "number"))])), ("exclusiveMaximum", (.obj [("type", (.str "number"))])), ("minimum", (.obj [("type", (.str "number"))])), ("exclusiveMinimum", (.obj [("type", (.str "number"))])), ("maxLength", (.obj [("$ref", (.str "#/$defs/nonNegativeInteger"))])), ("minLength", (.obj [("$ref", (.str "#/$defs/nonNegativeIntegerDefault0"))])), ("pattern", (.obj [("type", (.str "string")), ("format", (.str "regex"))])), ("maxItems", (.obj [("$ref", (.str "#/$defs/nonNegativeInteger"))])), ("minItems", (.obj [("$ref", (.str "#/$defs/nonNegativeIntegerDefault0"))])), ("uniqueItems", (.obj [("type", (.str "boolean")), ("default", (.bool false))])), ("maxContains", (.obj [("$ref", (.str "#/$defs/nonNegativeInteger"))])), ("minContains", (.obj [("$ref", (.str "#/$defs/nonNegativeInteger")), ("default", (.num (1) 0))])), ("maxProperties", (.obj [("$ref", (.str "#/$defs/nonNegativeInteger"))])), ("minProperties", (.obj [("$ref", (.str "#/$defs/nonNegativeIntegerDefault0"))])), ("required", (.obj [("$ref", (.str "#/$defs/stringArray"))])), ("dependentRequired", (.obj [("type", (.str "object")), ("additionalProperties", (.obj [("$ref", (.str "#/$defs/stringArray"))]))]))])), ("$defs", (.obj [("nonNegativeInteger", (.obj [("type", (.str "integer")), ("minimum", (.num (0) 0))])), ("nonNegativeIntegerDefault0", (.obj [("$ref", (.str "#/$defs/nonNegativeInteger")), ("default", (.num (0) 0))])), ("simpleTypes", (.obj [("enum", (.arr [(.str "array"), (.str "boolean"), (.str "integer"), (.str "null"), (.str "number"), (.str "object"), (.str "string")]))])), ("stringArray", (.obj [("type", (.str "array")), ("items", (.obj [("type", (.str "string"))])), ("uniqueItems", (.bool true)), ("default", (.arr []))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/meta-data`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/meta-data.json`. -/
def remote5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/meta-data")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Meta-data vocabulary meta-schema")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("title", (.obj [("type", (.str "string"))])), ("description", (.obj [("type", (.str "string"))])), ("default", (.bool true)), ("deprecated", (.obj [("type", (.str "boolean")), ("default", (.bool false))])), ("readOnly", (.obj [("type", (.str "boolean")), ("default", (.bool false))])), ("writeOnly", (.obj [("type", (.str "boolean")), ("default", (.bool false))])), ("examples", (.obj [("type", (.str "array")), ("items", (.bool true))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/format-annotation`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/format-annotation.json`. -/
def remote6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/format-annotation")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Format vocabulary meta-schema for annotation results")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("format", (.obj [("type", (.str "string"))]))]))])

/-- `https://json-schema.org/draft/2020-12/meta/content`, loaded by `loadRemote` from `internal/jsonschema/meta-schemas/draft2020-12/meta/content.json`. -/
def remote7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://json-schema.org/draft/2020-12/meta/content")), ("$dynamicAnchor", (.str "meta")), ("title", (.str "Content vocabulary meta-schema")), ("type", (.arr [(.str "object"), (.str "boolean")])), ("properties", (.obj [("contentEncoding", (.obj [("type", (.str "string"))])), ("contentMediaType", (.obj [("type", (.str "string"))])), ("contentSchema", (.obj [("$dynamicRef", (.str "#meta"))]))]))])

/-- The documents `loadRemote` can supply to this module's tests. -/
def docs : List (String × J) := [("https://json-schema.org/draft/2020-12/schema", remote0), ("https://json-schema.org/draft/2020-12/meta/core", remote1), ("https://json-schema.org/draft/2020-12/meta/applicator", remote2), ("https://json-schema.org/draft/2020-12/meta/unevaluated", remote3), ("https://json-schema.org/draft/2020-12/meta/validation", remote4), ("https://json-schema.org/draft/2020-12/meta/meta-data", remote5), ("https://json-schema.org/draft/2020-12/meta/format-annotation", remote6), ("https://json-schema.org/draft/2020-12/meta/content", remote7)]


-- § root pointer ref

/-- Schema of the group "root pointer ref". -/
def g0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "#"))]))])), ("additionalProperties", (.bool false))])

/-- root pointer ref: match (valid). -/
theorem g0_t0_match : valid docs g0 (.obj [("foo", (.bool false))]) = true := by decide +kernel

/-- root pointer ref: recursive match (valid). -/
theorem g0_t1_recursive_match : valid docs g0 (.obj [("foo", (.obj [("foo", (.bool false))]))]) = true := by decide +kernel

/-- root pointer ref: mismatch (invalid). -/
theorem g0_t2_mismatch : valid docs g0 (.obj [("bar", (.bool false))]) = false := by decide +kernel

/-- root pointer ref: recursive mismatch (invalid). -/
theorem g0_t3_recursive_mismatch : valid docs g0 (.obj [("foo", (.obj [("bar", (.bool false))]))]) = false := by decide +kernel


-- § relative pointer ref to object

/-- Schema of the group "relative pointer ref to object". -/
def g1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo", (.obj [("type", (.str "integer"))])), ("bar", (.obj [("$ref", (.str "#/properties/foo"))]))]))])

/-- relative pointer ref to object: match (valid). -/
theorem g1_t0_match : valid docs g1 (.obj [("bar", (.num (3) 0))]) = true := by decide +kernel

/-- relative pointer ref to object: mismatch (invalid). -/
theorem g1_t1_mismatch : valid docs g1 (.obj [("bar", (.bool true))]) = false := by decide +kernel


-- § relative pointer ref to array

/-- Schema of the group "relative pointer ref to array". -/
def g2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("prefixItems", (.arr [(.obj [("type", (.str "integer"))]), (.obj [("$ref", (.str "#/prefixItems/0"))])]))])

/-- relative pointer ref to array: match array (valid). -/
theorem g2_t0_match_array : valid docs g2 (.arr [(.num (1) 0), (.num (2) 0)]) = true := by decide +kernel

/-- relative pointer ref to array: mismatch array (invalid). -/
theorem g2_t1_mismatch_array : valid docs g2 (.arr [(.num (1) 0), (.str "foo")]) = false := by decide +kernel


-- § escaped pointer ref

/-- Schema of the group "escaped pointer ref". -/
def g3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("tilde~field", (.obj [("type", (.str "integer"))])), ("slash/field", (.obj [("type", (.str "integer"))])), ("percent%field", (.obj [("type", (.str "integer"))]))])), ("properties", (.obj [("tilde", (.obj [("$ref", (.str "#/$defs/tilde~0field"))])), ("slash", (.obj [("$ref", (.str "#/$defs/slash~1field"))])), ("percent", (.obj [("$ref", (.str "#/$defs/percent%25field"))]))]))])

/-- escaped pointer ref: slash invalid (invalid). -/
theorem g3_t0_slash_invalid : valid docs g3 (.obj [("slash", (.str "aoeu"))]) = false := by decide +kernel

/-- escaped pointer ref: tilde invalid (invalid). -/
theorem g3_t1_tilde_invalid : valid docs g3 (.obj [("tilde", (.str "aoeu"))]) = false := by decide +kernel

/-- escaped pointer ref: percent invalid (invalid). -/
theorem g3_t2_percent_invalid : valid docs g3 (.obj [("percent", (.str "aoeu"))]) = false := by decide +kernel

/-- escaped pointer ref: slash valid (valid). -/
theorem g3_t3_slash_valid : valid docs g3 (.obj [("slash", (.num (123) 0))]) = true := by decide +kernel

/-- escaped pointer ref: tilde valid (valid). -/
theorem g3_t4_tilde_valid : valid docs g3 (.obj [("tilde", (.num (123) 0))]) = true := by decide +kernel

/-- escaped pointer ref: percent valid (valid). -/
theorem g3_t5_percent_valid : valid docs g3 (.obj [("percent", (.num (123) 0))]) = true := by decide +kernel


-- § nested refs

/-- Schema of the group "nested refs". -/
def g4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("a", (.obj [("type", (.str "integer"))])), ("b", (.obj [("$ref", (.str "#/$defs/a"))])), ("c", (.obj [("$ref", (.str "#/$defs/b"))]))])), ("$ref", (.str "#/$defs/c"))])

/-- nested refs: nested ref valid (valid). -/
theorem g4_t0_nested_ref_valid : valid docs g4 (.num (5) 0) = true := by decide +kernel

/-- nested refs: nested ref invalid (invalid). -/
theorem g4_t1_nested_ref_invalid : valid docs g4 (.str "a") = false := by decide +kernel


-- § ref applies alongside sibling keywords

/-- Schema of the group "ref applies alongside sibling keywords". -/
def g5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("reffed", (.obj [("type", (.str "array"))]))])), ("properties", (.obj [("foo", (.obj [("$ref", (.str "#/$defs/reffed")), ("maxItems", (.num (2) 0))]))]))])

/-- ref applies alongside sibling keywords: ref valid, maxItems valid (valid). -/
theorem g5_t0_ref_valid_maxitems_valid : valid docs g5 (.obj [("foo", (.arr []))]) = true := by decide +kernel

/-- ref applies alongside sibling keywords: ref valid, maxItems invalid (invalid). -/
theorem g5_t1_ref_valid_maxitems_invalid : valid docs g5 (.obj [("foo", (.arr [(.num (1) 0), (.num (2) 0), (.num (3) 0)]))]) = false := by decide +kernel

/-- ref applies alongside sibling keywords: ref invalid (invalid). -/
theorem g5_t2_ref_invalid : valid docs g5 (.obj [("foo", (.str "string"))]) = false := by decide +kernel


-- § remote ref, containing refs itself

/-- Schema of the group "remote ref, containing refs itself". -/
def g6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "https://json-schema.org/draft/2020-12/schema"))])

/-- remote ref, containing refs itself: remote ref valid (valid). -/
theorem g6_t0_remote_ref_valid : valid docs g6 (.obj [("minLength", (.num (1) 0))]) = true := by decide +kernel

/-- remote ref, containing refs itself: remote ref invalid (invalid). -/
theorem g6_t1_remote_ref_invalid : valid docs g6 (.obj [("minLength", (.num (-1) 0))]) = false := by decide +kernel


-- § property named $ref that is not a reference

/-- Schema of the group "property named $ref that is not a reference". -/
def g7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("$ref", (.obj [("type", (.str "string"))]))]))])

/-- property named $ref that is not a reference: property named $ref valid (valid). -/
theorem g7_t0_property_named_ref_valid : valid docs g7 (.obj [("$ref", (.str "a"))]) = true := by decide +kernel

/-- property named $ref that is not a reference: property named $ref invalid (invalid). -/
theorem g7_t1_property_named_ref_invalid : valid docs g7 (.obj [("$ref", (.num (2) 0))]) = false := by decide +kernel


-- § property named $ref, containing an actual $ref

/-- Schema of the group "property named $ref, containing an actual $ref". -/
def g8 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("$ref", (.obj [("$ref", (.str "#/$defs/is-string"))]))])), ("$defs", (.obj [("is-string", (.obj [("type", (.str "string"))]))]))])

/-- property named $ref, containing an actual $ref: property named $ref valid (valid). -/
theorem g8_t0_property_named_ref_valid : valid docs g8 (.obj [("$ref", (.str "a"))]) = true := by decide +kernel

/-- property named $ref, containing an actual $ref: property named $ref invalid (invalid). -/
theorem g8_t1_property_named_ref_invalid : valid docs g8 (.obj [("$ref", (.num (2) 0))]) = false := by decide +kernel


-- § $ref to boolean schema true

/-- Schema of the group "$ref to boolean schema true". -/
def g9 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "#/$defs/bool")), ("$defs", (.obj [("bool", (.bool true))]))])

/-- $ref to boolean schema true: any value is valid (valid). -/
theorem g9_t0_any_value_is_valid : valid docs g9 (.str "foo") = true := by decide +kernel


-- § $ref to boolean schema false

/-- Schema of the group "$ref to boolean schema false". -/
def g10 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "#/$defs/bool")), ("$defs", (.obj [("bool", (.bool false))]))])

/-- $ref to boolean schema false: any value is invalid (invalid). -/
theorem g10_t0_any_value_is_invalid : valid docs g10 (.str "foo") = false := by decide +kernel


-- § Recursive references between schemas

/-- Schema of the group "Recursive references between schemas". -/
def g11 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://localhost:1234/draft2020-12/tree")), ("description", (.str "tree of nodes")), ("type", (.str "object")), ("properties", (.obj [("meta", (.obj [("type", (.str "string"))])), ("nodes", (.obj [("type", (.str "array")), ("items", (.obj [("$ref", (.str "node"))]))]))])), ("required", (.arr [(.str "meta"), (.str "nodes")])), ("$defs", (.obj [("node", (.obj [("$id", (.str "http://localhost:1234/draft2020-12/node")), ("description", (.str "node")), ("type", (.str "object")), ("properties", (.obj [("value", (.obj [("type", (.str "number"))])), ("subtree", (.obj [("$ref", (.str "tree"))]))])), ("required", (.arr [(.str "value")]))]))]))])

/-- Recursive references between schemas: valid tree (valid). -/
theorem g11_t0_valid_tree : valid docs g11 (.obj [("meta", (.str "root")), ("nodes", (.arr [(.obj [("value", (.num (1) 0)), ("subtree", (.obj [("meta", (.str "child")), ("nodes", (.arr [(.obj [("value", (.num (11) 1))]), (.obj [("value", (.num (12) 1))])]))]))]), (.obj [("value", (.num (2) 0)), ("subtree", (.obj [("meta", (.str "child")), ("nodes", (.arr [(.obj [("value", (.num (21) 1))]), (.obj [("value", (.num (22) 1))])]))]))])]))]) = true := by decide +kernel

/-- Recursive references between schemas: invalid tree (invalid). -/
theorem g11_t1_invalid_tree : valid docs g11 (.obj [("meta", (.str "root")), ("nodes", (.arr [(.obj [("value", (.num (1) 0)), ("subtree", (.obj [("meta", (.str "child")), ("nodes", (.arr [(.obj [("value", (.str "string is invalid"))]), (.obj [("value", (.num (12) 1))])]))]))]), (.obj [("value", (.num (2) 0)), ("subtree", (.obj [("meta", (.str "child")), ("nodes", (.arr [(.obj [("value", (.num (21) 1))]), (.obj [("value", (.num (22) 1))])]))]))])]))]) = false := by decide +kernel


-- § refs with quote

/-- Schema of the group "refs with quote". -/
def g12 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("properties", (.obj [("foo\"bar", (.obj [("$ref", (.str "#/$defs/foo%22bar"))]))])), ("$defs", (.obj [("foo\"bar", (.obj [("type", (.str "number"))]))]))])

/-- refs with quote: object with numbers is valid (valid). -/
theorem g12_t0_object_with_numbers_is_valid : valid docs g12 (.obj [("foo\"bar", (.num (1) 0))]) = true := by decide +kernel

/-- refs with quote: object with strings is invalid (invalid). -/
theorem g12_t1_object_with_strings_is_invalid : valid docs g12 (.obj [("foo\"bar", (.str "1"))]) = false := by decide +kernel


-- § ref creates new scope when adjacent to keywords

/-- Schema of the group "ref creates new scope when adjacent to keywords". -/
def g13 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("A", (.obj [("unevaluatedProperties", (.bool false))]))])), ("properties", (.obj [("prop1", (.obj [("type", (.str "string"))]))])), ("$ref", (.str "#/$defs/A"))])

/-- ref creates new scope when adjacent to keywords: referenced subschema doesn't see annotations from properties (invalid). -/
theorem g13_t0_referenced_subschema_doesn_t_see_annotations_from_properties : valid docs g13 (.obj [("prop1", (.str "match"))]) = false := by decide +kernel


-- § naive replacement of $ref with its destination is not correct

/-- Schema of the group "naive replacement of $ref with its destination is not correct". -/
def g14 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("a_string", (.obj [("type", (.str "string"))]))])), ("enum", (.arr [(.obj [("$ref", (.str "#/$defs/a_string"))])]))])

/-- naive replacement of $ref with its destination is not correct: do not evaluate the $ref inside the enum, matching any string (invalid). -/
theorem g14_t0_do_not_evaluate_the_ref_inside_the_enum_matching_any_string : valid docs g14 (.str "this is a string") = false := by decide +kernel

/-- naive replacement of $ref with its destination is not correct: do not evaluate the $ref inside the enum, definition exact match (invalid). -/
theorem g14_t1_do_not_evaluate_the_ref_inside_the_enum_definition_exact_mat : valid docs g14 (.obj [("type", (.str "string"))]) = false := by decide +kernel

/-- naive replacement of $ref with its destination is not correct: match the enum exactly (valid). -/
theorem g14_t2_match_the_enum_exactly : valid docs g14 (.obj [("$ref", (.str "#/$defs/a_string"))]) = true := by decide +kernel


-- § refs with relative uris and defs

/-- Schema of the group "refs with relative uris and defs". -/
def g15 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://example.com/schema-relative-uri-defs1.json")), ("properties", (.obj [("foo", (.obj [("$id", (.str "schema-relative-uri-defs2.json")), ("$defs", (.obj [("inner", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))]))])), ("$ref", (.str "#/$defs/inner"))]))])), ("$ref", (.str "schema-relative-uri-defs2.json"))])

/-- refs with relative uris and defs: invalid on inner field (invalid). -/
theorem g15_t0_invalid_on_inner_field : valid docs g15 (.obj [("foo", (.obj [("bar", (.num (1) 0))])), ("bar", (.str "a"))]) = false := by decide +kernel

/-- refs with relative uris and defs: invalid on outer field (invalid). -/
theorem g15_t1_invalid_on_outer_field : valid docs g15 (.obj [("foo", (.obj [("bar", (.str "a"))])), ("bar", (.num (1) 0))]) = false := by decide +kernel

/-- refs with relative uris and defs: valid on both fields (valid). -/
theorem g15_t2_valid_on_both_fields : valid docs g15 (.obj [("foo", (.obj [("bar", (.str "a"))])), ("bar", (.str "a"))]) = true := by decide +kernel


-- § relative refs with absolute uris and defs

/-- Schema of the group "relative refs with absolute uris and defs". -/
def g16 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://example.com/schema-refs-absolute-uris-defs1.json")), ("properties", (.obj [("foo", (.obj [("$id", (.str "http://example.com/schema-refs-absolute-uris-defs2.json")), ("$defs", (.obj [("inner", (.obj [("properties", (.obj [("bar", (.obj [("type", (.str "string"))]))]))]))])), ("$ref", (.str "#/$defs/inner"))]))])), ("$ref", (.str "schema-refs-absolute-uris-defs2.json"))])

/-- relative refs with absolute uris and defs: invalid on inner field (invalid). -/
theorem g16_t0_invalid_on_inner_field : valid docs g16 (.obj [("foo", (.obj [("bar", (.num (1) 0))])), ("bar", (.str "a"))]) = false := by decide +kernel

/-- relative refs with absolute uris and defs: invalid on outer field (invalid). -/
theorem g16_t1_invalid_on_outer_field : valid docs g16 (.obj [("foo", (.obj [("bar", (.str "a"))])), ("bar", (.num (1) 0))]) = false := by decide +kernel

/-- relative refs with absolute uris and defs: valid on both fields (valid). -/
theorem g16_t2_valid_on_both_fields : valid docs g16 (.obj [("foo", (.obj [("bar", (.str "a"))])), ("bar", (.str "a"))]) = true := by decide +kernel


-- § $id must be resolved against nearest parent, not just immediate parent

/-- Schema of the group "$id must be resolved against nearest parent, not just immediate parent". -/
def g17 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://example.com/a.json")), ("$defs", (.obj [("x", (.obj [("$id", (.str "http://example.com/b/c.json")), ("not", (.obj [("$defs", (.obj [("y", (.obj [("$id", (.str "d.json")), ("type", (.str "number"))]))]))]))]))])), ("allOf", (.arr [(.obj [("$ref", (.str "http://example.com/b/d.json"))])]))])

/-- $id must be resolved against nearest parent, not just immediate parent: number is valid (valid). -/
theorem g17_t0_number_is_valid : valid docs g17 (.num (1) 0) = true := by decide +kernel

/-- $id must be resolved against nearest parent, not just immediate parent: non-number is invalid (invalid). -/
theorem g17_t1_non_number_is_invalid : valid docs g17 (.str "a") = false := by decide +kernel


-- § order of evaluation: $id and $ref

/-- Schema of the group "order of evaluation: $id and $ref". -/
def g18 : J := (.obj [("$comment", (.str "$id must be evaluated before $ref to get the proper $ref destination")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://example.com/draft2020-12/ref-and-id1/base.json")), ("$ref", (.str "int.json")), ("$defs", (.obj [("bigint", (.obj [("$comment", (.str "canonical uri: https://example.com/ref-and-id1/int.json")), ("$id", (.str "int.json")), ("maximum", (.num (10) 0))])), ("smallint", (.obj [("$comment", (.str "canonical uri: https://example.com/ref-and-id1-int.json")), ("$id", (.str "/draft2020-12/ref-and-id1-int.json")), ("maximum", (.num (2) 0))]))]))])

/-- order of evaluation: $id and $ref: data is valid against first definition (valid). -/
theorem g18_t0_data_is_valid_against_first_definition : valid docs g18 (.num (5) 0) = true := by decide +kernel

/-- order of evaluation: $id and $ref: data is invalid against first definition (invalid). -/
theorem g18_t1_data_is_invalid_against_first_definition : valid docs g18 (.num (50) 0) = false := by decide +kernel


-- § order of evaluation: $id and $anchor and $ref

/-- Schema of the group "order of evaluation: $id and $anchor and $ref". -/
def g19 : J := (.obj [("$comment", (.str "$id must be evaluated before $ref to get the proper $ref destination")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "https://example.com/draft2020-12/ref-and-id2/base.json")), ("$ref", (.str "#bigint")), ("$defs", (.obj [("bigint", (.obj [("$comment", (.str "canonical uri: /ref-and-id2/base.json#/$defs/bigint; another valid uri for this location: /ref-and-id2/base.json#bigint")), ("$anchor", (.str "bigint")), ("maximum", (.num (10) 0))])), ("smallint", (.obj [("$comment", (.str "canonical uri: https://example.com/ref-and-id2#/$defs/smallint; another valid uri for this location: https://example.com/ref-and-id2/#bigint")), ("$id", (.str "https://example.com/draft2020-12/ref-and-id2/")), ("$anchor", (.str "bigint")), ("maximum", (.num (2) 0))]))]))])

/-- order of evaluation: $id and $anchor and $ref: data is valid against first definition (valid). -/
theorem g19_t0_data_is_valid_against_first_definition : valid docs g19 (.num (5) 0) = true := by decide +kernel

/-- order of evaluation: $id and $anchor and $ref: data is invalid against first definition (invalid). -/
theorem g19_t1_data_is_invalid_against_first_definition : valid docs g19 (.num (50) 0) = false := by decide +kernel


-- § simple URN base URI with $ref via the URN

/-- Schema of the group "simple URN base URI with $ref via the URN". -/
def g20 : J := (.obj [("$comment", (.str "URIs do not have to have HTTP(s) schemes")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")), ("minimum", (.num (30) 0)), ("properties", (.obj [("foo", (.obj [("$ref", (.str "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed"))]))]))])

/-- simple URN base URI with $ref via the URN: valid under the URN IDed schema (valid). -/
theorem g20_t0_valid_under_the_urn_ided_schema : valid docs g20 (.obj [("foo", (.num (37) 0))]) = true := by decide +kernel

/-- simple URN base URI with $ref via the URN: invalid under the URN IDed schema (invalid). -/
theorem g20_t1_invalid_under_the_urn_ided_schema : valid docs g20 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § simple URN base URI with JSON pointer

/-- Schema of the group "simple URN base URI with JSON pointer". -/
def g21 : J := (.obj [("$comment", (.str "URIs do not have to have HTTP(s) schemes")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:uuid:deadbeef-1234-00ff-ff00-4321feebdaed")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "#/$defs/bar"))]))])), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])

/-- simple URN base URI with JSON pointer: a string is valid (valid). -/
theorem g21_t0_a_string_is_valid : valid docs g21 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- simple URN base URI with JSON pointer: a non-string is invalid (invalid). -/
theorem g21_t1_a_non_string_is_invalid : valid docs g21 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § URN base URI with NSS

/-- Schema of the group "URN base URI with NSS". -/
def g22 : J := (.obj [("$comment", (.str "RFC 8141 \u00a72.2")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:example:1/406/47452/2")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "#/$defs/bar"))]))])), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])

/-- URN base URI with NSS: a string is valid (valid). -/
theorem g22_t0_a_string_is_valid : valid docs g22 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- URN base URI with NSS: a non-string is invalid (invalid). -/
theorem g22_t1_a_non_string_is_invalid : valid docs g22 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § URN base URI with r-component

/-- Schema of the group "URN base URI with r-component". -/
def g23 : J := (.obj [("$comment", (.str "RFC 8141 \u00a72.3.1")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:example:foo-bar-baz-qux?+CCResolve:cc=uk")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "#/$defs/bar"))]))])), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])

/-- URN base URI with r-component: a string is valid (valid). -/
theorem g23_t0_a_string_is_valid : valid docs g23 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- URN base URI with r-component: a non-string is invalid (invalid). -/
theorem g23_t1_a_non_string_is_invalid : valid docs g23 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § URN base URI with q-component

/-- Schema of the group "URN base URI with q-component". -/
def g24 : J := (.obj [("$comment", (.str "RFC 8141 \u00a72.3.2")), ("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:example:weather?=op=map&lat=39.56&lon=-104.85&datetime=1969-07-21T02:56:15Z")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "#/$defs/bar"))]))])), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])

/-- URN base URI with q-component: a string is valid (valid). -/
theorem g24_t0_a_string_is_valid : valid docs g24 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- URN base URI with q-component: a non-string is invalid (invalid). -/
theorem g24_t1_a_non_string_is_invalid : valid docs g24 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § URN base URI with URN and JSON pointer ref

/-- Schema of the group "URN base URI with URN and JSON pointer ref". -/
def g25 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:uuid:deadbeef-1234-0000-0000-4321feebdaed")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "urn:uuid:deadbeef-1234-0000-0000-4321feebdaed#/$defs/bar"))]))])), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))]))])

/-- URN base URI with URN and JSON pointer ref: a string is valid (valid). -/
theorem g25_t0_a_string_is_valid : valid docs g25 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- URN base URI with URN and JSON pointer ref: a non-string is invalid (invalid). -/
theorem g25_t1_a_non_string_is_invalid : valid docs g25 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § URN base URI with URN and anchor ref

/-- Schema of the group "URN base URI with URN and anchor ref". -/
def g26 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "urn:uuid:deadbeef-1234-ff00-00ff-4321feebdaed")), ("properties", (.obj [("foo", (.obj [("$ref", (.str "urn:uuid:deadbeef-1234-ff00-00ff-4321feebdaed#something"))]))])), ("$defs", (.obj [("bar", (.obj [("$anchor", (.str "something")), ("type", (.str "string"))]))]))])

/-- URN base URI with URN and anchor ref: a string is valid (valid). -/
theorem g26_t0_a_string_is_valid : valid docs g26 (.obj [("foo", (.str "bar"))]) = true := by decide +kernel

/-- URN base URI with URN and anchor ref: a non-string is invalid (invalid). -/
theorem g26_t1_a_non_string_is_invalid : valid docs g26 (.obj [("foo", (.num (12) 0))]) = false := by decide +kernel


-- § URN ref with nested pointer ref

/-- Schema of the group "URN ref with nested pointer ref". -/
def g27 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed")), ("$defs", (.obj [("foo", (.obj [("$id", (.str "urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed")), ("$defs", (.obj [("bar", (.obj [("type", (.str "string"))]))])), ("$ref", (.str "#/$defs/bar"))]))]))])

/-- URN ref with nested pointer ref: a string is valid (valid). -/
theorem g27_t0_a_string_is_valid : valid docs g27 (.str "bar") = true := by decide +kernel

/-- URN ref with nested pointer ref: a non-string is invalid (invalid). -/
theorem g27_t1_a_non_string_is_invalid : valid docs g27 (.num (12) 0) = false := by decide +kernel


-- § ref to if

/-- Schema of the group "ref to if". -/
def g28 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://example.com/ref/if")), ("if", (.obj [("$id", (.str "http://example.com/ref/if")), ("type", (.str "integer"))]))])

/-- ref to if: a non-integer is invalid due to the $ref (invalid). -/
theorem g28_t0_a_non_integer_is_invalid_due_to_the_ref : valid docs g28 (.str "foo") = false := by decide +kernel

/-- ref to if: an integer is valid (valid). -/
theorem g28_t1_an_integer_is_valid : valid docs g28 (.num (12) 0) = true := by decide +kernel


-- § ref to then

/-- Schema of the group "ref to then". -/
def g29 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://example.com/ref/then")), ("then", (.obj [("$id", (.str "http://example.com/ref/then")), ("type", (.str "integer"))]))])

/-- ref to then: a non-integer is invalid due to the $ref (invalid). -/
theorem g29_t0_a_non_integer_is_invalid_due_to_the_ref : valid docs g29 (.str "foo") = false := by decide +kernel

/-- ref to then: an integer is valid (valid). -/
theorem g29_t1_an_integer_is_valid : valid docs g29 (.num (12) 0) = true := by decide +kernel


-- § ref to else

/-- Schema of the group "ref to else". -/
def g30 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$ref", (.str "http://example.com/ref/else")), ("else", (.obj [("$id", (.str "http://example.com/ref/else")), ("type", (.str "integer"))]))])

/-- ref to else: a non-integer is invalid due to the $ref (invalid). -/
theorem g30_t0_a_non_integer_is_invalid_due_to_the_ref : valid docs g30 (.str "foo") = false := by decide +kernel

/-- ref to else: an integer is valid (valid). -/
theorem g30_t1_an_integer_is_valid : valid docs g30 (.num (12) 0) = true := by decide +kernel


-- § ref with absolute-path-reference

/-- Schema of the group "ref with absolute-path-reference". -/
def g31 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "http://example.com/ref/absref.json")), ("$defs", (.obj [("a", (.obj [("$id", (.str "http://example.com/ref/absref/foobar.json")), ("type", (.str "number"))])), ("b", (.obj [("$id", (.str "http://example.com/absref/foobar.json")), ("type", (.str "string"))]))])), ("$ref", (.str "/absref/foobar.json"))])

/-- ref with absolute-path-reference: a string is valid (valid). -/
theorem g31_t0_a_string_is_valid : valid docs g31 (.str "foo") = true := by decide +kernel

/-- ref with absolute-path-reference: an integer is invalid (invalid). -/
theorem g31_t1_an_integer_is_invalid : valid docs g31 (.num (12) 0) = false := by decide +kernel


-- § $id with file URI still resolves pointers - *nix

/-- Schema of the group "$id with file URI still resolves pointers - *nix". -/
def g32 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "file:///folder/file.json")), ("$defs", (.obj [("foo", (.obj [("type", (.str "number"))]))])), ("$ref", (.str "#/$defs/foo"))])

/-- $id with file URI still resolves pointers - *nix: number is valid (valid). -/
theorem g32_t0_number_is_valid : valid docs g32 (.num (1) 0) = true := by decide +kernel

/-- $id with file URI still resolves pointers - *nix: non-number is invalid (invalid). -/
theorem g32_t1_non_number_is_invalid : valid docs g32 (.str "a") = false := by decide +kernel


-- § $id with file URI still resolves pointers - windows

/-- Schema of the group "$id with file URI still resolves pointers - windows". -/
def g33 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$id", (.str "file:///c:/folder/file.json")), ("$defs", (.obj [("foo", (.obj [("type", (.str "number"))]))])), ("$ref", (.str "#/$defs/foo"))])

/-- $id with file URI still resolves pointers - windows: number is valid (valid). -/
theorem g33_t0_number_is_valid : valid docs g33 (.num (1) 0) = true := by decide +kernel

/-- $id with file URI still resolves pointers - windows: non-number is invalid (invalid). -/
theorem g33_t1_non_number_is_invalid : valid docs g33 (.str "a") = false := by decide +kernel


-- § empty tokens in $ref json-pointer

/-- Schema of the group "empty tokens in $ref json-pointer". -/
def g34 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("$defs", (.obj [("", (.obj [("$defs", (.obj [("", (.obj [("type", (.str "number"))]))]))]))])), ("allOf", (.arr [(.obj [("$ref", (.str "#/$defs//$defs/"))])]))])

/-- empty tokens in $ref json-pointer: number is valid (valid). -/
theorem g34_t0_number_is_valid : valid docs g34 (.num (1) 0) = true := by decide +kernel

/-- empty tokens in $ref json-pointer: non-number is invalid (invalid). -/
theorem g34_t1_non_number_is_invalid : valid docs g34 (.str "a") = false := by decide +kernel


-- § URI reference resolution

/-- A relative `$id` resolves against the nearest enclosing base, not the root. -/
theorem resolve_nearest_parent : resolveL "http://example.com/b/c.json".toList "d.json".toList = "http://example.com/b/d.json".toList := by decide

/-- An absolute-path reference keeps only the scheme and authority of the base. -/
theorem resolve_absolute_path : resolveL "http://example.com/ref/absref.json".toList "/absref/foobar.json".toList = "http://example.com/absref/foobar.json".toList := by decide

/-- A URN is an absolute URI and is used unchanged. -/
theorem resolve_urn : resolveL "http://example.com/x.json".toList "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed".toList = "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed".toList := by decide

/-- A fragment-only reference against a URN base keeps the whole URN, including its q-component. -/
theorem resolve_urn_fragment : resolveL "urn:example:weather?=op=map&lat=39.56".toList "#/$defs/bar".toList = "urn:example:weather?=op=map&lat=39.56#/$defs/bar".toList := by decide

/-- A relative name replaces the last path segment of the base (`tree` from `node`). -/
theorem resolve_sibling : resolveL "http://localhost:1234/draft2020-12/node".toList "tree".toList = "http://localhost:1234/draft2020-12/tree".toList := by decide

/-- `$id` is applied before `$ref`: `int.json` resolves against the schema's own `$id`. -/
theorem resolve_id_before_ref : resolveL "https://example.com/draft2020-12/ref-and-id1/base.json".toList "int.json".toList = "https://example.com/draft2020-12/ref-and-id1/int.json".toList := by decide

/-- A file URI with a Windows drive letter still resolves a fragment reference. -/
theorem resolve_file_windows : resolveL "file:///c:/folder/file.json".toList "#/$defs/foo".toList = "file:///c:/folder/file.json#/$defs/foo".toList := by decide


-- § JSON pointer decoding

/-- `~0` decodes to `~`. -/
theorem ptr_tilde : ptrTokens "/$defs/tilde~0field".toList = ["$defs".toList, "tilde~field".toList] := by decide

/-- `~1` decodes to `/`. -/
theorem ptr_slash : ptrTokens "/$defs/slash~1field".toList = ["$defs".toList, "slash/field".toList] := by decide

/-- `%25` is percent-decoded to `%`. -/
theorem ptr_percent : ptrTokens "/$defs/percent%25field".toList = ["$defs".toList, "percent%field".toList] := by decide

/-- `%22` is percent-decoded to a double quote. -/
theorem ptr_quote : ptrTokens "/$defs/foo%22bar".toList = ["$defs".toList, "foo\"bar".toList] := by decide

/-- Empty pointer tokens are kept and name the member with the empty key. -/
theorem ptr_empty_tokens : ptrTokens "/$defs//$defs/".toList = ["$defs".toList, [], "$defs".toList, []] := by decide


end EinsteinOS.Theory.LocalRefResolution
