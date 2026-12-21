/-!
# MODULE: type_keyword_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/type.json, internal/jsonschema/validate.go, internal/jsonschema/annotations.go, internal/jsonschema/util.go
Formal model of the `type` keyword over the seven JSON types, including `integer` as numbers with zero fractional part and type lists. Every test sentence of type.json is a theorem.

## Source semantics
`integer` accepts numbers whose fractional part is zero, such as `1.0` (`g0_t1_a_float_with_zero_fractional_part_is_an_integer`, `int_one_point_zero`).
`integer` rejects `1.1` and every non-number (`g0_t2_a_float_is_not_an_integer`, `g0_t4_a_string_is_still_not_an_integer_even_if_it_looks_like_one`).
`number` accepts integers and decimals (`g1_t0_an_integer_is_a_number`, `g1_t2_a_float_is_a_number`).
Strings never match numeric types even when they look like numbers (`g0_t4_a_string_is_still_not_an_integer_even_if_it_looks_like_one`, `g1_t4_a_string_is_still_not_a_number_even_if_it_looks_like_one`).
`boolean` accepts only `true` and `false`, not `0` (`g5_t1_zero_is_not_a_boolean`, `g5_t7_true_is_a_boolean`).
`null` accepts only `null`, not `false`, `0` or the empty string (`g6_t2_zero_is_not_null`, `g6_t4_an_empty_string_is_not_null`, `g6_t8_false_is_not_null`, `g6_t9_null_is_null`).
A list of types accepts an instance matching any member (`g7_t0_an_integer_is_valid`, `g7_t1_a_string_is_valid`, `g7_t2_a_float_is_invalid`).

## Form template identifiers
J ↦ JsonValue (Go: reflect.Value / any) ; jeq ↦ json_equal (Go: Equal)
ev ↦ Validator::validate (Go: state.validate) ; Ann ↦ Annotations (Go: annotations)
Ann.u ↦ Annotations::merge (Go: annotations.merge) ; asserts ↦ Validator::checkAssertions
valid ↦ ResolvedSchema::validate (Go: Resolved.Validate) ; docs ↦ RemoteLoader (Go: loadRemote)
tyOk ↦ jsonType (Go: jsonType) ; isInt ↦ Rat::isInteger (Go: big.Rat.IsInt)
-/

namespace EinsteinOS.Theory.TypeKeywordValidation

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


-- § integer type matches integers

/-- Schema of the group "integer type matches integers". -/
def g0 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "integer"))])

/-- integer type matches integers: an integer is an integer (valid). -/
theorem g0_t0_an_integer_is_an_integer : valid docs g0 (.num (1) 0) = true := by decide +kernel

/-- integer type matches integers: a float with zero fractional part is an integer (valid). -/
theorem g0_t1_a_float_with_zero_fractional_part_is_an_integer : valid docs g0 (.num (10) 1) = true := by decide +kernel

/-- integer type matches integers: a float is not an integer (invalid). -/
theorem g0_t2_a_float_is_not_an_integer : valid docs g0 (.num (11) 1) = false := by decide +kernel

/-- integer type matches integers: a string is not an integer (invalid). -/
theorem g0_t3_a_string_is_not_an_integer : valid docs g0 (.str "foo") = false := by decide +kernel

/-- integer type matches integers: a string is still not an integer, even if it looks like one (invalid). -/
theorem g0_t4_a_string_is_still_not_an_integer_even_if_it_looks_like_one : valid docs g0 (.str "1") = false := by decide +kernel

/-- integer type matches integers: an object is not an integer (invalid). -/
theorem g0_t5_an_object_is_not_an_integer : valid docs g0 (.obj []) = false := by decide +kernel

/-- integer type matches integers: an array is not an integer (invalid). -/
theorem g0_t6_an_array_is_not_an_integer : valid docs g0 (.arr []) = false := by decide +kernel

/-- integer type matches integers: a boolean is not an integer (invalid). -/
theorem g0_t7_a_boolean_is_not_an_integer : valid docs g0 (.bool true) = false := by decide +kernel

/-- integer type matches integers: null is not an integer (invalid). -/
theorem g0_t8_null_is_not_an_integer : valid docs g0 .null = false := by decide +kernel


-- § number type matches numbers

/-- Schema of the group "number type matches numbers". -/
def g1 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "number"))])

/-- number type matches numbers: an integer is a number (valid). -/
theorem g1_t0_an_integer_is_a_number : valid docs g1 (.num (1) 0) = true := by decide +kernel

/-- number type matches numbers: a float with zero fractional part is a number (and an integer) (valid). -/
theorem g1_t1_a_float_with_zero_fractional_part_is_a_number_and_an_integer : valid docs g1 (.num (10) 1) = true := by decide +kernel

/-- number type matches numbers: a float is a number (valid). -/
theorem g1_t2_a_float_is_a_number : valid docs g1 (.num (11) 1) = true := by decide +kernel

/-- number type matches numbers: a string is not a number (invalid). -/
theorem g1_t3_a_string_is_not_a_number : valid docs g1 (.str "foo") = false := by decide +kernel

/-- number type matches numbers: a string is still not a number, even if it looks like one (invalid). -/
theorem g1_t4_a_string_is_still_not_a_number_even_if_it_looks_like_one : valid docs g1 (.str "1") = false := by decide +kernel

/-- number type matches numbers: an object is not a number (invalid). -/
theorem g1_t5_an_object_is_not_a_number : valid docs g1 (.obj []) = false := by decide +kernel

/-- number type matches numbers: an array is not a number (invalid). -/
theorem g1_t6_an_array_is_not_a_number : valid docs g1 (.arr []) = false := by decide +kernel

/-- number type matches numbers: a boolean is not a number (invalid). -/
theorem g1_t7_a_boolean_is_not_a_number : valid docs g1 (.bool true) = false := by decide +kernel

/-- number type matches numbers: null is not a number (invalid). -/
theorem g1_t8_null_is_not_a_number : valid docs g1 .null = false := by decide +kernel


-- § string type matches strings

/-- Schema of the group "string type matches strings". -/
def g2 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "string"))])

/-- string type matches strings: 1 is not a string (invalid). -/
theorem g2_t0_1_is_not_a_string : valid docs g2 (.num (1) 0) = false := by decide +kernel

/-- string type matches strings: a float is not a string (invalid). -/
theorem g2_t1_a_float_is_not_a_string : valid docs g2 (.num (11) 1) = false := by decide +kernel

/-- string type matches strings: a string is a string (valid). -/
theorem g2_t2_a_string_is_a_string : valid docs g2 (.str "foo") = true := by decide +kernel

/-- string type matches strings: a string is still a string, even if it looks like a number (valid). -/
theorem g2_t3_a_string_is_still_a_string_even_if_it_looks_like_a_number : valid docs g2 (.str "1") = true := by decide +kernel

/-- string type matches strings: an empty string is still a string (valid). -/
theorem g2_t4_an_empty_string_is_still_a_string : valid docs g2 (.str "") = true := by decide +kernel

/-- string type matches strings: an object is not a string (invalid). -/
theorem g2_t5_an_object_is_not_a_string : valid docs g2 (.obj []) = false := by decide +kernel

/-- string type matches strings: an array is not a string (invalid). -/
theorem g2_t6_an_array_is_not_a_string : valid docs g2 (.arr []) = false := by decide +kernel

/-- string type matches strings: a boolean is not a string (invalid). -/
theorem g2_t7_a_boolean_is_not_a_string : valid docs g2 (.bool true) = false := by decide +kernel

/-- string type matches strings: null is not a string (invalid). -/
theorem g2_t8_null_is_not_a_string : valid docs g2 .null = false := by decide +kernel


-- § object type matches objects

/-- Schema of the group "object type matches objects". -/
def g3 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "object"))])

/-- object type matches objects: an integer is not an object (invalid). -/
theorem g3_t0_an_integer_is_not_an_object : valid docs g3 (.num (1) 0) = false := by decide +kernel

/-- object type matches objects: a float is not an object (invalid). -/
theorem g3_t1_a_float_is_not_an_object : valid docs g3 (.num (11) 1) = false := by decide +kernel

/-- object type matches objects: a string is not an object (invalid). -/
theorem g3_t2_a_string_is_not_an_object : valid docs g3 (.str "foo") = false := by decide +kernel

/-- object type matches objects: an object is an object (valid). -/
theorem g3_t3_an_object_is_an_object : valid docs g3 (.obj []) = true := by decide +kernel

/-- object type matches objects: an array is not an object (invalid). -/
theorem g3_t4_an_array_is_not_an_object : valid docs g3 (.arr []) = false := by decide +kernel

/-- object type matches objects: a boolean is not an object (invalid). -/
theorem g3_t5_a_boolean_is_not_an_object : valid docs g3 (.bool true) = false := by decide +kernel

/-- object type matches objects: null is not an object (invalid). -/
theorem g3_t6_null_is_not_an_object : valid docs g3 .null = false := by decide +kernel


-- § array type matches arrays

/-- Schema of the group "array type matches arrays". -/
def g4 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "array"))])

/-- array type matches arrays: an integer is not an array (invalid). -/
theorem g4_t0_an_integer_is_not_an_array : valid docs g4 (.num (1) 0) = false := by decide +kernel

/-- array type matches arrays: a float is not an array (invalid). -/
theorem g4_t1_a_float_is_not_an_array : valid docs g4 (.num (11) 1) = false := by decide +kernel

/-- array type matches arrays: a string is not an array (invalid). -/
theorem g4_t2_a_string_is_not_an_array : valid docs g4 (.str "foo") = false := by decide +kernel

/-- array type matches arrays: an object is not an array (invalid). -/
theorem g4_t3_an_object_is_not_an_array : valid docs g4 (.obj []) = false := by decide +kernel

/-- array type matches arrays: an array is an array (valid). -/
theorem g4_t4_an_array_is_an_array : valid docs g4 (.arr []) = true := by decide +kernel

/-- array type matches arrays: a boolean is not an array (invalid). -/
theorem g4_t5_a_boolean_is_not_an_array : valid docs g4 (.bool true) = false := by decide +kernel

/-- array type matches arrays: null is not an array (invalid). -/
theorem g4_t6_null_is_not_an_array : valid docs g4 .null = false := by decide +kernel


-- § boolean type matches booleans

/-- Schema of the group "boolean type matches booleans". -/
def g5 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "boolean"))])

/-- boolean type matches booleans: an integer is not a boolean (invalid). -/
theorem g5_t0_an_integer_is_not_a_boolean : valid docs g5 (.num (1) 0) = false := by decide +kernel

/-- boolean type matches booleans: zero is not a boolean (invalid). -/
theorem g5_t1_zero_is_not_a_boolean : valid docs g5 (.num (0) 0) = false := by decide +kernel

/-- boolean type matches booleans: a float is not a boolean (invalid). -/
theorem g5_t2_a_float_is_not_a_boolean : valid docs g5 (.num (11) 1) = false := by decide +kernel

/-- boolean type matches booleans: a string is not a boolean (invalid). -/
theorem g5_t3_a_string_is_not_a_boolean : valid docs g5 (.str "foo") = false := by decide +kernel

/-- boolean type matches booleans: an empty string is not a boolean (invalid). -/
theorem g5_t4_an_empty_string_is_not_a_boolean : valid docs g5 (.str "") = false := by decide +kernel

/-- boolean type matches booleans: an object is not a boolean (invalid). -/
theorem g5_t5_an_object_is_not_a_boolean : valid docs g5 (.obj []) = false := by decide +kernel

/-- boolean type matches booleans: an array is not a boolean (invalid). -/
theorem g5_t6_an_array_is_not_a_boolean : valid docs g5 (.arr []) = false := by decide +kernel

/-- boolean type matches booleans: true is a boolean (valid). -/
theorem g5_t7_true_is_a_boolean : valid docs g5 (.bool true) = true := by decide +kernel

/-- boolean type matches booleans: false is a boolean (valid). -/
theorem g5_t8_false_is_a_boolean : valid docs g5 (.bool false) = true := by decide +kernel

/-- boolean type matches booleans: null is not a boolean (invalid). -/
theorem g5_t9_null_is_not_a_boolean : valid docs g5 .null = false := by decide +kernel


-- § null type matches only the null object

/-- Schema of the group "null type matches only the null object". -/
def g6 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.str "null"))])

/-- null type matches only the null object: an integer is not null (invalid). -/
theorem g6_t0_an_integer_is_not_null : valid docs g6 (.num (1) 0) = false := by decide +kernel

/-- null type matches only the null object: a float is not null (invalid). -/
theorem g6_t1_a_float_is_not_null : valid docs g6 (.num (11) 1) = false := by decide +kernel

/-- null type matches only the null object: zero is not null (invalid). -/
theorem g6_t2_zero_is_not_null : valid docs g6 (.num (0) 0) = false := by decide +kernel

/-- null type matches only the null object: a string is not null (invalid). -/
theorem g6_t3_a_string_is_not_null : valid docs g6 (.str "foo") = false := by decide +kernel

/-- null type matches only the null object: an empty string is not null (invalid). -/
theorem g6_t4_an_empty_string_is_not_null : valid docs g6 (.str "") = false := by decide +kernel

/-- null type matches only the null object: an object is not null (invalid). -/
theorem g6_t5_an_object_is_not_null : valid docs g6 (.obj []) = false := by decide +kernel

/-- null type matches only the null object: an array is not null (invalid). -/
theorem g6_t6_an_array_is_not_null : valid docs g6 (.arr []) = false := by decide +kernel

/-- null type matches only the null object: true is not null (invalid). -/
theorem g6_t7_true_is_not_null : valid docs g6 (.bool true) = false := by decide +kernel

/-- null type matches only the null object: false is not null (invalid). -/
theorem g6_t8_false_is_not_null : valid docs g6 (.bool false) = false := by decide +kernel

/-- null type matches only the null object: null is null (valid). -/
theorem g6_t9_null_is_null : valid docs g6 .null = true := by decide +kernel


-- § multiple types can be specified in an array

/-- Schema of the group "multiple types can be specified in an array". -/
def g7 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.arr [(.str "integer"), (.str "string")]))])

/-- multiple types can be specified in an array: an integer is valid (valid). -/
theorem g7_t0_an_integer_is_valid : valid docs g7 (.num (1) 0) = true := by decide +kernel

/-- multiple types can be specified in an array: a string is valid (valid). -/
theorem g7_t1_a_string_is_valid : valid docs g7 (.str "foo") = true := by decide +kernel

/-- multiple types can be specified in an array: a float is invalid (invalid). -/
theorem g7_t2_a_float_is_invalid : valid docs g7 (.num (11) 1) = false := by decide +kernel

/-- multiple types can be specified in an array: an object is invalid (invalid). -/
theorem g7_t3_an_object_is_invalid : valid docs g7 (.obj []) = false := by decide +kernel

/-- multiple types can be specified in an array: an array is invalid (invalid). -/
theorem g7_t4_an_array_is_invalid : valid docs g7 (.arr []) = false := by decide +kernel

/-- multiple types can be specified in an array: a boolean is invalid (invalid). -/
theorem g7_t5_a_boolean_is_invalid : valid docs g7 (.bool true) = false := by decide +kernel

/-- multiple types can be specified in an array: null is invalid (invalid). -/
theorem g7_t6_null_is_invalid : valid docs g7 .null = false := by decide +kernel


-- § type as array with one item

/-- Schema of the group "type as array with one item". -/
def g8 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.arr [(.str "string")]))])

/-- type as array with one item: string is valid (valid). -/
theorem g8_t0_string_is_valid : valid docs g8 (.str "foo") = true := by decide +kernel

/-- type as array with one item: number is invalid (invalid). -/
theorem g8_t1_number_is_invalid : valid docs g8 (.num (123) 0) = false := by decide +kernel


-- § type: array or object

/-- Schema of the group "type: array or object". -/
def g9 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.arr [(.str "array"), (.str "object")]))])

/-- type: array or object: array is valid (valid). -/
theorem g9_t0_array_is_valid : valid docs g9 (.arr [(.num (1) 0), (.num (2) 0), (.num (3) 0)]) = true := by decide +kernel

/-- type: array or object: object is valid (valid). -/
theorem g9_t1_object_is_valid : valid docs g9 (.obj [("foo", (.num (123) 0))]) = true := by decide +kernel

/-- type: array or object: number is invalid (invalid). -/
theorem g9_t2_number_is_invalid : valid docs g9 (.num (123) 0) = false := by decide +kernel

/-- type: array or object: string is invalid (invalid). -/
theorem g9_t3_string_is_invalid : valid docs g9 (.str "foo") = false := by decide +kernel

/-- type: array or object: null is invalid (invalid). -/
theorem g9_t4_null_is_invalid : valid docs g9 .null = false := by decide +kernel


-- § type: array, object or null

/-- Schema of the group "type: array, object or null". -/
def g10 : J := (.obj [("$schema", (.str "https://json-schema.org/draft/2020-12/schema")), ("type", (.arr [(.str "array"), (.str "object"), (.str "null")]))])

/-- type: array, object or null: array is valid (valid). -/
theorem g10_t0_array_is_valid : valid docs g10 (.arr [(.num (1) 0), (.num (2) 0), (.num (3) 0)]) = true := by decide +kernel

/-- type: array, object or null: object is valid (valid). -/
theorem g10_t1_object_is_valid : valid docs g10 (.obj [("foo", (.num (123) 0))]) = true := by decide +kernel

/-- type: array, object or null: null is valid (valid). -/
theorem g10_t2_null_is_valid : valid docs g10 .null = true := by decide +kernel

/-- type: array, object or null: number is invalid (invalid). -/
theorem g10_t3_number_is_invalid : valid docs g10 (.num (123) 0) = false := by decide +kernel

/-- type: array, object or null: string is invalid (invalid). -/
theorem g10_t4_string_is_invalid : valid docs g10 (.str "foo") = false := by decide +kernel


-- § Numbers

/-- `1.0` (encoded as `10/10^1`) is an integer and `1.1` is not. -/
theorem int_one_point_zero : (isInt 10 1 && !isInt 11 1) = true := by decide


end EinsteinOS.Theory.TypeKeywordValidation
