/-!
# MODULE: dynamic_ref_resolution
SOURCES: internal/jsonschema/testdata/draft2020-12/dynamicRef.json
Theory of `$dynamicRef`/`$dynamicAnchor`: static resolution, the bookending rule, and dynamic-scope search (outermost resource first), including interaction with `$ref`, `if/then/else` and `unevaluatedProperties`.

## Source semantics
- `$dynamicRef` is first resolved exactly like `$ref`. If its fragment is a plain name and the statically resolved schema declares a `$dynamicAnchor` of that name (the *bookend*), the target is replaced by the first schema in the dynamic scope (outermost resource first) that declares a `$dynamicAnchor` of that name; otherwise it behaves as `$ref`.
- `$anchor` of the same name never participates in dynamic resolution; a JSON-pointer fragment never triggers it.
- The dynamic scope is the sequence of schema resources entered during evaluation; following a reference enters the target's own resource (intermediate resources that are never entered are skipped), and leaving a subschema leaves its scope.
- `unevaluatedProperties` sees properties evaluated through `$ref`/`$dynamicRef`.
- Remote documents `tree.json`, `extendible-dynamic-ref.json`, `detached-dynamicref.json` (internal/jsonschema/testdata/remotes/draft2020-12, verbatim) are preloaded as `REMOTES`.

## Form template identifiers
Go `Schema` (internal/jsonschema/schema.go) → `Sch`; JSON instance (`any`) → `J`;
`ID`/`Anchor`/`DynamicAnchor`/`Ref`/`DynamicRef`/`Defs` → `id_`/`anchor`/`dynAnchor`/`ref`/`dynRef`/`defs`;
`Types` → `type`; `Not`/`If`/`Then`/`Else`/`Default` → `not_`/`if_`/`then_`/`else_`/`default_`;
every other keyword keeps its JSON/Go name in lowerCamelCase. Schema-compilation (resolve.go) → `walk`/`mkCtx`;
validation (validate.go) → `ev`/`valid`; evaluated-property annotations (annotations.go) → the `List String`
carried in `ev`'s result. C++ port: `struct Schema`, `class Resolver`, `Validator::validate(const Json&)`.
-/

namespace EinsteinOS.JsonSchema.DynamicRefResolution

-- § Core model: JSON instances, schemas, and the 2020-12 evaluator
-- (self-contained; every module of this chunk carries an identical copy so
--  each file verifies in isolation)

/-- A JSON instance. Numbers are exact decimals: `num m e` denotes `m · 10^(-e)`,
so `1`, `1.0` and `10e-1` are all the same mathematical value (JSON Schema
compares numbers by value, never by spelling). -/
inductive J where
  | null
  | bool (b : Bool)
  | num (m : Int) (e : Nat)
  | str (s : String)
  | arr (xs : List J)
  | obj (kv : List (String × J))

/-- The seven JSON Schema simple types (`$defs/simpleTypes` of the validation
vocabulary meta-schema). -/
inductive Ty where
  | array | boolean | integer | null | number | object | string
  deriving DecidableEq

/-- A schema object. Every keyword is optional; an absent keyword imposes no
constraint. `isFalse` encodes the boolean schema `false`; the boolean schema
`true` is the empty schema `{}`. Decimal keyword arguments are `(m, e)` pairs as
in `J.num`. Field names follow the Go `Schema` struct (`ID`, `Ref`, `Defs`, …). -/
structure Sch where
  isFalse : Bool := false
  id_ : Option String := none
  anchor : Option String := none
  dynAnchor : Option String := none
  ref : Option String := none
  dynRef : Option String := none
  defs : List (String × Sch) := []
  type : Option (List Ty) := none
  const : Option J := none
  enum : Option (List J) := none
  multipleOf : Option (Int × Nat) := none
  maximum : Option (Int × Nat) := none
  exclusiveMaximum : Option (Int × Nat) := none
  minimum : Option (Int × Nat) := none
  exclusiveMinimum : Option (Int × Nat) := none
  maxLength : Option Nat := none
  minLength : Option Nat := none
  pattern : Option String := none
  maxItems : Option Nat := none
  minItems : Option Nat := none
  uniqueItems : Bool := false
  maxContains : Option Nat := none
  minContains : Option Nat := none
  maxProperties : Option Nat := none
  minProperties : Option Nat := none
  required : List String := []
  dependentRequired : List (String × List String) := []
  properties : List (String × Sch) := []
  patternProperties : List (String × Sch) := []
  additionalProperties : Option Sch := none
  propertyNames : Option Sch := none
  allOf : List Sch := []
  anyOf : Option (List Sch) := none
  oneOf : Option (List Sch) := none
  not_ : Option Sch := none
  if_ : Option Sch := none
  then_ : Option Sch := none
  else_ : Option Sch := none
  items : Option Sch := none
  contains : Option Sch := none
  dependentSchemas : List (String × Sch) := []
  unevaluatedProperties : Option Sch := none
  default_ : Option J := none
  format : Option String := none

/-- The boolean schema `true`: the empty schema. -/
def T : Sch := {}
/-- The boolean schema `false`. -/
def F : Sch := { isFalse := true }

/-- `10^e` as an integer. -/
def p10 (e : Nat) : Int := (10 : Int) ^ e
/-- Decimal `≤`. -/
def dle (a b : Int × Nat) : Bool := decide (a.1 * p10 b.2 ≤ b.1 * p10 a.2)
/-- Decimal `<`. -/
def dlt (a b : Int × Nat) : Bool := decide (a.1 * p10 b.2 < b.1 * p10 a.2)
/-- A decimal is an integer iff it has no fractional part (`1.0` is an integer). -/
def isInt (m : Int) (e : Nat) : Bool := m % p10 e == 0
/-- `m·10^-e` is an integer multiple of the positive decimal `k`. -/
def multOf (m : Int) (e : Nat) (k : Int × Nat) : Bool :=
  (m * p10 k.2) % (k.1 * p10 e) == 0

/-- Structural JSON equality (fuelled): numbers by value, objects ignore member
order, and values of different JSON types are never equal (`false ≠ 0`). -/
def jeq : Nat → J → J → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num m e, .num m' e' => m * p10 e' == m' * p10 e
  | _+1, .str a, .str b => a == b
  | n+1, .arr xs, .arr ys =>
      xs.length == ys.length && (List.zip xs ys).all (fun p => jeq n p.1 p.2)
  | n+1, .obj a, .obj b =>
      a.length == b.length &&
        a.all (fun p => match b.lookup p.1 with
                        | some y => jeq n p.2 y
                        | none => false)
  | _, _, _ => false

/-- Instance-type membership; `integer` is the subset of `number` with zero
fractional part. -/
def hasTy : J → Ty → Bool
  | .null, .null => true
  | .bool _, .boolean => true
  | .num _ _, .number => true
  | .num m e, .integer => isInt m e
  | .str _, .string => true
  | .arr _, .array => true
  | .obj _, .object => true
  | _, _ => false

/-- List-prefix test. -/
def isPre : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPre as bs
/-- List-infix test. -/
def isInf (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => isPre p (c :: cs) || isInf p cs
/-- The regex fragment used by `patternProperties` here: `^lit` anchors at the
start, otherwise the literal may occur anywhere (ECMA-262 `search` semantics). -/
def pmatch (pat key : String) : Bool :=
  match pat.toList with
  | '^' :: p => isPre p key.toList
  | p => isInf p key.toList

/-- Split a URI reference at its first `#`. -/
def splitHash : List Char → List Char × List Char
  | [] => ([], [])
  | '#' :: r => ([], r)
  | c :: r => let x := splitHash r; (c :: x.1, x.2)
/-- Base "directory": everything up to and including the last `/`. -/
def dirOf (b : List Char) : List Char := (b.reverse.dropWhile (· != '/')).reverse
/-- Resolve a fragment-free reference against a base URI (RFC 3986 subset used
by the suite: absolute URIs and last-segment-relative paths). -/
def resolveId (base r : List Char) : List Char :=
  if isInf [':', '/', '/'] r then r else dirOf base ++ r
/-- Resolve a reference to the registry key `uri#fragment`. -/
def resolve (base r : List Char) : List Char :=
  let x := splitHash r
  (if x.1.isEmpty then base else resolveId base x.1) ++ '#' :: x.2

/-- A registry entry: the key `uri#fragment`, the base URI in effect where the
node occurs (its parent's), and the node. -/
structure Ent where
  key : List Char
  base : List Char
  sch : Sch
/-- A `$dynamicAnchor` declaration: the schema resource that declares it. -/
structure Dyn where
  res : List Char
  name : List Char
  base : List Char
  sch : Sch
/-- The compiled schema registry (static anchors/pointers + dynamic anchors). -/
structure Ctx where
  ents : List Ent := []
  dyns : List Dyn := []

def Ctx.join (a b : Ctx) : Ctx := ⟨a.ents ++ b.ents, a.dyns ++ b.dyns⟩
def Ctx.find (cx : Ctx) (k : List Char) : Option Ent := cx.ents.find? (fun e => e.key == k)
def Ctx.dynIn (cx : Ctx) (r a : List Char) : Option Dyn :=
  cx.dyns.find? (fun d => d.res == r && d.name == a)

def idx {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: idx (i+1) xs

/-- Every direct subschema with its JSON-pointer step. -/
def children (s : Sch) : List (List Char × Sch) :=
  let named (kw : String) (xs : List (String × Sch)) :=
    xs.map (fun p => ('/' :: kw.toList ++ '/' :: p.1.toList, p.2))
  let one (kw : String) (o : Option Sch) :=
    match o with | some t => [('/' :: kw.toList, t)] | none => []
  let many (kw : String) (xs : List Sch) :=
    (idx 0 xs).map (fun p => ('/' :: kw.toList ++ '/' :: Nat.toDigits 10 p.1, p.2))
  named "$defs" s.defs ++ named "properties" s.properties ++
  named "patternProperties" s.patternProperties ++
  named "dependentSchemas" s.dependentSchemas ++
  many "allOf" s.allOf ++ many "anyOf" (s.anyOf.getD []) ++ many "oneOf" (s.oneOf.getD []) ++
  one "additionalProperties" s.additionalProperties ++ one "propertyNames" s.propertyNames ++
  one "not" s.not_ ++ one "if" s.if_ ++ one "then" s.then_ ++ one "else" s.else_ ++
  one "items" s.items ++ one "contains" s.contains ++
  one "unevaluatedProperties" s.unevaluatedProperties

/-- Compile a schema document into the registry: each `$id` opens a schema
resource (resolved against the enclosing base); every node is addressable by
JSON pointer within its resource; `$anchor` and `$dynamicAnchor` both register a
plain-name fragment, and `$dynamicAnchor` additionally records a dynamic anchor
owned by its resource. -/
def walk : Nat → List Char → List Char → Sch → Ctx
  | 0, _, _, _ => {}
  | n+1, pb, ptr, s =>
    let eff := match s.id_ with | some i => resolveId pb i.toList | none => pb
    let here := if s.id_.isSome then [] else ptr
    let own : List Ent :=
      ⟨eff ++ '#' :: here, pb, s⟩ ::
      ((if s.id_.isSome then [⟨pb ++ '#' :: ptr, pb, s⟩] else []) ++
       (match s.anchor with | some a => [⟨eff ++ '#' :: a.toList, pb, s⟩] | none => []) ++
       (match s.dynAnchor with | some a => [⟨eff ++ '#' :: a.toList, pb, s⟩] | none => []))
    let dy : List Dyn :=
      match s.dynAnchor with | some a => [⟨eff, a.toList, pb, s⟩] | none => []
    (children s).foldl (fun acc p => acc.join (walk n eff (here ++ p.1) p.2)) ⟨own, dy⟩

/-- Conjunction of applicator results; annotations (evaluated property names)
are unioned. -/
def allOpt : List (Option (List String)) → Option (List String)
  | [] => some []
  | none :: _ => none
  | some a :: rs => (allOpt rs).map (a ++ ·)

/-- The 2020-12 evaluator. Returns `none` when the instance is invalid and
`some names` when valid, `names` being the object members evaluated by this
schema (the annotation consumed by `unevaluatedProperties`). `sc` is the dynamic
scope (schema resources entered, outermost first); `pb` the parent base URI. -/
def ev : Nat → Ctx → List (List Char) → List Char → Sch → J → Option (List String)
  | 0, _, _, _, _, _ => none
  | n+1, cx, sc0, pb, s, j =>
    if s.isFalse then none else
    let b := match s.id_ with | some i => resolveId pb i.toList | none => pb
    let sc := if s.id_.isSome then sc0 ++ [b] else sc0
    let go : Sch → J → Option (List String) := fun t x => ev n cx sc b t x
    -- following a reference enters the target's own schema resource: a target
    -- with `$id` pushes itself; otherwise its enclosing resource is pushed
    let enter : List Char → Sch → List (List Char) := fun eb t =>
      if t.id_.isSome then sc else sc ++ [eb]
    let jump : Ent → Option (List String) := fun e => ev n cx (enter e.base e.sch) e.base e.sch j
    -- assertions
    let okType := match s.type with | none => true | some ts => ts.any (hasTy j)
    let okConst := match s.const with | none => true | some c => jeq 64 c j
    let okEnum := match s.enum with | none => true | some cs => cs.any (fun c => jeq 64 c j)
    let okNum := match j with
      | .num m e =>
        (match s.multipleOf with | none => true | some k => multOf m e k) &&
        (match s.maximum with | none => true | some k => dle (m, e) k) &&
        (match s.exclusiveMaximum with | none => true | some k => dlt (m, e) k) &&
        (match s.minimum with | none => true | some k => dle k (m, e)) &&
        (match s.exclusiveMinimum with | none => true | some k => dlt k (m, e))
      | _ => true
    let okStr := match j with
      | .str t =>
        (match s.maxLength with | none => true | some k => decide (t.toList.length ≤ k)) &&
        (match s.minLength with | none => true | some k => decide (k ≤ t.toList.length))
      | _ => true
    -- in-place applicators
    let rRef : Option (List String) := match s.ref with
      | none => some []
      | some r => match cx.find (resolve b r.toList) with
        | none => none
        | some e => jump e
    let rDyn : Option (List String) := match s.dynRef with
      | none => some []
      | some r =>
        match cx.find (resolve b r.toList) with
        | none => none
        | some e =>
          let frag := (splitHash r.toList).2
          let bookend := !frag.isEmpty && frag.head? != some '/' &&
            (match e.sch.dynAnchor with | some a => a.toList == frag | none => false)
          if bookend then
            match sc.findSome? (fun r' => cx.dynIn r' frag) with
            | some d => ev n cx (enter d.base d.sch) d.base d.sch j
            | none => jump e
          else jump e
    let rAll := allOpt (s.allOf.map (go · j))
    let rAny : Option (List String) := match s.anyOf with
      | none => some []
      | some ts => let rs := ts.filterMap (go · j)
                   if rs.isEmpty then none else some rs.flatten
    let rOne : Option (List String) := match s.oneOf with
      | none => some []
      | some ts => match ts.filterMap (go · j) with
                   | [a] => some a
                   | _ => none
    let rNot : Option (List String) := match s.not_ with
      | none => some []
      | some t => match go t j with | some _ => none | none => some []
    let rIf : Option (List String) := match s.if_ with
      | none => some []
      | some t => match go t j with
        | some a => (match s.then_ with | none => some [] | some u => go u j).map (a ++ ·)
        | none => match s.else_ with | none => some [] | some u => go u j
    let rArr : Option (List String) := match j with
      | .arr xs =>
        let okSize :=
          (match s.maxItems with | none => true | some k => decide (xs.length ≤ k)) &&
          (match s.minItems with | none => true | some k => decide (k ≤ xs.length))
        let okUniq := !s.uniqueItems ||
          (idx 0 xs).all (fun p => (idx 0 xs).all (fun q => p.1 == q.1 || !jeq 64 p.2 q.2))
        let okItems := match s.items with
          | none => true | some t => xs.all (fun x => (go t x).isSome)
        let okCont := match s.contains with
          | none => true
          | some t =>
            let c := (xs.filter (fun x => (go t x).isSome)).length
            decide (s.minContains.getD 1 ≤ c) &&
              (match s.maxContains with | none => true | some k => decide (c ≤ k))
        if okSize && okUniq && okItems && okCont then some [] else none
      | _ => some []
    let rObj : Option (List String) := match j with
      | .obj kv =>
        let keys := kv.map (·.1)
        let inProps := fun (k : String) => s.properties.any (·.1 == k)
        let inPat := fun (k : String) => s.patternProperties.any (fun p => pmatch p.1 k)
        let okSize :=
          (match s.maxProperties with | none => true | some k => decide (kv.length ≤ k)) &&
          (match s.minProperties with | none => true | some k => decide (k ≤ kv.length))
        let okReq := s.required.all (keys.contains ·)
        let okDep := s.dependentRequired.all (fun p => !keys.contains p.1 || p.2.all (keys.contains ·))
        let okProps := kv.all (fun p => match s.properties.lookup p.1 with
          | some t => (go t p.2).isSome | none => true)
        let okPat := kv.all (fun p => s.patternProperties.all (fun q => !pmatch q.1 p.1 || (go q.2 p.2).isSome))
        let okAddl := match s.additionalProperties with
          | none => true
          | some t => kv.all (fun p => inProps p.1 || inPat p.1 || (go t p.2).isSome)
        let okNames := match s.propertyNames with
          | none => true | some t => keys.all (fun k => (go t (.str k)).isSome)
        if okSize && okReq && okDep && okProps && okPat && okAddl && okNames then
          some (keys.filter (fun k => inProps k || inPat k || s.additionalProperties.isSome))
        else none
      | _ => some []
    let rDepS : Option (List String) := match j with
      | .obj kv => allOpt ((s.dependentSchemas.filter (fun p => (kv.map (·.1)).contains p.1)).map (go ·.2 j))
      | _ => some []
    if okType && okConst && okEnum && okNum && okStr then
      match allOpt [rRef, rDyn, rAll, rAny, rOne, rNot, rIf, rArr, rObj, rDepS] with
      | none => none
      | some ann =>
        match j, s.unevaluatedProperties with
        | .obj kv, some t =>
          if kv.all (fun p => ann.contains p.1 || (go t p.2).isSome)
          then some (kv.map (·.1)) else none
        | _, _ => some ann
    else none

/-- Evaluation fuel: bounds recursion depth (schema nesting + reference hops). -/
def FUEL : Nat := 48

/-- Build the registry from the root document and the remote documents it may
reference. -/
def mkCtx (docs : List Sch) : Ctx :=
  docs.foldl (fun acc d => acc.join (walk FUEL [] [] d)) {}

/-- Top-level validity of instance `j` against root schema `root`, with `remotes`
preloaded (the suite's `http://localhost:1234/` documents). -/
def valid (remotes : List Sch) (root : Sch) (j : J) : Bool :=
  (ev FUEL (mkCtx (root :: remotes)) [] [] root j).isSome

-- § Core lemmas

/-- Conjunction of applicator results succeeds iff every result succeeds. -/
theorem allOpt_isSome (l : List (Option (List String))) :
    (allOpt l).isSome = l.all (·.isSome) := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [allOpt, ih]

/-- Disjunction of applicator results: some branch succeeds iff the list of
successful results is non-empty. -/
theorem filterMap_isEmpty {α : Type} (ts : List α) (f : α → Option (List String)) :
    (ts.filterMap f).isEmpty = !(ts.any (fun t => (f t).isSome)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases h : f t <;> simp_all

/-- The boolean schema `false` rejects every instance at every fuel level. -/
theorem false_rejects (n : Nat) (cx : Ctx) (sc : List (List Char)) (b : List Char) (j : J) :
    ev (n+1) cx sc b F j = none := rfl

/-- The empty schema `{}` (boolean schema `true`) accepts every instance. -/
theorem true_accepts (n : Nat) (cx : Ctx) (sc : List (List Char)) (b : List Char) (j : J) :
    (ev (n+1) cx sc b T j).isSome = true := by
  cases j <;> simp [ev, T, allOpt]

/-- Filtering by the constantly-false predicate yields the empty list. -/
theorem filter_const_false {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.filter, ih]

/-- Remote documents preloaded for this module. -/
def REMOTES : List Sch := [{ id_ := some "http://localhost:1234/draft2020-12/tree.json", dynAnchor := some "node", type := some [.object], properties := [("data", T), ("children", { type := some [.array], items := some { dynRef := some "#node" } })] },
  { id_ := some "http://localhost:1234/draft2020-12/extendible-dynamic-ref.json", type := some [.object], properties := [("elements", { type := some [.array], items := some { dynRef := some "#elements" } })], required := ["elements"], additionalProperties := some F, defs := [("elements", { dynAnchor := some "elements" })] },
  { id_ := some "http://localhost:1234/draft2020-12/detached-dynamicref.json", defs := [("foo", { dynRef := some "#detached" }), ("detached", { dynAnchor := some "detached", type := some [.integer] })] }]

-- § Laws (specification sentences, for all instances)

/-- A `$dynamicRef` whose static resolution fails makes the instance invalid. -/
theorem unresolved_dynamicRef_fails (n : Nat) (cx : Ctx) (sc : List (List Char)) (b : List Char) (r : String) (j : J)
    (h : cx.find (resolve b r.toList) = none) : ev (n+1) cx sc b { dynRef := some r } j = none := by
  cases j <;> simp [ev, h, allOpt]

/-- The dynamic-scope search returns the outermost resource that declares the anchor. -/
theorem dynamic_scope_outermost_first (cx : Ctx) (r : List Char) (rs : List (List Char)) (a : List Char)
    (d : Dyn) (h : cx.dynIn r a = some d) : (r :: rs).findSome? (fun r' => cx.dynIn r' a) = some d := by
  simp [List.findSome?, h]

-- § g01: A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor

/-- Schema of group 1: A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor. -/
def S_g01 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamicRef-dynamicAnchor-same-schema/root",
    type := some [.array],
    items := some { dynRef := some "#items" },
    defs := [("foo", { dynAnchor := some "items", type := some [.string] })] }

/-- Instances and expected outcomes of group 1. -/
def cases_g01 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.str "bar")]), true),
   ((.arr [(.str "foo"), (.num 42 0)]), false)]

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor. 
Every listed instance has exactly the expected outcome. -/
theorem g01_a_dynamicref_to_a_dynamicanchor_in_the_same_sche :
    (cases_g01).all (fun c => valid REMOTES S_g01 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid (expected: valid). -/
theorem g01_t1_an_array_of_strings_is_valid :
    valid REMOTES S_g01
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid (expected: invalid). -/
theorem g01_t2_an_array_containing_non_strings_is_invalid :
    valid REMOTES S_g01
      (.arr [(.str "foo"), (.num 42 0)]) = false := by decide +kernel

-- § g02: A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor

/-- Schema of group 2: A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor. -/
def S_g02 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamicRef-anchor-same-schema/root",
    type := some [.array],
    items := some { dynRef := some "#items" },
    defs := [("foo", { anchor := some "items", type := some [.string] })] }

/-- Instances and expected outcomes of group 2. -/
def cases_g02 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.str "bar")]), true),
   ((.arr [(.str "foo"), (.num 42 0)]), false)]

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor. 
Every listed instance has exactly the expected outcome. -/
theorem g02_a_dynamicref_to_an_anchor_in_the_same_schema_res :
    (cases_g02).all (fun c => valid REMOTES S_g02 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid (expected: valid). -/
theorem g02_t1_an_array_of_strings_is_valid :
    valid REMOTES S_g02
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef to an $anchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid (expected: invalid). -/
theorem g02_t2_an_array_containing_non_strings_is_invalid :
    valid REMOTES S_g02
      (.arr [(.str "foo"), (.num 42 0)]) = false := by decide +kernel

-- § g03: A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor

/-- Schema of group 3: A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor. -/
def S_g03 : Sch :=
  { id_ := some "https://test.json-schema.org/ref-dynamicAnchor-same-schema/root",
    type := some [.array],
    items := some { ref := some "#items" },
    defs := [("foo", { dynAnchor := some "items", type := some [.string] })] }

/-- Instances and expected outcomes of group 3. -/
def cases_g03 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.str "bar")]), true),
   ((.arr [(.str "foo"), (.num 42 0)]), false)]

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor. 
Every listed instance has exactly the expected outcome. -/
theorem g03_a_ref_to_a_dynamicanchor_in_the_same_schema_reso :
    (cases_g03).all (fun c => valid REMOTES S_g03 c.1 == c.2) = true := by decide +kernel

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array of strings is valid (expected: valid). -/
theorem g03_t1_an_array_of_strings_is_valid :
    valid REMOTES S_g03
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $ref to a $dynamicAnchor in the same schema resource behaves like a normal $ref to an $anchor — An array containing non-strings is invalid (expected: invalid). -/
theorem g03_t2_an_array_containing_non_strings_is_invalid :
    valid REMOTES S_g03
      (.arr [(.str "foo"), (.num 42 0)]) = false := by decide +kernel

-- § g04: A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated

/-- Schema of group 4: A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated. -/
def S_g04 : Sch :=
  { id_ := some "https://test.json-schema.org/typical-dynamic-resolution/root",
    ref := some "list",
    defs := [("foo", { dynAnchor := some "items", type := some [.string] }), ("list", { id_ := some "list", type := some [.array], items := some { dynRef := some "#items" }, defs := [("items", { dynAnchor := some "items" })] })] }

/-- Instances and expected outcomes of group 4. -/
def cases_g04 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.str "bar")]), true),
   ((.arr [(.str "foo"), (.num 42 0)]), false)]

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated. 
Every listed instance has exactly the expected outcome. -/
theorem g04_a_dynamicref_resolves_to_the_first_dynamicanchor :
    (cases_g04).all (fun c => valid REMOTES S_g04 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array of strings is valid (expected: valid). -/
theorem g04_t1_an_array_of_strings_is_valid :
    valid REMOTES S_g04
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef resolves to the first $dynamicAnchor still in scope that is encountered when the schema is evaluated — An array containing non-strings is invalid (expected: invalid). -/
theorem g04_t2_an_array_containing_non_strings_is_invalid :
    valid REMOTES S_g04
      (.arr [(.str "foo"), (.num 42 0)]) = false := by decide +kernel

-- § g05: A $dynamicRef without anchor in fragment behaves identical to $ref

/-- Schema of group 5: A $dynamicRef without anchor in fragment behaves identical to $ref. -/
def S_g05 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamicRef-without-anchor/root",
    ref := some "list",
    defs := [("foo", { dynAnchor := some "items", type := some [.string] }), ("list", { id_ := some "list", type := some [.array], items := some { dynRef := some "#/$defs/items" }, defs := [("items", { dynAnchor := some "items", type := some [.number] })] })] }

/-- Instances and expected outcomes of group 5. -/
def cases_g05 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.str "bar")]), false),
   ((.arr [(.num 24 0), (.num 42 0)]), true)]

/-- A $dynamicRef without anchor in fragment behaves identical to $ref. 
Every listed instance has exactly the expected outcome. -/
theorem g05_a_dynamicref_without_anchor_in_fragment_behaves :
    (cases_g05).all (fun c => valid REMOTES S_g05 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of strings is invalid (expected: invalid). -/
theorem g05_t1_an_array_of_strings_is_invalid :
    valid REMOTES S_g05
      (.arr [(.str "foo"), (.str "bar")]) = false := by decide +kernel

/-- A $dynamicRef without anchor in fragment behaves identical to $ref — An array of numbers is valid (expected: valid). -/
theorem g05_t2_an_array_of_numbers_is_valid :
    valid REMOTES S_g05
      (.arr [(.num 24 0), (.num 42 0)]) = true := by decide +kernel

-- § g06: A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution

/-- Schema of group 6: A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution. -/
def S_g06 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamic-resolution-with-intermediate-scopes/root",
    ref := some "intermediate-scope",
    defs := [("foo", { dynAnchor := some "items", type := some [.string] }), ("intermediate-scope", { id_ := some "intermediate-scope", ref := some "list" }), ("list", { id_ := some "list", type := some [.array], items := some { dynRef := some "#items" }, defs := [("items", { dynAnchor := some "items" })] })] }

/-- Instances and expected outcomes of group 6. -/
def cases_g06 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.str "bar")]), true),
   ((.arr [(.str "foo"), (.num 42 0)]), false)]

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution. 
Every listed instance has exactly the expected outcome. -/
theorem g06_a_dynamicref_with_intermediate_scopes_that_don_t :
    (cases_g06).all (fun c => valid REMOTES S_g06 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array of strings is valid (expected: valid). -/
theorem g06_t1_an_array_of_strings_is_valid :
    valid REMOTES S_g06
      (.arr [(.str "foo"), (.str "bar")]) = true := by decide +kernel

/-- A $dynamicRef with intermediate scopes that don't include a matching $dynamicAnchor does not affect dynamic scope resolution — An array containing non-strings is invalid (expected: invalid). -/
theorem g06_t2_an_array_containing_non_strings_is_invalid :
    valid REMOTES S_g06
      (.arr [(.str "foo"), (.num 42 0)]) = false := by decide +kernel

-- § g07: An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution

/-- Schema of group 7: An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution. -/
def S_g07 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamic-resolution-ignores-anchors/root",
    ref := some "list",
    defs := [("foo", { anchor := some "items", type := some [.string] }), ("list", { id_ := some "list", type := some [.array], items := some { dynRef := some "#items" }, defs := [("items", { dynAnchor := some "items" })] })] }

/-- Instances and expected outcomes of group 7. -/
def cases_g07 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.num 42 0)]), true)]

/-- An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution. 
Every listed instance has exactly the expected outcome. -/
theorem g07_an_anchor_with_the_same_name_as_a_dynamicanchor :
    (cases_g07).all (fun c => valid REMOTES S_g07 c.1 == c.2) = true := by decide +kernel

/-- An $anchor with the same name as a $dynamicAnchor is not used for dynamic scope resolution — Any array is valid (expected: valid). -/
theorem g07_t1_any_array_is_valid :
    valid REMOTES S_g07
      (.arr [(.str "foo"), (.num 42 0)]) = true := by decide +kernel

-- § g08: A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor

/-- Schema of group 8: A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor. -/
def S_g08 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamic-resolution-without-bookend/root",
    ref := some "list",
    defs := [("foo", { dynAnchor := some "items", type := some [.string] }), ("list", { id_ := some "list", type := some [.array], items := some { dynRef := some "#items" }, defs := [("items", { anchor := some "items" })] })] }

/-- Instances and expected outcomes of group 8. -/
def cases_g08 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.num 42 0)]), true)]

/-- A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor. 
Every listed instance has exactly the expected outcome. -/
theorem g08_a_dynamicref_without_a_matching_dynamicanchor_in :
    (cases_g08).all (fun c => valid REMOTES S_g08 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef without a matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid (expected: valid). -/
theorem g08_t1_any_array_is_valid :
    valid REMOTES S_g08
      (.arr [(.str "foo"), (.num 42 0)]) = true := by decide +kernel

-- § g09: A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor

/-- Schema of group 9: A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor. -/
def S_g09 : Sch :=
  { id_ := some "https://test.json-schema.org/unmatched-dynamic-anchor/root",
    ref := some "list",
    defs := [("foo", { dynAnchor := some "items", type := some [.string] }), ("list", { id_ := some "list", type := some [.array], items := some { dynRef := some "#items" }, defs := [("items", { anchor := some "items", dynAnchor := some "foo" })] })] }

/-- Instances and expected outcomes of group 9. -/
def cases_g09 : List (J × Bool) :=
  [((.arr [(.str "foo"), (.num 42 0)]), true)]

/-- A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor. 
Every listed instance has exactly the expected outcome. -/
theorem g09_a_dynamicref_with_a_non_matching_dynamicanchor_i :
    (cases_g09).all (fun c => valid REMOTES S_g09 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef with a non-matching $dynamicAnchor in the same schema resource behaves like a normal $ref to $anchor — Any array is valid (expected: valid). -/
theorem g09_t1_any_array_is_valid :
    valid REMOTES S_g09
      (.arr [(.str "foo"), (.num 42 0)]) = true := by decide +kernel

-- § g10: A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope

/-- Schema of group 10: A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope. -/
def S_g10 : Sch :=
  { id_ := some "https://test.json-schema.org/relative-dynamic-reference/root",
    dynAnchor := some "meta",
    type := some [.object],
    properties := [("foo", { const := some (.str "pass") })],
    ref := some "extended",
    defs := [("extended", { id_ := some "extended", dynAnchor := some "meta", type := some [.object], properties := [("bar", { ref := some "bar" })] }), ("bar", { id_ := some "bar", type := some [.object], properties := [("baz", { dynRef := some "extended#meta" })] })] }

/-- Instances and expected outcomes of group 10. -/
def cases_g10 : List (J × Bool) :=
  [((.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "pass"))]))]))]), true),
   ((.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]), false)]

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope. 
Every listed instance has exactly the expected outcome. -/
theorem g10_a_dynamicref_that_initially_resolves_to_a_schema :
    (cases_g10).all (fun c => valid REMOTES S_g10 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is valid against the root (expected: valid). -/
theorem g10_t1_the_recursive_part_is_valid_against_the_root :
    valid REMOTES S_g10
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "pass"))]))]))]) = true := by decide +kernel

/-- A $dynamicRef that initially resolves to a schema with a matching $dynamicAnchor resolves to the first $dynamicAnchor in the dynamic scope — The recursive part is not valid against the root (expected: invalid). -/
theorem g10_t2_the_recursive_part_is_not_valid_against_the_root :
    valid REMOTES S_g10
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]) = false := by decide +kernel

-- § g11: A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor

/-- Schema of group 11: A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor. -/
def S_g11 : Sch :=
  { id_ := some "https://test.json-schema.org/relative-dynamic-reference-without-bookend/root",
    dynAnchor := some "meta",
    type := some [.object],
    properties := [("foo", { const := some (.str "pass") })],
    ref := some "extended",
    defs := [("extended", { id_ := some "extended", anchor := some "meta", type := some [.object], properties := [("bar", { ref := some "bar" })] }), ("bar", { id_ := some "bar", type := some [.object], properties := [("baz", { dynRef := some "extended#meta" })] })] }

/-- Instances and expected outcomes of group 11. -/
def cases_g11 : List (J × Bool) :=
  [((.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]), true)]

/-- A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor. 
Every listed instance has exactly the expected outcome. -/
theorem g11_a_dynamicref_that_initially_resolves_to_a_schema :
    (cases_g11).all (fun c => valid REMOTES S_g11 c.1 == c.2) = true := by decide +kernel

/-- A $dynamicRef that initially resolves to a schema without a matching $dynamicAnchor behaves like a normal $ref to $anchor — The recursive part doesn't need to validate against the root (expected: valid). -/
theorem g11_t1_the_recursive_part_doesn_t_need_to_validate_agai :
    valid REMOTES S_g11
      (.obj [("foo", (.str "pass")), ("bar", (.obj [("baz", (.obj [("foo", (.str "fail"))]))]))]) = true := by decide +kernel

-- § g12: multiple dynamic paths to the $dynamicRef keyword

/-- Schema of group 12: multiple dynamic paths to the $dynamicRef keyword. -/
def S_g12 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamic-ref-with-multiple-paths/main",
    if_ := some { properties := [("kindOfList", { const := some (.str "numbers") })], required := ["kindOfList"] },
    then_ := some { ref := some "numberList" },
    else_ := some { ref := some "stringList" },
    defs := [("genericList", { id_ := some "genericList", properties := [("list", { items := some { dynRef := some "#itemType" } })], defs := [("defaultItemType", { dynAnchor := some "itemType" })] }), ("numberList", { id_ := some "numberList", defs := [("itemType", { dynAnchor := some "itemType", type := some [.number] })], ref := some "genericList" }), ("stringList", { id_ := some "stringList", defs := [("itemType", { dynAnchor := some "itemType", type := some [.string] })], ref := some "genericList" })] }

/-- Instances and expected outcomes of group 12. -/
def cases_g12 : List (J × Bool) :=
  [((.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.num 11 1)]))]), true),
   ((.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.str "foo")]))]), false),
   ((.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.num 11 1)]))]), false),
   ((.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.str "foo")]))]), true)]

/-- multiple dynamic paths to the $dynamicRef keyword. 
Every listed instance has exactly the expected outcome. -/
theorem g12_multiple_dynamic_paths_to_the_dynamicref_keyword :
    (cases_g12).all (fun c => valid REMOTES S_g12 c.1 == c.2) = true := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — number list with number values (expected: valid). -/
theorem g12_t1_number_list_with_number_values :
    valid REMOTES S_g12
      (.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.num 11 1)]))]) = true := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — number list with string values (expected: invalid). -/
theorem g12_t2_number_list_with_string_values :
    valid REMOTES S_g12
      (.obj [("kindOfList", (.str "numbers")), ("list", (.arr [(.str "foo")]))]) = false := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with number values (expected: invalid). -/
theorem g12_t3_string_list_with_number_values :
    valid REMOTES S_g12
      (.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.num 11 1)]))]) = false := by decide +kernel

/-- multiple dynamic paths to the $dynamicRef keyword — string list with string values (expected: valid). -/
theorem g12_t4_string_list_with_string_values :
    valid REMOTES S_g12
      (.obj [("kindOfList", (.str "strings")), ("list", (.arr [(.str "foo")]))]) = true := by decide +kernel

-- § g13: after leaving a dynamic scope, it is not used by a $dynamicRef

/-- Schema of group 13: after leaving a dynamic scope, it is not used by a $dynamicRef. -/
def S_g13 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamic-ref-leaving-dynamic-scope/main",
    if_ := some { id_ := some "first_scope", defs := [("thingy", { dynAnchor := some "thingy", type := some [.number] })] },
    then_ := some { id_ := some "second_scope", ref := some "start", defs := [("thingy", { dynAnchor := some "thingy", type := some [.null] })] },
    defs := [("start", { id_ := some "start", dynRef := some "inner_scope#thingy" }), ("thingy", { id_ := some "inner_scope", dynAnchor := some "thingy", type := some [.string] })] }

/-- Instances and expected outcomes of group 13. -/
def cases_g13 : List (J × Bool) :=
  [((.str "a string"), false),
   ((.num 42 0), false),
   (.null, true)]

/-- after leaving a dynamic scope, it is not used by a $dynamicRef. 
Every listed instance has exactly the expected outcome. -/
theorem g13_after_leaving_a_dynamic_scope_it_is_not_used_by :
    (cases_g13).all (fun c => valid REMOTES S_g13 c.1 == c.2) = true := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — string matches /$defs/thingy, but the $dynamicRef does not stop here (expected: invalid). -/
theorem g13_t1_string_matches_defs_thingy_but_the_dynamicref_do :
    valid REMOTES S_g13
      (.str "a string") = false := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — first_scope is not in dynamic scope for the $dynamicRef (expected: invalid). -/
theorem g13_t2_first_scope_is_not_in_dynamic_scope_for_the_dyna :
    valid REMOTES S_g13
      (.num 42 0) = false := by decide +kernel

/-- after leaving a dynamic scope, it is not used by a $dynamicRef — /then/$defs/thingy is the final stop for the $dynamicRef (expected: valid). -/
theorem g13_t3_then_defs_thingy_is_the_final_stop_for_the_dynam :
    valid REMOTES S_g13
      .null = true := by decide +kernel

-- § g14: strict-tree schema, guards against misspelled properties

/-- Schema of group 14: strict-tree schema, guards against misspelled properties. -/
def S_g14 : Sch :=
  { id_ := some "http://localhost:1234/draft2020-12/strict-tree.json",
    dynAnchor := some "node",
    ref := some "tree.json",
    unevaluatedProperties := some F }

/-- Instances and expected outcomes of group 14. -/
def cases_g14 : List (J × Bool) :=
  [((.obj [("children", (.arr [(.obj [("daat", (.num 1 0))])]))]), false),
   ((.obj [("children", (.arr [(.obj [("data", (.num 1 0))])]))]), true)]

/-- strict-tree schema, guards against misspelled properties. 
Every listed instance has exactly the expected outcome. -/
theorem g14_strict_tree_schema_guards_against_misspelled_pro :
    (cases_g14).all (fun c => valid REMOTES S_g14 c.1 == c.2) = true := by decide +kernel

/-- strict-tree schema, guards against misspelled properties — instance with misspelled field (expected: invalid). -/
theorem g14_t1_instance_with_misspelled_field :
    valid REMOTES S_g14
      (.obj [("children", (.arr [(.obj [("daat", (.num 1 0))])]))]) = false := by decide +kernel

/-- strict-tree schema, guards against misspelled properties — instance with correct field (expected: valid). -/
theorem g14_t2_instance_with_correct_field :
    valid REMOTES S_g14
      (.obj [("children", (.arr [(.obj [("data", (.num 1 0))])]))]) = true := by decide +kernel

-- § g15: tests for implementation dynamic anchor and reference link

/-- Schema of group 15: tests for implementation dynamic anchor and reference link. -/
def S_g15 : Sch :=
  { id_ := some "http://localhost:1234/draft2020-12/strict-extendible.json",
    ref := some "extendible-dynamic-ref.json",
    defs := [("elements", { dynAnchor := some "elements", properties := [("a", T)], required := ["a"], additionalProperties := some F })] }

/-- Instances and expected outcomes of group 15. -/
def cases_g15 : List (J × Bool) :=
  [((.obj [("a", (.bool true))]), false),
   ((.obj [("elements", (.arr [(.obj [("b", (.num 1 0))])]))]), false),
   ((.obj [("elements", (.arr [(.obj [("a", (.num 1 0))])]))]), true)]

/-- tests for implementation dynamic anchor and reference link. 
Every listed instance has exactly the expected outcome. -/
theorem g15_tests_for_implementation_dynamic_anchor_and_refe :
    (cases_g15).all (fun c => valid REMOTES S_g15 c.1 == c.2) = true := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — incorrect parent schema (expected: invalid). -/
theorem g15_t1_incorrect_parent_schema :
    valid REMOTES S_g15
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — incorrect extended schema (expected: invalid). -/
theorem g15_t2_incorrect_extended_schema :
    valid REMOTES S_g15
      (.obj [("elements", (.arr [(.obj [("b", (.num 1 0))])]))]) = false := by decide +kernel

/-- tests for implementation dynamic anchor and reference link — correct extended schema (expected: valid). -/
theorem g15_t3_correct_extended_schema :
    valid REMOTES S_g15
      (.obj [("elements", (.arr [(.obj [("a", (.num 1 0))])]))]) = true := by decide +kernel

-- § g16: $ref and $dynamicAnchor are independent of order - $defs first

/-- Schema of group 16: $ref and $dynamicAnchor are independent of order - $defs first. -/
def S_g16 : Sch :=
  { id_ := some "http://localhost:1234/draft2020-12/strict-extendible-allof-defs-first.json",
    allOf := [{ ref := some "extendible-dynamic-ref.json" }, { defs := [("elements", { dynAnchor := some "elements", properties := [("a", T)], required := ["a"], additionalProperties := some F })] }] }

/-- Instances and expected outcomes of group 16. -/
def cases_g16 : List (J × Bool) :=
  [((.obj [("a", (.bool true))]), false),
   ((.obj [("elements", (.arr [(.obj [("b", (.num 1 0))])]))]), false),
   ((.obj [("elements", (.arr [(.obj [("a", (.num 1 0))])]))]), true)]

/-- $ref and $dynamicAnchor are independent of order - $defs first. 
Every listed instance has exactly the expected outcome. -/
theorem g16_ref_and_dynamicanchor_are_independent_of_order_d :
    (cases_g16).all (fun c => valid REMOTES S_g16 c.1 == c.2) = true := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect parent schema (expected: invalid). -/
theorem g16_t1_incorrect_parent_schema :
    valid REMOTES S_g16
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — incorrect extended schema (expected: invalid). -/
theorem g16_t2_incorrect_extended_schema :
    valid REMOTES S_g16
      (.obj [("elements", (.arr [(.obj [("b", (.num 1 0))])]))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $defs first — correct extended schema (expected: valid). -/
theorem g16_t3_correct_extended_schema :
    valid REMOTES S_g16
      (.obj [("elements", (.arr [(.obj [("a", (.num 1 0))])]))]) = true := by decide +kernel

-- § g17: $ref and $dynamicAnchor are independent of order - $ref first

/-- Schema of group 17: $ref and $dynamicAnchor are independent of order - $ref first. -/
def S_g17 : Sch :=
  { id_ := some "http://localhost:1234/draft2020-12/strict-extendible-allof-ref-first.json",
    allOf := [{ defs := [("elements", { dynAnchor := some "elements", properties := [("a", T)], required := ["a"], additionalProperties := some F })] }, { ref := some "extendible-dynamic-ref.json" }] }

/-- Instances and expected outcomes of group 17. -/
def cases_g17 : List (J × Bool) :=
  [((.obj [("a", (.bool true))]), false),
   ((.obj [("elements", (.arr [(.obj [("b", (.num 1 0))])]))]), false),
   ((.obj [("elements", (.arr [(.obj [("a", (.num 1 0))])]))]), true)]

/-- $ref and $dynamicAnchor are independent of order - $ref first. 
Every listed instance has exactly the expected outcome. -/
theorem g17_ref_and_dynamicanchor_are_independent_of_order_r :
    (cases_g17).all (fun c => valid REMOTES S_g17 c.1 == c.2) = true := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect parent schema (expected: invalid). -/
theorem g17_t1_incorrect_parent_schema :
    valid REMOTES S_g17
      (.obj [("a", (.bool true))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — incorrect extended schema (expected: invalid). -/
theorem g17_t2_incorrect_extended_schema :
    valid REMOTES S_g17
      (.obj [("elements", (.arr [(.obj [("b", (.num 1 0))])]))]) = false := by decide +kernel

/-- $ref and $dynamicAnchor are independent of order - $ref first — correct extended schema (expected: valid). -/
theorem g17_t3_correct_extended_schema :
    valid REMOTES S_g17
      (.obj [("elements", (.arr [(.obj [("a", (.num 1 0))])]))]) = true := by decide +kernel

-- § g18: $ref to $dynamicRef finds detached $dynamicAnchor

/-- Schema of group 18: $ref to $dynamicRef finds detached $dynamicAnchor. -/
def S_g18 : Sch :=
  { ref := some "http://localhost:1234/draft2020-12/detached-dynamicref.json#/$defs/foo" }

/-- Instances and expected outcomes of group 18. -/
def cases_g18 : List (J × Bool) :=
  [((.num 1 0), true),
   ((.str "a"), false)]

/-- $ref to $dynamicRef finds detached $dynamicAnchor. 
Every listed instance has exactly the expected outcome. -/
theorem g18_ref_to_dynamicref_finds_detached_dynamicanchor :
    (cases_g18).all (fun c => valid REMOTES S_g18 c.1 == c.2) = true := by decide +kernel

/-- $ref to $dynamicRef finds detached $dynamicAnchor — number is valid (expected: valid). -/
theorem g18_t1_number_is_valid :
    valid REMOTES S_g18
      (.num 1 0) = true := by decide +kernel

/-- $ref to $dynamicRef finds detached $dynamicAnchor — non-number is invalid (expected: invalid). -/
theorem g18_t2_non_number_is_invalid :
    valid REMOTES S_g18
      (.str "a") = false := by decide +kernel

-- § g19: $dynamicRef points to a boolean schema

/-- Schema of group 19: $dynamicRef points to a boolean schema. -/
def S_g19 : Sch :=
  { defs := [("true", T), ("false", F)],
    properties := [("true", { dynRef := some "#/$defs/true" }), ("false", { dynRef := some "#/$defs/false" })] }

/-- Instances and expected outcomes of group 19. -/
def cases_g19 : List (J × Bool) :=
  [((.obj [("true", (.num 1 0))]), true),
   ((.obj [("false", (.num 1 0))]), false)]

/-- $dynamicRef points to a boolean schema. 
Every listed instance has exactly the expected outcome. -/
theorem g19_dynamicref_points_to_a_boolean_schema :
    (cases_g19).all (fun c => valid REMOTES S_g19 c.1 == c.2) = true := by decide +kernel

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a true schema (expected: valid). -/
theorem g19_t1_follow_dynamicref_to_a_true_schema :
    valid REMOTES S_g19
      (.obj [("true", (.num 1 0))]) = true := by decide +kernel

/-- $dynamicRef points to a boolean schema — follow $dynamicRef to a false schema (expected: invalid). -/
theorem g19_t2_follow_dynamicref_to_a_false_schema :
    valid REMOTES S_g19
      (.obj [("false", (.num 1 0))]) = false := by decide +kernel

-- § g20: $dynamicRef skips over intermediate resources - direct reference

/-- Schema of group 20: $dynamicRef skips over intermediate resources - direct reference. -/
def S_g20 : Sch :=
  { id_ := some "https://test.json-schema.org/dynamic-ref-skips-intermediate-resource/main",
    type := some [.object],
    properties := [("bar-item", { ref := some "item" })],
    defs := [("bar", { id_ := some "bar", type := some [.array], items := some { ref := some "item" }, defs := [("item", { id_ := some "item", type := some [.object], properties := [("content", { dynRef := some "#content" })], defs := [("defaultContent", { dynAnchor := some "content", type := some [.integer] })] }), ("content", { dynAnchor := some "content", type := some [.string] })] })] }

/-- Instances and expected outcomes of group 20. -/
def cases_g20 : List (J × Bool) :=
  [((.obj [("bar-item", (.obj [("content", (.num 42 0))]))]), true),
   ((.obj [("bar-item", (.obj [("content", (.str "value"))]))]), false)]

/-- $dynamicRef skips over intermediate resources - direct reference. 
Every listed instance has exactly the expected outcome. -/
theorem g20_dynamicref_skips_over_intermediate_resources_dir :
    (cases_g20).all (fun c => valid REMOTES S_g20 c.1 == c.2) = true := by decide +kernel

/-- $dynamicRef skips over intermediate resources - direct reference — integer property passes (expected: valid). -/
theorem g20_t1_integer_property_passes :
    valid REMOTES S_g20
      (.obj [("bar-item", (.obj [("content", (.num 42 0))]))]) = true := by decide +kernel

/-- $dynamicRef skips over intermediate resources - direct reference — string property fails (expected: invalid). -/
theorem g20_t2_string_property_fails :
    valid REMOTES S_g20
      (.obj [("bar-item", (.obj [("content", (.str "value"))]))]) = false := by decide +kernel

end EinsteinOS.JsonSchema.DynamicRefResolution
