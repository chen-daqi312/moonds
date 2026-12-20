/-!
# MODULE: contains_array_matching
SOURCES: internal/jsonschema/testdata/draft2020-12/contains.json
Theory of the `contains` applicator: an array is valid iff at least one element (default `minContains` 1) satisfies the subschema; non-arrays are ignored.

## Source semantics
- For an array, count the elements valid against the `contains` subschema; the instance is valid iff the count is ≥ `minContains` (default 1) and ≤ `maxContains` (if present).
- Hence an empty array never satisfies `contains`, and `contains: false` rejects every array.
- Non-array instances are ignored.
- `items` and `contains` are independent conjuncts; `if: false` inside `contains` routes to `else`.

## Form template identifiers
Go `Schema` (internal/jsonschema/schema.go) → `Sch`; JSON instance (`any`) → `J`;
`ID`/`Anchor`/`DynamicAnchor`/`Ref`/`DynamicRef`/`Defs` → `id_`/`anchor`/`dynAnchor`/`ref`/`dynRef`/`defs`;
`Types` → `type`; `Not`/`If`/`Then`/`Else`/`Default` → `not_`/`if_`/`then_`/`else_`/`default_`;
every other keyword keeps its JSON/Go name in lowerCamelCase. Schema-compilation (resolve.go) → `walk`/`mkCtx`;
validation (validate.go) → `ev`/`valid`; evaluated-property annotations (annotations.go) → the `List String`
carried in `ev`'s result. C++ port: `struct Schema`, `class Resolver`, `Validator::validate(const Json&)`.
-/

namespace EinsteinOS.JsonSchema.ContainsArrayMatching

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
def REMOTES : List Sch := []

-- § Laws (specification sentences, for all instances)

/-- “empty array is invalid”: no subschema can be contained in `[]`. -/
theorem contains_rejects_empty_array (n : Nat) (cx : Ctx) (sc : List (List Char)) (b : List Char) (t : Sch) :
    ev (n+1) cx sc b { contains := some t } (.arr []) = none := by
  simp [ev, allOpt]

/-- “not array is valid” / “non-arrays are valid”: `contains` ignores non-arrays. -/
theorem contains_ignores_non_arrays (n : Nat) (cx : Ctx) (sc : List (List Char)) (b : List Char) (t : Sch) (j : J)
    (h : ∀ xs, j ≠ .arr xs) : (ev (n+1) cx sc b { contains := some t } j).isSome = true := by
  cases j <;> simp_all [ev, allOpt]

/-- “contains keyword with boolean schema false”: every array is rejected. -/
theorem contains_false_rejects_arrays (n : Nat) (cx : Ctx) (sc : List (List Char)) (b : List Char) (xs : List J) :
    ev (n+2) cx sc b { contains := some F } (.arr xs) = none := by
  simp [ev, allOpt, F, filter_const_false]

-- § g01: contains keyword validation

/-- Schema of group 1: contains keyword validation. -/
def S_g01 : Sch :=
  { contains := some { minimum := some (5, 0) } }

/-- Instances and expected outcomes of group 1. -/
def cases_g01 : List (J × Bool) :=
  [((.arr [(.num 3 0), (.num 4 0), (.num 5 0)]), true),
   ((.arr [(.num 3 0), (.num 4 0), (.num 6 0)]), true),
   ((.arr [(.num 3 0), (.num 4 0), (.num 5 0), (.num 6 0)]), true),
   ((.arr [(.num 2 0), (.num 3 0), (.num 4 0)]), false),
   ((.arr []), false),
   ((.obj []), true)]

/-- contains keyword validation. 
Every listed instance has exactly the expected outcome. -/
theorem g01_contains_keyword_validation :
    (cases_g01).all (fun c => valid REMOTES S_g01 c.1 == c.2) = true := by decide +kernel

/-- contains keyword validation — array with item matching schema (5) is valid (expected: valid). -/
theorem g01_t1_array_with_item_matching_schema_5_is_valid :
    valid REMOTES S_g01
      (.arr [(.num 3 0), (.num 4 0), (.num 5 0)]) = true := by decide +kernel

/-- contains keyword validation — array with item matching schema (6) is valid (expected: valid). -/
theorem g01_t2_array_with_item_matching_schema_6_is_valid :
    valid REMOTES S_g01
      (.arr [(.num 3 0), (.num 4 0), (.num 6 0)]) = true := by decide +kernel

/-- contains keyword validation — array with two items matching schema (5, 6) is valid (expected: valid). -/
theorem g01_t3_array_with_two_items_matching_schema_5_6_is_vali :
    valid REMOTES S_g01
      (.arr [(.num 3 0), (.num 4 0), (.num 5 0), (.num 6 0)]) = true := by decide +kernel

/-- contains keyword validation — array without items matching schema is invalid (expected: invalid). -/
theorem g01_t4_array_without_items_matching_schema_is_invalid :
    valid REMOTES S_g01
      (.arr [(.num 2 0), (.num 3 0), (.num 4 0)]) = false := by decide +kernel

/-- contains keyword validation — empty array is invalid (expected: invalid). -/
theorem g01_t5_empty_array_is_invalid :
    valid REMOTES S_g01
      (.arr []) = false := by decide +kernel

/-- contains keyword validation — not array is valid (expected: valid). -/
theorem g01_t6_not_array_is_valid :
    valid REMOTES S_g01
      (.obj []) = true := by decide +kernel

-- § g02: contains keyword with const keyword

/-- Schema of group 2: contains keyword with const keyword. -/
def S_g02 : Sch :=
  { contains := some { const := some (.num 5 0) } }

/-- Instances and expected outcomes of group 2. -/
def cases_g02 : List (J × Bool) :=
  [((.arr [(.num 3 0), (.num 4 0), (.num 5 0)]), true),
   ((.arr [(.num 3 0), (.num 4 0), (.num 5 0), (.num 5 0)]), true),
   ((.arr [(.num 1 0), (.num 2 0), (.num 3 0), (.num 4 0)]), false)]

/-- contains keyword with const keyword. 
Every listed instance has exactly the expected outcome. -/
theorem g02_contains_keyword_with_const_keyword :
    (cases_g02).all (fun c => valid REMOTES S_g02 c.1 == c.2) = true := by decide +kernel

/-- contains keyword with const keyword — array with item 5 is valid (expected: valid). -/
theorem g02_t1_array_with_item_5_is_valid :
    valid REMOTES S_g02
      (.arr [(.num 3 0), (.num 4 0), (.num 5 0)]) = true := by decide +kernel

/-- contains keyword with const keyword — array with two items 5 is valid (expected: valid). -/
theorem g02_t2_array_with_two_items_5_is_valid :
    valid REMOTES S_g02
      (.arr [(.num 3 0), (.num 4 0), (.num 5 0), (.num 5 0)]) = true := by decide +kernel

/-- contains keyword with const keyword — array without item 5 is invalid (expected: invalid). -/
theorem g02_t3_array_without_item_5_is_invalid :
    valid REMOTES S_g02
      (.arr [(.num 1 0), (.num 2 0), (.num 3 0), (.num 4 0)]) = false := by decide +kernel

-- § g03: contains keyword with boolean schema true

/-- Schema of group 3: contains keyword with boolean schema true. -/
def S_g03 : Sch :=
  { contains := some T }

/-- Instances and expected outcomes of group 3. -/
def cases_g03 : List (J × Bool) :=
  [((.arr [(.str "foo")]), true),
   ((.arr []), false)]

/-- contains keyword with boolean schema true. 
Every listed instance has exactly the expected outcome. -/
theorem g03_contains_keyword_with_boolean_schema_true :
    (cases_g03).all (fun c => valid REMOTES S_g03 c.1 == c.2) = true := by decide +kernel

/-- contains keyword with boolean schema true — any non-empty array is valid (expected: valid). -/
theorem g03_t1_any_non_empty_array_is_valid :
    valid REMOTES S_g03
      (.arr [(.str "foo")]) = true := by decide +kernel

/-- contains keyword with boolean schema true — empty array is invalid (expected: invalid). -/
theorem g03_t2_empty_array_is_invalid :
    valid REMOTES S_g03
      (.arr []) = false := by decide +kernel

-- § g04: contains keyword with boolean schema false

/-- Schema of group 4: contains keyword with boolean schema false. -/
def S_g04 : Sch :=
  { contains := some F }

/-- Instances and expected outcomes of group 4. -/
def cases_g04 : List (J × Bool) :=
  [((.arr [(.str "foo")]), false),
   ((.arr []), false),
   ((.str "contains does not apply to strings"), true)]

/-- contains keyword with boolean schema false. 
Every listed instance has exactly the expected outcome. -/
theorem g04_contains_keyword_with_boolean_schema_false :
    (cases_g04).all (fun c => valid REMOTES S_g04 c.1 == c.2) = true := by decide +kernel

/-- contains keyword with boolean schema false — any non-empty array is invalid (expected: invalid). -/
theorem g04_t1_any_non_empty_array_is_invalid :
    valid REMOTES S_g04
      (.arr [(.str "foo")]) = false := by decide +kernel

/-- contains keyword with boolean schema false — empty array is invalid (expected: invalid). -/
theorem g04_t2_empty_array_is_invalid :
    valid REMOTES S_g04
      (.arr []) = false := by decide +kernel

/-- contains keyword with boolean schema false — non-arrays are valid (expected: valid). -/
theorem g04_t3_non_arrays_are_valid :
    valid REMOTES S_g04
      (.str "contains does not apply to strings") = true := by decide +kernel

-- § g05: items + contains

/-- Schema of group 5: items + contains. -/
def S_g05 : Sch :=
  { items := some { multipleOf := some (2, 0) },
    contains := some { multipleOf := some (3, 0) } }

/-- Instances and expected outcomes of group 5. -/
def cases_g05 : List (J × Bool) :=
  [((.arr [(.num 2 0), (.num 4 0), (.num 8 0)]), false),
   ((.arr [(.num 3 0), (.num 6 0), (.num 9 0)]), false),
   ((.arr [(.num 6 0), (.num 12 0)]), true),
   ((.arr [(.num 1 0), (.num 5 0)]), false)]

/-- items + contains. 
Every listed instance has exactly the expected outcome. -/
theorem g05_items_contains :
    (cases_g05).all (fun c => valid REMOTES S_g05 c.1 == c.2) = true := by decide +kernel

/-- items + contains — matches items, does not match contains (expected: invalid). -/
theorem g05_t1_matches_items_does_not_match_contains :
    valid REMOTES S_g05
      (.arr [(.num 2 0), (.num 4 0), (.num 8 0)]) = false := by decide +kernel

/-- items + contains — does not match items, matches contains (expected: invalid). -/
theorem g05_t2_does_not_match_items_matches_contains :
    valid REMOTES S_g05
      (.arr [(.num 3 0), (.num 6 0), (.num 9 0)]) = false := by decide +kernel

/-- items + contains — matches both items and contains (expected: valid). -/
theorem g05_t3_matches_both_items_and_contains :
    valid REMOTES S_g05
      (.arr [(.num 6 0), (.num 12 0)]) = true := by decide +kernel

/-- items + contains — matches neither items nor contains (expected: invalid). -/
theorem g05_t4_matches_neither_items_nor_contains :
    valid REMOTES S_g05
      (.arr [(.num 1 0), (.num 5 0)]) = false := by decide +kernel

-- § g06: contains with false if subschema

/-- Schema of group 6: contains with false if subschema. -/
def S_g06 : Sch :=
  { contains := some { if_ := some F, else_ := some T } }

/-- Instances and expected outcomes of group 6. -/
def cases_g06 : List (J × Bool) :=
  [((.arr [(.str "foo")]), true),
   ((.arr []), false)]

/-- contains with false if subschema. 
Every listed instance has exactly the expected outcome. -/
theorem g06_contains_with_false_if_subschema :
    (cases_g06).all (fun c => valid REMOTES S_g06 c.1 == c.2) = true := by decide +kernel

/-- contains with false if subschema — any non-empty array is valid (expected: valid). -/
theorem g06_t1_any_non_empty_array_is_valid :
    valid REMOTES S_g06
      (.arr [(.str "foo")]) = true := by decide +kernel

/-- contains with false if subschema — empty array is invalid (expected: invalid). -/
theorem g06_t2_empty_array_is_invalid :
    valid REMOTES S_g06
      (.arr []) = false := by decide +kernel

-- § g07: contains with null instance elements

/-- Schema of group 7: contains with null instance elements. -/
def S_g07 : Sch :=
  { contains := some { type := some [.null] } }

/-- Instances and expected outcomes of group 7. -/
def cases_g07 : List (J × Bool) :=
  [((.arr [.null]), true)]

/-- contains with null instance elements. 
Every listed instance has exactly the expected outcome. -/
theorem g07_contains_with_null_instance_elements :
    (cases_g07).all (fun c => valid REMOTES S_g07 c.1 == c.2) = true := by decide +kernel

/-- contains with null instance elements — allows null items (expected: valid). -/
theorem g07_t1_allows_null_items :
    valid REMOTES S_g07
      (.arr [.null]) = true := by decide +kernel

end EinsteinOS.JsonSchema.ContainsArrayMatching
