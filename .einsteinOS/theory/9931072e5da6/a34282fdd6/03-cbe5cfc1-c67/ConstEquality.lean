/-!
# MODULE: const_equality
SOURCES: internal/jsonschema/testdata/draft2020-12/const.json
Theory of the `const` keyword: the instance must equal the given value under JSON-Schema equality.

## Source semantics
- Equality is structural: objects compare as unordered maps, arrays element-wise and length-exactly.
- Numbers compare by mathematical value: `1 = 1.0`, `-2 = -2.0`, `9007199254740992 = 9007199254740992.0`, `-2.00001 ≠ -2`.
- Values of different JSON types are never equal: `false ≠ 0`, `true ≠ 1`, `0 ≠ ""`, `0 ≠ {}`, `0 ≠ []`, also inside arrays and objects.
- Strings compare code point for code point, including NUL.

## Form template identifiers
Go `Schema` (internal/jsonschema/schema.go) → `Sch`; JSON instance (`any`) → `J`;
`ID`/`Anchor`/`DynamicAnchor`/`Ref`/`DynamicRef`/`Defs` → `id_`/`anchor`/`dynAnchor`/`ref`/`dynRef`/`defs`;
`Types` → `type`; `Not`/`If`/`Then`/`Else`/`Default` → `not_`/`if_`/`then_`/`else_`/`default_`;
every other keyword keeps its JSON/Go name in lowerCamelCase. Schema-compilation (resolve.go) → `walk`/`mkCtx`;
validation (validate.go) → `ev`/`valid`; evaluated-property annotations (annotations.go) → the `List String`
carried in `ev`'s result. C++ port: `struct Schema`, `class Resolver`, `Validator::validate(const Json&)`.
-/

namespace EinsteinOS.JsonSchema.ConstEquality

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

/-- Booleans never equal numbers (“const with false does not match 0”, “true does not match 1”). -/
theorem bool_never_equals_number (f : Nat) (x : Bool) (m : Int) (e : Nat) :
    jeq f (.bool x) (.num m e) = false := by
  cases f <;> rfl

/-- Numbers never equal booleans (the symmetric direction). -/
theorem number_never_equals_bool (f : Nat) (x : Bool) (m : Int) (e : Nat) :
    jeq f (.num m e) (.bool x) = false := by
  cases f <;> rfl

/-- Numbers never equal strings, arrays or objects (“0 does not match other zero-like types”). -/
theorem number_never_equals_container (f : Nat) (m : Int) (e : Nat) (s : String)
    (xs : List J) (kv : List (String × J)) :
    jeq f (.num m e) (.str s) = false ∧ jeq f (.num m e) (.arr xs) = false ∧
      jeq f (.num m e) (.obj kv) = false := by
  cases f <;> exact ⟨rfl, rfl, rfl⟩

/-- Trailing zero digits do not change a number's value (`1 = 1.0 = 1.00`). -/
theorem trailing_zeros_equal (f : Nat) (m : Int) (e : Nat) :
    jeq (f+1) (.num m e) (.num (m * 10) (e+1)) = true := by
  simp [jeq, p10, Int.pow_succ, Int.mul_comm, Int.mul_assoc]

-- § g01: const validation

/-- Schema of group 1: const validation. -/
def S_g01 : Sch :=
  { const := some (.num 2 0) }

/-- Instances and expected outcomes of group 1. -/
def cases_g01 : List (J × Bool) :=
  [((.num 2 0), true),
   ((.num 5 0), false),
   ((.str "a"), false)]

/-- const validation. 
Every listed instance has exactly the expected outcome. -/
theorem g01_const_validation :
    (cases_g01).all (fun c => valid REMOTES S_g01 c.1 == c.2) = true := by decide +kernel

/-- const validation — same value is valid (expected: valid). -/
theorem g01_t1_same_value_is_valid :
    valid REMOTES S_g01
      (.num 2 0) = true := by decide +kernel

/-- const validation — another value is invalid (expected: invalid). -/
theorem g01_t2_another_value_is_invalid :
    valid REMOTES S_g01
      (.num 5 0) = false := by decide +kernel

/-- const validation — another type is invalid (expected: invalid). -/
theorem g01_t3_another_type_is_invalid :
    valid REMOTES S_g01
      (.str "a") = false := by decide +kernel

-- § g02: const with object

/-- Schema of group 2: const with object. -/
def S_g02 : Sch :=
  { const := some (.obj [("foo", (.str "bar")), ("baz", (.str "bax"))]) }

/-- Instances and expected outcomes of group 2. -/
def cases_g02 : List (J × Bool) :=
  [((.obj [("foo", (.str "bar")), ("baz", (.str "bax"))]), true),
   ((.obj [("baz", (.str "bax")), ("foo", (.str "bar"))]), true),
   ((.obj [("foo", (.str "bar"))]), false),
   ((.arr [(.num 1 0), (.num 2 0)]), false)]

/-- const with object. 
Every listed instance has exactly the expected outcome. -/
theorem g02_const_with_object :
    (cases_g02).all (fun c => valid REMOTES S_g02 c.1 == c.2) = true := by decide +kernel

/-- const with object — same object is valid (expected: valid). -/
theorem g02_t1_same_object_is_valid :
    valid REMOTES S_g02
      (.obj [("foo", (.str "bar")), ("baz", (.str "bax"))]) = true := by decide +kernel

/-- const with object — same object with different property order is valid (expected: valid). -/
theorem g02_t2_same_object_with_different_property_order_is_val :
    valid REMOTES S_g02
      (.obj [("baz", (.str "bax")), ("foo", (.str "bar"))]) = true := by decide +kernel

/-- const with object — another object is invalid (expected: invalid). -/
theorem g02_t3_another_object_is_invalid :
    valid REMOTES S_g02
      (.obj [("foo", (.str "bar"))]) = false := by decide +kernel

/-- const with object — another type is invalid (expected: invalid). -/
theorem g02_t4_another_type_is_invalid :
    valid REMOTES S_g02
      (.arr [(.num 1 0), (.num 2 0)]) = false := by decide +kernel

-- § g03: const with array

/-- Schema of group 3: const with array. -/
def S_g03 : Sch :=
  { const := some (.arr [(.obj [("foo", (.str "bar"))])]) }

/-- Instances and expected outcomes of group 3. -/
def cases_g03 : List (J × Bool) :=
  [((.arr [(.obj [("foo", (.str "bar"))])]), true),
   ((.arr [(.num 2 0)]), false),
   ((.arr [(.num 1 0), (.num 2 0), (.num 3 0)]), false)]

/-- const with array. 
Every listed instance has exactly the expected outcome. -/
theorem g03_const_with_array :
    (cases_g03).all (fun c => valid REMOTES S_g03 c.1 == c.2) = true := by decide +kernel

/-- const with array — same array is valid (expected: valid). -/
theorem g03_t1_same_array_is_valid :
    valid REMOTES S_g03
      (.arr [(.obj [("foo", (.str "bar"))])]) = true := by decide +kernel

/-- const with array — another array item is invalid (expected: invalid). -/
theorem g03_t2_another_array_item_is_invalid :
    valid REMOTES S_g03
      (.arr [(.num 2 0)]) = false := by decide +kernel

/-- const with array — array with additional items is invalid (expected: invalid). -/
theorem g03_t3_array_with_additional_items_is_invalid :
    valid REMOTES S_g03
      (.arr [(.num 1 0), (.num 2 0), (.num 3 0)]) = false := by decide +kernel

-- § g04: const with null

/-- Schema of group 4: const with null. -/
def S_g04 : Sch :=
  { const := some .null }

/-- Instances and expected outcomes of group 4. -/
def cases_g04 : List (J × Bool) :=
  [(.null, true),
   ((.num 0 0), false)]

/-- const with null. 
Every listed instance has exactly the expected outcome. -/
theorem g04_const_with_null :
    (cases_g04).all (fun c => valid REMOTES S_g04 c.1 == c.2) = true := by decide +kernel

/-- const with null — null is valid (expected: valid). -/
theorem g04_t1_null_is_valid :
    valid REMOTES S_g04
      .null = true := by decide +kernel

/-- const with null — not null is invalid (expected: invalid). -/
theorem g04_t2_not_null_is_invalid :
    valid REMOTES S_g04
      (.num 0 0) = false := by decide +kernel

-- § g05: const with false does not match 0

/-- Schema of group 5: const with false does not match 0. -/
def S_g05 : Sch :=
  { const := some (.bool false) }

/-- Instances and expected outcomes of group 5. -/
def cases_g05 : List (J × Bool) :=
  [((.bool false), true),
   ((.num 0 0), false),
   ((.num 0 1), false)]

/-- const with false does not match 0. 
Every listed instance has exactly the expected outcome. -/
theorem g05_const_with_false_does_not_match_0 :
    (cases_g05).all (fun c => valid REMOTES S_g05 c.1 == c.2) = true := by decide +kernel

/-- const with false does not match 0 — false is valid (expected: valid). -/
theorem g05_t1_false_is_valid :
    valid REMOTES S_g05
      (.bool false) = true := by decide +kernel

/-- const with false does not match 0 — integer zero is invalid (expected: invalid). -/
theorem g05_t2_integer_zero_is_invalid :
    valid REMOTES S_g05
      (.num 0 0) = false := by decide +kernel

/-- const with false does not match 0 — float zero is invalid (expected: invalid). -/
theorem g05_t3_float_zero_is_invalid :
    valid REMOTES S_g05
      (.num 0 1) = false := by decide +kernel

-- § g06: const with true does not match 1

/-- Schema of group 6: const with true does not match 1. -/
def S_g06 : Sch :=
  { const := some (.bool true) }

/-- Instances and expected outcomes of group 6. -/
def cases_g06 : List (J × Bool) :=
  [((.bool true), true),
   ((.num 1 0), false),
   ((.num 10 1), false)]

/-- const with true does not match 1. 
Every listed instance has exactly the expected outcome. -/
theorem g06_const_with_true_does_not_match_1 :
    (cases_g06).all (fun c => valid REMOTES S_g06 c.1 == c.2) = true := by decide +kernel

/-- const with true does not match 1 — true is valid (expected: valid). -/
theorem g06_t1_true_is_valid :
    valid REMOTES S_g06
      (.bool true) = true := by decide +kernel

/-- const with true does not match 1 — integer one is invalid (expected: invalid). -/
theorem g06_t2_integer_one_is_invalid :
    valid REMOTES S_g06
      (.num 1 0) = false := by decide +kernel

/-- const with true does not match 1 — float one is invalid (expected: invalid). -/
theorem g06_t3_float_one_is_invalid :
    valid REMOTES S_g06
      (.num 10 1) = false := by decide +kernel

-- § g07: const with [false] does not match [0]

/-- Schema of group 7: const with [false] does not match [0]. -/
def S_g07 : Sch :=
  { const := some (.arr [(.bool false)]) }

/-- Instances and expected outcomes of group 7. -/
def cases_g07 : List (J × Bool) :=
  [((.arr [(.bool false)]), true),
   ((.arr [(.num 0 0)]), false),
   ((.arr [(.num 0 1)]), false)]

/-- const with [false] does not match [0]. 
Every listed instance has exactly the expected outcome. -/
theorem g07_const_with_false_does_not_match_0 :
    (cases_g07).all (fun c => valid REMOTES S_g07 c.1 == c.2) = true := by decide +kernel

/-- const with [false] does not match [0] — [false] is valid (expected: valid). -/
theorem g07_t1_false_is_valid :
    valid REMOTES S_g07
      (.arr [(.bool false)]) = true := by decide +kernel

/-- const with [false] does not match [0] — [0] is invalid (expected: invalid). -/
theorem g07_t2_0_is_invalid :
    valid REMOTES S_g07
      (.arr [(.num 0 0)]) = false := by decide +kernel

/-- const with [false] does not match [0] — [0.0] is invalid (expected: invalid). -/
theorem g07_t3_0_0_is_invalid :
    valid REMOTES S_g07
      (.arr [(.num 0 1)]) = false := by decide +kernel

-- § g08: const with [true] does not match [1]

/-- Schema of group 8: const with [true] does not match [1]. -/
def S_g08 : Sch :=
  { const := some (.arr [(.bool true)]) }

/-- Instances and expected outcomes of group 8. -/
def cases_g08 : List (J × Bool) :=
  [((.arr [(.bool true)]), true),
   ((.arr [(.num 1 0)]), false),
   ((.arr [(.num 10 1)]), false)]

/-- const with [true] does not match [1]. 
Every listed instance has exactly the expected outcome. -/
theorem g08_const_with_true_does_not_match_1 :
    (cases_g08).all (fun c => valid REMOTES S_g08 c.1 == c.2) = true := by decide +kernel

/-- const with [true] does not match [1] — [true] is valid (expected: valid). -/
theorem g08_t1_true_is_valid :
    valid REMOTES S_g08
      (.arr [(.bool true)]) = true := by decide +kernel

/-- const with [true] does not match [1] — [1] is invalid (expected: invalid). -/
theorem g08_t2_1_is_invalid :
    valid REMOTES S_g08
      (.arr [(.num 1 0)]) = false := by decide +kernel

/-- const with [true] does not match [1] — [1.0] is invalid (expected: invalid). -/
theorem g08_t3_1_0_is_invalid :
    valid REMOTES S_g08
      (.arr [(.num 10 1)]) = false := by decide +kernel

-- § g09: const with {"a": false} does not match {"a": 0}

/-- Schema of group 9: const with {"a": false} does not match {"a": 0}. -/
def S_g09 : Sch :=
  { const := some (.obj [("a", (.bool false))]) }

/-- Instances and expected outcomes of group 9. -/
def cases_g09 : List (J × Bool) :=
  [((.obj [("a", (.bool false))]), true),
   ((.obj [("a", (.num 0 0))]), false),
   ((.obj [("a", (.num 0 1))]), false)]

/-- const with {"a": false} does not match {"a": 0}. 
Every listed instance has exactly the expected outcome. -/
theorem g09_const_with_a_false_does_not_match_a_0 :
    (cases_g09).all (fun c => valid REMOTES S_g09 c.1 == c.2) = true := by decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": false} is valid (expected: valid). -/
theorem g09_t1_a_false_is_valid :
    valid REMOTES S_g09
      (.obj [("a", (.bool false))]) = true := by decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": 0} is invalid (expected: invalid). -/
theorem g09_t2_a_0_is_invalid :
    valid REMOTES S_g09
      (.obj [("a", (.num 0 0))]) = false := by decide +kernel

/-- const with {"a": false} does not match {"a": 0} — {"a": 0.0} is invalid (expected: invalid). -/
theorem g09_t3_a_0_0_is_invalid :
    valid REMOTES S_g09
      (.obj [("a", (.num 0 1))]) = false := by decide +kernel

-- § g10: const with {"a": true} does not match {"a": 1}

/-- Schema of group 10: const with {"a": true} does not match {"a": 1}. -/
def S_g10 : Sch :=
  { const := some (.obj [("a", (.bool true))]) }

/-- Instances and expected outcomes of group 10. -/
def cases_g10 : List (J × Bool) :=
  [((.obj [("a", (.bool true))]), true),
   ((.obj [("a", (.num 1 0))]), false),
   ((.obj [("a", (.num 10 1))]), false)]

/-- const with {"a": true} does not match {"a": 1}. 
Every listed instance has exactly the expected outcome. -/
theorem g10_const_with_a_true_does_not_match_a_1 :
    (cases_g10).all (fun c => valid REMOTES S_g10 c.1 == c.2) = true := by decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": true} is valid (expected: valid). -/
theorem g10_t1_a_true_is_valid :
    valid REMOTES S_g10
      (.obj [("a", (.bool true))]) = true := by decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": 1} is invalid (expected: invalid). -/
theorem g10_t2_a_1_is_invalid :
    valid REMOTES S_g10
      (.obj [("a", (.num 1 0))]) = false := by decide +kernel

/-- const with {"a": true} does not match {"a": 1} — {"a": 1.0} is invalid (expected: invalid). -/
theorem g10_t3_a_1_0_is_invalid :
    valid REMOTES S_g10
      (.obj [("a", (.num 10 1))]) = false := by decide +kernel

-- § g11: const with 0 does not match other zero-like types

/-- Schema of group 11: const with 0 does not match other zero-like types. -/
def S_g11 : Sch :=
  { const := some (.num 0 0) }

/-- Instances and expected outcomes of group 11. -/
def cases_g11 : List (J × Bool) :=
  [((.bool false), false),
   ((.num 0 0), true),
   ((.num 0 1), true),
   ((.obj []), false),
   ((.arr []), false),
   ((.str ""), false)]

/-- const with 0 does not match other zero-like types. 
Every listed instance has exactly the expected outcome. -/
theorem g11_const_with_0_does_not_match_other_zero_like_type :
    (cases_g11).all (fun c => valid REMOTES S_g11 c.1 == c.2) = true := by decide +kernel

/-- const with 0 does not match other zero-like types — false is invalid (expected: invalid). -/
theorem g11_t1_false_is_invalid :
    valid REMOTES S_g11
      (.bool false) = false := by decide +kernel

/-- const with 0 does not match other zero-like types — integer zero is valid (expected: valid). -/
theorem g11_t2_integer_zero_is_valid :
    valid REMOTES S_g11
      (.num 0 0) = true := by decide +kernel

/-- const with 0 does not match other zero-like types — float zero is valid (expected: valid). -/
theorem g11_t3_float_zero_is_valid :
    valid REMOTES S_g11
      (.num 0 1) = true := by decide +kernel

/-- const with 0 does not match other zero-like types — empty object is invalid (expected: invalid). -/
theorem g11_t4_empty_object_is_invalid :
    valid REMOTES S_g11
      (.obj []) = false := by decide +kernel

/-- const with 0 does not match other zero-like types — empty array is invalid (expected: invalid). -/
theorem g11_t5_empty_array_is_invalid :
    valid REMOTES S_g11
      (.arr []) = false := by decide +kernel

/-- const with 0 does not match other zero-like types — empty string is invalid (expected: invalid). -/
theorem g11_t6_empty_string_is_invalid :
    valid REMOTES S_g11
      (.str "") = false := by decide +kernel

-- § g12: const with 1 does not match true

/-- Schema of group 12: const with 1 does not match true. -/
def S_g12 : Sch :=
  { const := some (.num 1 0) }

/-- Instances and expected outcomes of group 12. -/
def cases_g12 : List (J × Bool) :=
  [((.bool true), false),
   ((.num 1 0), true),
   ((.num 10 1), true)]

/-- const with 1 does not match true. 
Every listed instance has exactly the expected outcome. -/
theorem g12_const_with_1_does_not_match_true :
    (cases_g12).all (fun c => valid REMOTES S_g12 c.1 == c.2) = true := by decide +kernel

/-- const with 1 does not match true — true is invalid (expected: invalid). -/
theorem g12_t1_true_is_invalid :
    valid REMOTES S_g12
      (.bool true) = false := by decide +kernel

/-- const with 1 does not match true — integer one is valid (expected: valid). -/
theorem g12_t2_integer_one_is_valid :
    valid REMOTES S_g12
      (.num 1 0) = true := by decide +kernel

/-- const with 1 does not match true — float one is valid (expected: valid). -/
theorem g12_t3_float_one_is_valid :
    valid REMOTES S_g12
      (.num 10 1) = true := by decide +kernel

-- § g13: const with -2.0 matches integer and float types

/-- Schema of group 13: const with -2.0 matches integer and float types. -/
def S_g13 : Sch :=
  { const := some (.num (-20) 1) }

/-- Instances and expected outcomes of group 13. -/
def cases_g13 : List (J × Bool) :=
  [((.num (-2) 0), true),
   ((.num 2 0), false),
   ((.num (-20) 1), true),
   ((.num 20 1), false),
   ((.num (-200001) 5), false)]

/-- const with -2.0 matches integer and float types. 
Every listed instance has exactly the expected outcome. -/
theorem g13_const_with_2_0_matches_integer_and_float_types :
    (cases_g13).all (fun c => valid REMOTES S_g13 c.1 == c.2) = true := by decide +kernel

/-- const with -2.0 matches integer and float types — integer -2 is valid (expected: valid). -/
theorem g13_t1_integer_2_is_valid :
    valid REMOTES S_g13
      (.num (-2) 0) = true := by decide +kernel

/-- const with -2.0 matches integer and float types — integer 2 is invalid (expected: invalid). -/
theorem g13_t2_integer_2_is_invalid :
    valid REMOTES S_g13
      (.num 2 0) = false := by decide +kernel

/-- const with -2.0 matches integer and float types — float -2.0 is valid (expected: valid). -/
theorem g13_t3_float_2_0_is_valid :
    valid REMOTES S_g13
      (.num (-20) 1) = true := by decide +kernel

/-- const with -2.0 matches integer and float types — float 2.0 is invalid (expected: invalid). -/
theorem g13_t4_float_2_0_is_invalid :
    valid REMOTES S_g13
      (.num 20 1) = false := by decide +kernel

/-- const with -2.0 matches integer and float types — float -2.00001 is invalid (expected: invalid). -/
theorem g13_t5_float_2_00001_is_invalid :
    valid REMOTES S_g13
      (.num (-200001) 5) = false := by decide +kernel

-- § g14: float and integers are equal up to 64-bit representation limits

/-- Schema of group 14: float and integers are equal up to 64-bit representation limits. -/
def S_g14 : Sch :=
  { const := some (.num 9007199254740992 0) }

/-- Instances and expected outcomes of group 14. -/
def cases_g14 : List (J × Bool) :=
  [((.num 9007199254740992 0), true),
   ((.num 9007199254740991 0), false),
   ((.num 90071992547409920 1), true),
   ((.num 90071992547409910 1), false)]

/-- float and integers are equal up to 64-bit representation limits. 
Every listed instance has exactly the expected outcome. -/
theorem g14_float_and_integers_are_equal_up_to_64_bit_repres :
    (cases_g14).all (fun c => valid REMOTES S_g14 c.1 == c.2) = true := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — integer is valid (expected: valid). -/
theorem g14_t1_integer_is_valid :
    valid REMOTES S_g14
      (.num 9007199254740992 0) = true := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — integer minus one is invalid (expected: invalid). -/
theorem g14_t2_integer_minus_one_is_invalid :
    valid REMOTES S_g14
      (.num 9007199254740991 0) = false := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — float is valid (expected: valid). -/
theorem g14_t3_float_is_valid :
    valid REMOTES S_g14
      (.num 90071992547409920 1) = true := by decide +kernel

/-- float and integers are equal up to 64-bit representation limits — float minus one is invalid (expected: invalid). -/
theorem g14_t4_float_minus_one_is_invalid :
    valid REMOTES S_g14
      (.num 90071992547409910 1) = false := by decide +kernel

-- § g15: nul characters in strings

/-- Schema of group 15: nul characters in strings. -/
def S_g15 : Sch :=
  { const := some (.str "hello\x00there") }

/-- Instances and expected outcomes of group 15. -/
def cases_g15 : List (J × Bool) :=
  [((.str "hello\x00there"), true),
   ((.str "hellothere"), false)]

/-- nul characters in strings. 
Every listed instance has exactly the expected outcome. -/
theorem g15_nul_characters_in_strings :
    (cases_g15).all (fun c => valid REMOTES S_g15 c.1 == c.2) = true := by decide +kernel

/-- nul characters in strings — match string with nul (expected: valid). -/
theorem g15_t1_match_string_with_nul :
    valid REMOTES S_g15
      (.str "hello\x00there") = true := by decide +kernel

/-- nul characters in strings — do not match string lacking nul (expected: invalid). -/
theorem g15_t2_do_not_match_string_lacking_nul :
    valid REMOTES S_g15
      (.str "hellothere") = false := by decide +kernel

end EinsteinOS.JsonSchema.ConstEquality
