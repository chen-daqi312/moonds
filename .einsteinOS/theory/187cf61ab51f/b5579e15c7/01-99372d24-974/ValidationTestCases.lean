/-!
# MODULE: validation_test_cases
SOURCES: internal/jsonschema/validate_test.go
The validation tests: the official-suite harness (`TestValidate`), error messages that
name the failing subschema path (`TestValidateErrors`), default validation during
Resolve (`TestValidateDefaults`), `ApplyDefaults` on maps and structs
(`TestApplyDefaults`), and Go structs validated as objects (`TestStructInstance`).

## Source semantics
* Suite harness: a test fails iff validation errs on a valid instance or succeeds on
  an invalid one; remote refs under localhost:1234 load from testdata/remotes and the
  2020-12 meta-schema prefix loads from meta-schemas; anything else is unknown.
* `[["1"]]` against `{prefixItems: [{contains: {type: integer}}]}` fails with an error that
  contains "prefixItems/0" (errors are wrapped with the path of each schema on the way).
* Defaults consistent with their schemas resolve; `{a:1, b:2}` as a default where b is a
  string fails with `has type "integer", want "string"`.
* ApplyDefaults: map `{B:0}` becomes `{A:1, B:0}` (C required, not added); struct `{B:1}`
  becomes `{A:1, B:1, C:0}`.
* Struct instance `{I:1, b:true, P:nil, u:0}`: properties are I, b, P (u is unexported);
  P counts as present for minProperties/required, as absent for maxProperties and for
  optional property schemas; the 17 table cases have the listed outcomes.

## Form template identifiers
* validator from schema_validation → `V` (errors wrapped with `Env.pathOf`)
* harness → `testPasses`, remote loader → `loadRemote`
* struct instance → `Field` list with zero flags, struct validation → `structValidate`
-/

namespace EinsteinOS.ValidationTests

abbrev Str := List Char

/-- A JSON instance; `num n d` is n/d with d > 0. -/
inductive JV where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : Str)
  | arr (xs : List JV)
  | obj (kvs : List (Str × JV))
  deriving Inhabited

/-- Rationals as (numerator, positive denominator). -/
abbrev Q := Int × Nat

/-- A schema node; subschemas are referenced by index. -/
structure Sch where
  schemaV : Str := []
  type : Str := []
  types : Option (List Str) := none
  enum : Option (List JV) := none
  const : Option JV := none
  multipleOf : Option Q := none
  minimum : Option Q := none
  maximum : Option Q := none
  exclMin : Option Q := none
  exclMax : Option Q := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  pattern : Option (Str → Bool) := none
  ref : Option Nat := none
  dynLexical : Option Nat := none
  dynAnchor : Str := []
  allOf : Option (List Nat) := none
  anyOf : Option (List Nat) := none
  oneOf : Option (List Nat) := none
  not : Option Nat := none
  if_ : Option Nat := none
  then_ : Option Nat := none
  else_ : Option Nat := none
  prefixItems : List Nat := []
  items : Option Nat := none
  contains : Option Nat := none
  minContains : Option Nat := none
  maxContains : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  uniqueItems : Bool := false
  unevaluatedItems : Option Nat := none
  properties : List (Str × Nat) := []
  patternProperties : List ((Str → Bool) × Nat) := []
  additionalProperties : Option Nat := none
  propertyNames : Option Nat := none
  minProperties : Option Nat := none
  maxProperties : Option Nat := none
  required : Option (List Str) := none
  dependentRequired : List (Str × List Str) := []
  dependentSchemas : List (Str × Nat) := []
  unevaluatedProperties : Option Nat := none
  base : Nat := 0

/-- The resolved schema graph and the anchors of each base. -/
structure Env where
  sch : Nat → Sch
  anchors : Nat → List (Str × Nat × Bool)
  pathOf : Nat → Str := fun _ => []

/-- Annotations. -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  idx : List Nat := []
  allProps : Bool := false
  props : List Str := []

/-- Merge annotations (caller ⊕ callee). -/
def Ann.merge (a b : Ann) : Ann :=
  ⟨a.allItems || b.allItems, max a.endIndex b.endIndex, a.idx ++ b.idx,
   a.allProps || b.allProps, a.props ++ b.props⟩

/-- Recursive validation, as seen by a phase. -/
abbrev Rec := JV → Nat → Except Str Ann

/-- Succeeds. -/
def isOk {ε α} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

/-- Validate each element; the first failure wins. -/
def checkEach {α} (f : α → Except Str Unit) : List α → Except Str Unit
  | [] => .ok ()
  | x :: xs => match f x with
    | .ok _ => checkEach f xs
    | .error e => .error e

/-- Lift a validation result to unit. -/
def unitOf (r : Except Str Ann) : Except Str Unit := r.map fun _ => ()

/-- Type names. -/
def tInteger : Str := "integer".toList
def tNumber : Str := "number".toList

/-- `jsonType`. -/
def jsonType : JV → Str
  | .null => "null".toList
  | .bool _ => "boolean".toList
  | .num n d => if n % (d : Int) = 0 then tInteger else tNumber
  | .str _ => "string".toList
  | .arr _ => "array".toList
  | .obj _ => "object".toList

/-- The `type` keyword. -/
def typeOk (s : Sch) (t : Str) : Bool :=
  if s.type ≠ [] then t = s.type || (t = tInteger && s.type = tNumber)
  else match s.types with
    | none => true
    | some ts => ts.contains t || (t = tInteger && ts.contains tNumber)

/-- Optional predicate. -/
def opt {α} (o : Option α) (p : α → Bool) : Bool :=
  match o with
  | some a => p a
  | none => false

/-- x < y on rationals. -/
def qlt (x y : Q) : Bool := x.1 * y.2 < y.1 * x.2

/-- x ≤ y on rationals. -/
def qle (x y : Q) : Bool := x.1 * y.2 ≤ y.1 * x.2

/-- Numeric keywords (only for numbers). -/
def checkNumbers (s : Sch) : JV → Except Str Unit
  | .num n d =>
    let x : Q := (n, d)
    if opt s.multipleOf (fun m => (n * m.2) % ((d : Int) * m.1) ≠ 0) then .error "multipleOf".toList
    else if opt s.minimum (fun m => qlt x m) then .error "minimum".toList
    else if opt s.maximum (fun m => qlt m x) then .error "maximum".toList
    else if opt s.exclMin (fun m => qle x m) then .error "exclusiveMinimum".toList
    else if opt s.exclMax (fun m => qle m x) then .error "exclusiveMaximum".toList
    else .ok ()
  | _ => .ok ()

/-- String keywords (only for strings); lengths are code-point counts. -/
def checkStrings (s : Sch) : JV → Except Str Unit
  | .str str =>
    if opt s.minLength (fun m => str.length < m) then .error "minLength".toList
    else if opt s.maxLength (fun m => str.length > m) then .error "maxLength".toList
    else if opt s.pattern (fun re => !re str) then .error "pattern".toList
    else .ok ()
  | _ => .ok ()

/-- Assertions that do not recurse. -/
def checkAssertions (eqv : JV → JV → Bool) (s : Sch) (inst : JV) : Except Str Unit :=
  if !typeOk s (jsonType inst) then
    .error ("type: has type \"".toList ++ jsonType inst ++ "\", want \"".toList ++ s.type ++ "\"".toList)
  else if opt s.enum (fun l => !l.any (eqv · inst)) then .error "enum".toList
  else if opt s.const (fun c => !eqv c inst) then .error "const".toList
  else match checkNumbers s inst with
    | .error e => .error e
    | .ok _ => checkStrings s inst

/-- Outermost-first search of the dynamic scope for a dynamic anchor. -/
def findDyn (E : Env) (stack : List Nat) (a : Str) : Option Nat :=
  stack.findSome? fun sid => match (E.anchors (E.sch sid).base).lookup a with
    | some (t, true) => some t
    | _ => none

/-- `$ref` and `$dynamicRef`. -/
def refPhase (E : Env) (stack : List Nat) (rec : Rec) (s : Sch) (inst : JV) (a : Ann) : Except Str Ann :=
  let r1 : Except Str Ann := match s.ref with
    | none => .ok a
    | some r => (rec inst r).map a.merge
  match r1 with
  | .error e => .error e
  | .ok a => match s.dynLexical with
    | some r => (rec inst r).map a.merge
    | none =>
      if s.dynAnchor = [] then .ok a
      else match findDyn E stack s.dynAnchor with
        | none => .error "missing dynamic anchor".toList
        | some t => (rec inst t).map a.merge

/-- allOf. -/
def allOfP (rec : Rec) (inst : JV) : List Nat → Ann → Except Str Ann
  | [], a => .ok a
  | x :: xs, a => match rec inst x with
    | .ok b => allOfP rec inst xs (a.merge b)
    | .error e => .error e

/-- anyOf/oneOf: number of passing subschemas, with their annotations merged. -/
def collect (rec : Rec) (inst : JV) : List Nat → Ann → Nat × Ann
  | [], a => (0, a)
  | x :: xs, a => match rec inst x with
    | .ok b => let r := collect rec inst xs (a.merge b); (r.1 + 1, r.2)
    | .error _ => collect rec inst xs a

/-- The logic keywords. -/
def logicPhase (rec : Rec) (s : Sch) (inst : JV) (a : Ann) : Except Str Ann :=
  let r1 : Except Str Ann := match s.allOf with
    | none => .ok a
    | some l => allOfP rec inst l a
  match r1 with
  | .error e => .error e
  | .ok a =>
  let r2 : Except Str Ann := match s.anyOf with
    | none => .ok a
    | some l => let c := collect rec inst l a; if c.1 = 0 then .error "anyOf".toList else .ok c.2
  match r2 with
  | .error e => .error e
  | .ok a =>
  let r3 : Except Str Ann := match s.oneOf with
    | none => .ok a
    | some l => let c := collect rec inst l a; if c.1 = 1 then .ok c.2 else .error "oneOf".toList
  match r3 with
  | .error e => .error e
  | .ok a =>
  let r4 : Except Str Ann := match s.not with
    | none => .ok a
    | some n => if isOk (rec inst n) then .error "not".toList else .ok a
  match r4 with
  | .error e => .error e
  | .ok a =>
  match s.if_ with
  | none => .ok a
  | some i => match rec inst i with
    | .ok b => let a := a.merge b; match s.then_ with
      | none => .ok a
      | some t => (rec inst t).map a.merge
    | .error _ => match s.else_ with
      | none => .ok a
      | some e => (rec inst e).map a.merge

/-- Some two items are Equal. -/
def hasDup (eqv : JV → JV → Bool) : List JV → Bool
  | [] => false
  | x :: r => r.any (eqv x) || hasDup eqv r

/-- Array applicators and assertions. -/
def arrayPhase (eqv : JV → JV → Bool) (rec : Rec) (s : Sch) (xs : List JV) (a : Ann) : Except Str Ann :=
  match checkEach (fun p => unitOf (rec p.1 p.2)) (xs.zip s.prefixItems) with
  | .error e => .error e
  | .ok _ =>
  let a := { a with endIndex := max a.endIndex (min s.prefixItems.length xs.length) }
  let r : Except Str Ann := match s.items with
    | none => .ok a
    | some it => match checkEach (fun x => unitOf (rec x it)) (xs.drop s.prefixItems.length) with
      | .error e => .error e
      | .ok _ => .ok { a with allItems := true }
  match r with
  | .error e => .error e
  | .ok a =>
  let cidx : List Nat := match s.contains with
    | none => []
    | some c => (List.range xs.length).filter fun i => isOk (rec (xs.getD i .null) c)
  let n := cidx.length
  let a := { a with idx := a.idx ++ cidx }
  if s.contains.isSome ∧ n = 0 ∧ (opt s.minContains (· > 0) ∨ s.minContains.isNone) then .error "contains".toList
  else if s.contains.isSome ∧ opt s.minContains (n < ·) then .error "minContains".toList
  else if s.contains.isSome ∧ opt s.maxContains (n > ·) then .error "maxContains".toList
  else if opt s.minItems (xs.length < ·) then .error "minItems".toList
  else if opt s.maxItems (xs.length > ·) then .error "maxItems".toList
  else if s.uniqueItems ∧ hasDup eqv xs then .error "uniqueItems".toList
  else match s.unevaluatedItems with
    | some u =>
      if a.allItems then .ok a
      else
        let todo := ((List.range xs.length).filter fun i => a.endIndex ≤ i ∧ i ∉ a.idx)
        match checkEach (fun i => unitOf (rec (xs.getD i .null) u)) todo with
        | .error e => .error e
        | .ok _ => .ok { a with allItems := true }
    | none => .ok a

/-- A trivially accepting validator, for examples. -/
def accept : Rec := fun _ _ => .ok {}

/-- A validator that accepts exactly integers, for examples. -/
def onlyInts : Rec := fun v _ => match v with
  | .num n d => if n % (d : Int) = 0 then .ok {} else .error "x".toList
  | _ => .error "x".toList

/-- Key lookup in an object instance. -/
def has (kvs : List (Str × JV)) (k : Str) : Bool := (kvs.lookup k).isSome

/-- Object applicators and assertions. -/
def objectPhase (rec : Rec) (s : Sch) (kvs : List (Str × JV)) (a : Ann) : Except Str Ann :=
  let present := s.properties.filter fun p => has kvs p.1
  match checkEach (fun p => unitOf (rec ((kvs.lookup p.1).getD .null) p.2)) present with
  | .error e => .error e
  | .ok _ =>
  let pmatches := kvs.flatMap fun kv => (s.patternProperties.filter fun rp => rp.1 kv.1).map fun rp => (kv, rp.2)
  match checkEach (fun m => unitOf (rec m.1.2 m.2)) pmatches with
  | .error e => .error e
  | .ok _ =>
  let eval := present.map Prod.fst ++ pmatches.map (·.1.1)
  let rest := kvs.filter fun kv => kv.1 ∉ eval
  let r : Except Str (List Str) := match s.additionalProperties with
    | none => .ok eval
    | some ap => match checkEach (fun kv => unitOf (rec kv.2 ap)) rest with
      | .error e => .error e
      | .ok _ => .ok (eval ++ rest.map Prod.fst)
  match r with
  | .error e => .error e
  | .ok eval =>
  let a := { a with props := a.props ++ eval }
  let rn : Except Str Unit := match s.propertyNames with
    | none => .ok ()
    | some pn => checkEach (fun kv => unitOf (rec (.str kv.1) pn)) kvs
  match rn with
  | .error e => .error e
  | .ok _ =>
  if opt s.minProperties (kvs.length < ·) then .error "minProperties".toList
  else if opt s.maxProperties (kvs.length > ·) then .error "maxProperties".toList
  else if opt s.required (fun req => req.any fun p => !has kvs p) then .error "required".toList
  else if s.dependentRequired.any (fun d => has kvs d.1 && d.2.any fun p => !has kvs p) then
    .error "dependentRequired".toList
  else
  let deps := s.dependentSchemas.filter fun d => has kvs d.1
  let rd : Except Str Ann := deps.foldl (fun acc d => match acc with
      | .error e => .error e
      | .ok a => (rec (.obj kvs) d.2).map a.merge) (.ok a)
  match rd with
  | .error e => .error e
  | .ok a =>
  match s.unevaluatedProperties with
  | some u =>
    if a.allProps then .ok a
    else match checkEach (fun kv => unitOf (rec kv.2 u)) (kvs.filter fun kv => kv.1 ∉ a.props) with
      | .error e => .error e
      | .ok _ => .ok { a with allProps := true }
  | none => .ok a

/-- `state.validate`, bounded by fuel; `stack` is the dynamic scope (outermost first). -/
def V (E : Env) (eqv : JV → JV → Bool) : Nat → List Nat → JV → Nat → Except Str Ann
  | 0, _, _, _ => .error "depth".toList
  | f + 1, stack, inst, sid =>
    Except.mapError (fun e => "validating ".toList ++ E.pathOf sid ++ ": ".toList ++ e) <|
    let s := E.sch sid
    let st := stack ++ [sid]
    let rec_ : Rec := V E eqv f st
    match checkAssertions eqv s inst with
    | .error e => .error e
    | .ok _ =>
    match refPhase E st rec_ s inst {} with
    | .error e => .error e
    | .ok a =>
    match logicPhase rec_ s inst a with
    | .error e => .error e
    | .ok a =>
    match (match inst with | .arr xs => arrayPhase eqv rec_ s xs a | _ => .ok a) with
    | .error e => .error e
    | .ok a => match inst with
      | .obj kvs => objectPhase rec_ s kvs a
      | _ => .ok a

/-- `validateDefaults` over the list (schema index, default, has-$dynamicRef). -/
def validateDefaults (val : JV → Nat → Except Str Ann) : List (Nat × Option JV × Bool) → Except Str Unit
  | [] => .ok ()
  | (sid, d, dyn) :: rest =>
    if dyn then .error "validateDefaults does not support dynamic refs".toList
    else match d with
      | none => validateDefaults val rest
      | some v => match val v sid with
        | .error e => .error e
        | .ok _ => validateDefaults val rest

/-- `ApplyDefaults` on a map: add missing, non-required properties that have defaults. -/
def applyDefaultsMap (props : List (Str × Option JV)) (required : List Str) (m : List (Str × JV)) :
    List (Str × JV) :=
  props.foldl (fun m p => match p.2 with
    | some d => if p.1 ∈ required ∨ has m p.1 then m else m ++ [(p.1, d)]
    | none => m) m

/-- A struct field: (name, value, isZero). -/
abbrev Field := Str × JV × Bool

/-- `ApplyDefaults` on a struct: zero-valued optional fields take their default. -/
def applyDefaultsStruct (dflt : Str → Option JV) (required : List Str) (fs : List Field) : List Field :=
  fs.map fun f => match dflt f.1 with
    | some d => if f.2.2 ∧ f.1 ∉ required then (f.1, d, false) else f
    | none => f

/-- `numPropertiesBounds` for a struct: (non-zero or required, all fields). -/
def numPropertiesBounds (fs : List Field) (required : List Str) : Nat × Nat :=
  ((fs.filter fun f => !f.2.2 || f.1 ∈ required).length, fs.length)

/-- minProperties is checked against the upper bound (zero fields might be present). -/
def structMinOk (fs : List Field) (req : List Str) (m : Nat) : Bool := (numPropertiesBounds fs req).2 ≥ m

/-- maxProperties is checked against the lower bound (zero fields might be absent). -/
def structMaxOk (fs : List Field) (req : List Str) (m : Nat) : Bool := (numPropertiesBounds fs req).1 ≤ m

/-- `properties` of a struct skips zero fields marked omitempty/omitzero. -/
def structProperties (fs : List (Field × Bool)) : List Str :=
  (fs.filter fun f => !(f.1.2.2 && f.2)).map (·.1.1)

/-- Does `pat` occur in `s`? -/
def containsStr (s pat : Str) : Bool :=
  (List.range (s.length + 1)).any fun i => (s.drop i).take pat.length == pat

/-- The error text, or empty on success. -/
def errText {α} : Except Str α → Str
  | .error e => e
  | .ok _ => []

-- § TestValidate

/-- One suite test passes iff the outcome matches the expected validity. -/
def testPasses (validated : Bool) (valid : Bool) : Bool := validated == valid

/-- An error on a valid instance fails the test ("wanted success"). -/
theorem harness_wanted_success : testPasses false true = false := rfl

/-- Success on an invalid instance fails the test ("succeeded but wanted failure"). -/
theorem harness_wanted_failure : testPasses true false = false := rfl

/-- Matching outcomes pass. -/
theorem harness_match (b : Bool) : testPasses b b = true := by cases b <;> rfl

/-- Where `loadRemote` reads a schema from. -/
inductive Source where
  | remotes (path : Str)
  | metaSchema (name : Str)
  | unknown
  deriving DecidableEq

/-- `loadRemote`. -/
def loadRemote (host path uri : Str) : Source :=
  let metaPrefix := "https://json-schema.org/draft/2020-12/".toList
  if host = "localhost:1234".toList then .remotes ("testdata/remotes".toList ++ path)
  else if metaPrefix.isPrefixOf uri then .metaSchema ("meta-schemas/draft2020-12/".toList ++ uri.drop metaPrefix.length ++ ".json".toList)
  else .unknown

/-- localhost:1234 refers to the remotes directory of the test suite. -/
theorem loadRemote_localhost (p u : Str) :
    loadRemote "localhost:1234".toList p u = .remotes ("testdata/remotes".toList ++ p) := by
  simp [loadRemote]

/-- Meta-schema URIs load from the meta-schemas directory. -/
theorem loadRemote_meta :
    loadRemote "json-schema.org".toList [] "https://json-schema.org/draft/2020-12/meta/core".toList =
      .metaSchema "meta-schemas/draft2020-12/meta/core.json".toList := by decide

-- § TestValidateErrors

/-- Schema 0 = {prefixItems:[1]}, 1 = {contains:2}, 2 = {type:"integer"}. -/
def errEnv : Env where
  sch := fun n => if n = 0 then { prefixItems := [1] } else if n = 1 then { contains := some 2 } else { type := tInteger }
  anchors := fun _ => []
  pathOf := fun n => if n = 0 then "root".toList else if n = 1 then "/prefixItems/0".toList else "/prefixItems/0/contains".toList

/-- Validating [["1"]] fails, and the error names "prefixItems/0". -/
theorem validate_errors :
    containsStr (errText (V errEnv (fun _ _ => false) 10 [] (.arr [.arr [.str ['1']]]) 0)) "prefixItems/0".toList = true := by
  decide

-- § TestValidateDefaults

/-- Schemas: 0 = {properties: {a: 1, b: 2}}, 1 = {type: integer}, 2 = {type: string}. -/
def defEnv : Env where
  sch := fun n => if n = 0 then { properties := [(['a'], 1), (['b'], 2)] }
    else if n = 1 then { type := tInteger } else { type := "string".toList }
  anchors := fun _ => []

/-- Validate defaults with the validator. -/
def checkDefaults (ds : List (Nat × Option JV × Bool)) : Except Str Unit :=
  validateDefaults (fun v sid => V defEnv (fun _ _ => false) 10 [] v sid) ds

/-- Consistent defaults (a:1, b:"s", root {a:1, b:"two"}) resolve. -/
theorem defaults_ok :
    checkDefaults [(0, some (.obj [(['a'], .num 1 1), (['b'], .str "two".toList)]), false),
                   (1, some (.num 1 1), false), (2, some (.str ['s']), false)] = .ok () := rfl

/-- The default {a:1, b:2} fails: b has type "integer", want "string". -/
theorem defaults_bad :
    containsStr (errText (checkDefaults [(0, some (.obj [(['a'], .num 1 1), (['b'], .num 2 1)]), false),
                   (1, some (.num 3 1), false), (2, some (.str ['s']), false)]))
      "has type \"integer\", want \"string\"".toList = true := by decide

-- § TestApplyDefaults

/-- Map case: A filled from its default, B untouched, C (required) not added. -/
theorem apply_defaults_map :
    applyDefaultsMap [(['A'], some (.num 1 1)), (['B'], some (.num 2 1)), (['C'], some (.num 3 1))] [['C']]
      [(['B'], .num 0 1)] = [(['B'], .num 0 1), (['A'], .num 1 1)] := rfl

/-- Struct case: A filled, B untouched (non-zero), C untouched (required). -/
theorem apply_defaults_struct :
    applyDefaultsStruct (fun n => if n = ['A'] then some (.num 1 1) else if n = ['B'] then some (.num 2 1) else some (.num 3 1))
      [['C']] [(['A'], .num 0 1, true), (['B'], .num 1 1, false), (['C'], .num 0 1, true)] =
      [(['A'], .num 1 1, false), (['B'], .num 1 1, false), (['C'], .num 0 1, true)] := rfl

-- § TestStructInstance

/-- The keywords the struct cases use. -/
structure SS where
  minProperties : Option Nat := none
  maxProperties : Option Nat := none
  required : List Str := []
  propNameMinLength : Option Nat := none
  properties : List (Str × Str) := []
  additionalFalse : Bool := false
  dependentRequired : List (Str × List Str) := []
  dependentFalse : List Str := []
  unevaluatedFalse : Bool := false

/-- Validation of a struct instance (fields: JSON name, value, is-zero). -/
def structValidate (s : SS) (fs : List Field) : Bool :=
  let names := fs.map (·.1)
  let has := fun p => names.contains p
  let (lo, hi) := numPropertiesBounds fs s.required
  let propsOk := s.properties.all fun (p, t) =>
    match fs.find? (·.1 = p) with
    | none => true
    | some (_, v, z) => (z && !s.required.contains p) || typeOk { type := t } (jsonType v)
  let evaluated := s.properties.filter (fun pt => has pt.1) |>.map Prod.fst
  opt s.minProperties (fun m => hi < m) == false &&
  opt s.maxProperties (fun m => lo > m) == false &&
  s.required.all has &&
  opt s.propNameMinLength (fun m => names.any (·.length < m)) == false &&
  propsOk &&
  !(s.additionalFalse && names.any (fun n => !evaluated.contains n)) &&
  s.dependentRequired.all (fun (d, rs) => !has d || rs.all has) &&
  s.dependentFalse.all (fun d => !has d) &&
  !(s.unevaluatedFalse && names.any (fun n => !evaluated.contains n))

/-- The instance {I: 1, b: true, P: nil}; `u` is unexported, hence not a field. -/
def inst : List Field := [(['I'], .num 1 1, false), (['b'], .bool true, false), (['P'], .null, true)]

/-- minProperties 4 fails; minProperties 3 passes (P interpreted as present). -/
theorem struct_minProperties :
    structValidate { minProperties := some 4 } inst = false ∧ structValidate { minProperties := some 3 } inst = true := by
  decide

/-- maxProperties 1 fails; maxProperties 2 passes (P interpreted as absent). -/
theorem struct_maxProperties :
    structValidate { maxProperties := some 1 } inst = false ∧ structValidate { maxProperties := some 2 } inst = true := by
  decide

/-- Required uses JSON names: "i" and "B" are missing; "I" is present. -/
theorem struct_required_names :
    structValidate { required := [['i']] } inst = false ∧ structValidate { required := [['B']] } inst = false ∧
    structValidate { required := [['I']] } inst = true := by decide

/-- propertyNames with minLength 2 fails: every name has length 1. -/
theorem struct_propertyNames : structValidate { propNameMinLength := some 2 } inst = false := by decide

/-- properties: b is a boolean, not a number. -/
theorem struct_properties :
    structValidate { properties := [(['b'], "boolean".toList)] } inst = true ∧
    structValidate { properties := [(['b'], tNumber)] } inst = false := by decide

/-- Required I and P passes (P interpreted as present). -/
theorem struct_required_P : structValidate { required := [['I'], ['P']] } inst = true := by decide

/-- Required P with a number schema fails: P is present but nil, not a number. -/
theorem struct_required_P_number :
    structValidate { required := [['I'], ['P']], properties := [(['P'], tNumber)] } inst = false := by decide

/-- Optional P with a number schema passes: zero P is interpreted as absent. -/
theorem struct_optional_P_number :
    structValidate { required := [['I']], properties := [(['P'], tNumber)] } inst = true := by decide

/-- additionalProperties false fails: I, b and P are not covered by properties. -/
theorem struct_additional_false : structValidate { required := [['I']], additionalFalse := true } inst = false := by
  decide

/-- dependentRequired b → u fails: u is not a property. -/
theorem struct_dependentRequired : structValidate { dependentRequired := [(['b'], [['u']])] } inst = false := by decide

/-- dependentSchemas b → false fails because b is present. -/
theorem struct_dependentSchemas : structValidate { dependentFalse := [['b']] } inst = false := by decide

/-- unevaluatedProperties false fails. -/
theorem struct_unevaluated : structValidate { unevaluatedFalse := true } inst = false := by decide

end EinsteinOS.ValidationTests
