/-!
# MODULE: schema_validation
SOURCES: internal/jsonschema/validate.go
Validation of a JSON instance (a map/slice value or a Go struct) against a resolved
draft 2020-12 schema, including the annotations that `unevaluatedItems` and
`unevaluatedProperties` depend on, the dynamic scope used by `$dynamicRef`, default
application, and property-count bounds.

## Source semantics
* `Validate` refuses schemas whose `$schema` is set to anything but draft 2020-12,
  then validates the root; every keyword that is present must hold. A successful call
  hands its annotations to its caller; a failed call hands over none.
* `type`: the instance's JSON type must equal `Type` or be in `Types`, where `number`
  also admits integers. `enum` (if non-nil) requires equality with some element, so an
  empty enum rejects everything; `const` requires equality.
* Numeric keywords (`multipleOf`, `minimum`, `maximum`, `exclusiveMinimum`,
  `exclusiveMaximum`) apply only to numbers; `multipleOf` divides as floats, so a zero
  divisor rejects every number. String keywords apply only to strings; lengths count
  Unicode code points and `pattern` must match.
* `$ref` validates the instance against the referenced schema and keeps its annotations.
* `allOf` needs every subschema, `anyOf` at least one, `oneOf` exactly one, and each
  successful subschema contributes its annotations; `not` inverts and contributes none;
  `if` selects `then` on success and `else` on failure (either may be absent).
* Arrays: `prefixItems` checks positionally (shorter arrays are fine) and marks those
  indexes evaluated; `items` checks the rest and marks all items evaluated; `contains`
  needs at least one match unless `minContains` is 0, marks the matching indexes, and
  `minContains`/`maxContains` bound the match count; `minItems`/`maxItems` bound the
  length; `uniqueItems` rejects equal items; `unevaluatedItems` checks every item that
  no successful keyword evaluated, after which all items count as evaluated.
* Objects: `properties` apply only to present properties (and, on a struct, not to a
  zero-valued optional field); `patternProperties` apply to every property whose name
  matches; `additionalProperties` applies to the properties neither of them evaluated
  in this schema; `propertyNames` validates each name as a string; `required` and
  `dependentRequired` demand presence; `minProperties`/`maxProperties` use the
  generous struct bounds; `dependentSchemas` validates the whole instance when its
  property is present; `unevaluatedProperties` checks every property not evaluated by
  this schema or its successful in-place subschemas.
* A struct's properties are its fields; a field is present even when zero, but the
  property iterator skips zero fields marked `omitempty`/`omitzero`.
* `$dynamicRef` uses the outermost schema on the dynamic stack whose base has a
  matching `$dynamicAnchor`; none is an error. The stack is restored after each call.
* A map instance whose key kind is not string is an error before any object keyword.
* A `$dynamicRef` either behaves like `$ref` (lexical) or validates against the schema of
  the outermost dynamic-scope frame carrying its `$dynamicAnchor`, failing if there is none.
* `validateDefaults` treats each schema with a default as its own root and validates the
  default against it; `Resolve` runs it only when `ValidateDefaults` is set.
* `ApplyDefaults` fills only missing (map) or zero (struct) non-required properties that
  have a default; `numPropertiesBounds` is (len, len) for maps and
  (#non-zero-or-required, #fields) for structs; `validateDefaults` rejects dynamic refs.

## Form template identifiers
JSON instance → `JVal` (map → `obj`, struct → `strct` with (name, value, isZero, omitempty));
property → `property`; properties → `properties`; numPropertiesBounds → `numPropertiesBounds`;
Schema (validation keywords) → `Sch` (`$ref` resolved target → `refS`, `Not` → `notS`,
`If/Then/Else` → `ifS/thenS/elseS`, compiled regexps → predicates);
annotations → `Ann`; jsonType → `jsonType`; state.validate → `validateA` (returns the
annotations on success; fuel-indexed: each nested call uses one unit and exhausted fuel
fails), split into `localOk` (type, enum, const, numbers, strings), `logicA` (`$ref`, allOf,
anyOf, oneOf, not, if/then/else), `arrA` (arrays), `objA` (objects); success predicate →
`validate`; Resolved.Validate → `Validate`; state.stack / resolveDynamicRef → `Frame` /
`findDynamic`; ApplyDefaults → `applyDefaults` / `applyDefaultsStruct`; validateDefaults'
dynamic-ref guard → `defaultsGuard`; validateDefaults → `validateDefaults` over `DefaultSite`;
ResolveOptions.ValidateDefaults → `resolveDefaults`; the $dynamicRef block → `dynRefStep` over
`DynRef`; the map-key-kind checks → `mapKeyGuard`. Value equality is mathematical equality of canonical
values (the computable `Equal` is in `json_value_equality`).
-/

namespace EinsteinOS.Validate

noncomputable section

-- § Instances

/-- A JSON instance (numbers as normalized rationals, strings as code points). Struct fields
    carry their name, value, whether the value is the zero value, and whether the field is
    marked `omitempty`/`omitzero`. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (r : Rat)
  | str (s : List Char)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))
  | strct (fs : List (String × JVal × Bool × Bool))

/-- Instance equality is mathematical equality of canonical values. -/
instance : DecidableEq JVal := fun a b => Classical.propDecidable (a = b)

/-- `jsonType`. -/
def jsonType : JVal → String
  | .null => "null"
  | .bool _ => "boolean"
  | .num r => if r.den = 1 then "integer" else "number"
  | .str _ => "string"
  | .arr _ => "array"
  | .obj _ => "object"
  | .strct _ => "object"

/-- Key lookup in a map instance. -/
def prop (kvs : List (String × JVal)) (p : String) : Option JVal :=
  (kvs.find? (fun e => e.1 = p)).map Prod.snd

/-- `property`: the map value or struct field of that name (a zero field is present). -/
def property : JVal → String → Option JVal
  | .obj kvs, p => prop kvs p
  | .strct fs, p => (fs.find? (fun f => f.1 = p)).map (fun f => f.2.1)
  | _, _ => none

/-- Whether the struct field of that name holds its zero value. -/
def fieldZero : JVal → String → Bool
  | .strct fs, p => match fs.find? (fun f => f.1 = p) with
    | some f => f.2.2.1
    | none => false
  | _, _ => false

/-- `properties`: the iterated properties (zero `omitempty`/`omitzero` struct fields skipped). -/
def properties : JVal → List (String × JVal)
  | .obj kvs => kvs
  | .strct fs => (fs.filter (fun f => !(f.2.2.1 && f.2.2.2))).map (fun f => (f.1, f.2.1))
  | _ => []

/-- Whether object keywords apply. -/
def isObject : JVal → Bool
  | .obj _ => true
  | .strct _ => true
  | _ => false

/-- Whether the instance is a struct. -/
def isStruct : JVal → Bool
  | .strct _ => true
  | _ => false

/-- `numPropertiesBounds`. -/
def numPropertiesBounds (v : JVal) (req : List String) : Nat × Nat :=
  match v with
  | .obj kvs => (kvs.length, kvs.length)
  | .strct fs => ((fs.filter (fun f => !f.2.2.1 || decide (f.1 ∈ req))).length, fs.length)
  | _ => (0, 0)

-- § Schemas and annotations

/-- The validation keywords of `Schema`. -/
structure Sch where
  schemaDecl : String := ""
  ty : String := ""
  tys : Option (List String) := none
  enum : Option (List JVal) := none
  const : Option JVal := none
  multipleOf : Option Rat := none
  minimum : Option Rat := none
  maximum : Option Rat := none
  exclusiveMinimum : Option Rat := none
  exclusiveMaximum : Option Rat := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  pattern : Option (List Char → Bool) := none
  refS : Option Sch := none
  allOf : Option (List Sch) := none
  anyOf : Option (List Sch) := none
  oneOf : Option (List Sch) := none
  notS : Option Sch := none
  ifS : Option Sch := none
  thenS : Option Sch := none
  elseS : Option Sch := none
  prefixItems : List Sch := []
  items : Option Sch := none
  contains : Option Sch := none
  minContains : Option Nat := none
  maxContains : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  uniqueItems : Bool := false
  unevaluatedItems : Option Sch := none
  properties : List (String × Sch) := []
  patternProperties : List ((String → Bool) × Sch) := []
  additionalProperties : Option Sch := none
  propertyNames : Option Sch := none
  required : List String := []
  dependentRequired : List (String × List String) := []
  dependentSchemas : List (String × Sch) := []
  unevaluatedProperties : Option Sch := none
  minProperties : Option Nat := none
  maxProperties : Option Nat := none

/-- The empty schema `{}` (JSON `true`). -/
def emptyS : Sch := {}

/-- `falseSchema`: `{not: {}}` (JSON `false`). -/
def falseS : Sch := { notS := some {} }

/-- A JSON boolean as a schema. -/
def ofBool (b : Bool) : Sch := if b then emptyS else falseS

/-- `annotations`. -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  idx : List Nat := []
  allProps : Bool := false
  props : List String := []

/-- `annotations.merge`. -/
def Ann.merge (a b : Ann) : Ann :=
  { allItems := a.allItems || b.allItems, endIndex := max a.endIndex b.endIndex,
    idx := a.idx ++ b.idx, allProps := a.allProps || b.allProps, props := a.props ++ b.props }

/-- `noteEndIndex`. -/
def Ann.noteEnd (a : Ann) (e : Nat) : Ann := if e > a.endIndex then { a with endIndex := e } else a

/-- `noteIndex`. -/
def Ann.noteIdx (a : Ann) (i : Nat) : Ann := { a with idx := i :: a.idx }

/-- `noteProperties`. -/
def Ann.noteProps (a : Ann) (ps : List String) : Ann := { a with props := a.props ++ ps }

-- § Local keywords

/-- `type`. -/
def typeOk (s : Sch) (v : JVal) : Bool :=
  let got := jsonType v
  if s.ty ≠ "" then decide (got = s.ty ∨ (got = "integer" ∧ s.ty = "number"))
  else match s.tys with
    | none => true
    | some ts => decide (got ∈ ts ∨ (got = "integer" ∧ "number" ∈ ts))

/-- `enum`. -/
def enumOk (s : Sch) (v : JVal) : Bool :=
  match s.enum with
  | none => true
  | some es => decide (v ∈ es)

/-- `const`. -/
def constOk (s : Sch) (v : JVal) : Bool :=
  match s.const with
  | none => true
  | some c => decide (v = c)

/-- The numeric keywords (numbers only). -/
def numOk (s : Sch) (v : JVal) : Bool :=
  match v with
  | .num r =>
    (match s.multipleOf with
     | none => true
     | some m => if m = 0 then false else decide ((r / m).den = 1)) &&
    (match s.minimum with | none => true | some m => decide (m ≤ r)) &&
    (match s.maximum with | none => true | some m => decide (r ≤ m)) &&
    (match s.exclusiveMinimum with | none => true | some m => decide (m < r)) &&
    (match s.exclusiveMaximum with | none => true | some m => decide (r < m))
  | _ => true

/-- The string keywords (strings only). -/
def strOk (s : Sch) (v : JVal) : Bool :=
  match v with
  | .str cs =>
    (match s.minLength with | none => true | some m => decide (m ≤ cs.length)) &&
    (match s.maxLength with | none => true | some m => decide (cs.length ≤ m)) &&
    (match s.pattern with | none => true | some re => re cs)
  | _ => true

/-- All keywords that look only at the instance itself. -/
def localOk (s : Sch) (v : JVal) : Bool :=
  typeOk s v && enumOk s v && constOk s v && numOk s v && strOk s v

-- § In-place applicators

/-- `allOf`: every subschema must succeed; their annotations are merged in order. -/
def allFold (rec : Sch → JVal → Option Ann) (v : JVal) : List Sch → Ann → Option Ann
  | [], a => some a
  | t :: ts, a =>
    match rec t v with
    | none => none
    | some b => allFold rec v ts (a.merge b)

/-- `$ref`. -/
def refStep (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match s.refS with
  | none => some a
  | some t => (rec t v).map a.merge

/-- `allOf`. -/
def allStep (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match s.allOf with
  | none => some a
  | some ss => allFold rec v ss a

/-- `anyOf`: every subschema is tried so that all successful annotations are collected. -/
def anyStep (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match s.anyOf with
  | none => some a
  | some ss =>
    let oks := ss.filterMap (rec · v)
    if oks = [] then none else some (oks.foldl Ann.merge a)

/-- `oneOf`. -/
def oneStep (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match s.oneOf with
  | none => some a
  | some ss =>
    let oks := ss.filterMap (rec · v)
    if oks.length = 1 then some (oks.foldl Ann.merge a) else none

/-- `not` (its annotations are ignored). -/
def notStep (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match s.notS with
  | none => some a
  | some t => if (rec t v).isSome then none else some a

/-- `if` / `then` / `else`. -/
def ifStep (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match s.ifS with
  | none => some a
  | some c =>
    match rec c v with
    | some ca =>
      match s.thenS with
      | none => some (a.merge ca)
      | some t => (rec t v).map (a.merge ca).merge
    | none =>
      match s.elseS with
      | none => some a
      | some e => (rec e v).map a.merge

/-- The in-place applicators, in source order. -/
def logicA (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) : Option Ann :=
  (refStep rec s v {}).bind fun a => (allStep rec s v a).bind fun a =>
  (anyStep rec s v a).bind fun a => (oneStep rec s v a).bind fun a =>
  (notStep rec s v a).bind fun a => ifStep rec s v a

-- § Arrays

/-- `contains` with `minContains`/`maxContains`: the updated annotations, or failure. -/
def containsStep (rec : Sch → JVal → Option Ann) (s : Sch) (xs : List JVal) (a : Ann) :
    Option Ann :=
  match s.contains with
  | none => some a
  | some c =>
    let hits := (xs.zipIdx.filter (fun p => (rec c p.1).isSome)).map Prod.snd
    let n := hits.length
    if (n == 0 && (match s.minContains with | none => true | some m => decide (m > 0))) then none
    else if (match s.minContains with | none => false | some m => decide (n < m)) then none
    else if (match s.maxContains with | none => false | some m => decide (n > m)) then none
    else some (hits.foldl Ann.noteIdx a)

/-- The array keywords. -/
def arrA (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  match v with
  | .arr xs =>
    if !(s.prefixItems.zip xs).all (fun p => (rec p.1 p.2).isSome) then none else
    let a := a.noteEnd (min s.prefixItems.length xs.length)
    let itemsRes : Option Ann :=
      match s.items with
      | none => some a
      | some it =>
        if (xs.drop s.prefixItems.length).all (fun x => (rec it x).isSome)
        then some { a with allItems := true } else none
    itemsRes.bind fun a => (containsStep rec s xs a).bind fun a =>
    if (match s.minItems with | none => false | some m => decide (xs.length < m)) then none
    else if (match s.maxItems with | none => false | some m => decide (xs.length > m)) then none
    else if s.uniqueItems ∧ ¬ xs.Nodup then none
    else
      match s.unevaluatedItems with
      | none => some a
      | some u =>
        if a.allItems then some a
        else if (xs.zipIdx.filter (fun p => decide (a.endIndex ≤ p.2) && !decide (p.2 ∈ a.idx))).all
            (fun p => (rec u p.1).isSome)
        then some { a with allItems := true } else none
  | _ => some a

-- § Objects

/-- `dependentSchemas`: each applicable subschema must succeed; annotations are merged. -/
def depFold (rec : Sch → JVal → Option Ann) (v : JVal) : List (String × Sch) → Ann → Option Ann
  | [], a => some a
  | d :: ds, a =>
    if (property v d.1).isSome then
      match rec d.2 v with
      | none => none
      | some b => depFold rec v ds (a.merge b)
    else depFold rec v ds a

/-- The names evaluated by `properties`, with their results (absent and zero optional struct
    fields are skipped). -/
def propChecks (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) : List (String × Bool) :=
  s.properties.filterMap fun ps =>
    match property v ps.1 with
    | none => none
    | some x =>
      if isStruct v ∧ fieldZero v ps.1 ∧ ps.1 ∉ s.required then none
      else some (ps.1, (rec ps.2 x).isSome)

/-- The (name, result) pairs of `patternProperties`: one per property and matching pattern. -/
def patChecks (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) : List (String × Bool) :=
  (properties v).flatMap fun kx =>
    (s.patternProperties.filter (fun q => q.1 kx.1)).map fun q => (kx.1, (rec q.2 kx.2).isSome)

/-- The object keywords. -/
def objA (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann) : Option Ann :=
  if !isObject v then some a else
  let pc := propChecks rec s v
  let pp := patChecks rec s v
  if !(pc.all Prod.snd && pp.all Prod.snd) then none else
  let eval := pc.map Prod.fst ++ pp.map Prod.fst
  let others := (properties v).filter (fun kx => kx.1 ∉ eval)
  let addl : Option (List String) :=
    match s.additionalProperties with
    | none => some []
    | some ap => if others.all (fun kx => (rec ap kx.2).isSome) then some (others.map Prod.fst) else none
  addl.bind fun e3 =>
  let a := a.noteProps (eval ++ e3)
  let b := numPropertiesBounds v s.required
  if !(match s.propertyNames with
       | none => true
       | some pn => (properties v).all (fun kx => (rec pn (.str kx.1.toList)).isSome)) then none
  else if (match s.minProperties with | none => false | some m => decide (b.2 < m)) then none
  else if (match s.maxProperties with | none => false | some m => decide (b.1 > m)) then none
  else if !s.required.all (fun r => (property v r).isSome) then none
  else if !s.dependentRequired.all (fun d =>
      !(property v d.1).isSome || d.2.all (fun r => (property v r).isSome)) then none
  else (depFold rec v s.dependentSchemas a).bind fun a =>
    match s.unevaluatedProperties with
    | none => some a
    | some u =>
      if a.allProps then some a
      else if ((properties v).filter (fun kx => kx.1 ∉ a.props)).all (fun kx => (rec u kx.2).isSome)
      then some { a with allProps := true } else none

-- § The validator

/-- `state.validate` with `fuel` nested calls available: the annotations on success. -/
def validateA : Nat → Sch → JVal → Option Ann
  | 0, _, _ => none
  | n + 1, s, v =>
    if localOk s v then
      (logicA (validateA n) s v).bind fun a =>
      (arrA (validateA n) s v a).bind fun a => objA (validateA n) s v a
    else none

/-- Whether validation succeeds. -/
def validate (n : Nat) (s : Sch) (v : JVal) : Bool := (validateA n s v).isSome

/-- The draft we can validate. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `Resolved.Validate`. -/
def Validate (fuel : Nat) (s : Sch) (v : JVal) : Except String Unit :=
  if s.schemaDecl ≠ "" ∧ s.schemaDecl ≠ draft202012 then .error "cannot validate version"
  else if validate fuel s v then .ok () else .error "validation failed"

/-- One unfolding step of `validate`. -/
theorem validate_succ (n : Nat) (s : Sch) (v : JVal) :
    validate (n + 1) s v =
      (if localOk s v then
        (logicA (validateA n) s v).bind fun a =>
        (arrA (validateA n) s v a).bind fun a => objA (validateA n) s v a
      else none).isSome := by
  simp only [validate, validateA]

/-- Validation without any recursion budget fails (the model's stand-in for non-termination). -/
theorem validate_zero (s : Sch) (v : JVal) : validate 0 s v = false := rfl


-- § Helper lemmas

/-- No array keyword is present. -/
def plainArr (s : Sch) : Prop :=
  s.prefixItems = [] ∧ s.items = none ∧ s.contains = none ∧ s.minItems = none ∧
  s.maxItems = none ∧ s.uniqueItems = false ∧ s.unevaluatedItems = none

/-- No object keyword is present. -/
def plainObj (s : Sch) : Prop :=
  s.properties = [] ∧ s.patternProperties = [] ∧ s.additionalProperties = none ∧
  s.propertyNames = none ∧ s.required = [] ∧ s.dependentRequired = [] ∧
  s.dependentSchemas = [] ∧ s.unevaluatedProperties = none ∧ s.minProperties = none ∧
  s.maxProperties = none

/-- Without array keywords, the array step succeeds and keeps the annotations. -/
theorem arrA_plain (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann)
    (h : plainArr s) : arrA rec s v a = some a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases v <;> simp [arrA, containsStep, Ann.noteEnd, h1, h2, h3, h4, h5, h6, h7]

/-- Without object keywords, the object step succeeds. -/
theorem objA_plain (rec : Sch → JVal → Option Ann) (s : Sch) (v : JVal) (a : Ann)
    (h : plainObj s) : (objA rec s v a).isSome = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hpc : propChecks rec s v = [] := by
    unfold propChecks; rw [h1]; rfl
  have hpp : patChecks rec s v = [] := by
    unfold patChecks; rw [h2]
    generalize properties v = l
    induction l with
    | nil => rfl
    | cons x xs ih => exact ih
  unfold objA
  rw [hpc, hpp, h3, h4, h5, h6, h7, h8, h9, h10]
  cases v <;> rfl

/-- For a schema without array and object keywords, validation is the local keywords
    followed by the in-place applicators. -/
theorem validate_plain (n : Nat) (s : Sch) (v : JVal) (ha : plainArr s) (ho : plainObj s) :
    validate (n + 1) s v = (localOk s v && (logicA (validateA n) s v).isSome) := by
  rw [validate_succ]
  by_cases hl : localOk s v = true
  · simp only [hl, ite_true, Bool.true_and]
    cases hlg : logicA (validateA n) s v with
    | none => rfl
    | some a => simp [arrA_plain _ s v a ha, objA_plain _ s v a ho]
  · simp at hl; simp [hl]

/-- If a local keyword fails, validation fails. -/
theorem validate_local_false (n : Nat) (s : Sch) (v : JVal) (h : localOk s v = false) :
    validate (n + 1) s v = false := by
  rw [validate_succ]; simp [h]

/-- `allOf` succeeds iff every subschema succeeds. -/
theorem allFold_isSome (rec : Sch → JVal → Option Ann) (v : JVal) :
    ∀ (ss : List Sch) (a : Ann), (allFold rec v ss a).isSome = ss.all (fun t => (rec t v).isSome)
  | [], _ => rfl
  | t :: ts, a => by
    cases h : rec t v with
    | none => simp [allFold, h]
    | some b => simp [allFold, h, allFold_isSome rec v ts]

/-- `filterMap` is empty iff no element maps to `some`. -/
theorem filterMap_ne_nil_iff {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f ≠ []) ↔ l.any (fun x => (f x).isSome) = true := by
  rw [ne_eq, List.filterMap_eq_nil_iff, List.any_eq_true]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro a ha
    cases hf : f a with
    | none => rfl
    | some b => exact absurd ⟨a, ha, by simp [hf]⟩ hn
  · rintro ⟨x, hx, hs⟩ hall
    rw [hall x hx] at hs
    simp at hs

/-- `filterMap` keeps as many elements as map to `some`. -/
theorem length_filterMap {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length = (l.filter (fun x => (f x).isSome)).length
  | [] => rfl
  | x :: xs => by
    cases h : f x <;> simp [List.filterMap_cons, h, length_filterMap f xs]

/-- The local keywords of the empty schema hold for every instance. -/
theorem localOk_empty (v : JVal) : localOk {} v = true := by
  cases v <;> simp [localOk, typeOk, enumOk, constOk, numOk, strOk]

-- § Boolean schemas and versions

/-- The empty schema validates every instance. -/
theorem validate_empty (n : Nat) (v : JVal) : validate (n + 1) emptyS v = true := by
  rw [validate_plain n emptyS v (by simp [plainArr, emptyS]) (by simp [plainObj, emptyS])]
  simp [emptyS, localOk_empty, logicA, refStep, allStep, anyStep, oneStep, notStep, ifStep]

/-- `falseSchema` validates no instance. -/
theorem validate_false (n : Nat) (v : JVal) : validate (n + 2) falseS v = false := by
  rw [validate_plain (n + 1) falseS v (by simp [plainArr, falseS]) (by simp [plainObj, falseS])]
  have h := validate_empty n v
  simp only [validate, emptyS] at h
  simp [falseS, logicA, refStep, allStep, anyStep, oneStep, notStep, ifStep, h]

/-- A boolean schema validates exactly when the boolean is `true`. -/
theorem validate_ofBool (n : Nat) (b : Bool) (v : JVal) : validate (n + 2) (ofBool b) v = b := by
  cases b
  · exact validate_false n v
  · exact validate_empty (n + 1) v

/-- A schema declaring another draft cannot be validated. -/
theorem Validate_other_draft (f : Nat) (s : Sch) (v : JVal) (h1 : s.schemaDecl ≠ "")
    (h2 : s.schemaDecl ≠ draft202012) : (Validate f s v).toOption = none := by
  simp [Validate, h1, h2, Except.toOption]

/-- A schema declaring draft 2020-12 is validated normally. -/
theorem Validate_draft (f : Nat) (s : Sch) (v : JVal) (h : s.schemaDecl = draft202012) :
    (Validate f s v).toOption = (if validate f s v then some () else none) := by
  simp [Validate, h]; split <;> rfl

/-- A schema without `$schema` is validated normally. -/
theorem Validate_undeclared (f : Nat) (s : Sch) (v : JVal) (h : s.schemaDecl = "") :
    (Validate f s v).toOption = (if validate f s v then some () else none) := by
  simp [Validate, h]; split <;> rfl

/-- No local keyword is present. -/
def plainLocal (s : Sch) : Prop :=
  s.ty = "" ∧ s.tys = none ∧ s.enum = none ∧ s.const = none ∧ s.multipleOf = none ∧
  s.minimum = none ∧ s.maximum = none ∧ s.exclusiveMinimum = none ∧ s.exclusiveMaximum = none ∧
  s.minLength = none ∧ s.maxLength = none ∧ s.pattern = none

/-- Without local keywords, the local check passes for every instance. -/
theorem localOk_plain (s : Sch) (v : JVal) (h : plainLocal s) : localOk s v = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  cases v <;> simp [localOk, typeOk, enumOk, constOk, numOk, strOk, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12]

/-- The plain-schema reduction for a schema without local keywords and any instance. -/
macro "gen_simp" : tactic => `(tactic| (
  rw [validate_plain _ _ _ (by simp [plainArr]) (by simp [plainObj]),
    localOk_plain _ _ (by simp [plainLocal])];
  simp [logicA, refStep, allStep, anyStep, oneStep, notStep, ifStep]))

/-- Unfolds the local keywords and the plain-schema reduction for a concrete schema. -/
macro "plain_simp" : tactic => `(tactic| (
  rw [validate_plain _ _ _ (by simp [plainArr]) (by simp [plainObj])];
  simp [localOk, typeOk, enumOk, constOk, numOk, strOk, jsonType, logicA, refStep, allStep,
    anyStep, oneStep, notStep, ifStep]))

-- § type

/-- `number` admits integers. -/
theorem type_number_integer (n : Nat) (r : Rat) (h : r.den = 1) :
    validate (n + 1) { ty := "number" } (.num r) = true := by plain_simp <;> simp [h]

/-- `integer` rejects numbers with a fractional part. -/
theorem type_integer_fraction (n : Nat) (r : Rat) (h : r.den ≠ 1) :
    validate (n + 1) { ty := "integer" } (.num r) = false := by plain_simp <;> simp [h]

/-- A single `type` rejects values of another type. -/
theorem type_mismatch (n : Nat) (cs : List Char) :
    validate (n + 1) { ty := "integer" } (.str cs) = false := by plain_simp

/-- `Types` admits any listed type. -/
theorem types_null (n : Nat) : validate (n + 1) { tys := some ["null", "string"] } .null = true := by
  plain_simp

/-- `Types` containing `number` admits integers. -/
theorem types_number_integer (n : Nat) (r : Rat) (h : r.den = 1) :
    validate (n + 1) { tys := some ["number"] } (.num r) = true := by plain_simp <;> simp [h]

/-- `Types` rejects unlisted types. -/
theorem types_mismatch (n : Nat) (b : Bool) :
    validate (n + 1) { tys := some ["null", "string"] } (.bool b) = false := by plain_simp

/-- Structs have JSON type `object`. -/
theorem jsonType_strct (fs : List (String × JVal × Bool × Bool)) : jsonType (.strct fs) = "object" := rfl

-- § enum and const

/-- A nil `enum` places no constraint. -/
theorem enum_nil (s : Sch) (v : JVal) (h : s.enum = none) : enumOk s v = true := by simp [enumOk, h]

/-- An empty, non-nil `enum` rejects every instance. -/
theorem enum_empty (n : Nat) (v : JVal) : validate (n + 1) { enum := some [] } v = false := by
  apply validate_local_false; simp [localOk, enumOk]

/-- `enum` admits exactly its elements. -/
theorem enum_mem (es : List JVal) (v : JVal) : enumOk { enum := some es } v = decide (v ∈ es) := rfl

/-- `const` rejects every other value. -/
theorem const_ne (n : Nat) (c v : JVal) (h : v ≠ c) :
    validate (n + 1) { const := some c } v = false := by
  apply validate_local_false; simp [localOk, constOk, h]

/-- `const` admits its value. -/
theorem const_eq (c : JVal) : constOk { const := some c } c = true := by simp [constOk]

/-- An explicit `const: null` admits only null. -/
theorem const_null (n : Nat) (b : Bool) :
    validate (n + 1) { const := some .null } (.bool b) = false :=
  const_ne n .null (.bool b) (by simp)

-- § Numbers

/-- A number below `minimum` is rejected. -/
theorem minimum_violated (n : Nat) (m r : Rat) (h : r < m) :
    validate (n + 1) { minimum := some m } (.num r) = false := by
  apply validate_local_false
  have : ¬ m ≤ r := Rat.not_le.mpr h
  simp [localOk, typeOk, enumOk, constOk, numOk, this]

/-- A number above `maximum` is rejected. -/
theorem maximum_violated (n : Nat) (m r : Rat) (h : m < r) :
    validate (n + 1) { maximum := some m } (.num r) = false := by
  apply validate_local_false
  have : ¬ r ≤ m := Rat.not_le.mpr h
  simp [localOk, typeOk, enumOk, constOk, numOk, this]

/-- `exclusiveMinimum` rejects its own bound. -/
theorem exclusiveMinimum_bound (n : Nat) (m : Rat) :
    validate (n + 1) { exclusiveMinimum := some m } (.num m) = false := by
  apply validate_local_false; simp [localOk, typeOk, enumOk, constOk, numOk, Rat.lt_irrefl]

/-- `exclusiveMaximum` rejects its own bound. -/
theorem exclusiveMaximum_bound (n : Nat) (m : Rat) :
    validate (n + 1) { exclusiveMaximum := some m } (.num m) = false := by
  apply validate_local_false; simp [localOk, typeOk, enumOk, constOk, numOk, Rat.lt_irrefl]

/-- `multipleOf` admits a number whose quotient by the divisor is integral. -/
theorem multipleOf_ok (n : Nat) (m r : Rat) (hm : m ≠ 0) (h : (r / m).den = 1) :
    validate (n + 1) { multipleOf := some m } (.num r) = true := by plain_simp <;> simp [hm, h]

/-- `multipleOf` rejects a number whose quotient has a fractional part. -/
theorem multipleOf_violated (n : Nat) (m r : Rat) (h : (r / m).den ≠ 1) :
    validate (n + 1) { multipleOf := some m } (.num r) = false := by
  apply validate_local_false; simp [localOk, typeOk, enumOk, constOk, numOk, h]

/-- A zero `multipleOf` rejects every number (float division by zero is not integral). -/
theorem multipleOf_zero (n : Nat) (r : Rat) :
    validate (n + 1) { multipleOf := some 0 } (.num r) = false := by
  apply validate_local_false; simp [localOk, typeOk, enumOk, constOk, numOk]

/-- Numeric keywords do not apply to non-numbers. -/
theorem numOk_non_number (s : Sch) (cs : List Char) : numOk s (.str cs) = true := rfl

-- § Strings

/-- A string shorter than `minLength` code points is rejected. -/
theorem minLength_violated (n m : Nat) (cs : List Char) (h : cs.length < m) :
    validate (n + 1) { minLength := some m } (.str cs) = false := by
  apply validate_local_false
  have : ¬ m ≤ cs.length := by omega
  simp [localOk, typeOk, enumOk, constOk, numOk, strOk, this]

/-- A string longer than `maxLength` code points is rejected. -/
theorem maxLength_violated (n m : Nat) (cs : List Char) (h : m < cs.length) :
    validate (n + 1) { maxLength := some m } (.str cs) = false := by
  apply validate_local_false
  have : ¬ cs.length ≤ m := by omega
  simp [localOk, typeOk, enumOk, constOk, numOk, strOk, this]

/-- Lengths count code points, not bytes: `é` has length 1. -/
theorem maxLength_code_points : strOk { maxLength := some 1 } (.str ['é']) = true := by
  simp [strOk]

/-- A string that does not match `pattern` is rejected. -/
theorem pattern_mismatch (n : Nat) (re : List Char → Bool) (cs : List Char) (h : re cs = false) :
    validate (n + 1) { pattern := some re } (.str cs) = false := by
  apply validate_local_false; simp [localOk, typeOk, enumOk, constOk, numOk, strOk, h]

/-- A string that matches `pattern` is accepted. -/
theorem pattern_match (n : Nat) (re : List Char → Bool) (cs : List Char) (h : re cs = true) :
    validate (n + 1) { pattern := some re } (.str cs) = true := by plain_simp <;> simp [h]

/-- String keywords do not apply to non-strings. -/
theorem strOk_non_string (s : Sch) (r : Rat) : strOk s (.num r) = true := rfl

-- § In-place applicators

/-- The schema `{allOf: ss}`. -/
def allOfS (ss : List Sch) : Sch := { allOf := some ss }
/-- The schema `{anyOf: ss}`. -/
def anyOfS (ss : List Sch) : Sch := { anyOf := some ss }
/-- The schema `{oneOf: ss}`. -/
def oneOfS (ss : List Sch) : Sch := { oneOf := some ss }

/-- `$ref` succeeds iff the referenced schema validates the instance. -/
theorem ref_iff (n : Nat) (t : Sch) (v : JVal) :
    validate (n + 1) { refS := some t } v = validate n t v := by
  gen_simp
  simp only [validate]

/-- `allOf` holds iff every subschema validates. -/
theorem allOf_iff (n : Nat) (ss : List Sch) (v : JVal) :
    validate (n + 1) (allOfS ss) v = ss.all (validate n · v) := by
  rw [validate_plain _ _ _ (by simp [plainArr, allOfS]) (by simp [plainObj, allOfS])]
  have hl : localOk (allOfS ss) v = true := localOk_empty v
  rw [hl]
  simp only [logicA, refStep, allOfS, Option.bind_some, Bool.true_and]
  simp only [allStep, anyStep, oneStep, notStep, ifStep]
  cases h : allFold (validateA n) v ss {} with
  | none =>
    have := allFold_isSome (validateA n) v ss {}
    rw [h] at this; simp [validate, ← this]
  | some a =>
    have := allFold_isSome (validateA n) v ss {}
    rw [h] at this; simp [validate, ← this]

/-- `anyOf` holds iff some subschema validates. -/
theorem anyOf_iff (n : Nat) (ss : List Sch) (v : JVal) :
    validate (n + 1) (anyOfS ss) v = ss.any (validate n · v) := by
  rw [validate_plain _ _ _ (by simp [plainArr, anyOfS]) (by simp [plainObj, anyOfS])]
  have hl : localOk (anyOfS ss) v = true := localOk_empty v
  rw [hl]
  simp only [logicA, refStep, allStep, anyOfS, Option.bind_some, Bool.true_and]
  simp only [anyStep, oneStep, notStep, ifStep]
  have key := filterMap_ne_nil_iff (validateA n · v) ss
  by_cases h : ss.filterMap (validateA n · v) = []
  · simp only [h, ite_true]
    have : ¬ ss.any (fun x => (validateA n x v).isSome) = true := fun e => key.mpr e h
    simp only [validate]; simp at this ⊢; simpa using this
  · simp only [h, ite_false]
    have := key.mp h
    simp only [validate]; simpa using this

/-- An empty `anyOf` rejects everything. -/
theorem anyOf_empty (n : Nat) (v : JVal) : validate (n + 1) (anyOfS []) v = false := by
  rw [anyOf_iff]; rfl

/-- `oneOf` holds iff exactly one subschema validates. -/
theorem oneOf_iff (n : Nat) (ss : List Sch) (v : JVal) :
    validate (n + 1) (oneOfS ss) v = ((ss.filter (validate n · v)).length == 1) := by
  rw [validate_plain _ _ _ (by simp [plainArr, oneOfS]) (by simp [plainObj, oneOfS])]
  have hl : localOk (oneOfS ss) v = true := localOk_empty v
  rw [hl]
  simp only [logicA, refStep, allStep, anyStep, oneOfS, Option.bind_some, Bool.true_and]
  simp only [oneStep, notStep, ifStep]
  rw [length_filterMap]
  simp only [validate]
  split <;> simp_all

/-- `oneOf` fails when two subschemas validate. -/
theorem oneOf_two (n : Nat) (v : JVal) :
    validate (n + 2) (oneOfS [emptyS, emptyS]) v = false := by
  rw [oneOf_iff]; simp [validate_empty]

/-- `not` inverts its subschema. -/
theorem not_iff (n : Nat) (t : Sch) (v : JVal) :
    validate (n + 1) { notS := some t } v = !validate n t v := by
  gen_simp
  simp only [validate]; cases validateA n t v <;> simp

/-- `if` success selects `then`. -/
theorem if_then (n : Nat) (c t e : Sch) (v : JVal) (h : validate n c v = true) :
    validate (n + 1) { ifS := some c, thenS := some t, elseS := some e } v = validate n t v := by
  gen_simp
  simp only [validate] at h ⊢
  obtain ⟨ca, hc⟩ := Option.isSome_iff_exists.mp h
  simp [hc]

/-- `if` failure selects `else`. -/
theorem if_else (n : Nat) (c t e : Sch) (v : JVal) (h : validate n c v = false) :
    validate (n + 1) { ifS := some c, thenS := some t, elseS := some e } v = validate n e v := by
  gen_simp
  simp only [validate] at h ⊢
  have hc : validateA n c v = none := by cases hh : validateA n c v <;> simp_all
  simp [hc]

/-- An `if` whose selected branch is absent places no constraint. -/
theorem if_no_branch (n : Nat) (c : Sch) (v : JVal) :
    validate (n + 1) { ifS := some c } v = true := by
  gen_simp
  cases validateA n c v <;> simp

-- § Annotations of the boolean schemas

/-- The empty schema succeeds with no annotations. -/
theorem validateA_empty (n : Nat) (v : JVal) : validateA (n + 1) emptyS v = some {} := by
  have h1 := arrA_plain (validateA n) emptyS v {} (by simp [plainArr, emptyS])
  rw [validateA]
  simp only [localOk_plain emptyS v (by simp [plainLocal, emptyS]), ite_true]
  have hl : logicA (validateA n) emptyS v = some {} := by
    simp [logicA, refStep, allStep, anyStep, oneStep, notStep, ifStep, emptyS]
  rw [hl, Option.bind_some, h1, Option.bind_some]
  cases v <;> simp [objA, isObject, propChecks, patChecks, depFold, properties,
    numPropertiesBounds, Ann.noteProps, emptyS]

/-- `falseSchema` fails. -/
theorem validateA_false (n : Nat) (v : JVal) : validateA (n + 2) falseS v = none := by
  have h := validate_false n v
  simp only [validate] at h
  cases hh : validateA (n + 2) falseS v <;> simp_all

/-- Evaluates the keyword groups once the outermost call is unfolded. -/
macro "inner_simp" : tactic => `(tactic| (
  simp [*, ↓validateA_empty, ↓validateA_false, localOk, typeOk, enumOk,
    constOk, numOk, strOk, jsonType, logicA, refStep, allStep, anyStep, oneStep, notStep,
    ifStep, allFold, arrA, containsStep, objA, propChecks, patChecks, depFold, property,
    properties, fieldZero, isObject, isStruct, numPropertiesBounds, prop, Ann.noteEnd,
    Ann.noteIdx, Ann.noteProps, Ann.merge]))

/-- Unfolds the outermost validation call once, then evaluates. -/
macro "eval_simp" : tactic => `(tactic| (simp only [validate]; rw [validateA]; inner_simp))

-- § Arrays

/-- `prefixItems` accepts arrays shorter than the prefix. -/
theorem prefixItems_short (n : Nat) (ps : List Sch) :
    validate (n + 1) { prefixItems := ps } (.arr []) = true := by eval_simp

/-- `prefixItems` checks items by position. -/
theorem prefixItems_first (n : Nat) (x : JVal) :
    validate (n + 3) { prefixItems := [falseS] } (.arr [x]) = false := by eval_simp

/-- `items` applies only after the prefix. -/
theorem items_after_prefix (n : Nat) (x : JVal) :
    validate (n + 3) { prefixItems := [emptyS], items := some falseS } (.arr [x]) = true := by
  eval_simp

/-- `items` rejects a non-conforming item past the prefix. -/
theorem items_reject (n : Nat) (x : JVal) :
    validate (n + 3) { items := some falseS } (.arr [x]) = false := by eval_simp

/-- By default `contains` requires at least one matching item. -/
theorem contains_default (n : Nat) (xs : List JVal) :
    validate (n + 3) { contains := some falseS } (.arr xs) = false := by eval_simp

/-- `minContains: 0` allows no match at all. -/
theorem contains_min_zero (n : Nat) (xs : List JVal) :
    validate (n + 3) { contains := some falseS, minContains := some 0 } (.arr xs) = true := by
  eval_simp

/-- `maxContains` bounds the number of matches. -/
theorem maxContains_violated (n : Nat) (x y : JVal) :
    validate (n + 2) { contains := some emptyS, maxContains := some 1 } (.arr [x, y]) = false := by
  eval_simp

/-- `minContains` requires enough matches. -/
theorem minContains_violated (n : Nat) (x : JVal) :
    validate (n + 2) { contains := some emptyS, minContains := some 2 } (.arr [x]) = false := by
  eval_simp

/-- An array shorter than `minItems` is rejected. -/
theorem minItems_violated (n m : Nat) (xs : List JVal) (h : xs.length < m) :
    validate (n + 1) { minItems := some m } (.arr xs) = false := by eval_simp

/-- An array longer than `maxItems` is rejected. -/
theorem maxItems_violated (n m : Nat) (xs : List JVal) (h : m < xs.length) :
    validate (n + 1) { maxItems := some m } (.arr xs) = false := by eval_simp

/-- `uniqueItems` rejects two equal items. -/
theorem uniqueItems_dup (n : Nat) (x : JVal) :
    validate (n + 1) { uniqueItems := true } (.arr [x, x]) = false := by eval_simp

/-- `uniqueItems` accepts distinct items. -/
theorem uniqueItems_distinct (n : Nat) (x y : JVal) (h : x ≠ y) :
    validate (n + 1) { uniqueItems := true } (.arr [x, y]) = true := by eval_simp

/-- Array keywords do not apply to non-arrays. -/
theorem arrA_non_array (rec : Sch → JVal → Option Ann) (s : Sch) (a : Ann) :
    arrA rec s .null a = some a := rfl

-- § unevaluatedItems

/-- On its own, `unevaluatedItems` applies to every item. -/
theorem unevaluatedItems_alone (n : Nat) (x : JVal) :
    validate (n + 3) { unevaluatedItems := some falseS } (.arr [x]) = false := by eval_simp

/-- `unevaluatedItems` holds vacuously for an empty array. -/
theorem unevaluatedItems_empty (n : Nat) :
    validate (n + 3) { unevaluatedItems := some falseS } (.arr []) = true := by eval_simp

/-- Items covered by `prefixItems` are evaluated. -/
theorem unevaluatedItems_after_prefix (n : Nat) (x : JVal) :
    validate (n + 3) { prefixItems := [emptyS], unevaluatedItems := some falseS } (.arr [x]) = true := by
  eval_simp

/-- Items beyond `prefixItems` are still unevaluated. -/
theorem unevaluatedItems_beyond_prefix (n : Nat) (x y : JVal) :
    validate (n + 3) { prefixItems := [emptyS], unevaluatedItems := some falseS } (.arr [x, y]) = false := by
  eval_simp

/-- Items matched by `contains` are evaluated. -/
theorem unevaluatedItems_contains (n : Nat) (x : JVal) :
    validate (n + 3) { contains := some emptyS, unevaluatedItems := some falseS } (.arr [x]) = true := by
  eval_simp

/-- `items` evaluates all items, so `unevaluatedItems` is then vacuous. -/
theorem unevaluatedItems_items (n : Nat) (x : JVal) :
    validate (n + 3) { items := some emptyS, unevaluatedItems := some falseS } (.arr [x]) = true := by
  eval_simp

/-- Annotations of a `$ref` target count as evaluated. -/
theorem unevaluatedItems_via_ref (n : Nat) (x : JVal) :
    validate (n + 4) { refS := some { items := some emptyS }, unevaluatedItems := some falseS }
      (.arr [x]) = true := by
  have hsub : validateA (n + 3) { items := some emptyS } (.arr [x]) = some { allItems := true } := by
    rw [validateA]; inner_simp
  eval_simp

/-- Annotations of an `allOf` subschema count as evaluated. -/
theorem unevaluatedItems_via_allOf (n : Nat) (x : JVal) :
    validate (n + 4) { allOf := some [{ items := some emptyS }], unevaluatedItems := some falseS }
      (.arr [x]) = true := by
  have hsub : validateA (n + 3) { items := some emptyS } (.arr [x]) = some { allItems := true } := by
    rw [validateA]; inner_simp
  eval_simp

/-- A failed `anyOf` branch contributes no annotations. -/
theorem unevaluatedItems_failed_branch (n : Nat) (x : JVal) :
    validate (n + 4)
      { anyOf := some [({ items := some falseS } : Sch), emptyS], unevaluatedItems := some falseS }
      (.arr [x]) = false := by
  have hsub : validateA (n + 3) { items := some falseS } (.arr [x]) = none := by
    rw [validateA]; inner_simp
  eval_simp

/-- `not` contributes no annotations. -/
theorem unevaluatedItems_not (n : Nat) (x : JVal) :
    validate (n + 4) { notS := some { contains := some falseS }, unevaluatedItems := some falseS }
      (.arr [x]) = false := by
  have hsub : validateA (n + 3) { contains := some falseS } (.arr [x]) = none := by
    rw [validateA]; inner_simp
  eval_simp

-- § Objects

/-- The schema `{properties: {k: true}}`. -/
def propS (k : String) : Sch := { properties := [(k, emptyS)] }

/-- `properties` constrain only properties that are present. -/
theorem properties_absent (n : Nat) (p : String) :
    validate (n + 3) { properties := [(p, falseS)] } (.obj []) = true := by eval_simp

/-- A present property is validated against its schema. -/
theorem properties_present (n : Nat) (p : String) (x : JVal) :
    validate (n + 3) { properties := [(p, falseS)] } (.obj [(p, x)]) = false := by eval_simp

/-- A missing required property is rejected. -/
theorem required_missing (n : Nat) (p : String) :
    validate (n + 1) { required := [p] } (.obj []) = false := by eval_simp

/-- A present required property satisfies `required`. -/
theorem required_present (n : Nat) (p : String) (x : JVal) :
    validate (n + 1) { required := [p] } (.obj [(p, x)]) = true := by eval_simp

/-- `additionalProperties: false` rejects properties not named in `properties`. -/
theorem additional_false_unknown (n : Nat) (k : String) (x : JVal) :
    validate (n + 3) { additionalProperties := some falseS } (.obj [(k, x)]) = false := by eval_simp

/-- `additionalProperties` does not apply to properties evaluated by `properties`. -/
theorem additional_false_known (n : Nat) (k : String) (x : JVal) :
    validate (n + 3) { properties := [(k, emptyS)], additionalProperties := some falseS }
      (.obj [(k, x)]) = true := by eval_simp

/-- A property whose name matches a `patternProperties` pattern is validated against it. -/
theorem patternProperties_match (n : Nat) (re : String → Bool) (k : String) (x : JVal)
    (h : re k = true) :
    validate (n + 3) { patternProperties := [(re, falseS)] } (.obj [(k, x)]) = false := by eval_simp

/-- A property whose name matches no pattern is not constrained by `patternProperties`. -/
theorem patternProperties_nomatch (n : Nat) (re : String → Bool) (k : String) (x : JVal)
    (h : re k = false) :
    validate (n + 3) { patternProperties := [(re, falseS)] } (.obj [(k, x)]) = true := by eval_simp

/-- `additionalProperties` skips properties evaluated by `patternProperties`. -/
theorem additional_skips_pattern (n : Nat) (re : String → Bool) (k : String) (x : JVal)
    (h : re k = true) :
    validate (n + 3) { patternProperties := [(re, emptyS)], additionalProperties := some falseS }
      (.obj [(k, x)]) = true := by eval_simp

/-- `additionalProperties` does not see properties evaluated by an `allOf` subschema. -/
theorem additional_ignores_allOf (n : Nat) (k : String) (x : JVal) :
    validate (n + 4) { allOf := some [propS k], additionalProperties := some falseS }
      (.obj [(k, x)]) = false := by
  have hsub : validateA (n + 3) (propS k) (.obj [(k, x)]) = some { props := [k] } := by
    rw [validateA]; simp only [propS]; inner_simp
  eval_simp

/-- `propertyNames` validates each name as a string instance. -/
theorem propertyNames_violated (n : Nat) (x : JVal) :
    validate (n + 3) { propertyNames := some { maxLength := some 0 } } (.obj [("a", x)]) = false := by
  have hsub : validateA (n + 2) { maxLength := some 0 } (.str ['a']) = none := by
    rw [validateA]; inner_simp
  eval_simp

/-- A map with fewer entries than `minProperties` is rejected. -/
theorem minProperties_violated (n : Nat) :
    validate (n + 1) { minProperties := some 1 } (.obj []) = false := by eval_simp

/-- A map with more entries than `maxProperties` is rejected. -/
theorem maxProperties_violated (n : Nat) (k : String) (x : JVal) :
    validate (n + 1) { maxProperties := some 0 } (.obj [(k, x)]) = false := by eval_simp

/-- `dependentRequired` applies when the trigger property is present. -/
theorem dependentRequired_violated (n : Nat) (d r : String) (x : JVal) (h : r ≠ d) :
    validate (n + 1) { dependentRequired := [(d, [r])] } (.obj [(d, x)]) = false := by
  have h' : d ≠ r := fun e => h e.symm
  eval_simp

/-- `dependentRequired` is vacuous when the trigger property is absent. -/
theorem dependentRequired_absent (n : Nat) (d r : String) :
    validate (n + 1) { dependentRequired := [(d, [r])] } (.obj []) = true := by eval_simp

/-- `dependentSchemas` validates the whole instance when its property is present. -/
theorem dependentSchemas_present (n : Nat) (d : String) (x : JVal) :
    validate (n + 3) { dependentSchemas := [(d, falseS)] } (.obj [(d, x)]) = false := by eval_simp

/-- `dependentSchemas` is vacuous when its property is absent. -/
theorem dependentSchemas_absent (n : Nat) (d : String) :
    validate (n + 3) { dependentSchemas := [(d, falseS)] } (.obj []) = true := by eval_simp

/-- Object keywords do not apply to non-objects. -/
theorem objA_non_object (rec : Sch → JVal → Option Ann) (s : Sch) (b : Bool) (a : Ann) :
    objA rec s (.bool b) a = some a := rfl

-- § unevaluatedProperties

/-- On its own, `unevaluatedProperties` applies to every property. -/
theorem unevaluatedProperties_alone (n : Nat) (k : String) (x : JVal) :
    validate (n + 3) { unevaluatedProperties := some falseS } (.obj [(k, x)]) = false := by eval_simp

/-- Properties evaluated by `properties` are not unevaluated. -/
theorem unevaluatedProperties_properties (n : Nat) (k : String) (x : JVal) :
    validate (n + 3) { properties := [(k, emptyS)], unevaluatedProperties := some falseS }
      (.obj [(k, x)]) = true := by eval_simp

/-- Unlike `additionalProperties`, `unevaluatedProperties` sees through `allOf`. -/
theorem unevaluatedProperties_allOf (n : Nat) (k : String) (x : JVal) :
    validate (n + 4) { allOf := some [propS k], unevaluatedProperties := some falseS }
      (.obj [(k, x)]) = true := by
  have hsub : validateA (n + 3) (propS k) (.obj [(k, x)]) = some { props := [k] } := by
    rw [validateA]; simp only [propS]; inner_simp
  eval_simp

/-- Annotations from `dependentSchemas` count as evaluated. -/
theorem unevaluatedProperties_dependentSchemas (n : Nat) (k : String) (x : JVal) :
    validate (n + 4) { dependentSchemas := [(k, propS k)], unevaluatedProperties := some falseS }
      (.obj [(k, x)]) = true := by
  have hsub : validateA (n + 3) (propS k) (.obj [(k, x)]) = some { props := [k] } := by
    rw [validateA]; simp only [propS]; inner_simp
  eval_simp

/-- `additionalProperties` evaluates every remaining property, so `unevaluatedProperties`
    is then vacuous. -/
theorem unevaluatedProperties_after_additional (n : Nat) (k : String) (x : JVal) :
    validate (n + 3) { additionalProperties := some emptyS, unevaluatedProperties := some falseS }
      (.obj [(k, x)]) = true := by eval_simp

-- § Struct instances

/-- A zero-valued optional struct field is treated as missing by `properties`. -/
theorem struct_zero_optional_skipped (n : Nat) (p : String) (x : JVal) :
    validate (n + 3) { properties := [(p, falseS)] } (.strct [(p, x, true, false)]) = true := by
  eval_simp

/-- A zero-valued required struct field is still validated. -/
theorem struct_zero_required_checked (n : Nat) (p : String) (x : JVal) :
    validate (n + 3) { properties := [(p, falseS)], required := [p] }
      (.strct [(p, x, true, false)]) = false := by eval_simp

/-- A non-zero struct field is validated. -/
theorem struct_nonzero_checked (n : Nat) (p : String) (x : JVal) :
    validate (n + 3) { properties := [(p, falseS)] } (.strct [(p, x, false, false)]) = false := by
  eval_simp

/-- A struct field is present for `required` even when it holds its zero value. -/
theorem struct_required_zero_present (n : Nat) (p : String) (x : JVal) :
    validate (n + 1) { required := [p] } (.strct [(p, x, true, true)]) = true := by eval_simp

/-- A struct without the field misses the required property. -/
theorem struct_required_missing (n : Nat) (p : String) :
    validate (n + 1) { required := [p] } (.strct []) = false := by eval_simp

/-- A zero `omitempty` field is not iterated, so `additionalProperties` ignores it. -/
theorem struct_omitempty_zero_not_iterated (n : Nat) (p : String) (x : JVal) :
    validate (n + 3) { additionalProperties := some falseS } (.strct [(p, x, true, true)]) = true := by
  eval_simp

/-- A non-zero field is iterated, so `additionalProperties` applies to it. -/
theorem struct_nonzero_iterated (n : Nat) (p : String) (x : JVal) :
    validate (n + 3) { additionalProperties := some falseS } (.strct [(p, x, false, true)]) = false := by
  eval_simp

/-- `minProperties` uses the generous upper bound (all fields count). -/
theorem struct_minProperties_generous (n : Nat) (p : String) (x : JVal) :
    validate (n + 1) { minProperties := some 1 } (.strct [(p, x, true, true)]) = true := by
  eval_simp

/-- `maxProperties` uses the generous lower bound (zero optional fields do not count). -/
theorem struct_maxProperties_generous (n : Nat) (p : String) (x : JVal) :
    validate (n + 1) { maxProperties := some 0 } (.strct [(p, x, true, false)]) = true := by
  eval_simp

/-- A non-zero field counts against `maxProperties`. -/
theorem struct_maxProperties_nonzero (n : Nat) (p : String) (x : JVal) :
    validate (n + 1) { maxProperties := some 0 } (.strct [(p, x, false, false)]) = false := by
  eval_simp
-- § Dynamic scope

/-- A frame of the dynamic scope: a schema and the anchors of its base. -/
structure Frame where
  sid : Nat
  baseAnchors : List (String × (Nat × Bool))

/-- `resolveDynamicRef`'s search: the outermost frame whose base has the dynamic anchor. -/
def findDynamic (stack : List Frame) (a : String) : Option Nat :=
  match stack with
  | [] => none
  | f :: rest =>
    match f.baseAnchors.find? (fun e => e.1 = a) with
    | some (_, (target, true)) => some target
    | _ => findDynamic rest a

/-- `validate` pushes its schema on entry. -/
def push (stack : List Frame) (f : Frame) : List Frame := stack ++ [f]

/-- The stack is a dynamic-scope stack: a push followed by the deferred pop restores it. -/
theorem push_pop (stack : List Frame) (f : Frame) : (push stack f).dropLast = stack := by
  simp [push]

/-- Pushing never changes which outer frame answers a dynamic reference. -/
theorem findDynamic_push (stack : List Frame) (f : Frame) (a : String) (t : Nat)
    (h : findDynamic stack a = some t) : findDynamic (push stack f) a = some t := by
  induction stack with
  | nil => simp [findDynamic] at h
  | cons g rest ih =>
    simp only [push, List.cons_append] at ih ⊢
    unfold findDynamic at h ⊢
    cases hf : g.baseAnchors.find? (fun e => e.1 = a) with
    | none => simp only [hf] at h ⊢; exact ih h
    | some e =>
      obtain ⟨k, tgt, d⟩ := e
      cases d
      · simp only [hf] at h ⊢; exact ih h
      · simp only [hf] at h ⊢; exact h

/-- The outermost frame with the dynamic anchor wins, even if inner frames also have it. -/
theorem findDynamic_outermost (a : String) (t1 t2 : Nat) :
    findDynamic [⟨0, [(a, (t1, true))]⟩, ⟨1, [(a, (t2, true))]⟩] a = some t1 := by
  simp [findDynamic]

/-- A non-dynamic anchor of the same name is skipped. -/
theorem findDynamic_skip_static (a : String) (t1 t2 : Nat) :
    findDynamic [⟨0, [(a, (t1, false))]⟩, ⟨1, [(a, (t2, true))]⟩] a = some t2 := by
  simp [findDynamic]

/-- With no matching dynamic anchor on the stack, the reference is missing. -/
theorem findDynamic_missing (a : String) : findDynamic [] a = none := rfl

-- § Defaults

/-- `ApplyDefaults` on a map instance: (name, default) for each property schema. -/
def applyDefaults (props : List (String × Option JVal)) (required : List String)
    (m : List (String × JVal)) : List (String × JVal) :=
  props.foldl (fun acc p =>
    if p.1 ∈ required then acc
    else match p.2, prop acc p.1 with
      | some d, none => acc ++ [(p.1, d)]
      | _, _ => acc) m

/-- A missing optional property with a default is added. -/
theorem applyDefaults_missing (p : String) (d : JVal) :
    prop (applyDefaults [(p, some d)] [] []) p = some d := by
  simp [applyDefaults, prop]

/-- Required properties never receive defaults. -/
theorem applyDefaults_required (p : String) (d : JVal) :
    applyDefaults [(p, some d)] [p] [] = [] := by
  simp [applyDefaults]

/-- A present property keeps its value. -/
theorem applyDefaults_present (p : String) (d x : JVal) :
    applyDefaults [(p, some d)] [] [(p, x)] = [(p, x)] := by
  simp [applyDefaults, prop]

/-- A property without a default is left alone. -/
theorem applyDefaults_no_default (p : String) (m : List (String × JVal)) :
    applyDefaults [(p, none)] [] m = m := by
  simp [applyDefaults]

/-- `ApplyDefaults` never removes a property. -/
theorem applyDefaults_mono (props : List (String × Option JVal)) (req : List String)
    (m : List (String × JVal)) (kv : String × JVal) (h : kv ∈ m) :
    kv ∈ applyDefaults props req m := by
  unfold applyDefaults
  induction props generalizing m with
  | nil => simpa using h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h
    · split
      · exact List.mem_append_left _ h
      · exact h

-- § Struct defaults and instance dispatch

/-- `ApplyDefaults` on a struct instance: a zero, non-required field with a default is set. -/
def applyDefaultsStruct (props : List (String × Option JVal)) (required : List String)
    (fs : List (String × JVal × Bool × Bool)) : List (String × JVal × Bool × Bool) :=
  props.foldl (fun acc p =>
    if p.1 ∈ required then acc
    else match p.2 with
      | none => acc
      | some d => acc.map (fun f => if f.1 = p.1 ∧ f.2.2.1 = true then (f.1, d, false, f.2.2.2) else f)) fs

/-- A zero optional field receives its default. -/
theorem applyDefaultsStruct_zero (p : String) (x d : JVal) (o : Bool) :
    applyDefaultsStruct [(p, some d)] [] [(p, x, true, o)] = [(p, d, false, o)] := by
  simp [applyDefaultsStruct]

/-- A non-zero field keeps its value. -/
theorem applyDefaultsStruct_nonzero (p : String) (x d : JVal) (o : Bool) :
    applyDefaultsStruct [(p, some d)] [] [(p, x, false, o)] = [(p, x, false, o)] := by
  simp [applyDefaultsStruct]

/-- Required fields never receive defaults. -/
theorem applyDefaultsStruct_required (p : String) (x d : JVal) (o : Bool) :
    applyDefaultsStruct [(p, some d)] [p] [(p, x, true, o)] = [(p, x, true, o)] := by
  simp [applyDefaultsStruct]

/-- Defaults never add or remove struct fields. -/
theorem applyDefaultsStruct_length (props : List (String × Option JVal)) (req : List String)
    (fs : List (String × JVal × Bool × Bool)) :
    (applyDefaultsStruct props req fs).length = fs.length := by
  unfold applyDefaultsStruct
  induction props generalizing fs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rfl
    · split <;> simp

/-- `ApplyDefaults` on an instance: maps and structs get defaults, anything else is unchanged. -/
def applyDefaultsV (props : List (String × Option JVal)) (req : List String) : JVal → JVal
  | .obj kvs => .obj (applyDefaults props req kvs)
  | .strct fs => .strct (applyDefaultsStruct props req fs)
  | v => v

/-- Defaults are not applied to top-level arrays or scalars. -/
theorem applyDefaultsV_array (props : List (String × Option JVal)) (req : List String)
    (xs : List JVal) : applyDefaultsV props req (.arr xs) = .arr xs := rfl

-- § Property-count bounds

/-- For maps both bounds are the map's size. -/
theorem bounds_map (kvs : List (String × JVal)) (req : List String) :
    numPropertiesBounds (.obj kvs) req = (kvs.length, kvs.length) := rfl

/-- For structs the lower bound never exceeds the upper bound. -/
theorem bounds_struct_le (fs : List (String × JVal × Bool × Bool)) (req : List String) :
    (numPropertiesBounds (.strct fs) req).1 ≤ (numPropertiesBounds (.strct fs) req).2 :=
  List.length_filter_le _ _

/-- The struct upper bound is the number of fields. -/
theorem bounds_struct_max (fs : List (String × JVal × Bool × Bool)) (req : List String) :
    (numPropertiesBounds (.strct fs) req).2 = fs.length := rfl

/-- A struct whose fields are all non-zero has equal bounds. -/
theorem bounds_struct_nonzero (fs : List (String × JVal × Bool × Bool)) (req : List String)
    (h : ∀ f ∈ fs, f.2.2.1 = false) :
    (numPropertiesBounds (.strct fs) req).1 = (numPropertiesBounds (.strct fs) req).2 := by
  simp only [numPropertiesBounds]
  rw [List.filter_eq_self.mpr]
  intro f hf; simp [h f hf]

/-- A required zero field still counts toward the lower bound. -/
theorem bounds_struct_required (p : String) (x : JVal) (o : Bool) :
    (numPropertiesBounds (.strct [(p, x, true, o)]) [p]).1 = 1 := by
  simp [numPropertiesBounds]

/-- `validateDefaults`' guard: schemas with dynamic refs are rejected. -/
def defaultsGuard (hasDynamicRef : List Bool) : Except String Unit :=
  if hasDynamicRef.any id then .error "validateDefaults does not support dynamic refs" else .ok ()

/-- Default validation refuses schema trees with a dynamic reference. -/
theorem defaultsGuard_dynamic (bs : List Bool) (h : true ∈ bs) :
    (defaultsGuard bs).toOption = none := by
  have : bs.any id = true := List.any_eq_true.mpr ⟨true, h, rfl⟩
  simp [defaultsGuard, this, Except.toOption]



-- § Map key type

/-- The key-kind guard of `validate` and `applyDefaults`: a map instance must have string keys
    (checked before any object keyword, so it applies whatever the schema). -/
def mapKeyGuard (keyIsString : Bool) : Except String Unit :=
  if keyIsString then .ok () else .error "map key type is not a string"

/-- A map with non-string keys is rejected, even by the empty schema. -/
theorem mapKeyGuard_reject : (mapKeyGuard false).toOption = none := rfl

/-- A map with string keys passes the guard. -/
theorem mapKeyGuard_accept : mapKeyGuard true = .ok () := rfl

-- § $dynamicRef inside validation

/-- How a resolved `$dynamicRef` behaves: lexically (a fixed target) or dynamically (an anchor). -/
inductive DynRef where
  | lexical (target : Sch)
  | dynamic (anchor : String)

/-- The `$dynamicRef` step of `validate`: the lexical target, or the outermost dynamic-scope
    frame with the anchor (`schemaOf` maps that frame's anchor target to its schema). -/
def dynRefStep (rec : Sch → JVal → Option Ann) (stack : List Frame) (schemaOf : Nat → Option Sch)
    (d : DynRef) (v : JVal) (a : Ann) : Option Ann :=
  match d with
  | .lexical t => (rec t v).map a.merge
  | .dynamic anc =>
    match findDynamic stack anc with
    | none => none
    | some sid =>
      match schemaOf sid with
      | none => none
      | some t => (rec t v).map a.merge

/-- A lexically resolved `$dynamicRef` behaves exactly like `$ref`. -/
theorem dynRefStep_lexical (rec : Sch → JVal → Option Ann) (st : List Frame) (so : Nat → Option Sch)
    (t : Sch) (v : JVal) (a : Ann) :
    dynRefStep rec st so (.lexical t) v a = refStep rec { refS := some t } v a := rfl

/-- A dynamic `$dynamicRef` with no matching anchor on the stack fails ("missing dynamic anchor"). -/
theorem dynRefStep_missing (rec : Sch → JVal → Option Ann) (so : Nat → Option Sch) (anc : String)
    (v : JVal) (a : Ann) : dynRefStep rec [] so (.dynamic anc) v a = none := rfl

/-- A dynamic `$dynamicRef` validates against the outermost frame's anchored schema and keeps
    its annotations. -/
theorem dynRefStep_outermost (rec : Sch → JVal → Option Ann) (anc : String) (t1 t2 : Nat)
    (so : Nat → Option Sch) (s1 : Sch) (h : so t1 = some s1) (v : JVal) (a : Ann) :
    dynRefStep rec [⟨0, [(anc, (t1, true))]⟩, ⟨1, [(anc, (t2, true))]⟩] so (.dynamic anc) v a =
      (rec s1 v).map a.merge := by
  simp [dynRefStep, findDynamic, h]

/-- The dynamic target's failure is the `$dynamicRef`'s failure. -/
theorem dynRefStep_target_fails (rec : Sch → JVal → Option Ann) (st : List Frame)
    (so : Nat → Option Sch) (anc : String) (sid : Nat) (t : Sch) (v : JVal) (a : Ann)
    (h1 : findDynamic st anc = some sid) (h2 : so sid = some t) (h3 : rec t v = none) :
    dynRefStep rec st so (.dynamic anc) v a = none := by
  simp [dynRefStep, h1, h2, h3]

-- § validateDefaults

/-- One schema as `validateDefaults` sees it: the schema, its `default`, whether it has a
    `$dynamicRef`. -/
structure DefaultSite where
  schema : Sch
  default : Option JVal
  hasDynamicRef : Bool

/-- `validateDefaults`: walk the schemas in preorder; a dynamic ref is an error; each default
    must validate against the schema that contains it. -/
def validateDefaults (fuel : Nat) : List DefaultSite → Except String Unit
  | [] => .ok ()
  | d :: ds =>
    if d.hasDynamicRef then .error "validateDefaults does not support dynamic refs"
    else match d.default with
      | none => validateDefaults fuel ds
      | some x =>
        if validate fuel d.schema x then validateDefaults fuel ds
        else .error "default does not validate"

/-- Schemas without defaults or dynamic refs pass. -/
theorem validateDefaults_none (f : Nat) (s : Sch) :
    validateDefaults f [⟨s, none, false⟩] = .ok () := rfl

/-- A default that validates against its schema passes. -/
theorem validateDefaults_valid (n : Nat) (x : JVal) :
    validateDefaults (n + 1) [⟨emptyS, some x, false⟩] = .ok () := by
  simp [validateDefaults, validate_empty]

/-- A default that fails its schema is reported. -/
theorem validateDefaults_invalid (n : Nat) (x : JVal) :
    (validateDefaults (n + 2) [⟨falseS, some x, false⟩]).toOption = none := by
  simp [validateDefaults, validate_false, Except.toOption]

/-- Any dynamic ref makes default validation fail. -/
theorem validateDefaults_dynamic (f : Nat) (s : Sch) (d : Option JVal) (rest : List DefaultSite) :
    (validateDefaults f (⟨s, d, true⟩ :: rest)).toOption = none := by
  simp [validateDefaults, Except.toOption]

/-- Each schema's default is checked against that schema itself (it is its own root). -/
theorem validateDefaults_own_root (f : Nat) (s : Sch) (x : JVal) (h : validate f s x = true) :
    validateDefaults f [⟨s, some x, false⟩] = .ok () := by
  simp [validateDefaults, h]

/-- `Resolve` runs `validateDefaults` only when `ValidateDefaults` is set. -/
def resolveDefaults (validateOpt : Bool) (f : Nat) (sites : List DefaultSite) : Except String Unit :=
  if validateOpt then validateDefaults f sites else .ok ()

/-- Without `ValidateDefaults`, bad defaults are not reported. -/
theorem resolveDefaults_off (f : Nat) (sites : List DefaultSite) :
    resolveDefaults false f sites = .ok () := rfl

/-- With `ValidateDefaults`, a bad default fails resolution. -/
theorem resolveDefaults_on (n : Nat) (x : JVal) :
    (resolveDefaults true (n + 2) [⟨falseS, some x, false⟩]).toOption = none :=
  validateDefaults_invalid n x

end

end EinsteinOS.Validate