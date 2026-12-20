/-!
# MODULE: validation_vocabulary_meta_schema
SOURCES: internal/jsonschema/meta-schemas/draft2020-12/meta/validation.json
Theory of the draft 2020-12 validation-vocabulary meta-schema: which values are well-formed arguments of the validation keywords (`type`, `const`, `enum`, numeric bounds, length/size bounds, `pattern`, `uniqueItems`, `required`, `dependentRequired`).

## Source semantics
- A schema is a boolean or an object; keywords outside this vocabulary are unconstrained here.
- `type` is a simple type name or a non-empty array of unique simple type names (`$defs/simpleTypes`).
- `const` takes any value; `enum` any array.
- `multipleOf` is a number > 0; `maximum`/`exclusiveMaximum`/`minimum`/`exclusiveMinimum` are numbers.
- `maxLength`/`maxItems`/`maxContains`/`maxProperties` are non-negative integers; the `min*` counterparts too, with defaults 0 (`minContains` default 1). Defaults are annotations, never asserted.
- `pattern` is a string; its `format: regex` is an annotation only.
- `uniqueItems` is a boolean; `required` and the values of `dependentRequired` are arrays of unique strings.

## Form template identifiers
Go `Schema` (internal/jsonschema/schema.go) → `Sch`; JSON instance (`any`) → `J`;
`ID`/`Anchor`/`DynamicAnchor`/`Ref`/`DynamicRef`/`Defs` → `id_`/`anchor`/`dynAnchor`/`ref`/`dynRef`/`defs`;
`Types` → `type`; `Not`/`If`/`Then`/`Else`/`Default` → `not_`/`if_`/`then_`/`else_`/`default_`;
every other keyword keeps its JSON/Go name in lowerCamelCase. Schema-compilation (resolve.go) → `walk`/`mkCtx`;
validation (validate.go) → `ev`/`valid`; evaluated-property annotations (annotations.go) → the `List String`
carried in `ev`'s result. C++ port: `struct Schema`, `class Resolver`, `Validator::validate(const Json&)`.
Meta-schema loaded by schema.go from meta-schemas/draft2020-12/meta/*.json → `META`; `$defs/nonNegativeInteger`, `$defs/simpleTypes`, `$defs/stringArray` are reached by `$ref` through `walk`'s JSON-pointer registry entries.
-/

namespace EinsteinOS.JsonSchema.ValidationVocabularyMetaSchema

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

-- § The meta-schema

/-- The validation vocabulary meta-schema, transcribed keyword for keyword
(`$id` …/meta/validation, `$dynamicAnchor` meta, `type` [object, boolean], `properties`, `$defs`). -/
def META : Sch :=
  { id_ := some "https://json-schema.org/draft/2020-12/meta/validation",
    dynAnchor := some "meta",
    type := some [.object, .boolean],
    properties := [("type", { anyOf := some [{ ref := some "#/$defs/simpleTypes" }, { type := some [.array], items := some { ref := some "#/$defs/simpleTypes" }, minItems := some 1, uniqueItems := true }] }), ("const", T), ("enum", { type := some [.array], items := some T }), ("multipleOf", { type := some [.number], exclusiveMinimum := some (0, 0) }), ("maximum", { type := some [.number] }), ("exclusiveMaximum", { type := some [.number] }), ("minimum", { type := some [.number] }), ("exclusiveMinimum", { type := some [.number] }), ("maxLength", { ref := some "#/$defs/nonNegativeInteger" }), ("minLength", { ref := some "#/$defs/nonNegativeIntegerDefault0" }), ("pattern", { type := some [.string], format := some "regex" }), ("maxItems", { ref := some "#/$defs/nonNegativeInteger" }), ("minItems", { ref := some "#/$defs/nonNegativeIntegerDefault0" }), ("uniqueItems", { type := some [.boolean], default_ := some (.bool false) }), ("maxContains", { ref := some "#/$defs/nonNegativeInteger" }), ("minContains", { ref := some "#/$defs/nonNegativeInteger", default_ := some (.num 1 0) }), ("maxProperties", { ref := some "#/$defs/nonNegativeInteger" }), ("minProperties", { ref := some "#/$defs/nonNegativeIntegerDefault0" }), ("required", { ref := some "#/$defs/stringArray" }), ("dependentRequired", { type := some [.object], additionalProperties := some { ref := some "#/$defs/stringArray" } })],
    defs := [("nonNegativeInteger", { type := some [.integer], minimum := some (0, 0) }), ("nonNegativeIntegerDefault0", { ref := some "#/$defs/nonNegativeInteger", default_ := some (.num 0 0) }), ("simpleTypes", { enum := some [(.str "array"), (.str "boolean"), (.str "integer"), (.str "null"), (.str "number"), (.str "object"), (.str "string")] }), ("stringArray", { type := some [.array], items := some { type := some [.string] }, uniqueItems := true, default_ := some (.arr []) })] }

/-- “$id”: the meta-schema is registered under its absolute `$id`. -/
theorem meta_registered_by_id :
    ((mkCtx [META]).find "https://json-schema.org/draft/2020-12/meta/validation#".toList).isSome = true := by decide +kernel

/-- “$dynamicAnchor”: `meta` is a dynamic anchor owned by the meta-schema resource. -/
theorem meta_dynamic_anchor :
    ((mkCtx [META]).dynIn "https://json-schema.org/draft/2020-12/meta/validation".toList "meta".toList).isSome = true := by decide +kernel

/-- “$defs/simpleTypes”: exactly the seven simple type names are accepted. -/
theorem simple_types_exact :
    (["array", "boolean", "integer", "null", "number", "object", "string"].all
      (fun t => valid [] META (.obj [("type", .str t)]))) = true ∧
    valid [] META (.obj [("type", .str "float")]) = false := by decide +kernel

-- § m01: “type”: the meta-schema is itself a boolean-or-object schema

/-- Candidate schemas for: “type”: the meta-schema is itself a boolean-or-object schema. -/
def cases_m01 : List (J × Bool) :=
  [((.bool true), true),
   ((.bool false), true),
   ((.obj []), true),
   ((.num 5 0), false),
   ((.str "integer"), false)]

/-- “type”: the meta-schema is itself a boolean-or-object schema. Every listed candidate schema has exactly the expected outcome. -/
theorem m01_type_the_meta_schema_is_itself_a_boolean_or_obje :
    (cases_m01).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “type”: the meta-schema is itself a boolean-or-object schema — boolean schema true is a valid schema (expected: valid). -/
theorem m01_t1_boolean_schema_true_is_a_valid_schema :
    valid [] META (.bool true) = true := by decide +kernel

/-- “type”: the meta-schema is itself a boolean-or-object schema — boolean schema false is a valid schema (expected: valid). -/
theorem m01_t2_boolean_schema_false_is_a_valid_schema :
    valid [] META (.bool false) = true := by decide +kernel

/-- “type”: the meta-schema is itself a boolean-or-object schema — the empty object is a valid schema (expected: valid). -/
theorem m01_t3_the_empty_object_is_a_valid_schema :
    valid [] META (.obj []) = true := by decide +kernel

/-- “type”: the meta-schema is itself a boolean-or-object schema — a number is not a schema (expected: invalid). -/
theorem m01_t4_a_number_is_not_a_schema :
    valid [] META (.num 5 0) = false := by decide +kernel

/-- “type”: the meta-schema is itself a boolean-or-object schema — a string is not a schema (expected: invalid). -/
theorem m01_t5_a_string_is_not_a_schema :
    valid [] META (.str "integer") = false := by decide +kernel

-- § m02: “type” keyword: a simple type name or a non-empty array of unique simple type names

/-- Candidate schemas for: “type” keyword: a simple type name or a non-empty array of unique simple type names. -/
def cases_m02 : List (J × Bool) :=
  [((.obj [("type", (.str "string"))]), true),
   ((.obj [("type", (.arr [(.str "array"), (.str "boolean"), (.str "integer"), (.str "null"), (.str "number"), (.str "object"), (.str "string")]))]), true),
   ((.obj [("type", (.str "strin"))]), false),
   ((.obj [("type", (.arr []))]), false),
   ((.obj [("type", (.arr [(.str "string"), (.str "string")]))]), false),
   ((.obj [("type", (.arr [(.num 1 0)]))]), false),
   ((.obj [("type", (.num 3 0))]), false)]

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names. Every listed candidate schema has exactly the expected outcome. -/
theorem m02_type_keyword_a_simple_type_name_or_a_non_empty_a :
    (cases_m02).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — a single simple type name (expected: valid). -/
theorem m02_t1_a_single_simple_type_name :
    valid [] META (.obj [("type", (.str "string"))]) = true := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — every simple type name is accepted (expected: valid). -/
theorem m02_t2_every_simple_type_name_is_accepted :
    valid [] META (.obj [("type", (.arr [(.str "array"), (.str "boolean"), (.str "integer"), (.str "null"), (.str "number"), (.str "object"), (.str "string")]))]) = true := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — an unknown type name is rejected (expected: invalid). -/
theorem m02_t3_an_unknown_type_name_is_rejected :
    valid [] META (.obj [("type", (.str "strin"))]) = false := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — an empty type array is rejected (minItems 1) (expected: invalid). -/
theorem m02_t4_an_empty_type_array_is_rejected_minitems_1 :
    valid [] META (.obj [("type", (.arr []))]) = false := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — duplicate type names are rejected (uniqueItems) (expected: invalid). -/
theorem m02_t5_duplicate_type_names_are_rejected_uniqueitems :
    valid [] META (.obj [("type", (.arr [(.str "string"), (.str "string")]))]) = false := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — non-string array members are rejected (expected: invalid). -/
theorem m02_t6_non_string_array_members_are_rejected :
    valid [] META (.obj [("type", (.arr [(.num 1 0)]))]) = false := by decide +kernel

/-- “type” keyword: a simple type name or a non-empty array of unique simple type names — a number is rejected (expected: invalid). -/
theorem m02_t7_a_number_is_rejected :
    valid [] META (.obj [("type", (.num 3 0))]) = false := by decide +kernel

-- § m03: “const”: any JSON value is allowed

/-- Candidate schemas for: “const”: any JSON value is allowed. -/
def cases_m03 : List (J × Bool) :=
  [((.obj [("const", (.obj [("a", (.arr [(.num 1 0), .null]))]))]), true),
   ((.obj [("const", .null)]), true)]

/-- “const”: any JSON value is allowed. Every listed candidate schema has exactly the expected outcome. -/
theorem m03_const_any_json_value_is_allowed :
    (cases_m03).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “const”: any JSON value is allowed — object const (expected: valid). -/
theorem m03_t1_object_const :
    valid [] META (.obj [("const", (.obj [("a", (.arr [(.num 1 0), .null]))]))]) = true := by decide +kernel

/-- “const”: any JSON value is allowed — null const (expected: valid). -/
theorem m03_t2_null_const :
    valid [] META (.obj [("const", .null)]) = true := by decide +kernel

-- § m04: “enum”: an array whose items are arbitrary

/-- Candidate schemas for: “enum”: an array whose items are arbitrary. -/
def cases_m04 : List (J × Bool) :=
  [((.obj [("enum", (.arr [(.num 1 0), (.str "a"), .null, (.obj [])]))]), true),
   ((.obj [("enum", (.arr []))]), true),
   ((.obj [("enum", (.num 1 0))]), false)]

/-- “enum”: an array whose items are arbitrary. Every listed candidate schema has exactly the expected outcome. -/
theorem m04_enum_an_array_whose_items_are_arbitrary :
    (cases_m04).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “enum”: an array whose items are arbitrary — heterogeneous enum (expected: valid). -/
theorem m04_t1_heterogeneous_enum :
    valid [] META (.obj [("enum", (.arr [(.num 1 0), (.str "a"), .null, (.obj [])]))]) = true := by decide +kernel

/-- “enum”: an array whose items are arbitrary — empty enum array is allowed by this meta-schema (expected: valid). -/
theorem m04_t2_empty_enum_array_is_allowed_by_this_meta_schema :
    valid [] META (.obj [("enum", (.arr []))]) = true := by decide +kernel

/-- “enum”: an array whose items are arbitrary — non-array enum is rejected (expected: invalid). -/
theorem m04_t3_non_array_enum_is_rejected :
    valid [] META (.obj [("enum", (.num 1 0))]) = false := by decide +kernel

-- § m05: “multipleOf”: a number strictly greater than 0

/-- Candidate schemas for: “multipleOf”: a number strictly greater than 0. -/
def cases_m05 : List (J × Bool) :=
  [((.obj [("multipleOf", (.num 2 0))]), true),
   ((.obj [("multipleOf", (.num 5 1))]), true),
   ((.obj [("multipleOf", (.num 0 0))]), false),
   ((.obj [("multipleOf", (.num (-1) 0))]), false),
   ((.obj [("multipleOf", (.str "2"))]), false)]

/-- “multipleOf”: a number strictly greater than 0. Every listed candidate schema has exactly the expected outcome. -/
theorem m05_multipleof_a_number_strictly_greater_than_0 :
    (cases_m05).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “multipleOf”: a number strictly greater than 0 — positive integer (expected: valid). -/
theorem m05_t1_positive_integer :
    valid [] META (.obj [("multipleOf", (.num 2 0))]) = true := by decide +kernel

/-- “multipleOf”: a number strictly greater than 0 — positive decimal (expected: valid). -/
theorem m05_t2_positive_decimal :
    valid [] META (.obj [("multipleOf", (.num 5 1))]) = true := by decide +kernel

/-- “multipleOf”: a number strictly greater than 0 — zero is rejected (exclusiveMinimum 0) (expected: invalid). -/
theorem m05_t3_zero_is_rejected_exclusiveminimum_0 :
    valid [] META (.obj [("multipleOf", (.num 0 0))]) = false := by decide +kernel

/-- “multipleOf”: a number strictly greater than 0 — negative is rejected (expected: invalid). -/
theorem m05_t4_negative_is_rejected :
    valid [] META (.obj [("multipleOf", (.num (-1) 0))]) = false := by decide +kernel

/-- “multipleOf”: a number strictly greater than 0 — string is rejected (expected: invalid). -/
theorem m05_t5_string_is_rejected :
    valid [] META (.obj [("multipleOf", (.str "2"))]) = false := by decide +kernel

-- § m06: “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers

/-- Candidate schemas for: “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers. -/
def cases_m06 : List (J × Bool) :=
  [((.obj [("maximum", (.num 15 1))]), true),
   ((.obj [("exclusiveMaximum", (.num (-3) 0))]), true),
   ((.obj [("minimum", (.num 0 0))]), true),
   ((.obj [("exclusiveMinimum", (.num 225 2))]), true),
   ((.obj [("maximum", (.str "1"))]), false),
   ((.obj [("exclusiveMaximum", (.bool true))]), false),
   ((.obj [("minimum", .null)]), false),
   ((.obj [("exclusiveMinimum", (.arr [(.num 0 0)]))]), false)]

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers. Every listed candidate schema has exactly the expected outcome. -/
theorem m06_maximum_exclusivemaximum_minimum_exclusiveminimu :
    (cases_m06).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — maximum decimal (expected: valid). -/
theorem m06_t1_maximum_decimal :
    valid [] META (.obj [("maximum", (.num 15 1))]) = true := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — exclusiveMaximum negative (expected: valid). -/
theorem m06_t2_exclusivemaximum_negative :
    valid [] META (.obj [("exclusiveMaximum", (.num (-3) 0))]) = true := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — minimum integer (expected: valid). -/
theorem m06_t3_minimum_integer :
    valid [] META (.obj [("minimum", (.num 0 0))]) = true := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — exclusiveMinimum decimal (expected: valid). -/
theorem m06_t4_exclusiveminimum_decimal :
    valid [] META (.obj [("exclusiveMinimum", (.num 225 2))]) = true := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — maximum string rejected (expected: invalid). -/
theorem m06_t5_maximum_string_rejected :
    valid [] META (.obj [("maximum", (.str "1"))]) = false := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — exclusiveMaximum boolean rejected (expected: invalid). -/
theorem m06_t6_exclusivemaximum_boolean_rejected :
    valid [] META (.obj [("exclusiveMaximum", (.bool true))]) = false := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — minimum null rejected (expected: invalid). -/
theorem m06_t7_minimum_null_rejected :
    valid [] META (.obj [("minimum", .null)]) = false := by decide +kernel

/-- “maximum”, “exclusiveMaximum”, “minimum”, “exclusiveMinimum”: numbers — exclusiveMinimum array rejected (expected: invalid). -/
theorem m06_t8_exclusiveminimum_array_rejected :
    valid [] META (.obj [("exclusiveMinimum", (.arr [(.num 0 0)]))]) = false := by decide +kernel

-- § m07: “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0

/-- Candidate schemas for: “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0. -/
def cases_m07 : List (J × Bool) :=
  [((.obj [("maxLength", (.num 0 0))]), true),
   ((.obj [("maxLength", (.num 20 1))]), true),
   ((.obj [("maxLength", (.num (-1) 0))]), false),
   ((.obj [("maxLength", (.num 15 1))]), false),
   ((.obj [("minLength", (.num 3 0))]), true),
   ((.obj [("minLength", (.num (-2) 0))]), false),
   ((.obj [("minLength", (.str "3"))]), false)]

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0. Every listed candidate schema has exactly the expected outcome. -/
theorem m07_maxlength_nonnegativeinteger_minlength_nonnegati :
    (cases_m07).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — maxLength zero (expected: valid). -/
theorem m07_t1_maxlength_zero :
    valid [] META (.obj [("maxLength", (.num 0 0))]) = true := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — maxLength 2.0 is an integer (expected: valid). -/
theorem m07_t2_maxlength_2_0_is_an_integer :
    valid [] META (.obj [("maxLength", (.num 20 1))]) = true := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — maxLength negative rejected (minimum 0) (expected: invalid). -/
theorem m07_t3_maxlength_negative_rejected_minimum_0 :
    valid [] META (.obj [("maxLength", (.num (-1) 0))]) = false := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — maxLength fractional rejected (type integer) (expected: invalid). -/
theorem m07_t4_maxlength_fractional_rejected_type_integer :
    valid [] META (.obj [("maxLength", (.num 15 1))]) = false := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — minLength positive (expected: valid). -/
theorem m07_t5_minlength_positive :
    valid [] META (.obj [("minLength", (.num 3 0))]) = true := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — minLength negative rejected (expected: invalid). -/
theorem m07_t6_minlength_negative_rejected :
    valid [] META (.obj [("minLength", (.num (-2) 0))]) = false := by decide +kernel

/-- “maxLength”: nonNegativeInteger; “minLength”: nonNegativeIntegerDefault0 — minLength string rejected (expected: invalid). -/
theorem m07_t7_minlength_string_rejected :
    valid [] META (.obj [("minLength", (.str "3"))]) = false := by decide +kernel

-- § m08: “pattern”: a string (format regex is an annotation only)

/-- Candidate schemas for: “pattern”: a string (format regex is an annotation only). -/
def cases_m08 : List (J × Bool) :=
  [((.obj [("pattern", (.str "^a"))]), true),
   ((.obj [("pattern", (.str "("))]), true),
   ((.obj [("pattern", (.num 1 0))]), false)]

/-- “pattern”: a string (format regex is an annotation only). Every listed candidate schema has exactly the expected outcome. -/
theorem m08_pattern_a_string_format_regex_is_an_annotation_o :
    (cases_m08).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “pattern”: a string (format regex is an annotation only) — regex string (expected: valid). -/
theorem m08_t1_regex_string :
    valid [] META (.obj [("pattern", (.str "^a"))]) = true := by decide +kernel

/-- “pattern”: a string (format regex is an annotation only) — ill-formed regex still passes: format is not asserted (expected: valid). -/
theorem m08_t2_ill_formed_regex_still_passes_format_is_not_asse :
    valid [] META (.obj [("pattern", (.str "("))]) = true := by decide +kernel

/-- “pattern”: a string (format regex is an annotation only) — non-string rejected (expected: invalid). -/
theorem m08_t3_non_string_rejected :
    valid [] META (.obj [("pattern", (.num 1 0))]) = false := by decide +kernel

-- § m09: “maxItems”, “minItems”: non-negative integers

/-- Candidate schemas for: “maxItems”, “minItems”: non-negative integers. -/
def cases_m09 : List (J × Bool) :=
  [((.obj [("maxItems", (.num 4 0))]), true),
   ((.obj [("minItems", (.num 0 0))]), true),
   ((.obj [("maxItems", (.num (-1) 0))]), false),
   ((.obj [("minItems", (.num 5 1))]), false)]

/-- “maxItems”, “minItems”: non-negative integers. Every listed candidate schema has exactly the expected outcome. -/
theorem m09_maxitems_minitems_non_negative_integers :
    (cases_m09).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “maxItems”, “minItems”: non-negative integers — maxItems (expected: valid). -/
theorem m09_t1_maxitems :
    valid [] META (.obj [("maxItems", (.num 4 0))]) = true := by decide +kernel

/-- “maxItems”, “minItems”: non-negative integers — minItems zero (expected: valid). -/
theorem m09_t2_minitems_zero :
    valid [] META (.obj [("minItems", (.num 0 0))]) = true := by decide +kernel

/-- “maxItems”, “minItems”: non-negative integers — maxItems negative rejected (expected: invalid). -/
theorem m09_t3_maxitems_negative_rejected :
    valid [] META (.obj [("maxItems", (.num (-1) 0))]) = false := by decide +kernel

/-- “maxItems”, “minItems”: non-negative integers — minItems fractional rejected (expected: invalid). -/
theorem m09_t4_minitems_fractional_rejected :
    valid [] META (.obj [("minItems", (.num 5 1))]) = false := by decide +kernel

-- § m10: “uniqueItems”: boolean, default false

/-- Candidate schemas for: “uniqueItems”: boolean, default false. -/
def cases_m10 : List (J × Bool) :=
  [((.obj [("uniqueItems", (.bool true))]), true),
   ((.obj [("uniqueItems", (.bool false))]), true),
   ((.obj [("uniqueItems", (.str "true"))]), false)]

/-- “uniqueItems”: boolean, default false. Every listed candidate schema has exactly the expected outcome. -/
theorem m10_uniqueitems_boolean_default_false :
    (cases_m10).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “uniqueItems”: boolean, default false — true (expected: valid). -/
theorem m10_t1_true :
    valid [] META (.obj [("uniqueItems", (.bool true))]) = true := by decide +kernel

/-- “uniqueItems”: boolean, default false — false (expected: valid). -/
theorem m10_t2_false :
    valid [] META (.obj [("uniqueItems", (.bool false))]) = true := by decide +kernel

/-- “uniqueItems”: boolean, default false — string rejected (expected: invalid). -/
theorem m10_t3_string_rejected :
    valid [] META (.obj [("uniqueItems", (.str "true"))]) = false := by decide +kernel

-- § m11: “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1

/-- Candidate schemas for: “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1. -/
def cases_m11 : List (J × Bool) :=
  [((.obj [("maxContains", (.num 2 0))]), true),
   ((.obj [("minContains", (.num 0 0))]), true),
   ((.obj [("maxContains", (.num (-1) 0))]), false),
   ((.obj [("minContains", (.num 15 1))]), false)]

/-- “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1. Every listed candidate schema has exactly the expected outcome. -/
theorem m11_maxcontains_nonnegativeinteger_mincontains_nonne :
    (cases_m11).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1 — maxContains (expected: valid). -/
theorem m11_t1_maxcontains :
    valid [] META (.obj [("maxContains", (.num 2 0))]) = true := by decide +kernel

/-- “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1 — minContains zero (expected: valid). -/
theorem m11_t2_mincontains_zero :
    valid [] META (.obj [("minContains", (.num 0 0))]) = true := by decide +kernel

/-- “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1 — maxContains negative rejected (expected: invalid). -/
theorem m11_t3_maxcontains_negative_rejected :
    valid [] META (.obj [("maxContains", (.num (-1) 0))]) = false := by decide +kernel

/-- “maxContains”: nonNegativeInteger; “minContains”: nonNegativeInteger, default 1 — minContains fractional rejected (expected: invalid). -/
theorem m11_t4_mincontains_fractional_rejected :
    valid [] META (.obj [("minContains", (.num 15 1))]) = false := by decide +kernel

-- § m12: “maxProperties”, “minProperties”: non-negative integers

/-- Candidate schemas for: “maxProperties”, “minProperties”: non-negative integers. -/
def cases_m12 : List (J × Bool) :=
  [((.obj [("maxProperties", (.num 1 0))]), true),
   ((.obj [("minProperties", (.num 0 0))]), true),
   ((.obj [("maxProperties", (.num (-5) 0))]), false),
   ((.obj [("minProperties", (.bool false))]), false)]

/-- “maxProperties”, “minProperties”: non-negative integers. Every listed candidate schema has exactly the expected outcome. -/
theorem m12_maxproperties_minproperties_non_negative_integer :
    (cases_m12).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “maxProperties”, “minProperties”: non-negative integers — maxProperties (expected: valid). -/
theorem m12_t1_maxproperties :
    valid [] META (.obj [("maxProperties", (.num 1 0))]) = true := by decide +kernel

/-- “maxProperties”, “minProperties”: non-negative integers — minProperties (expected: valid). -/
theorem m12_t2_minproperties :
    valid [] META (.obj [("minProperties", (.num 0 0))]) = true := by decide +kernel

/-- “maxProperties”, “minProperties”: non-negative integers — maxProperties negative rejected (expected: invalid). -/
theorem m12_t3_maxproperties_negative_rejected :
    valid [] META (.obj [("maxProperties", (.num (-5) 0))]) = false := by decide +kernel

/-- “maxProperties”, “minProperties”: non-negative integers — minProperties boolean rejected (expected: invalid). -/
theorem m12_t4_minproperties_boolean_rejected :
    valid [] META (.obj [("minProperties", (.bool false))]) = false := by decide +kernel

-- § m13: “required”: stringArray (array of unique strings)

/-- Candidate schemas for: “required”: stringArray (array of unique strings). -/
def cases_m13 : List (J × Bool) :=
  [((.obj [("required", (.arr [(.str "a"), (.str "b")]))]), true),
   ((.obj [("required", (.arr []))]), true),
   ((.obj [("required", (.arr [(.str "a"), (.str "a")]))]), false),
   ((.obj [("required", (.arr [(.num 1 0)]))]), false),
   ((.obj [("required", (.str "a"))]), false)]

/-- “required”: stringArray (array of unique strings). Every listed candidate schema has exactly the expected outcome. -/
theorem m13_required_stringarray_array_of_unique_strings :
    (cases_m13).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “required”: stringArray (array of unique strings) — unique names (expected: valid). -/
theorem m13_t1_unique_names :
    valid [] META (.obj [("required", (.arr [(.str "a"), (.str "b")]))]) = true := by decide +kernel

/-- “required”: stringArray (array of unique strings) — empty array (the default) (expected: valid). -/
theorem m13_t2_empty_array_the_default :
    valid [] META (.obj [("required", (.arr []))]) = true := by decide +kernel

/-- “required”: stringArray (array of unique strings) — duplicate names rejected (expected: invalid). -/
theorem m13_t3_duplicate_names_rejected :
    valid [] META (.obj [("required", (.arr [(.str "a"), (.str "a")]))]) = false := by decide +kernel

/-- “required”: stringArray (array of unique strings) — non-string member rejected (expected: invalid). -/
theorem m13_t4_non_string_member_rejected :
    valid [] META (.obj [("required", (.arr [(.num 1 0)]))]) = false := by decide +kernel

/-- “required”: stringArray (array of unique strings) — bare string rejected (expected: invalid). -/
theorem m13_t5_bare_string_rejected :
    valid [] META (.obj [("required", (.str "a"))]) = false := by decide +kernel

-- § m14: “dependentRequired”: object whose values are stringArrays

/-- Candidate schemas for: “dependentRequired”: object whose values are stringArrays. -/
def cases_m14 : List (J × Bool) :=
  [((.obj [("dependentRequired", (.obj [("a", (.arr [(.str "b"), (.str "c")])), ("d", (.arr []))]))]), true),
   ((.obj [("dependentRequired", (.obj [("a", (.str "b"))]))]), false),
   ((.obj [("dependentRequired", (.obj [("a", (.arr [(.str "b"), (.str "b")]))]))]), false),
   ((.obj [("dependentRequired", (.arr []))]), false)]

/-- “dependentRequired”: object whose values are stringArrays. Every listed candidate schema has exactly the expected outcome. -/
theorem m14_dependentrequired_object_whose_values_are_string :
    (cases_m14).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- “dependentRequired”: object whose values are stringArrays — valid map (expected: valid). -/
theorem m14_t1_valid_map :
    valid [] META (.obj [("dependentRequired", (.obj [("a", (.arr [(.str "b"), (.str "c")])), ("d", (.arr []))]))]) = true := by decide +kernel

/-- “dependentRequired”: object whose values are stringArrays — value not an array rejected (expected: invalid). -/
theorem m14_t2_value_not_an_array_rejected :
    valid [] META (.obj [("dependentRequired", (.obj [("a", (.str "b"))]))]) = false := by decide +kernel

/-- “dependentRequired”: object whose values are stringArrays — duplicate dependency rejected (expected: invalid). -/
theorem m14_t3_duplicate_dependency_rejected :
    valid [] META (.obj [("dependentRequired", (.obj [("a", (.arr [(.str "b"), (.str "b")]))]))]) = false := by decide +kernel

/-- “dependentRequired”: object whose values are stringArrays — array instead of object rejected (expected: invalid). -/
theorem m14_t4_array_instead_of_object_rejected :
    valid [] META (.obj [("dependentRequired", (.arr []))]) = false := by decide +kernel

-- § m15: keywords of other vocabularies are not constrained by this meta-schema

/-- Candidate schemas for: keywords of other vocabularies are not constrained by this meta-schema. -/
def cases_m15 : List (J × Bool) :=
  [((.obj [("x-vendor", (.obj [("anything", (.num 1 0))]))]), true),
   ((.obj [("type", (.arr [(.str "integer"), (.str "null")])), ("minimum", (.num 0 0)), ("maximum", (.num 10 0)), ("multipleOf", (.num 2 0)), ("required", (.arr [(.str "k")]))]), true)]

/-- keywords of other vocabularies are not constrained by this meta-schema. Every listed candidate schema has exactly the expected outcome. -/
theorem m15_keywords_of_other_vocabularies_are_not_constrain :
    (cases_m15).all (fun c => valid [] META c.1 == c.2) = true := by decide +kernel

/-- keywords of other vocabularies are not constrained by this meta-schema — unknown keyword (expected: valid). -/
theorem m15_t1_unknown_keyword :
    valid [] META (.obj [("x-vendor", (.obj [("anything", (.num 1 0))]))]) = true := by decide +kernel

/-- keywords of other vocabularies are not constrained by this meta-schema — a full validation-vocabulary schema (expected: valid). -/
theorem m15_t2_a_full_validation_vocabulary_schema :
    valid [] META (.obj [("type", (.arr [(.str "integer"), (.str "null")])), ("minimum", (.num 0 0)), ("maximum", (.num 10 0)), ("multipleOf", (.num 2 0)), ("required", (.arr [(.str "k")]))]) = true := by decide +kernel

end EinsteinOS.JsonSchema.ValidationVocabularyMetaSchema
