/-!
# MODULE: schema_validation
SOURCES: internal/jsonschema/validate.go
Validation of a JSON instance against a resolved 2020-12 schema: assertion keywords
(type, enum, const, numeric bounds, string length/pattern), references
(`$ref`, lexical and dynamic `$dynamicRef`), logic (allOf/anyOf/oneOf/not/if),
array and object applicators with annotation tracking for `unevaluated*`, plus
`validateDefaults`, `ApplyDefaults`, and the struct-as-object conventions.

## Source semantics
* `Validate` only handles `$schema` empty or draft 2020-12; otherwise it errors.
* `type`: "number" subsumes "integer"; with `Types`, membership (same subsumption).
* `enum`: present ⇒ instance must Equal some element; `const`: must Equal it.
* Numeric keywords apply only to numbers: multipleOf, minimum, maximum,
  exclusiveMinimum (`≤` fails), exclusiveMaximum (`≥` fails).
* String keywords apply only to strings; lengths count Unicode code points; `pattern` must match.
* `$ref` validates against the resolved schema, collecting annotations. `$dynamicRef` acts
  lexically when statically resolved; otherwise the outermost schema on the dynamic stack
  whose base has the anchor as a dynamic anchor is used; none ⇒ "missing dynamic anchor".
* allOf: all must pass. anyOf: at least one (all are visited, annotations of passing ones
  kept). oneOf: exactly one. not: must fail (annotations ignored). if: then-branch if
  `if` passes, else-branch otherwise; an absent branch accepts.
* Arrays: prefixItems validate position-wise (a shorter array is fine) and set the end
  index; items validate the rest and mark all items; contains counts matches (none ⇒ error
  unless minContains is 0), min/maxContains bound that count; min/maxItems bound length;
  uniqueItems forbids two Equal items; unevaluatedItems validates items neither below the
  end index nor matched by contains, unless all items were already evaluated.
* Objects: properties validate present keys only; patternProperties validate every matching
  key; additionalProperties validate keys not handled by those two; propertyNames validate
  every key as a string; min/maxProperties bound the count; required/dependentRequired need
  keys present; dependentSchemas apply when the key is present; unevaluatedProperties
  validates keys not evaluated by any in-place keyword.
* On success the call's annotations are merged into the caller's.
* `validateDefaults` validates every `default` against its own schema, refusing dynamic refs.
* `ApplyDefaults` fills only non-required properties: a missing map key gets the default; a
  zero struct field gets the default; everything else is untouched.
* Structs: an optional zero field counts as missing; `numPropertiesBounds` gives
  (non-zero-or-required count, field count); minProperties is checked against the upper
  bound and maxProperties against the lower bound.

## Form template identifiers
* instance → `JV`, schema node → `Sch` (children by index into `Env.sch`)
* `state.validate` → `V` with fuel; phases `checkAssertions`, `refPhase`, `logicPhase`,
  `arrayPhase`, `objectPhase`; recursive call → `rec`; `Equal` → `eqv`
* `annotations` → `Ann`; `(*Resolved).Validate` → `validateTop`;
  `validateDefaults` → `validateDefaults`; `ApplyDefaults` → `applyDefaultsMap`/`applyDefaultsStruct`;
  `numPropertiesBounds` → `numPropertiesBounds`
-/

namespace EinsteinOS.SchemaValidation

abbrev Str := List Char

-- § model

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

/-- checkEach succeeds exactly when every element succeeds. -/
theorem checkEach_ok {α} (f : α → Except Str Unit) (xs : List α) :
    checkEach f xs = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [checkEach]
  | cons x xs ih =>
    simp only [checkEach, List.mem_cons, forall_eq_or_imp]
    cases h : f x with
    | ok u => cases u; simp [ih]
    | error e => simp

/-- Lift a validation result to unit. -/
def unitOf (r : Except Str Ann) : Except Str Unit := r.map fun _ => ()

-- § assertions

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
  if !typeOk s (jsonType inst) then .error "type".toList
  else if opt s.enum (fun l => !l.any (eqv · inst)) then .error "enum".toList
  else if opt s.const (fun c => !eqv c inst) then .error "const".toList
  else match checkNumbers s inst with
    | .error e => .error e
    | .ok _ => checkStrings s inst

/-- "number" subsumes integers. -/
theorem type_number_accepts_integer : typeOk { type := tNumber } tInteger = true := by decide

/-- "integer" rejects a number with a fractional part. -/
theorem type_integer_rejects_fraction : typeOk { type := tInteger } (jsonType (.num 1 2)) = false := by decide

/-- A float with zero fractional part has type "integer" (so 1.0 passes "integer"). -/
theorem type_integer_accepts_one_point_zero : typeOk { type := tInteger } (jsonType (.num 2 2)) = true := by
  decide

/-- With Types, membership decides, and "number" in the list admits integers. -/
theorem types_membership :
    typeOk { types := some [tNumber] } tInteger = true ∧
    typeOk { types := some ["string".toList] } tInteger = false := by decide

/-- No type keyword: every type is accepted. -/
theorem type_absent (t : Str) : typeOk {} t = true := rfl

/-- A type mismatch is a validation error. -/
theorem type_mismatch (eqv : JV → JV → Bool) (s : Sch) (inst : JV) (h : typeOk s (jsonType inst) = false) :
    checkAssertions eqv s inst = .error "type".toList := by
  simp [checkAssertions, h]

/-- enum: the instance must equal some element (an empty enum rejects everything). -/
theorem enum_rule (eqv : JV → JV → Bool) (l : List JV) (inst : JV)
    (h : l.any (eqv · inst) = false) :
    checkAssertions eqv { enum := some l } inst = .error "enum".toList := by
  simp [checkAssertions, typeOk, opt, h]

/-- const: the instance must equal the constant. -/
theorem const_rule (eqv : JV → JV → Bool) (c inst : JV) (h : eqv c inst = false) :
    checkAssertions eqv { const := some c } inst = .error "const".toList := by
  simp [checkAssertions, typeOk, opt, h]

/-- Numeric keywords don't apply to non-numbers. -/
theorem numbers_ignore_non_numbers (s : Sch) (str : Str) : checkNumbers s (.str str) = .ok () := rfl

/-- minimum: a smaller number fails. -/
theorem minimum_rule : checkNumbers { minimum := some (5, 1) } (.num 4 1) = .error "minimum".toList := by
  rfl

/-- minimum is inclusive. -/
theorem minimum_inclusive : checkNumbers { minimum := some (5, 1) } (.num 5 1) = .ok () := rfl

/-- maximum: a larger number fails. -/
theorem maximum_rule : checkNumbers { maximum := some (5, 1) } (.num 11 2) = .error "maximum".toList := rfl

/-- exclusiveMinimum: equality already fails. -/
theorem exclusiveMinimum_rule : checkNumbers { exclMin := some (5, 1) } (.num 5 1) = .error "exclusiveMinimum".toList :=
  rfl

/-- exclusiveMaximum: equality already fails. -/
theorem exclusiveMaximum_rule : checkNumbers { exclMax := some (5, 1) } (.num 10 2) = .error "exclusiveMaximum".toList :=
  rfl

/-- multipleOf: 7.5 is a multiple of 2.5, 7 is not. -/
theorem multipleOf_rule :
    checkNumbers { multipleOf := some (5, 2) } (.num 15 2) = .ok () ∧
    checkNumbers { multipleOf := some (5, 2) } (.num 7 1) = .error "multipleOf".toList := ⟨rfl, rfl⟩

/-- String keywords don't apply to non-strings. -/
theorem strings_ignore_non_strings (s : Sch) (n : Int) (d : Nat) : checkStrings s (.num n d) = .ok () := rfl

/-- minLength counts code points: "é" (one code point) has length 1. -/
theorem minLength_code_points : checkStrings { minLength := some 2 } (.str ['é']) = .error "minLength".toList ∧
    checkStrings { minLength := some 1 } (.str ['é']) = .ok () := ⟨rfl, rfl⟩

/-- maxLength bounds the number of code points. -/
theorem maxLength_rule : checkStrings { maxLength := some 1 } (.str ['a', 'b']) = .error "maxLength".toList := rfl

/-- pattern: the string must match the regular expression. -/
theorem pattern_rule (re : Str → Bool) (str : Str) (h : re str = false) :
    checkStrings { pattern := some re } (.str str) = .error "pattern".toList := by
  simp [checkStrings, opt, h]

-- § references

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

/-- A failing $ref target fails the schema. -/
theorem ref_error (E : Env) (st : List Nat) (rec : Rec) (inst : JV) (r : Nat) (e : Str) (a : Ann)
    (h : rec inst r = .error e) : refPhase E st rec { ref := some r } inst a = .error e := by
  simp [refPhase, h, Except.map]

/-- A passing $ref target contributes its annotations. -/
theorem ref_merges (E : Env) (st : List Nat) (rec : Rec) (inst : JV) (r : Nat) (b a : Ann)
    (h : rec inst r = .ok b) : refPhase E st rec { ref := some r } inst a = .ok (a.merge b) := by
  simp [refPhase, h, Except.map]

/-- A statically resolved $dynamicRef behaves like $ref. -/
theorem dynref_lexical (E : Env) (st : List Nat) (rec : Rec) (inst : JV) (r : Nat) (a : Ann) :
    refPhase E st rec { dynLexical := some r } inst a = (rec inst r).map a.merge := by
  simp [refPhase]

/-- No dynamic anchor on the stack: "missing dynamic anchor". -/
theorem dynref_missing (E : Env) (rec : Rec) (inst : JV) (x : Str) (hx : x ≠ []) (a : Ann) :
    refPhase E [] rec { dynAnchor := x } inst a = .error "missing dynamic anchor".toList := by
  simp [refPhase, hx, findDyn]

/-- The outermost schema on the stack with the dynamic anchor wins. -/
theorem dynref_outermost (sch : Nat → Sch) (x : Str) (h : ∀ i, (sch i).base = i) :
    findDyn ⟨sch, fun b => if b = 0 then [(x, 10, true)] else [(x, 20, true)]⟩
      [0, 1] x = some 10 := by
  simp [findDyn, h]

/-- A plain (non-dynamic) anchor on the stack does not count. -/
theorem dynref_needs_dynamic (sch : Nat → Sch) (x : Str) :
    findDyn ⟨sch, fun _ => [(x, 10, false)]⟩ [0] x = none := by
  simp [findDyn]

-- § logic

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

/-- allOf succeeds only if every subschema does. -/
theorem allOf_all (rec : Rec) (inst : JV) (l : List Nat) (a b : Ann) (h : allOfP rec inst l a = .ok b) :
    ∀ x ∈ l, isOk (rec inst x) = true := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [allOfP] at h
    split at h
    · rename_i c hc; intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp [hc, isOk]
      · exact ih _ h y hy
    · cases h

/-- The count of passing subschemas is at most the number of subschemas. -/
theorem collect_le (rec : Rec) (inst : JV) (l : List Nat) (a : Ann) : (collect rec inst l a).1 ≤ l.length := by
  induction l generalizing a with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect]; split
    · simp; exact ih _
    · exact Nat.le_succ_of_le (ih _)

/-- anyOf with no passing subschema fails. -/
theorem anyOf_none (rec : Rec) (inst : JV) (l : List Nat) (a : Ann) (h : (collect rec inst l a).1 = 0) :
    logicPhase rec { anyOf := some l } inst a = .error "anyOf".toList := by
  simp [logicPhase, h]

/-- An empty (present) anyOf rejects everything. -/
theorem anyOf_empty (rec : Rec) (inst : JV) (a : Ann) :
    logicPhase rec { anyOf := some [] } inst a = .error "anyOf".toList := by
  simp [logicPhase, collect]

/-- oneOf with two passing subschemas fails. -/
theorem oneOf_two (rec : Rec) (inst : JV) (l : List Nat) (a : Ann) (h : (collect rec inst l a).1 = 2) :
    logicPhase rec { oneOf := some l } inst a = .error "oneOf".toList := by
  simp [logicPhase, h]

/-- oneOf with exactly one passing subschema succeeds. -/
theorem oneOf_one (rec : Rec) (inst : JV) (l : List Nat) (a : Ann) (h : (collect rec inst l a).1 = 1) :
    logicPhase rec { oneOf := some l } inst a = .ok (collect rec inst l a).2 := by
  simp [logicPhase, h]

/-- not: a passing subschema fails the instance; its annotations are ignored. -/
theorem not_rule (rec : Rec) (inst : JV) (n : Nat) (a b : Ann) (h : rec inst n = .ok b) :
    logicPhase rec { not := some n } inst a = .error "not".toList := by
  simp [logicPhase, h, isOk]

/-- not: a failing subschema passes, adding no annotations. -/
theorem not_pass (rec : Rec) (inst : JV) (n : Nat) (a : Ann) (e : Str) (h : rec inst n = .error e) :
    logicPhase rec { not := some n } inst a = .ok a := by
  simp [logicPhase, h, isOk]

/-- if passes ⇒ then is applied. -/
theorem if_then (rec : Rec) (inst : JV) (i t : Nat) (a b : Ann) (h : rec inst i = .ok b) :
    logicPhase rec { if_ := some i, then_ := some t } inst a = (rec inst t).map (a.merge b).merge := by
  simp [logicPhase, h]

/-- if fails ⇒ else is applied. -/
theorem if_else (rec : Rec) (inst : JV) (i e : Nat) (a : Ann) (err : Str) (h : rec inst i = .error err) :
    logicPhase rec { if_ := some i, else_ := some e } inst a = (rec inst e).map a.merge := by
  simp [logicPhase, h]

/-- An absent branch accepts. -/
theorem if_no_branch (rec : Rec) (inst : JV) (i : Nat) (a : Ann) (err : Str) (h : rec inst i = .error err) :
    logicPhase rec { if_ := some i } inst a = .ok a := by
  simp [logicPhase, h]

-- § arrays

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

/-- prefixItems: an array shorter than prefixItems is fine. -/
theorem prefix_shorter_ok (eqv : JV → JV → Bool) :
    isOk (arrayPhase eqv onlyInts { prefixItems := [0, 0, 0] } [.num 1 1] {}) = true := rfl

/-- prefixItems checks each position. -/
theorem prefix_checks (eqv : JV → JV → Bool) :
    isOk (arrayPhase eqv onlyInts { prefixItems := [0] } [.str ['a']] {}) = false := rfl

/-- items validates the items after prefixItems and marks all items evaluated. -/
theorem items_rest (eqv : JV → JV → Bool) :
    isOk (arrayPhase eqv onlyInts { prefixItems := [1], items := some 0 } [.str ['a'], .num 1 1] {}) = false ∧
    (match arrayPhase eqv onlyInts { items := some 0 } [.num 1 1] {} with
      | .ok a => a.allItems | .error _ => false) = true := by
  constructor <;> rfl

/-- contains with no matching item fails. -/
theorem contains_none (eqv : JV → JV → Bool) :
    arrayPhase eqv onlyInts { contains := some 0 } [.str ['a']] {} = .error "contains".toList := rfl

/-- minContains 0 makes contains vacuous. -/
theorem minContains_zero (eqv : JV → JV → Bool) :
    isOk (arrayPhase eqv onlyInts { contains := some 0, minContains := some 0 } [.str ['a']] {}) = true := rfl

/-- maxContains bounds the number of matches. -/
theorem maxContains_rule (eqv : JV → JV → Bool) :
    arrayPhase eqv onlyInts { contains := some 0, maxContains := some 1 } [.num 1 1, .num 2 1] {}
      = .error "maxContains".toList := rfl

/-- minItems / maxItems bound the length. -/
theorem minmaxItems (eqv : JV → JV → Bool) :
    arrayPhase eqv accept { minItems := some 2 } [.null] {} = .error "minItems".toList ∧
    arrayPhase eqv accept { maxItems := some 0 } [.null] {} = .error "maxItems".toList := ⟨rfl, rfl⟩

/-- uniqueItems rejects two Equal items. -/
theorem uniqueItems_rule (eqv : JV → JV → Bool) (h : eqv .null .null = true) :
    arrayPhase eqv accept { uniqueItems := true } [.null, .null] {} = .error "uniqueItems".toList := by
  simp [arrayPhase, hasDup, h, checkEach, opt]

/-- unevaluatedItems skips items matched by contains and validates the rest. -/
theorem unevaluatedItems_rule (eqv : JV → JV → Bool) :
    isOk (arrayPhase eqv onlyInts { contains := some 0, unevaluatedItems := some 0 } [.num 1 1, .str ['a']] {}) = false ∧
    isOk (arrayPhase eqv onlyInts { contains := some 0, unevaluatedItems := some 0 } [.num 1 1, .num 2 1] {}) = true := by
  constructor <;> rfl

/-- unevaluatedItems does nothing when all items were already evaluated. -/
theorem unevaluatedItems_all (eqv : JV → JV → Bool) :
    isOk (arrayPhase eqv onlyInts { items := some 1, unevaluatedItems := some 0 } [.num 1 1] {}) = true := rfl

-- § objects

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

/-- A property absent from the instance is fine. -/
theorem property_absent_ok :
    isOk (objectPhase onlyInts { properties := [(['p'], 0)] } [] {}) = true := rfl

/-- A present property is validated. -/
theorem property_present_checked :
    isOk (objectPhase onlyInts { properties := [(['p'], 0)] } [(['p'], .str [])] {}) = false := rfl

/-- additionalProperties applies only to keys not handled by properties/patternProperties. -/
theorem additional_only_rest :
    isOk (objectPhase onlyInts { properties := [(['p'], 1)], additionalProperties := some 0 }
      [(['p'], .str []), (['q'], .num 1 1)] {}) = false ∧
    isOk (objectPhase accept { properties := [(['p'], 0)], additionalProperties := some 0 }
      [(['p'], .str [])] {}) = true := by
  constructor <;> rfl

/-- patternProperties validate every matching key. -/
theorem patternProperties_rule :
    isOk (objectPhase onlyInts { patternProperties := [(fun k => k.head? = some 'x', 0)] }
      [(['x', '1'], .str []), (['y'], .str [])] {}) = false := rfl

/-- propertyNames validate each key as a string. -/
theorem propertyNames_rule :
    isOk (objectPhase onlyInts { propertyNames := some 0 } [(['k'], .null)] {}) = false := rfl

/-- required: a missing key fails. -/
theorem required_rule :
    objectPhase accept { required := some [['a']] } [] {} = .error "required".toList := rfl

/-- dependentRequired: only when the trigger key is present. -/
theorem dependentRequired_rule :
    objectPhase accept { dependentRequired := [(['b'], [['u']])] } [(['b'], .null)] {}
      = .error "dependentRequired".toList ∧
    isOk (objectPhase accept { dependentRequired := [(['b'], [['u']])] } [] {}) = true := ⟨rfl, rfl⟩

/-- dependentSchemas apply to the whole object when the key is present. -/
theorem dependentSchemas_rule :
    isOk (objectPhase onlyInts { dependentSchemas := [(['b'], 0)] } [(['b'], .null)] {}) = false ∧
    isOk (objectPhase onlyInts { dependentSchemas := [(['b'], 0)] } [] {}) = true := ⟨rfl, rfl⟩

/-- min/maxProperties bound the number of keys. -/
theorem minmaxProperties :
    objectPhase accept { minProperties := some 1 } [] {} = .error "minProperties".toList ∧
    objectPhase accept { maxProperties := some 0 } [(['a'], .null)] {} = .error "maxProperties".toList :=
  ⟨rfl, rfl⟩

/-- unevaluatedProperties sees in-place annotations (e.g. from allOf) and checks the rest. -/
theorem unevaluatedProperties_rule :
    isOk (objectPhase onlyInts { unevaluatedProperties := some 0 } [(['a'], .null)] { props := [['a']] }) = true ∧
    isOk (objectPhase onlyInts { unevaluatedProperties := some 0 } [(['a'], .null)] {}) = false := ⟨rfl, rfl⟩

-- § the validator

/-- `state.validate`, bounded by fuel; `stack` is the dynamic scope (outermost first). -/
def V (E : Env) (eqv : JV → JV → Bool) : Nat → List Nat → JV → Nat → Except Str Ann
  | 0, _, _, _ => .error "depth".toList
  | f + 1, stack, inst, sid =>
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

/-- Assertions run first: a failing assertion fails validation. -/
theorem V_assertion_fails (E : Env) (eqv : JV → JV → Bool) (f : Nat) (st : List Nat) (inst : JV) (sid : Nat)
    (e : Str) (h : checkAssertions eqv (E.sch sid) inst = .error e) : V E eqv (f + 1) st inst sid = .error e := by
  simp [V, h]

/-- The schema being validated is pushed on the dynamic stack before its references are
    followed; a failing reference fails validation. -/
theorem V_ref_fails (E : Env) (eqv : JV → JV → Bool) (f : Nat) (st : List Nat) (inst : JV) (sid : Nat)
    (e : Str) (h1 : checkAssertions eqv (E.sch sid) inst = .ok ())
    (h2 : refPhase E (st ++ [sid]) (V E eqv f (st ++ [sid])) (E.sch sid) inst {} = .error e) :
    V E eqv (f + 1) st inst sid = .error e := by
  rw [V]; simp only [h1, h2]

/-- Logic keywords run after references, with the annotations collected so far. -/
theorem V_logic_fails (E : Env) (eqv : JV → JV → Bool) (f : Nat) (st : List Nat) (inst : JV) (sid : Nat)
    (a : Ann) (e : Str) (h1 : checkAssertions eqv (E.sch sid) inst = .ok ())
    (h2 : refPhase E (st ++ [sid]) (V E eqv f (st ++ [sid])) (E.sch sid) inst {} = .ok a)
    (h3 : logicPhase (V E eqv f (st ++ [sid])) (E.sch sid) inst a = .error e) :
    V E eqv (f + 1) st inst sid = .error e := by
  rw [V]; simp only [h1, h2, h3]

/-- The empty schema validates every scalar. -/
theorem V_empty_scalar (eqv : JV → JV → Bool) (f : Nat) (st : List Nat) (b : Bool) :
    V ⟨fun _ => {}, fun _ => []⟩ eqv (f + 1) st (.bool b) 0 = .ok {} := by
  cases b <;> rfl

/-- `Validate`: only draft 2020-12 (or no $schema) can be validated. -/
def validateTop (E : Env) (eqv : JV → JV → Bool) (fuel : Nat) (inst : JV) (root : Nat) : Except Str Ann :=
  let v := (E.sch root).schemaV
  if v ≠ [] ∧ v ≠ "https://json-schema.org/draft/2020-12/schema".toList then .error "cannot validate version".toList
  else V E eqv fuel [] inst root

/-- Another $schema version is refused. -/
theorem validate_other_version (eqv : JV → JV → Bool) (n : Nat) (inst : JV) :
    validateTop ⟨fun _ => { schemaV := "draft-07".toList }, fun _ => []⟩ eqv n inst 0
      = .error "cannot validate version".toList := by
  simp [validateTop]

-- § defaults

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

/-- A dynamic ref anywhere stops validateDefaults. -/
theorem validateDefaults_dynamic (val : JV → Nat → Except Str Ann) (sid : Nat) (d : Option JV) (r) :
    ∃ e, validateDefaults val ((sid, d, true) :: r) = .error e := ⟨_, rfl⟩

/-- An invalid default is reported. -/
theorem validateDefaults_invalid (val : JV → Nat → Except Str Ann) (sid : Nat) (v : JV) (e : Str) (r)
    (h : val v sid = .error e) : validateDefaults val ((sid, some v, false) :: r) = .error e := by
  simp [validateDefaults, h]

/-- Schemas without defaults are skipped. -/
theorem validateDefaults_skip (val : JV → Nat → Except Str Ann) (sid : Nat) (r) :
    validateDefaults val ((sid, none, false) :: r) = validateDefaults val r := rfl

/-- `ApplyDefaults` on a map: add missing, non-required properties that have defaults. -/
def applyDefaultsMap (props : List (Str × Option JV)) (required : List Str) (m : List (Str × JV)) :
    List (Str × JV) :=
  props.foldl (fun m p => match p.2 with
    | some d => if p.1 ∈ required ∨ has m p.1 then m else m ++ [(p.1, d)]
    | none => m) m

/-- A missing optional property is filled from its default (as in TestApplyDefaults). -/
theorem applyDefaults_fills :
    applyDefaultsMap [(['A'], some (.num 1 1)), (['B'], some (.num 2 1)), (['C'], some (.num 3 1))] [['C']]
      [(['B'], .num 0 1)] = [(['B'], .num 0 1), (['A'], .num 1 1)] := rfl

/-- Present keys are never overwritten. -/
theorem applyDefaults_keeps_present (k : Str) (d v : JV) :
    applyDefaultsMap [(k, some d)] [] [(k, v)] = [(k, v)] := by
  simp [applyDefaultsMap, has]

/-- Required properties are never filled. -/
theorem applyDefaults_skips_required (k : Str) (d : JV) :
    applyDefaultsMap [(k, some d)] [k] [] = [] := by
  simp [applyDefaultsMap]

/-- A struct field: (name, value, isZero). -/
abbrev Field := Str × JV × Bool

/-- `ApplyDefaults` on a struct: zero-valued optional fields take their default. -/
def applyDefaultsStruct (dflt : Str → Option JV) (required : List Str) (fs : List Field) : List Field :=
  fs.map fun f => match dflt f.1 with
    | some d => if f.2.2 ∧ f.1 ∉ required then (f.1, d, false) else f
    | none => f

/-- A zero optional field takes the default; non-zero and required fields are untouched. -/
theorem applyDefaults_struct :
    applyDefaultsStruct (fun _ => some (.num 1 1)) [['C']]
      [(['A'], .num 0 1, true), (['B'], .num 1 1, false), (['C'], .num 0 1, true)] =
      [(['A'], .num 1 1, false), (['B'], .num 1 1, false), (['C'], .num 0 1, true)] := rfl

-- § structs as objects

/-- `numPropertiesBounds` for a struct: (non-zero or required, all fields). -/
def numPropertiesBounds (fs : List Field) (required : List Str) : Nat × Nat :=
  ((fs.filter fun f => !f.2.2 || f.1 ∈ required).length, fs.length)

/-- The lower bound never exceeds the upper bound. -/
theorem bounds_ordered (fs : List Field) (req : List Str) :
    (numPropertiesBounds fs req).1 ≤ (numPropertiesBounds fs req).2 := List.length_filter_le _ _

/-- minProperties is checked against the upper bound (zero fields might be present). -/
def structMinOk (fs : List Field) (req : List Str) (m : Nat) : Bool := (numPropertiesBounds fs req).2 ≥ m

/-- maxProperties is checked against the lower bound (zero fields might be absent). -/
def structMaxOk (fs : List Field) (req : List Str) (m : Nat) : Bool := (numPropertiesBounds fs req).1 ≤ m

/-- Generous bounds (TestStructInstance): I=1, b=true, P=nil gives bounds 2..3. -/
theorem struct_bounds :
    let fs : List Field := [(['I'], .num 1 1, false), (['b'], .bool true, false), (['P'], .null, true)]
    structMinOk fs [] 3 = true ∧ structMinOk fs [] 4 = false ∧
    structMaxOk fs [] 2 = true ∧ structMaxOk fs [] 1 = false := by decide

/-- `properties` of a struct skips zero fields marked omitempty/omitzero. -/
def structProperties (fs : List (Field × Bool)) : List Str :=
  (fs.filter fun f => !(f.1.2.2 && f.2)).map (·.1.1)

/-- Zero omitempty fields are not properties; others are. -/
theorem structProperties_omitempty :
    structProperties [((['a'], .null, true), true), ((['b'], .null, true), false)] = [['b']] := rfl

end EinsteinOS.SchemaValidation
