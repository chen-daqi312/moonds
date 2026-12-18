/-!
# MODULE: schema_instance_validation_conformance
SOURCES: internal/jsonschema/validate_test.go
TestValidateErrors, TestValidateDefaults, TestApplyDefaults and TestStructInstance: error location, default validation, default application and struct property bounds. Each test case of the Go test file is a theorem here, over the same model as the
module for internal/jsonschema/validate.go (definitions repeated so the file checks on its own).

## Source semantics
The expected results asserted by internal/jsonschema/validate_test.go, each stated as a theorem and proved by
evaluation in the kernel.

## Form template identifiers
Schema (resolved) → `Node` in an `Arena`; Resolved.Validate → `validateRoot`;
state.validate → `V` (fuel-bounded, `stack` = dynamic scopes); annotations → `Ann`;
equalValue → `jeq`; jsonType → `jtype`; keyword guards → `typeOk`, `enumOk`, `constOk`,
`numOk`, `strOk`; resolveDynamicRef → `dynTarget`; numPropertiesBounds → `propBounds`;
ApplyDefaults → `applyDefaults`; validateDefaults → `validateDefaults`.
-/

namespace SchemaInstanceValidationConformance

-- § Instances and equality

/-- JSON instances; `num n d` is `n / d`. -/
inductive Json where
  | null | bool (b : Bool) | num (n : Int) (d : Nat) | str (s : String)
  | arr (xs : List Json) | obj (kv : List (String × Json))
deriving Repr, Inhabited

/-- Canonical tokens (as in json_value_equality). -/
inductive Tok where
  | null | bool (b : Bool) | num (n : Int) (d : Nat) | str (s : String) | arr (l : Nat) | obj (l : Nat) | key (s : String)
deriving DecidableEq, Repr

/-- Normalised rational. -/
def normNum (n : Int) (d : Nat) : Tok :=
  let g := Nat.gcd n.natAbs d
  if g = 0 then .num 0 1 else .num (n / g) (d / g)

/-- Sorted insertion by key. -/
def insertKey (p : String × List Tok) : List (String × List Tok) → List (String × List Tok)
  | [] => [p]
  | q :: qs => if decide (p.1 < q.1) then p :: q :: qs else q :: insertKey p qs

mutual
/-- Canonical encoding. -/
def enc : Json → List Tok
  | .null => [.null] | .bool b => [.bool b] | .num n d => [normNum n d] | .str s => [.str s]
  | .arr xs => .arr xs.length :: encL xs
  | .obj kv => .obj kv.length :: ((encO kv).foldr insertKey []).flatMap (fun p => .key p.1 :: p.2)
/-- Items. -/
def encL : List Json → List Tok
  | [] => [] | x :: xs => enc x ++ encL xs
/-- Entries. -/
def encO : List (String × Json) → List (String × List Tok)
  | [] => [] | (k, v) :: r => (k, enc v) :: encO r
end

/-- `equalValue`. -/
def jeq (x y : Json) : Bool := decide (enc x = enc y)

/-- `jsonType`. -/
def jtype : Json → String
  | .null => "null" | .bool _ => "boolean"
  | .num n d => if n % (d : Int) = 0 then "integer" else "number"
  | .str _ => "string" | .arr _ => "array" | .obj _ => "object"

-- § Schemas

/-- A rational bound `n / d` (`d > 0`). -/
abbrev Rat' := Int × Nat

/-- One resolved schema; subschemas are arena indices. -/
structure Node where
  metaSchema : String := ""
  type? : Option String := none
  types : Option (List String) := none
  enum : Option (List Json) := none
  const : Option Json := none
  multipleOf : Option Rat' := none
  minimum : Option Rat' := none
  maximum : Option Rat' := none
  exclusiveMinimum : Option Rat' := none
  exclusiveMaximum : Option Rat' := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  ref : Option Nat := none
  dynamicRef : Option Nat := none          -- resolvedDynamicRef (lexical)
  dynamicRefAnchor : Option String := none -- resolved at validation time
  base : Nat := 0
  anchors : List (String × Nat × Bool) := []
  allOf : List Nat := []
  anyOf : List Nat := []
  oneOf : List Nat := []
  not : Option Nat := none
  if? : Option Nat := none
  then? : Option Nat := none
  else? : Option Nat := none
  prefixItems : List Nat := []
  items : Option Nat := none
  contains : Option Nat := none
  minContains : Option Nat := none
  maxContains : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  uniqueItems : Bool := false
  unevaluatedItems : Option Nat := none
  properties : List (String × Nat) := []
  patternProperties : List ((String → Bool) × Nat) := []   -- compiled regexp ↦ subschema
  additionalProperties : Option Nat := none
  propertyNames : Option Nat := none
  minProperties : Option Nat := none
  maxProperties : Option Nat := none
  required : List String := []
  dependentRequired : List (String × List String) := []
  dependentSchemas : List (String × Nat) := []
  unevaluatedProperties : Option Nat := none
  default : Option Json := none
deriving Inhabited

/-- Resolved schemas by index. -/
abbrev Arena := List Node

/-- Annotations: evaluated items and properties. -/
structure Ann where
  allItems : Bool := false
  endIndex : Nat := 0
  idx : List Nat := []
  allProps : Bool := false
  props : List String := []
deriving DecidableEq, Repr

/-- `annotations.merge`. -/
def Ann.merge (a b : Ann) : Ann :=
  ⟨a.allItems || b.allItems, max a.endIndex b.endIndex, a.idx ++ b.idx, a.allProps || b.allProps, a.props ++ b.props⟩

-- § Keyword guards

/-- `type` / `types`. -/
def typeOk (s : Node) (x : Json) : Bool :=
  let g := jtype x
  match s.type?, s.types with
  | some t, _ => g = t || (g = "integer" && t = "number")
  | none, some ts => ts.contains g || (g = "integer" && ts.contains "number")
  | none, none => true

/-- `enum`. -/
def enumOk (s : Node) (x : Json) : Bool :=
  match s.enum with | none => true | some es => es.any (jeq · x)

/-- `const`. -/
def constOk (s : Node) (x : Json) : Bool :=
  match s.const with | none => true | some c => jeq c x

/-- Compare `n1/d1` with `n2/d2` (`d > 0`). -/
def ratCmp (a b : Rat') : Ordering := compare (a.1 * b.2) (b.1 * a.2)

/-- Numeric bounds; non-numbers pass. -/
def numOk (s : Node) (x : Json) : Bool :=
  match x with
  | .num n d =>
    let v : Rat' := (n, d)
    (s.multipleOf.all fun m => (n * m.2) % ((d : Int) * m.1) == 0) &&
    (s.minimum.all fun m => ratCmp v m != .lt) && (s.maximum.all fun m => ratCmp v m != .gt) &&
    (s.exclusiveMinimum.all fun m => ratCmp v m == .gt) && (s.exclusiveMaximum.all fun m => ratCmp v m == .lt)
  | _ => true

/-- String lengths in code points; non-strings pass. -/
def strOk (s : Node) (x : Json) : Bool :=
  match x with
  | .str t => (s.minLength.all fun m => m ≤ t.length) && (s.maxLength.all fun m => t.length ≤ m)
  | _ => true

/-- The dynamic scope search: the outermost schema on the stack whose base has a dynamic
anchor with this name. -/
def dynTarget (a : Arena) (stack : List Nat) (name : String) : Option Nat :=
  stack.findSome? fun j =>
    match ((a.getD (a.getD j default).base default).anchors.lookup name) with
    | some (t, true) => some t
    | _ => none

-- § Validation

/-- Run `f` on each element, threading annotations; fail on the first failure. -/
def allAnn {α : Type} (f : α → Option Ann) (xs : List α) (acc : Ann) : Option Ann :=
  xs.foldlM (fun acc x => (f x).map acc.merge) acc

/-- `state.validate`, bounded by fuel. `stack` holds the dynamic scopes. -/
def V (a : Arena) : Nat → List Nat → Json → Nat → Option Ann
  | 0, _, _, _ => none
  | n + 1, stack0, x, i =>
    let s := a.getD i default
    let stack := stack0 ++ [i]
    let sub := fun (y : Json) (j : Nat) => V a n stack y j
    let ok := fun (y : Json) (j : Nat) => (sub y j).isSome
    if typeOk s x = false then none else
    if enumOk s x = false then none else
    if constOk s x = false then none else
    if numOk s x = false then none else
    if strOk s x = false then none else
    -- $ref, $dynamicRef
    (match s.ref with | none => some ({} : Ann) | some r => (sub x r).map (({} : Ann).merge)) >>= fun ann =>
    (match s.dynamicRef, s.dynamicRefAnchor with
      | some r, _ => (sub x r).map ann.merge
      | none, some nm => match dynTarget a stack nm with
        | some t => (sub x t).map ann.merge
        | none => none
      | none, none => some ann) >>= fun ann =>
    -- logic
    allAnn (fun j => sub x j) s.allOf ann >>= fun ann =>
    (if s.anyOf = [] then some ann else
      let rs := s.anyOf.filterMap (fun j => sub x j)
      if rs = [] then none else some (rs.foldl Ann.merge ann)) >>= fun ann =>
    (if s.oneOf = [] then some ann else
      let rs := s.oneOf.filterMap (fun j => sub x j)
      if rs.length = 1 then some (rs.foldl Ann.merge ann) else none) >>= fun ann =>
    (match s.not with | some j => if ok x j then none else some ann | none => some ann) >>= fun ann =>
    (match s.if? with
      | none => some ann
      | some c => match sub x c with
        | some ca => (match s.then? with | some t => (sub x t).map (ann.merge ca).merge | none => some (ann.merge ca))
        | none => (match s.else? with | some e => (sub x e).map ann.merge | none => some ann)) >>= fun ann =>
    -- arrays
    (match x with
      | .arr xs =>
        let np := s.prefixItems.length
        if ¬ ((s.prefixItems.zip xs).all fun p => ok p.2 p.1) then none else
        let ann := { ann with endIndex := max ann.endIndex (min np xs.length) }
        if ¬ (s.items.all fun j => (xs.drop np).all (ok · j)) then none else
        let ann := if s.items.isSome then { ann with allItems := true } else ann
        let hits := match s.contains with
          | some c => (List.range xs.length).filter (fun k => ok (xs.getD k .null) c)
          | none => []
        let ann := { ann with idx := ann.idx ++ hits }
        if s.contains.isSome ∧ hits = [] ∧ (s.minContains.all (· > 0)) then none else
        if s.contains.isSome ∧ ¬ (s.minContains.all (· ≤ hits.length)) then none else
        if s.contains.isSome ∧ ¬ (s.maxContains.all (hits.length ≤ ·)) then none else
        if ¬ (s.minItems.all (· ≤ xs.length)) then none else
        if ¬ (s.maxItems.all (xs.length ≤ ·)) then none else
        if s.uniqueItems ∧ (List.range xs.length).any (fun p => (List.range p).any
            (fun q => jeq (xs.getD p .null) (xs.getD q .null))) then none else
        match s.unevaluatedItems with
        | some u =>
          if ann.allItems then some ann else
          if ((List.range xs.length).all fun k =>
              k < ann.endIndex || ann.idx.contains k || ok (xs.getD k .null) u)
          then some { ann with allItems := true } else none
        | none => some ann
      | _ => some ann) >>= fun ann =>
    -- objects
    (match x with
      | .obj kv =>
        let has := fun (p : String) => (kv.lookup p).isSome
        if ¬ (s.properties.all fun (p, j) => match kv.lookup p with | some v => ok v j | none => true) then none else
        if ¬ (kv.all fun (k, v) => s.patternProperties.all fun (re, j) => !re k || ok v j) then none else
        let ev := s.properties.filterMap (fun (p, _) => if has p then some p else none) ++
          kv.filterMap (fun (k, _) => if s.patternProperties.any (·.1 k) then some k else none)
        let rest := kv.filter (fun (k, _) => ¬ ev.contains k)
        if ¬ (s.additionalProperties.all fun j => rest.all fun (_, v) => ok v j) then none else
        let ev := if s.additionalProperties.isSome then ev ++ rest.map (·.1) else ev
        let ann := { ann with props := ann.props ++ ev }
        if ¬ (s.propertyNames.all fun j => kv.all fun (k, _) => ok (.str k) j) then none else
        if ¬ (s.minProperties.all (· ≤ kv.length)) then none else
        if ¬ (s.maxProperties.all (kv.length ≤ ·)) then none else
        if ¬ (s.required.all has) then none else
        if ¬ (s.dependentRequired.all fun (d, rs) => !has d || rs.all has) then none else
        allAnn (fun (d, j) => if has d then sub x j else some {}) s.dependentSchemas ann >>= fun ann =>
        match s.unevaluatedProperties with
        | some u =>
          if ann.allProps then some ann else
          if kv.all (fun (k, v) => ann.props.contains k || ok v u) then some { ann with allProps := true } else none
        | none => some ann
      | _ => some ann)

/-- Shorthand: does `x` validate against arena `a` (root 0) with ample fuel? -/
def valid (a : Arena) (x : Json) : Bool := (V a 20 [] x 0).isSome

-- § Struct instances

/-- `numPropertiesBounds` for a struct: fields as (name, isZero); min counts non-zero or
required fields, max counts all fields. -/
def propBounds (fields : List (String × Bool)) (req : List String) : Nat × Nat :=
  ((fields.filter fun (n, z) => !z || req.contains n).length, fields.length)

/-- Struct check: minProperties against max, maxProperties against min. -/
def structCountOk (fs : List (String × Bool)) (req : List String) (minP maxP : Option Nat) : Bool :=
  let (lo, hi) := propBounds fs req
  (minP.all (· ≤ hi)) && (maxP.all (lo ≤ ·))

/-- TestStructInstance fields: I=1, b=true, P=nil (u unexported, not a property). -/
def tsFields : List (String × Bool) := [("I", false), ("b", false), ("P", true)]

-- § Defaults

/-- `ApplyDefaults` on a map: for each non-required property with a default whose key is
missing, add it; existing keys and required properties are untouched. -/
def applyDefaults (a : Arena) (kv : List (String × Json)) : List (String × Json) :=
  let s := a.getD 0 default
  s.properties.foldl (fun acc (p, j) =>
    if s.required.contains p then acc
    else match (a.getD j default).default, acc.lookup p with
      | some d, none => acc ++ [(p, d)]
      | _, _ => acc) kv

/-- The TestApplyDefaults schema: A, B, C with defaults 1, 2, 3; C required. -/
def defArena : Arena :=
  [ { properties := [("A", 1), ("B", 2), ("C", 3)], required := ["C"] },
    { default := some (.num 1 1) }, { default := some (.num 2 1) }, { default := some (.num 3 1) } ]

/-- `validateDefaults`: every default must validate against its own schema; a dynamic ref
is unsupported. -/
def validateDefaults (a : Arena) : Except String Unit :=
  (List.range a.length).foldlM (fun _ i =>
    let s := a.getD i default
    if s.dynamicRefAnchor.isSome ∨ s.dynamicRef.isSome then .error "validateDefaults does not support dynamic refs"
    else match s.default with
      | none => .ok ()
      | some d => if (V a 20 [] d i).isSome then .ok () else .error "default does not validate") ()

-- § Test cases

/-- TestValidateErrors: `prefixItems: [{contains: {type: integer}}]` rejects `[["1"]]`. -/
theorem validate_errors : valid [{ prefixItems := [1] }, { contains := some 2 }, { type? := some "integer" }]
    (.arr [.arr [.str "1"]]) = false := by decide

/-- MinProperties 4 fails; 3 passes (P interpreted as present). -/
theorem ts_min : structCountOk tsFields [] (some 4) none = false ∧ structCountOk tsFields [] (some 3) none = true := by decide

/-- MaxProperties 1 fails; 2 passes (P interpreted as absent). -/
theorem ts_max : structCountOk tsFields [] none (some 1) = false ∧ structCountOk tsFields [] none (some 2) = true := by decide

/-- A required zero field counts toward the lower bound. -/
theorem ts_required_counts : (propBounds tsFields ["P"]).1 = 3 := by decide

/-- `{"B": 0}` becomes `{"B": 0, "A": 1}`: A filled, B untouched, C not added. -/
theorem test_apply_defaults : (applyDefaults defArena [("B", .num 0 1)]).map (·.1) = ["B", "A"] := by decide

/-- Present keys are never overwritten. -/
theorem defaults_keep_present : (applyDefaults defArena [("A", .num 7 1)]).map (·.1) = ["A", "B"] := by decide

/-- TestValidateDefaults: integer default 1 and string default "s" are fine; the object
default `{"a":1,"b":"two"}` is fine too. -/
theorem defaults_ok : (validateDefaults
    [ { properties := [("a", 1), ("b", 2)], default := some (.obj [("a", .num 1 1), ("b", .str "two")]) },
      { type? := some "integer", default := some (.num 1 1) }, { type? := some "string", default := some (.str "s") } ]).toBool = true := by
  decide

/-- …but `{"a":1,"b":2}` fails: b has type "integer", want "string". -/
theorem defaults_bad : (validateDefaults
    [ { properties := [("a", 1), ("b", 2)], default := some (.obj [("a", .num 1 1), ("b", .num 2 1)]) },
      { type? := some "integer", default := some (.num 3 1) }, { type? := some "string", default := some (.str "s") } ]).toBool = false := by
  decide

end SchemaInstanceValidationConformance
