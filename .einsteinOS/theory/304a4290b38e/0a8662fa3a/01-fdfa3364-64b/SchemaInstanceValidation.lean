/-!
# MODULE: schema_instance_validation
SOURCES: internal/jsonschema/validate.go
Validates a JSON instance against a resolved JSON Schema (draft 2020-12): type, enum,
const, numeric and string bounds, references (static and dynamic), the logic keywords,
array and object keywords including `unevaluatedItems` / `unevaluatedProperties` (driven by
annotations), plus validation and application of `default` values.

## Source semantics
* Only schemas whose `$schema` is empty or the 2020-12 URI can be validated.
* `type`: the instance's JSON type must match; "integer" also satisfies "number".
* `enum`: nil means absent (accept); otherwise the instance must equal some element, so an
  empty enum rejects everything. `const`: must equal the value (a null const included).
* Numeric keywords (multipleOf, minimum, maximum, exclusive bounds) apply only to numbers; string keywords only to strings, counting code
  points.
* `$ref` validates against the referenced schema; a dynamic `$dynamicRef` validates against
  the target of the matching dynamic anchor in the *outermost* scope on the stack.
* `allOf` needs every subschema, `anyOf` at least one (all are tried, for annotations),
  `oneOf` exactly one, `not` none; `if` selects `then`/`else`.
* Arrays: prefixItems per position (shorter arrays are fine), items for the rest, contains
  with minContains (0 allows no match)/maxContains, min/maxItems, uniqueItems, and
  unevaluatedItems for items no keyword evaluated.
* Objects: properties, patternProperties (compiled regexps), additionalProperties for the rest, propertyNames, min/maxProperties,
  required, dependentRequired, dependentSchemas, and unevaluatedProperties for properties
  not evaluated here or by in-place subschemas.
* Struct instances: zero optional fields may count as absent; minProperties is checked
  against the upper bound and maxProperties against the lower bound.
* `ApplyDefaults` fills missing, non-required map properties from their subschema's default.

## Form template identifiers
Schema (resolved) → `Node` in an `Arena`; Resolved.Validate → `validateRoot`;
state.validate → `V` (fuel-bounded, `stack` = dynamic scopes); annotations → `Ann`;
equalValue → `jeq`; jsonType → `jtype`; keyword guards → `typeOk`, `enumOk`, `constOk`,
`numOk`, `strOk`; resolveDynamicRef → `dynTarget`; numPropertiesBounds → `propBounds`;
ApplyDefaults → `applyDefaults`; validateDefaults → `validateDefaults`.
-/

namespace SchemaInstanceValidation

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

/-- The 2020-12 meta-schema URI. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `Resolved.Validate`: version check, then validate from the root (index 0). -/
def validateRoot (a : Arena) (fuel : Nat) (x : Json) : Except String Unit :=
  let m := (a.getD 0 default).metaSchema
  if m ≠ "" ∧ m ≠ draft202012 then .error "cannot validate version"
  else if (V a fuel [] x 0).isSome then .ok () else .error "validation failed"

/-- Shorthand: does `x` validate against arena `a` (root 0) with ample fuel? -/
def valid (a : Arena) (x : Json) : Bool := (V a 20 [] x 0).isSome

-- § Version

/-- "cannot validate version …, only 2020-12". -/
theorem other_version (a : Arena) (f : Nat) (x : Json) (h : (a.getD 0 default).metaSchema = "http://json-schema.org/draft-07/schema") :
    validateRoot a f x = .error "cannot validate version" := by
  simp only [validateRoot, h]; rfl

-- § type

/-- "number" subsumes integers. -/
theorem integer_is_number (s : Node) (n : Int) (d : Nat) (hs : s.type? = some "number") :
    typeOk s (.num n d) = true := by
  simp only [typeOk, hs]; unfold jtype; split <;> simp_all

/-- A mismatched type fails the whole validation. -/
theorem type_mismatch (a : Arena) (n : Nat) (st : List Nat) (x : Json) (i : Nat)
    (h : typeOk (a.getD i default) x = false) : V a (n + 1) st x i = none := by
  simp only [V, h, ↓reduceIte]

/-- An integral float has type "integer" (TestJSONType `1e2`). -/
theorem float_integer : jtype (.num 100 1) = "integer" ∧ jtype (.num 1 10) = "number" := by decide

/-- One of several types (`types`), with "integer" satisfying "number". -/
theorem types_number (s : Node) (hs : s.type? = none) (hts : s.types = some ["null", "number"]) :
    typeOk s (.num 3 1) = true ∧ typeOk s .null = true ∧ typeOk s (.str "x") = false := by
  simp [typeOk, hs, hts, jtype]

-- § enum and const

/-- `Schema{Enum: nil}` validates every instance. -/
theorem enum_nil (s : Node) (h : s.enum = none) (x : Json) : enumOk s x = true := by simp [enumOk, h]

/-- `Schema{Enum: []any{}}` vacuously rejects every instance. -/
theorem enum_empty (s : Node) (h : s.enum = some []) (x : Json) : enumOk s x = false := by simp [enumOk, h]

/-- An instance equal to some enum element is accepted (mathematical number equality). -/
theorem enum_member : enumOk { enum := some [.num 1 1, .str "a"] } (.num 10 10) = true := by decide

/-- A failing enum fails validation. -/
theorem enum_fails (a : Arena) (n : Nat) (st : List Nat) (x : Json) (i : Nat)
    (ht : typeOk (a.getD i default) x = true) (h : enumOk (a.getD i default) x = false) :
    V a (n + 1) st x i = none := by simp only [V, ht, h, Bool.true_eq_false, ↓reduceIte]

/-- `const` requires equality; a null const accepts only null. -/
theorem const_null : constOk { const := some .null } .null = true ∧
    constOk { const := some .null } (.num 0 1) = false := by decide

/-- A failing const fails validation. -/
theorem const_fails (a : Arena) (n : Nat) (st : List Nat) (x : Json) (i : Nat)
    (ht : typeOk (a.getD i default) x = true) (he : enumOk (a.getD i default) x = true)
    (h : constOk (a.getD i default) x = false) : V a (n + 1) st x i = none := by simp only [V, ht, he, h, Bool.true_eq_false, ↓reduceIte]

-- § numbers and strings

/-- "these keywords don't apply to non-numbers". -/
theorem num_non_number (s : Node) (t : String) : numOk s (.str t) = true := rfl

/-- minimum is inclusive, exclusiveMinimum is strict. -/
theorem num_bounds : numOk { minimum := some (2, 1) } (.num 2 1) = true ∧
    numOk { exclusiveMinimum := some (2, 1) } (.num 2 1) = false ∧
    numOk { maximum := some (5, 2) } (.num 3 1) = false ∧
    numOk { exclusiveMaximum := some (5, 2) } (.num 2 1) = true := by decide

/-- A failing numeric bound fails validation. -/
theorem num_fails (a : Arena) (n : Nat) (st : List Nat) (x : Json) (i : Nat)
    (ht : typeOk (a.getD i default) x = true) (he : enumOk (a.getD i default) x = true)
    (hc : constOk (a.getD i default) x = true) (h : numOk (a.getD i default) x = false) :
    V a (n + 1) st x i = none := by simp only [V, ht, he, hc, h, Bool.true_eq_false, ↓reduceIte]

/-- String keywords don't apply to non-strings. -/
theorem str_non_string (s : Node) (n : Int) (d : Nat) : strOk s (.num n d) = true := rfl

/-- Lengths count Unicode code points, not bytes: "é" has length 1. -/
theorem str_code_points : strOk { maxLength := some 1 } (.str "é") = true := by decide

/-- minLength / maxLength. -/
theorem str_bounds : strOk { minLength := some 2 } (.str "a") = false ∧
    strOk { maxLength := some 2 } (.str "abc") = false ∧ strOk { minLength := some 1, maxLength := some 3 } (.str "ab") = true := by
  decide

/-- A failing string bound fails validation. -/
theorem str_fails (a : Arena) (n : Nat) (st : List Nat) (x : Json) (i : Nat)
    (ht : typeOk (a.getD i default) x = true) (he : enumOk (a.getD i default) x = true)
    (hc : constOk (a.getD i default) x = true) (hn : numOk (a.getD i default) x = true)
    (h : strOk (a.getD i default) x = false) : V a (n + 1) st x i = none := by simp only [V, ht, he, hc, hn, h, Bool.true_eq_false, ↓reduceIte]

-- § Logic keywords

/-- The empty schema validates everything (here: a few instances). -/
theorem empty_schema : valid [{}] .null ∧ valid [{}] (.arr [.num 1 1]) ∧ valid [{}] (.obj [("a", .str "")]) := by
  decide

/-- The false schema `{not: {}}` validates nothing. -/
theorem false_schema : valid [{ not := some 1 }, {}] .null = false ∧ valid [{ not := some 1 }, {}] (.num 1 1) = false := by
  decide

/-- `allOf` needs every subschema. -/
theorem allOf_all : valid [{ allOf := [1, 2] }, { type? := some "number" }, { minimum := some (3, 1) }] (.num 5 1) ∧
    valid [{ allOf := [1, 2] }, { type? := some "number" }, { minimum := some (3, 1) }] (.num 1 1) = false := by decide

/-- `anyOf` needs at least one subschema. -/
theorem anyOf_some : valid [{ anyOf := [1, 2] }, { type? := some "string" }, { type? := some "null" }] .null ∧
    valid [{ anyOf := [1, 2] }, { type? := some "string" }, { type? := some "null" }] (.num 1 1) = false := by decide

/-- `oneOf` needs exactly one: matching both fails. -/
theorem oneOf_exactly : valid [{ oneOf := [1, 2] }, { type? := some "number" }, { minimum := some (3, 1) }] (.num 1 1) ∧
    valid [{ oneOf := [1, 2] }, { type? := some "number" }, { minimum := some (3, 1) }] (.num 5 1) = false := by decide

/-- `not` inverts. -/
theorem not_inverts : valid [{ not := some 1 }, { type? := some "string" }] (.num 1 1) ∧
    valid [{ not := some 1 }, { type? := some "string" }] (.str "x") = false := by decide

/-- `if` / `then` / `else`. -/
def ifArena : Arena := [{ if? := some 1, then? := some 2, else? := some 3 },
  { type? := some "string" }, { minLength := some 2 }, { type? := some "number" }]

/-- The `then` branch applies when `if` holds, `else` otherwise. -/
theorem if_then_else : valid ifArena (.str "ab") ∧ valid ifArena (.str "a") = false ∧
    valid ifArena (.num 1 1) ∧ valid ifArena .null = false := by decide

-- § References

/-- `$ref` validates against the referenced schema. -/
theorem ref_follows : valid [{ ref := some 1 }, { type? := some "string" }] (.str "x") ∧
    valid [{ ref := some 1 }, { type? := some "string" }] .null = false := by decide

/-- A lexical `$dynamicRef` behaves as `$ref`. -/
theorem dynref_lexical : valid [{ dynamicRef := some 1 }, { type? := some "string" }] .null = false := by decide

/-- The dynamic anchor of the *outermost* scope wins: root (base 0) declares anchor "T" ↦ 2
(string); the referenced list schema 1 has its own base whose "T" ↦ 3 (number); items of
1 use `$dynamicRef: #T`, which resolves to the root's string schema. -/
def dynArena : Arena :=
  [ { ref := some 1, base := 0, anchors := [("T", 2, true)] },
    { base := 1, anchors := [("T", 3, true)], items := some 4 },
    { type? := some "string" },
    { type? := some "number" },
    { base := 1, dynamicRefAnchor := some "T" } ]

/-- With the root in scope, items must be strings, not numbers. -/
theorem dynref_outermost : valid dynArena (.arr [.str "a"]) ∧ valid dynArena (.arr [.num 1 1]) = false := by decide

/-- Starting at schema 1 alone, its own anchor applies (numbers). -/
theorem dynref_inner : (V dynArena 20 [] (.arr [.num 1 1]) 1).isSome := by decide

/-- "missing dynamic anchor": no scope declares it. -/
theorem dynref_missing : valid [{ dynamicRefAnchor := some "Z" }] .null = false := by decide

/-- Reference cycles validate finitely (fuel runs out only on truly infinite descents);
here `{$ref: "#", items: …}` patterns are bounded by the instance. -/
theorem ref_cycle_finite : valid [{ items := some 0, type? := some "array" }] (.arr [.arr [], .arr [.arr []]]) := by decide

-- § Arrays

/-- prefixItems check by position; "shorter is OK". -/
theorem prefix_items : valid [{ prefixItems := [1, 2] }, { type? := some "string" }, { type? := some "number" }] (.arr [.str "a"]) ∧
    valid [{ prefixItems := [1, 2] }, { type? := some "string" }, { type? := some "number" }] (.arr [.num 1 1]) = false := by decide

/-- items applies after the prefix. -/
theorem items_after_prefix : valid [{ prefixItems := [1], items := some 2 }, { type? := some "string" }, { type? := some "number" }]
    (.arr [.str "a", .num 1 1, .num 2 1]) ∧
    valid [{ prefixItems := [1], items := some 2 }, { type? := some "string" }, { type? := some "number" }]
    (.arr [.str "a", .str "b"]) = false := by decide

/-- contains needs a match unless minContains is 0. -/
theorem contains_min : valid [{ contains := some 1 }, { type? := some "number" }] (.arr [.str "a"]) = false ∧
    valid [{ contains := some 1, minContains := some 0 }, { type? := some "number" }] (.arr [.str "a"]) ∧
    valid [{ contains := some 1, maxContains := some 1 }, { type? := some "number" }] (.arr [.num 1 1, .num 2 1]) = false := by decide

/-- minItems / maxItems. -/
theorem items_count : valid [{ minItems := some 2 }] (.arr [.null]) = false ∧ valid [{ maxItems := some 1 }] (.arr [.null]) := by
  decide

/-- uniqueItems compares mathematically: `[1, 1.0]` is not unique. -/
theorem unique_items : valid [{ uniqueItems := true }] (.arr [.num 1 1, .num 10 10]) = false ∧
    valid [{ uniqueItems := true }] (.arr [.num 1 1, .num 2 1]) := by decide

/-- unevaluatedItems sees items evaluated by an in-place `allOf` prefixItems. -/
theorem unevaluated_items : valid [{ allOf := [1], unevaluatedItems := some 2 }, { prefixItems := [3] }, { not := some 3 }, {}]
    (.arr [.str "a"]) ∧
    valid [{ allOf := [1], unevaluatedItems := some 2 }, { prefixItems := [3] }, { not := some 3 }, {}]
    (.arr [.str "a", .str "b"]) = false := by decide

-- § Objects

/-- properties validate present keys; absent ones are fine. -/
theorem props_present : valid [{ properties := [("a", 1)] }, { type? := some "number" }] (.obj [("a", .str "x")]) = false ∧
    valid [{ properties := [("a", 1)] }, { type? := some "number" }] (.obj [("b", .str "x")]) := by decide

/-- multipleOf: the quotient must have no fractional part (7.5 is a multiple of 2.5, 7 is not). -/
theorem multiple_of : numOk { multipleOf := some (5, 2) } (.num 15 2) = true ∧
    numOk { multipleOf := some (5, 2) } (.num 7 1) = false := by decide

/-- patternProperties validates every key its compiled regexp matches. -/
theorem pattern_props : valid [{ patternProperties := [(fun k => k.length == 1, 1)] }, { type? := some "number" }]
      (.obj [("a", .str "x")]) = false ∧
    valid [{ patternProperties := [(fun k => k.length == 1, 1)] }, { type? := some "number" }]
      (.obj [("ab", .str "x")]) := by decide

/-- Keys matched by patternProperties are not "additional". -/
theorem pattern_not_additional :
    valid [{ patternProperties := [(fun k => k.length == 1, 1)], additionalProperties := some 2 }, {}, { not := some 1 }]
      (.obj [("a", .null)]) ∧
    valid [{ patternProperties := [(fun k => k.length == 1, 1)], additionalProperties := some 2 }, {}, { not := some 1 }]
      (.obj [("ab", .null)]) = false := by decide

/-- additionalProperties applies to the rest. -/
theorem additional_props : valid [{ properties := [("a", 1)], additionalProperties := some 2 }, {}, { not := some 1 }]
    (.obj [("a", .null)]) ∧
    valid [{ properties := [("a", 1)], additionalProperties := some 2 }, {}, { not := some 1 }]
    (.obj [("a", .null), ("b", .null)]) = false := by decide

/-- propertyNames validates keys as strings. -/
theorem property_names : valid [{ propertyNames := some 1 }, { minLength := some 2 }] (.obj [("b", .null)]) = false := by decide

/-- required / dependentRequired. -/
theorem required_keys : valid [{ required := ["a"] }] (.obj []) = false ∧
    valid [{ dependentRequired := [("a", ["b"])] }] (.obj [("a", .null)]) = false ∧
    valid [{ dependentRequired := [("a", ["b"])] }] (.obj [("c", .null)]) := by decide

/-- min/maxProperties on maps (both bounds are the map size). -/
theorem prop_counts : valid [{ minProperties := some 2 }] (.obj [("a", .null)]) = false ∧
    valid [{ maxProperties := some 1 }] (.obj [("a", .null)]) := by decide

/-- dependentSchemas applies when the property is present. -/
theorem dependent_schemas : valid [{ dependentSchemas := [("a", 1)] }, { not := some 2 }, {}] (.obj [("a", .null)]) = false ∧
    valid [{ dependentSchemas := [("a", 1)] }, { not := some 2 }, {}] (.obj [("b", .null)]) := by decide

/-- unevaluatedProperties sees properties evaluated by in-place `allOf`, but not
additionalProperties ignoring them. -/
theorem unevaluated_props :
    valid [{ allOf := [1], unevaluatedProperties := some 2 }, { properties := [("a", 3)] }, { not := some 3 }, {}]
      (.obj [("a", .null)]) ∧
    valid [{ allOf := [1], unevaluatedProperties := some 2 }, { properties := [("a", 3)] }, { not := some 3 }, {}]
      (.obj [("a", .null), ("b", .null)]) = false := by decide

-- § Struct instances

/-- `numPropertiesBounds` for a struct: fields as (name, isZero); min counts non-zero or
required fields, max counts all fields. -/
def propBounds (fields : List (String × Bool)) (req : List String) : Nat × Nat :=
  ((fields.filter fun (n, z) => !z || req.contains n).length, fields.length)

/-- min ≤ max. -/
theorem propBounds_le (fs : List (String × Bool)) (req : List String) :
    (propBounds fs req).1 ≤ (propBounds fs req).2 := by simp [propBounds, List.length_filter_le]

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
is unsupported. Returns the indices of offending schemas. -/
def validateDefaults (a : Arena) : Except String Unit :=
  (List.range a.length).foldlM (fun _ i =>
    let s := a.getD i default
    if s.dynamicRefAnchor.isSome ∨ s.dynamicRef.isSome then .error "validateDefaults does not support dynamic refs"
    else match s.default with
      | none => .ok ()
      | some d => if (V a 20 [] d i).isSome then .ok () else .error "default does not validate") ()

/-- Dynamic refs are rejected by `validateDefaults`. -/
theorem defaults_dynamic : (validateDefaults [{ dynamicRefAnchor := some "x" }]).toBool = false := by decide

end SchemaInstanceValidation
