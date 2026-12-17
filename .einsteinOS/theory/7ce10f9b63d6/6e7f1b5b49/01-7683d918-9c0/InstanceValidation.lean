/-!
# MODULE: instance_validation
SOURCES: internal/jsonschema/validate.go
Validation of a JSON instance against a resolved 2020-12 schema: the type/enum/const,
numeric, string, reference, logical, array and object keywords; dynamic-scope lookup for
`$dynamicRef`; default validation and application; and the struct-instance property bounds.

## Source semantics
* Only the 2020-12 dialect is validated; any other non-empty `$schema` is an error.
* `type` "number" subsumes "integer"; a nil `Enum` is absent but an empty one rejects all;
  `const` requires JSON equality.
* Numeric keywords apply only to numbers; minimum/maximum are inclusive, the exclusive
  variants strict. String lengths count Unicode code points.
* `$ref` validates against the resolved target. `allOf` needs all, `anyOf` at least one
  (an empty list rejects), `oneOf` exactly one, `not` none, `if` chooses `then` or `else`.
* Arrays: `prefixItems` check the first items (shorter arrays are fine), `items` the rest,
  `contains` needs ≥1 match unless `minContains` is 0, `min/maxContains` bound the matches,
  `min/maxItems` the length, `uniqueItems` forbids two JSON-equal items.
* Objects: present `properties` are validated (missing ones are fine), `additionalProperties`
  only sees the others, `required` must be present, `min/maxProperties` bound the count.
* `$dynamicRef` looks for the outermost schema on the dynamic stack whose base defines the
  dynamic anchor; none → "missing dynamic anchor".
* `ApplyDefaults` fills only non-required properties: missing map keys are added, zero struct
  fields set; present/non-zero values and required properties are untouched.
* Struct instances: the property count lies between (non-zero or required fields) and
  (all fields); minProperties is checked against the upper bound, maxProperties against the
  lower one, so optional zero fields count either way generously.

## Form template identifiers
JSON instance → JVal; Schema (validation fields) → VS; equalValue → jeq; jsonType → jsonType;
state.validate → validate (fuel-indexed); Resolved.Validate → validateTop;
state.stack/s.base.anchors → dynamic stack of anchor tables, findDynamic;
validateDefaults → validateDefaults; applyDefaults → applyDefaultsMap / applyDefaultsStruct;
numPropertiesBounds → propBounds.
-/

namespace InstanceValidation

/-- JSON instances; numbers are `n / d`, `d > 0`. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JVal)
  | obj (kvs : List (String × JVal))

/-- Key lookup. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

mutual
/-- JSON equality (numbers by value). -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n1 d1, .num n2 d2 => n1 * d2 == n2 * d1
  | .str a, .str b => a == b
  | .arr xs, .arr ys => jeqList xs ys
  | .obj kvs, .obj ys => kvs.length == ys.length && jeqObj kvs ys
  | _, _ => false
/-- Lists. -/
def jeqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqList xs ys
  | _, _ => false
/-- Objects. -/
def jeqObj : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, ys => (match lookupKey k ys with | some w => jeq v w | none => false) && jeqObj r ys
end

/-- JSON types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType`. -/
def jsonType : JVal → JType
  | .null => .null
  | .bool _ => .boolean
  | .num n d => if n % (d : Int) = 0 then .integer else .number
  | .str _ => .string
  | .arr _ => .array
  | .obj _ => .object

/-- The validation keywords of `Schema` (resolved: `ref` is the target). -/
structure VS where
  dollarSchema : String := ""
  ty : Option JType := none
  types : Option (List JType) := none
  enum : Option (List JVal) := none
  const : Option JVal := none
  minimum : Option (Int × Nat) := none
  maximum : Option (Int × Nat) := none
  exMin : Option (Int × Nat) := none
  exMax : Option (Int × Nat) := none
  minLength : Option Nat := none
  maxLength : Option Nat := none
  ref : Option VS := none
  allOf : List VS := []
  anyOf : Option (List VS) := none
  oneOf : Option (List VS) := none
  notS : Option VS := none
  ifS : Option VS := none
  thenS : Option VS := none
  elseS : Option VS := none
  prefixItems : List VS := []
  items : Option VS := none
  contains : Option VS := none
  minContains : Option Nat := none
  maxContains : Option Nat := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  uniqueItems : Bool := false
  properties : List (String × VS) := []
  required : List String := []
  additionalProperties : Option VS := none
  minProperties : Option Nat := none
  maxProperties : Option Nat := none

/-- Rational comparison `n/d` vs `m/e` (sign of n·e − m·d). -/
def cmpQ (n : Int) (d : Nat) (q : Int × Nat) : Int := n * q.2 - q.1 * d

/-- "type": with "number" subsuming "integer". -/
def typeOk (s : VS) (x : JVal) : Bool :=
  let g := jsonType x
  match s.ty with
  | some t => t == g || (g == .integer && t == .number)
  | none => match s.types with
    | some ts => ts.contains g || (g == .integer && ts.contains .number)
    | none => true

/-- Numeric keywords (vacuous for non-numbers). -/
def numOk (s : VS) : JVal → Bool
  | .num n d =>
    (s.minimum.all fun q => cmpQ n d q ≥ 0) && (s.maximum.all fun q => cmpQ n d q ≤ 0) &&
    (s.exMin.all fun q => cmpQ n d q > 0) && (s.exMax.all fun q => cmpQ n d q < 0)
  | _ => true

/-- String keywords (vacuous for non-strings); lengths in code points. -/
def strOk (s : VS) : JVal → Bool
  | .str t => (s.minLength.all fun m => t.length ≥ m) && (s.maxLength.all fun m => t.length ≤ m)
  | _ => true

/-- No two JSON-equal items. -/
def allDistinct : List JVal → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !jeq x y) && allDistinct xs

/-- `state.validate`, bounded by fuel (enough fuel = depth of the schema). -/
def validate : Nat → VS → JVal → Bool
  | 0, _, _ => false
  | f + 1, s, x =>
    let v := validate f
    typeOk s x &&
    (s.enum.all fun es => es.any fun e => jeq e x) &&
    (s.const.all fun c => jeq c x) &&
    numOk s x && strOk s x &&
    (s.ref.all fun r => v r x) &&
    (s.allOf.all fun t => v t x) &&
    (s.anyOf.all fun ts => ts.any fun t => v t x) &&
    (s.oneOf.all fun ts => (ts.filter fun t => v t x).length == 1) &&
    (s.notS.all fun t => !v t x) &&
    (s.ifS.all fun c => if v c x then s.thenS.all (v · x) else s.elseS.all (v · x)) &&
    (match x with
     | .arr xs =>
       let n := s.prefixItems.length
       ((s.prefixItems.zip xs).all fun p => v p.1 p.2) &&
       (s.items.all fun t => (xs.drop n).all (v t)) &&
       (s.contains.all fun c =>
          let k := (xs.filter (v c)).length
          !(k == 0 && s.minContains.all (· > 0)) &&
          (s.minContains.all fun m => k ≥ m) && (s.maxContains.all fun m => k ≤ m)) &&
       (s.minItems.all fun m => xs.length ≥ m) && (s.maxItems.all fun m => xs.length ≤ m) &&
       (!s.uniqueItems || allDistinct xs)
     | .obj kvs =>
       (s.properties.all fun p => (lookupKey p.1 kvs).all (v p.2)) &&
       (s.additionalProperties.all fun t =>
          (kvs.filter fun kv => !(s.properties.any (·.1 == kv.1))).all fun kv => v t kv.2) &&
       (s.required.all fun r => (lookupKey r kvs).isSome) &&
       (s.minProperties.all fun m => kvs.length ≥ m) && (s.maxProperties.all fun m => kvs.length ≤ m)
     | _ => true)

/-- The supported dialect. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `Resolved.Validate`. -/
def validateTop (f : Nat) (s : VS) (x : JVal) : Except String Bool :=
  if s.dollarSchema ≠ "" ∧ s.dollarSchema ≠ draft202012 then .error "cannot validate version"
  else .ok (validate f s x)

/-- `falseSchema`. -/
def falseSchema : VS := { notS := some {} }

-- § dialect and trivial schemas

/-- "cannot validate version %s, only %s". -/
theorem other_dialect_rejected (f : Nat) (s : VS) (x : JVal) (h1 : s.dollarSchema ≠ "")
    (h2 : s.dollarSchema ≠ draft202012) : validateTop f s x = .error "cannot validate version" := by
  simp [validateTop, h1, h2]

/-- The empty schema (`true`, `Enum: nil`) validates every instance. -/
theorem empty_validates (f : Nat) (x : JVal) : validate (f + 1) {} x = true := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- `falseSchema` "fails to validate any value". -/
theorem false_rejects (f : Nat) (x : JVal) : validate (f + 2) falseSchema x = false := by
  have := empty_validates f x
  cases x <;> simp_all [validate, falseSchema, typeOk, numOk, strOk]

/-- "Schema{Enum: []any{}} … vacuously rejects every instance". -/
theorem empty_enum_rejects (f : Nat) (x : JVal) : validate (f + 1) { enum := some [] } x = false := by
  simp [validate]

-- § type, enum, const

/-- ""number" subsumes integers". -/
theorem number_accepts_integer (f : Nat) : validate (f + 1) { ty := some .number } (.num 3 1) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "integer" rejects 2.5. -/
theorem integer_rejects_fraction (f : Nat) : validate (f + 1) { ty := some .integer } (.num 5 2) = false := by
  simp [validate, typeOk, jsonType]

/-- `Types` accepts any listed type. -/
theorem types_list (f : Nat) :
    validate (f + 1) { types := some [.null, .boolean] } (.bool true) = true ∧
    validate (f + 1) { types := some [.null, .boolean] } (.str "x") = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- Enum membership uses JSON equality (1.0 matches 1). -/
theorem enum_json_equality (f : Nat) : validate (f + 1) { enum := some [.num 1 1] } (.num 10 10) = true := by
  simp [validate, typeOk, jeq, numOk, strOk]

/-- "const: %v does not equal %v". -/
theorem const_mismatch (f : Nat) : validate (f + 1) { const := some (.str "a") } (.str "b") = false := by
  simp [validate, typeOk, jeq]

-- § numbers and strings

/-- "minimum: %s is less than %f" (inclusive). -/
theorem minimum_inclusive (f : Nat) :
    validate (f + 1) { minimum := some (5, 1) } (.num 5 1) = true ∧
    validate (f + 1) { minimum := some (5, 1) } (.num 4 1) = false := by
  simp [validate, typeOk, numOk, strOk, cmpQ]

/-- "exclusiveMinimum: %s is less than or equal to %f". -/
theorem exclusive_minimum_strict (f : Nat) :
    validate (f + 1) { exMin := some (5, 1) } (.num 5 1) = false := by
  simp [validate, typeOk, numOk, cmpQ]

/-- "maximum" (inclusive) and "exclusiveMaximum" (strict). -/
theorem maximum_bounds (f : Nat) :
    validate (f + 1) { maximum := some (5, 1) } (.num 5 1) = true ∧
    validate (f + 1) { exMax := some (5, 1) } (.num 5 1) = false := by
  simp [validate, typeOk, numOk, strOk, cmpQ]

/-- "these keywords don't apply to non-numbers". -/
theorem numeric_vacuous (f : Nat) (t : String) :
    validate (f + 1) { minimum := some (5, 1), exMax := some (0, 1) } (.str t) = true := by
  simp [validate, typeOk, numOk, strOk]

/-- "%q contains %d Unicode code points": `héllo` has length 5. -/
theorem code_points (f : Nat) :
    validate (f + 1) { maxLength := some 5, minLength := some 5 } (.str "héllo") = true := by
  simp [validate, typeOk, numOk, strOk]; decide

/-- String keywords ignore non-strings. -/
theorem string_vacuous (f : Nat) (n : Int) (d : Nat) :
    validate (f + 1) { minLength := some 100 } (.num n d) = true := by
  cases h : jsonType (.num n d) <;> simp [validate, typeOk, numOk, strOk]

-- § references and logic

/-- "$ref": the referenced schema decides. -/
theorem ref_delegates (f : Nat) (r : VS) (x : JVal) :
    validate (f + 1) { ref := some r } x = validate f r x := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "allOf": all must validate. -/
theorem allOf_all (f : Nat) (ts : List VS) (x : JVal) :
    validate (f + 1) { allOf := ts } x = ts.all (fun t => validate f t x) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "anyOf: did not validate against any": an empty anyOf rejects. -/
theorem anyOf_empty (f : Nat) (x : JVal) : validate (f + 1) { anyOf := some [] } x = false := by
  simp [validate, typeOk]

/-- "anyOf": the instance must validate against at least one subschema. -/
theorem anyOf_eq (f : Nat) (ts : List VS) (x : JVal) :
    validate (f + 1) { anyOf := some ts } x = ts.any (fun t => validate f t x) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "oneOf": exactly one subschema may validate. -/
theorem oneOf_eq (f : Nat) (ts : List VS) (x : JVal) :
    validate (f + 1) { oneOf := some ts } x = ((ts.filter fun t => validate f t x).length == 1) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "not": the negated subschema must fail. -/
theorem not_eq (f : Nat) (t : VS) (x : JVal) :
    validate (f + 1) { notS := some t } x = !validate f t x := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "if": `then` applies when `if` validates, else `else`. -/
theorem if_eq (f : Nat) (c a b : VS) (x : JVal) :
    validate (f + 1) { ifS := some c, thenS := some a, elseS := some b } x =
      (if validate f c x then validate f a x else validate f b x) := by
  cases x <;> simp [validate, typeOk, numOk, strOk]

/-- "anyOf": one success suffices. -/
theorem anyOf_one (f : Nat) (x : JVal) :
    validate (f + 2) { anyOf := some [falseSchema, {}] } x = true := by
  simp [anyOf_eq, empty_validates]

/-- "oneOf: validated against both": two successes reject. -/
theorem oneOf_both (f : Nat) (x : JVal) : validate (f + 2) { oneOf := some [{}, {}] } x = false := by
  simp [oneOf_eq, empty_validates]

/-- "oneOf": exactly one success accepts. -/
theorem oneOf_exactly_one (f : Nat) (x : JVal) :
    validate (f + 3) { oneOf := some [{}, falseSchema] } x = true := by
  simp [oneOf_eq, empty_validates, false_rejects]

/-- "not: validated against": a valid negand rejects. -/
theorem not_rejects (f : Nat) (x : JVal) : validate (f + 2) { notS := some {} } x = false := by
  simp [not_eq, empty_validates]

/-- "if" picks "then" when it holds. -/
theorem if_then (f : Nat) (x : JVal) :
    validate (f + 3) { ifS := some {}, thenS := some falseSchema, elseS := some {} } x = false := by
  simp [if_eq, empty_validates, false_rejects]

/-- "if" picks "else" when it fails. -/
theorem if_else (f : Nat) (x : JVal) :
    validate (f + 3) { ifS := some falseSchema, thenS := some {}, elseS := some falseSchema } x = false := by
  simp [if_eq, false_rejects]

-- § arrays

/-- "shorter is OK" for prefixItems. -/
theorem prefix_shorter (f : Nat) :
    validate (f + 2) { prefixItems := [{ ty := some .string }, { ty := some .string }] } (.arr [.str "a"]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "items" applies after the prefix. -/
theorem items_after_prefix (f : Nat) :
    validate (f + 2) { prefixItems := [{ ty := some .string }], items := some { ty := some .integer } }
      (.arr [.str "a", .num 1 1]) = true ∧
    validate (f + 2) { prefixItems := [{ ty := some .string }], items := some { ty := some .integer } }
      (.arr [.str "a", .str "b"]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "contains: %s does not have an item matching %s". -/
theorem contains_none (f : Nat) :
    validate (f + 2) { contains := some { ty := some .string } } (.arr [.num 1 1]) = false := by
  simp [validate, typeOk, jsonType]

/-- `minContains: 0` allows no matches. -/
theorem contains_min_zero (f : Nat) :
    validate (f + 2) { contains := some { ty := some .string }, minContains := some 0 } (.arr [.num 1 1]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "maxContains: contains validated %d items, greater than %d". -/
theorem max_contains (f : Nat) :
    validate (f + 2) { contains := some {}, maxContains := some 1 } (.arr [.null, .null]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "minItems"/"maxItems" bound the length. -/
theorem items_count (f : Nat) :
    validate (f + 1) { minItems := some 2 } (.arr [.null]) = false ∧
    validate (f + 1) { maxItems := some 0 } (.arr [.null]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- "uniqueItems: array items %d and %d are equal" — 1 and 1.0 collide. -/
theorem unique_items (f : Nat) :
    validate (f + 1) { uniqueItems := true } (.arr [.num 1 1, .num 10 10]) = false ∧
    validate (f + 1) { uniqueItems := true } (.arr [.num 1 1, .num 2 1]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk, allDistinct, jeq]

-- § objects

/-- "It's OK if the instance doesn't have the property." -/
theorem missing_property_ok (f : Nat) :
    validate (f + 2) { properties := [("a", falseSchema)] } (.obj [("b", .null)]) = true := by
  simp [validate, typeOk, jsonType, numOk, strOk, lookupKey]

/-- A present property is validated. -/
theorem present_property_checked (f : Nat) :
    validate (f + 2) { properties := [("b", { ty := some .number })] } (.obj [("b", .num 2 1)]) = true ∧
    validate (f + 2) { properties := [("b", { ty := some .number })] } (.obj [("b", .str "x")]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk, lookupKey]

/-- "additionalProperties: Apply to all properties not handled above". -/
theorem additional_only_others :
    validate 4 { properties := [("a", {})], additionalProperties := some falseSchema }
      (.obj [("a", .null)]) = true ∧
    validate 4 { properties := [("a", {})], additionalProperties := some falseSchema }
      (.obj [("a", .null), ("z", .null)]) = false := by
  decide

/-- "required: missing properties". -/
theorem required_missing (f : Nat) :
    validate (f + 1) { required := ["a"] } (.obj [("b", .null)]) = false := by
  simp [validate, typeOk, jsonType, lookupKey]

/-- "minProperties"/"maxProperties" bound the count. -/
theorem properties_count (f : Nat) :
    validate (f + 1) { minProperties := some 2 } (.obj [("a", .null)]) = false ∧
    validate (f + 1) { maxProperties := some 0 } (.obj [("a", .null)]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk]

/-- TestValidateDefaults: default `{"a":1,"b":"two"}` fits its schema, `{"a":1,"b":2}` does not
("has type "integer", want "string""). -/
theorem test_defaults (f : Nat) :
    let s : VS := { properties := [("a", { ty := some .integer }), ("b", { ty := some .string })] }
    validate (f + 2) s (.obj [("a", .num 1 1), ("b", .str "two")]) = true ∧
    validate (f + 2) s (.obj [("a", .num 1 1), ("b", .num 2 1)]) = false := by
  simp [validate, typeOk, jsonType, numOk, strOk, lookupKey]

-- § dynamic scope

/-- Look up a dynamic anchor in the stack, outermost (first pushed) first. -/
def findDynamic (stack : List (List (String × Nat × Bool))) (a : String) : Except String Nat :=
  match stack.findSome? (fun tbl => match tbl.find? (fun e => e.1 == a && e.2.2) with
    | some e => some e.2.1
    | none => none) with
  | some t => .ok t
  | none => .error "missing dynamic anchor"

/-- "Look for the base of the outermost schema on the stack": the earliest entry wins. -/
theorem dynamic_outermost :
    findDynamic [[("node", 1, true)], [("node", 2, true)]] "node" = .ok 1 := by rfl

/-- A lexical (`$anchor`) entry with the same name is skipped ("ok && info.dynamic"). -/
theorem dynamic_skips_lexical :
    findDynamic [[("node", 1, false)], [("node", 2, true)]] "node" = .ok 2 := by rfl

/-- "missing dynamic anchor %q". -/
theorem dynamic_missing (a : String) : findDynamic [] a = .error "missing dynamic anchor" := rfl

-- § defaults

/-- "validateDefaults does not support dynamic refs"; otherwise each default must validate. -/
def validateDefaults (hasDynamicRef : Bool) (defaultsValid : List Bool) : Except String Unit :=
  if hasDynamicRef then .error "validateDefaults does not support dynamic refs"
  else if defaultsValid.all id then .ok () else .error "invalid default"

/-- Dynamic refs are refused. -/
theorem defaults_dynamic (l : List Bool) :
    validateDefaults true l = .error "validateDefaults does not support dynamic refs" := rfl

/-- One bad default fails the whole check. -/
theorem defaults_one_bad (l : List Bool) (h : false ∈ l) :
    validateDefaults false l = .error "invalid default" := by
  simp only [validateDefaults]
  have : l.all id = false := by
    rw [Bool.eq_false_iff]; intro hc; rw [List.all_eq_true] at hc
    exact Bool.false_ne_true (hc false h)
  simp [this]

/-- `applyDefaults` on a map: (property, default?, required?). -/
def applyDefaultsMap (props : List (String × Option JVal × Bool)) (m : List (String × JVal)) :
    List (String × JVal) :=
  props.foldl (fun acc p =>
    match p with
    | (k, some d, false) => if (lookupKey k acc).isSome then acc else acc ++ [(k, d)]
    | _ => acc) m

/-- TestApplyDefaults (map): A filled, B untouched, required C not added. -/
theorem apply_defaults_map :
    applyDefaultsMap [("A", some (.num 1 1), false), ("B", some (.num 2 1), false), ("C", some (.num 3 1), true)]
      [("B", .num 0 1)] = [("B", .num 0 1), ("A", .num 1 1)] := by rfl

/-- `applyDefaults` on a struct: (default?, required?, current value, isZero). -/
def applyDefaultsStruct (fields : List (Option Int × Bool × Int)) : List Int :=
  fields.map fun (d, req, v) => match d with
    | some dv => if !req && v == 0 then dv else v
    | none => v

/-- TestApplyDefaults (struct): `S{B:1}` becomes `S{A:1, B:1, C:0}`. -/
theorem apply_defaults_struct :
    applyDefaultsStruct [(some 1, false, 0), (some 2, false, 1), (some 3, true, 0)] = [1, 1, 0] := by rfl

/-- Required fields are never defaulted. -/
theorem apply_defaults_required (d : Int) (v : Int) :
    applyDefaultsStruct [(some d, true, v)] = [v] := by simp [applyDefaultsStruct]

-- § struct instances

/-- `numPropertiesBounds` for a struct: (name, isZero) fields. -/
def propBounds (fields : List (String × Bool)) (required : List String) : Nat × Nat :=
  ((fields.filter fun p => !p.2 || required.contains p.1).length, fields.length)

/-- The lower bound never exceeds the upper bound. -/
theorem propBounds_le (fields : List (String × Bool)) (req : List String) :
    (propBounds fields req).1 ≤ (propBounds fields req).2 := List.length_filter_le _ _

/-- A map-like instance with no zero fields has equal bounds. -/
theorem propBounds_nonzero (fields : List (String × Bool)) (req : List String)
    (h : ∀ p ∈ fields, p.2 = false) : (propBounds fields req).1 = (propBounds fields req).2 := by
  simp only [propBounds]
  rw [List.filter_eq_self.mpr]
  intro p hp; simp [h p hp]

/-- TestStructInstance {I:1, b:true, P:nil}: minProperties uses the max (3 ok, 4 fails),
maxProperties the min (2 ok, 1 fails). -/
theorem struct_bounds :
    propBounds [("I", false), ("b", false), ("P", true)] [] = (2, 3) ∧
    propBounds [("I", false), ("b", false), ("P", true)] ["I", "P"] = (3, 3) := by decide

end InstanceValidation
