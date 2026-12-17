/-!
# MODULE: validation_test_cases
SOURCES: internal/jsonschema/validate_test.go
The acceptance cases of `TestValidate` (the official-suite harness), `TestValidateErrors`,
`TestValidateDefaults`, `TestApplyDefaults` and `TestStructInstance`, plus the `loadRemote`
loader used by the suite.

## Source semantics
* `TestValidate` globs the draft2020-12 test files (none → fatal "no files"); for every test a
  run passes exactly when "validation succeeded" equals the test's `Valid` flag.
* `TestValidateErrors`: validating `[["1"]]` against `prefixItems: [{contains: integer}]`
  fails and the error mentions the path `prefixItems/0`.
* `TestValidateDefaults`: defaults consistent with their schemas resolve; a root default
  `{"a":1,"b":2}` against `b: string` fails with `has type "integer", want "string"`.
* `TestApplyDefaults`: on `map{"B":0}` A is filled with 1, B untouched, required C not added;
  on `S{B:1}` A becomes 1, B stays 1, required C stays 0.
* `TestStructInstance`: for `{I:1, b:true, P:nil}` (P zero, u unexported) the 17 schema rows
  give the listed verdicts: optional zero fields count as present for minProperties and as
  absent for maxProperties, JSON names (not Go names) are used, and P is treated as present
  only when required.
* `loadRemote` maps `localhost:1234` to `testdata/remotes/<path>`, the 2020-12 meta-schema
  prefix to `meta-schemas/draft2020-12/<rest>.json`, anything else to an error.

## Form template identifiers
instance → JVal; Schema → VS; Validate → validate; test harness → runPasses / globFiles;
error path → prefixFailPath; struct instance → SField list with StructS keywords → validateStruct;
ApplyDefaults → applyDefaultsMap / applyDefaultsStruct; loadRemote → loadRemote.
-/

namespace ValidationTestCases

/-- JSON instances. -/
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

/-- Validation keywords used by these tests. -/
structure VS where
  ty : Option JType := none
  contains : Option VS := none
  prefixItems : List VS := []
  properties : List (String × VS) := []
  required : List String := []

/-- Type check with "number" subsuming "integer". -/
def typeOk (s : VS) (x : JVal) : Bool :=
  match s.ty with
  | some t => t == jsonType x || (jsonType x == .integer && t == .number)
  | none => true

/-- `validate` restricted to the keywords above (fuel-indexed). -/
def validate : Nat → VS → JVal → Bool
  | 0, _, _ => false
  | f + 1, s, x =>
    typeOk s x &&
    (match x with
     | .arr xs =>
       ((s.prefixItems.zip xs).all fun p => validate f p.1 p.2) &&
       (s.contains.all fun c => (xs.filter (validate f c)).length > 0)
     | .obj kvs =>
       (s.properties.all fun p => (lookupKey p.1 kvs).all (validate f p.2)) &&
       (s.required.all fun r => (lookupKey r kvs).isSome)
     | _ => true)

-- § TestValidate harness

/-- `filepath.Glob(...)` result handling: "no files" is fatal. -/
def globFiles (files : List String) : Except String (List String) :=
  if files.isEmpty then .error "no files" else .ok files

/-- "no files" when the suite is missing. -/
theorem glob_empty : globFiles [] = .error "no files" := rfl

/-- One suite test passes iff (err == nil) agrees with `Valid`. -/
def runPasses (validated valid : Bool) : Bool := validated == valid

/-- "wanted success, but failed": a failing valid case fails the run. -/
theorem harness_wanted_success : runPasses false true = false := rfl
/-- "succeeded but wanted failure". -/
theorem harness_wanted_failure : runPasses true false = false := rfl
/-- Agreement passes. -/
theorem harness_agree (b : Bool) : runPasses b b = true := by cases b <;> rfl

-- § TestValidateErrors

/-- Index of the first failing prefixItems subschema, as an error path. -/
def prefixFailPath (f : Nat) (s : VS) : List JVal → Option String
  | xs => match ((s.prefixItems.zip xs).zipIdx.find? fun (p, _) => !validate f p.1 p.2) with
    | some (_, i) => some ("prefixItems/" ++ toString i)
    | none => none

/-- `PrefixItems: [{Contains: {Type: integer}}]` against `[["1"]]` fails … -/
theorem validate_errors_fails :
    validate 4 { prefixItems := [{ contains := some { ty := some .integer } }] } (.arr [.arr [.str "1"]]) = false := by
  decide

/-- … and the error mentions "prefixItems/0". -/
theorem validate_errors_path :
    prefixFailPath 3 { prefixItems := [{ contains := some { ty := some .integer } }] } [.arr [.str "1"]] =
    some "prefixItems/0" := by rfl

-- § TestValidateDefaults

/-- First schema: property defaults 1 (integer) and "s" (string) are valid … -/
theorem defaults_props_ok :
    validate 2 { ty := some .integer } (.num 1 1) = true ∧ validate 2 { ty := some .string } (.str "s") = true := by
  decide

/-- … and so is the root default `{"a":1,"b":"two"}`. -/
theorem defaults_root_ok :
    validate 3 { properties := [("a", { ty := some .integer }), ("b", { ty := some .string })] }
      (.obj [("a", .num 1 1), ("b", .str "two")]) = true := by decide

/-- Second schema: root default `{"a":1,"b":2}` fails (b has type "integer", want "string"). -/
theorem defaults_root_bad :
    validate 3 { properties := [("a", { ty := some .integer }), ("b", { ty := some .string })] }
      (.obj [("a", .num 1 1), ("b", .num 2 1)]) = false ∧
    jsonType (.num 2 1) = .integer := by decide

-- § TestApplyDefaults

/-- applyDefaults on a map: (property, default?, required?). -/
def applyDefaultsMap (props : List (String × Option JVal × Bool)) (m : List (String × JVal)) :
    List (String × JVal) :=
  props.foldl (fun acc p =>
    match p with
    | (k, some d, false) => if (lookupKey k acc).isSome then acc else acc ++ [(k, d)]
    | _ => acc) m

/-- applyDefaults on a struct: (default?, required?, current value). -/
def applyDefaultsStruct (fields : List (Option Int × Bool × Int)) : List Int :=
  fields.map fun (d, req, v) => match d with
    | some dv => if !req && v == 0 then dv else v
    | none => v

/-- The schema's defaults are untyped, so ValidateDefaults succeeds. -/
theorem apply_defaults_resolve : validate 2 {} (.num 1 1) && validate 2 {} (.num 2 1) && validate 2 {} (.num 3 1) = true := by
  decide

/-- Map row: A filled from default, B untouched, C (required) not added. -/
theorem apply_defaults_map :
    applyDefaultsMap [("A", some (.num 1 1), false), ("B", some (.num 2 1), false), ("C", some (.num 3 1), true)]
      [("B", .num 0 1)] = [("B", .num 0 1), ("A", .num 1 1)] := by rfl

/-- Struct row: `S{B: 1}` → `S{A: 1, B: 1, C: 0}`. -/
theorem apply_defaults_struct :
    applyDefaultsStruct [(some 1, false, 0), (some 2, false, 1), (some 3, true, 0)] = [1, 1, 0] := by rfl

-- § TestStructInstance

/-- A struct field: JSON name, value, is-zero. -/
abbrev SField := String × JVal × Bool

/-- The instance `{I: 1, B: true (json "b"), P: nil}`; `u` is unexported and absent. -/
def inst : List SField := [("I", .num 1 1, false), ("b", .bool true, false), ("P", .null, true)]

/-- Keywords used by the struct rows (`false` schemas are flags). -/
structure StructS where
  minProperties : Option Nat := none
  maxProperties : Option Nat := none
  required : List String := []
  propertyNamesMinLength : Option Nat := none
  properties : List (String × JType) := []
  additionalFalse : Bool := false
  dependentRequired : List (String × List String) := []
  dependentSchemasFalse : List String := []
  unevaluatedFalse : Bool := false

/-- Field lookup. -/
def findField (p : String) : List SField → Option (JVal × Bool)
  | [] => none
  | (n, v, z) :: r => if p = n then some (v, z) else findField p r

/-- Validation of a struct instance under the "zero optional field = missing" rule. -/
def validateStruct (k : StructS) (fs : List SField) : Bool :=
  let has := fun p => (findField p fs).isSome
  let isReq := fun p => k.required.contains p
  let evaluated := fun p => k.properties.any fun q => q.1 == p &&
    (match findField p fs with
     | some (_, z) => !(z && !isReq p)
     | none => false)
  let propsOk := k.properties.all fun (p, t) => match findField p fs with
    | none => true
    | some (v, z) => (z && !isReq p) || t == jsonType v || (jsonType v == .integer && t == .number)
  let lo := (fs.filter fun f => !f.2.2 || isReq f.1).length
  let hi := fs.length
  propsOk &&
  (!k.additionalFalse || fs.all fun f => evaluated f.1) &&
  (k.propertyNamesMinLength.all fun m => fs.all fun f => f.1.length ≥ m) &&
  (k.minProperties.all fun m => hi ≥ m) &&
  (k.maxProperties.all fun m => lo ≤ m) &&
  (k.required.all has) &&
  (k.dependentRequired.all fun (d, reqs) => !has d || reqs.all has) &&
  (k.dependentSchemasFalse.all fun d => !has d) &&
  (!k.unevaluatedFalse || fs.all fun f => evaluated f.1)

/-- Row 1: `MinProperties: 4` fails. -/
theorem struct_row1 : validateStruct { minProperties := some 4 } inst = false := by decide
/-- Row 2: `MinProperties: 3` passes (P interpreted as present). -/
theorem struct_row2 : validateStruct { minProperties := some 3 } inst = true := by decide
/-- Row 3: `MaxProperties: 1` fails. -/
theorem struct_row3 : validateStruct { maxProperties := some 1 } inst = false := by decide
/-- Row 4: `MaxProperties: 2` passes (P interpreted as absent). -/
theorem struct_row4 : validateStruct { maxProperties := some 2 } inst = true := by decide
/-- Row 5: `Required: ["i"]` fails (the name is "I"). -/
theorem struct_row5 : validateStruct { required := ["i"] } inst = false := by decide
/-- Row 6: `Required: ["B"]` fails (the name is "b"). -/
theorem struct_row6 : validateStruct { required := ["B"] } inst = false := by decide
/-- Row 7: `PropertyNames: {MinLength: 2}` fails. -/
theorem struct_row7 : validateStruct { propertyNamesMinLength := some 2 } inst = false := by decide
/-- Row 8: `Properties: {"b": boolean}` passes. -/
theorem struct_row8 : validateStruct { properties := [("b", .boolean)] } inst = true := by decide
/-- Row 9: `Properties: {"b": number}` fails. -/
theorem struct_row9 : validateStruct { properties := [("b", .number)] } inst = false := by decide
/-- Row 10: `Required: ["I"]` passes. -/
theorem struct_row10 : validateStruct { required := ["I"] } inst = true := by decide
/-- Row 11: `Required: ["I", "P"]` passes (P interpreted as present). -/
theorem struct_row11 : validateStruct { required := ["I", "P"] } inst = true := by decide
/-- Row 12: `Required: ["I","P"], Properties: {"P": number}` fails (P present, not a number). -/
theorem struct_row12 : validateStruct { required := ["I", "P"], properties := [("P", .number)] } inst = false := by
  decide
/-- Row 13: `Required: ["I"], Properties: {"P": number}` passes (P not required, so absent). -/
theorem struct_row13 : validateStruct { required := ["I"], properties := [("P", .number)] } inst = true := by
  decide
/-- Row 14: `Required: ["I"], AdditionalProperties: false` fails. -/
theorem struct_row14 : validateStruct { required := ["I"], additionalFalse := true } inst = false := by decide
/-- Row 15: `DependentRequired: {"b": ["u"]}` fails (u is unexported, so not a property). -/
theorem struct_row15 : validateStruct { dependentRequired := [("b", ["u"])] } inst = false := by decide
/-- Row 16: `DependentSchemas: {"b": false}` fails. -/
theorem struct_row16 : validateStruct { dependentSchemasFalse := ["b"] } inst = false := by decide
/-- Row 17: `UnevaluatedProperties: false` fails. -/
theorem struct_row17 : validateStruct { unevaluatedFalse := true } inst = false := by decide

-- § loadRemote

/-- The meta-schema prefix. -/
def metaPrefix : String := "https://json-schema.org/draft/2020-12/"

/-- `loadRemote`: the file a remote URI is read from. -/
def loadRemote (host path full : String) : Except String String :=
  if host = "localhost:1234" then .ok ("testdata/remotes" ++ path)
  else if metaPrefix.data.isPrefixOf full.data then
    .ok ("meta-schemas/draft2020-12/" ++ String.mk (full.data.drop metaPrefix.length) ++ ".json")
  else .error ("don't know how to load " ++ full)

/-- "Anything with localhost:1234 refers to the remotes directory". -/
theorem load_localhost :
    loadRemote "localhost:1234" "/integer.json" "http://localhost:1234/integer.json" =
    .ok "testdata/remotes/integer.json" := by rfl

/-- "One test needs the meta-schema files". -/
theorem load_meta :
    loadRemote "json-schema.org" "/draft/2020-12/schema" "https://json-schema.org/draft/2020-12/schema" =
    .ok "meta-schemas/draft2020-12/schema.json" := by rfl

/-- Anything else: "don't know how to load". -/
theorem load_other :
    loadRemote "example.com" "/x" "http://example.com/x" = .error "don't know how to load http://example.com/x" := by
  rfl

/-- `loadSchemaFromFile` wraps unmarshal errors with the file name. -/
def wrapLoadErr (file err : String) : String := "unmarshaling JSON at " ++ file ++ ": " ++ err

/-- The wrapped message names the file. -/
theorem wrap_names_file (file err : String) :
    wrapLoadErr file err = "unmarshaling JSON at " ++ file ++ ": " ++ err := rfl

end ValidationTestCases
