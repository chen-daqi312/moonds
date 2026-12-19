/-!
# MODULE: dependent_schemas
SOURCES: internal/jsonschema/testdata/draft2020-12/dependentSchemas.json
JSON Schema `dependentSchemas` keyword: if a trigger property is present in an
object instance, the entire instance must satisfy the associated sub-schema.

## Source semantics
- dependentSchemas: {bar: S} means: bar ∈ keys(obj) → obj satisfies S
- The sub-schema is applied to the WHOLE instance, not just the trigger's value
- Non-object instances always pass (keyword only applies to objects)
- Boolean sub-schemas: true always passes, false always fails
- The dependent schema's additionalProperties is evaluated independently of
  the root schema's properties (§ JSON Schema Core 10.3.2.3 / 10.2)

## Form template identifiers
depSchemaValid → Validator.DependentSchemas
trigger        → dependency trigger key (string)
sub_schema     → schema applied to whole instance when trigger is present
-/

-- § Core JSON value type

inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J


-- § Helper predicates

def jIsInt' : J → Bool | .int _ => true | _ => false
def jIsObj' : J → Bool | .obj _ => true | _ => false

/-- Nat ≤ as Bool -/
def natLE' (a b : Nat) : Bool := Nat.ble a b

-- § Group 1: single dependency with property type constraints

-- Schema: {dependentSchemas: {bar: {properties: {foo: integer, bar: integer}}}}
-- When "bar" is present, foo and bar must both be integers (if present)

def ds1_barSchema (data : J) : Bool :=
  match data with
  | .obj kvs =>
    (match kvs.find? (fun (k, _) => k == "foo") with
     | some (_, v) => jIsInt' v
     | none => true) &&
    (match kvs.find? (fun (k, _) => k == "bar") with
     | some (_, v) => jIsInt' v
     | none => true)
  | _ => true

def ds1Valid (data : J) : Bool :=
  match data with
  | .obj kvs =>
    if kvs.any (fun (k, _) => k == "bar") then ds1_barSchema data else true
  | _ => true

/-- valid — both present and integers -/
theorem ds1_valid :
    ds1Valid (J.obj [("foo", J.int 1), ("bar", J.int 2)]) = true := by decide

/-- no dependency — bar absent, foo's type unconstrained -/
theorem ds1_noDependency_valid :
    ds1Valid (J.obj [("foo", J.str "quux")]) = true := by decide

/-- wrong type — bar present, foo is string -/
theorem ds1_wrongType_invalid :
    ds1Valid (J.obj [("foo", J.str "quux"), ("bar", J.int 2)]) = false := by decide

/-- wrong type other — bar present and is string -/
theorem ds1_wrongTypeOther_invalid :
    ds1Valid (J.obj [("foo", J.int 2), ("bar", J.str "quux")]) = false := by decide

/-- wrong type both — both are strings -/
theorem ds1_wrongTypeBoth_invalid :
    ds1Valid (J.obj [("foo", J.str "quux"), ("bar", J.str "quux")]) = false := by decide

/-- ignores arrays -/
theorem ds1_ignoresArrays :
    ds1Valid (J.arr [J.str "bar"]) = true := by decide

/-- ignores strings -/
theorem ds1_ignoresStrings :
    ds1Valid (J.str "foobar") = true := by decide

/-- ignores other non-objects -/
theorem ds1_ignoresNonObjects :
    ds1Valid (J.int 12) = true := by decide

-- § Group 2: boolean sub-schemas

-- Schema: {dependentSchemas: {foo: true, bar: false}}
-- foo present → true schema → always valid
-- bar present → false schema → always invalid

def ds2Valid (data : J) : Bool :=
  match data with
  | .obj kvs =>
    -- if bar is present, false schema applies → invalid
    -- if foo is present, true schema applies → valid (no constraint)
    !(kvs.any (fun (k, _) => k == "bar"))
  | _ => true

/-- object with property having schema true is valid -/
theorem ds2_fooPresent_valid :
    ds2Valid (J.obj [("foo", J.int 1)]) = true := by decide

/-- object with property having schema false is invalid -/
theorem ds2_barPresent_invalid :
    ds2Valid (J.obj [("bar", J.int 2)]) = false := by decide

/-- object with both properties is invalid (bar triggers false) -/
theorem ds2_bothPresent_invalid :
    ds2Valid (J.obj [("foo", J.int 1), ("bar", J.int 2)]) = false := by decide

/-- empty object is valid -/
theorem ds2_emptyObj_valid :
    ds2Valid (J.obj []) = true := by decide

-- § Group 3: dependencies with escaped characters
-- {dependentSchemas: {"foo\tbar": {minProperties: 4}, "foo'bar": {required: ["foo\"bar"]}}}

def ds3Valid (data : J) : Bool :=
  match data with
  | .obj kvs =>
    let hasFooTab   := kvs.any (fun (k, _) => k == "foo\tbar")
    let hasFooQuote := kvs.any (fun (k, _) => k == "foo'bar")
    let minPropOk   := !hasFooTab || natLE' 4 kvs.length
    let reqOk       := !hasFooQuote || kvs.any (fun (k, _) => k == "foo\"bar")
    minPropOk && reqOk
  | _ => true

/-- quoted tab — foo\tbar present, 4 properties present -/
theorem ds3_quotedTab_valid :
    ds3Valid (J.obj [("foo\tbar", J.int 1), ("a", J.int 2), ("b", J.int 3), ("c", J.int 4)]) = true := by decide

/-- quoted quote — foo'bar present, foo"bar nested (not top-level) → invalid -/
theorem ds3_quotedQuote_invalid :
    ds3Valid (J.obj [("foo'bar", J.obj [("foo\"bar", J.int 1)])]) = false := by decide

/-- quoted tab invalid — only 2 properties, need ≥ 4 -/
theorem ds3_quotedTabInvalid :
    ds3Valid (J.obj [("foo\tbar", J.int 1), ("a", J.int 2)]) = false := by decide

/-- quoted quote invalid — foo'bar triggers, foo"bar absent -/
theorem ds3_quotedQuoteInvalid :
    ds3Valid (J.obj [("foo'bar", J.int 1)]) = false := by decide

-- § Group 4: dependent subschema incompatible with root
-- {properties: {foo: {}}, dependentSchemas: {foo: {properties: {bar: {}}, additionalProperties: false}}}
-- When foo is present, the dep schema allows only "bar"; so "foo" itself is an extra property → invalid

def ds4_fooDepSchema (data : J) : Bool :=
  match data with
  | .obj kvs =>
    -- additionalProperties: false with properties: [bar]
    -- every key must be "bar"
    kvs.all (fun (k, _) => k == "bar")
  | _ => true

def ds4Valid (data : J) : Bool :=
  match data with
  | .obj kvs =>
    if kvs.any (fun (k, _) => k == "foo") then ds4_fooDepSchema data else true
  | _ => true

/-- matches root — foo present, dep schema rejects it (foo ≠ bar) -/
theorem ds4_matchesRoot_invalid :
    ds4Valid (J.obj [("foo", J.int 1)]) = false := by decide

/-- matches dependency — only bar, foo not present so dep schema not triggered -/
theorem ds4_matchesDep_valid :
    ds4Valid (J.obj [("bar", J.int 1)]) = true := by decide

/-- matches both — foo present, dep schema rejects foo -/
theorem ds4_matchesBoth_invalid :
    ds4Valid (J.obj [("foo", J.int 1), ("bar", J.int 2)]) = false := by decide

/-- no dependency — only baz, neither foo nor bar -/
theorem ds4_noDependency_valid :
    ds4Valid (J.obj [("baz", J.int 1)]) = true := by decide
