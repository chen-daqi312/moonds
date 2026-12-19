/-!
# MODULE: default_keyword
SOURCES: internal/jsonschema/testdata/draft2020-12/default.json
JSON Schema `default` keyword: purely an annotation with no effect on validation.
Properties with an invalid `default` still validate normally; absent properties
are not substituted with their `default` value.

## Source semantics
- default is an annotation keyword (§ JSON Schema Validation 9.2).
- Validation of an instance against `{type: T, default: X}` is identical to
  validation against `{type: T}`, regardless of whether `X` satisfies type `T`.
- Missing optional properties are not filled in with the default during validation;
  they simply count as absent.

## Form template identifiers
default_schema → SchemaExpr.Default (annotation only)
optPropValid   → property validator (optional property semantics)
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

def jIsInt : J → Bool | .int _ => true | _ => false
def jIsStr : J → Bool | .str _ => true | _ => false
def jIsNum : J → Bool | .int _ | .frac _ _ => true | _ => false
def jIsObj : J → Bool | .obj _ => true | _ => false

/-- Integer ≤ comparison over `Int` using subtraction in the kernel. -/
def intLE (a b : Int) : Bool :=
  match a - b with
  | .ofNat (.succ _) => false
  | _ => true

/-- `satisfiesMaximum m v`: v ≤ m (applies to numeric J values). -/
def satisfiesMaximum (m : Int) : J → Bool
  | .int n    => intLE n m
  | .frac n d => intLE n (m * Int.ofNat d)
  | _         => false

/-- `satisfiesMinLength n v`: v is a string of length ≥ n. -/
def satisfiesMinLength (n : Nat) : J → Bool
  | .str s => Nat.ble n s.length
  | _      => false

/-- Look up an optional property in an object; returns the value or `none`. -/
def getProp (key : String) : J → Option J
  | .obj kvs => (kvs.find? (fun (k, _) => k == key)).map (·.2)
  | _        => none

/-- Validate an optional property: absent → valid; present → must satisfy `check`. -/
def optPropValid (key : String) (check : J → Bool) (data : J) : Bool :=
  match getProp key data with
  | none   => true
  | some v => check v

-- § Schema validators (default keyword is ignored)

/-- Schema 1: `{properties: {foo: {type: integer, default: []}}}` — `default: []` is ignored. -/
def defaultSchema1 (data : J) : Bool :=
  optPropValid "foo" jIsInt data

/-- Schema 2: `{properties: {bar: {type: string, minLength: 4, default: "bad"}}}`. -/
def defaultSchema2 (data : J) : Bool :=
  optPropValid "bar" (fun v => jIsStr v && satisfiesMinLength 4 v) data

/-- Schema 3: `{type: object, properties: {alpha: {type: number, maximum: 3, default: 5}}}`. -/
def defaultSchema3 (data : J) : Bool :=
  jIsObj data &&
  optPropValid "alpha" (fun v => jIsNum v && satisfiesMaximum 3 v) data

-- § Tests: invalid type for default

/-- valid when property is specified -/
theorem default_invalidType_specifiedProp_valid :
    defaultSchema1 (J.obj [("foo", J.int 13)]) = true := by decide

/-- still valid when the invalid default is used -/
theorem default_invalidType_missingProp_valid :
    defaultSchema1 (J.obj []) = true := by decide

-- § Tests: invalid string value for default

/-- valid when property is specified -/
theorem default_invalidString_specifiedProp_valid :
    defaultSchema2 (J.obj [("bar", J.str "good")]) = true := by decide

/-- still valid when the invalid default is used -/
theorem default_invalidString_missingProp_valid :
    defaultSchema2 (J.obj []) = true := by decide

-- § Tests: the default keyword does not do anything if the property is missing

/-- an explicit property value is checked against maximum (passing) -/
theorem default_doesNothing_alpha1_valid :
    defaultSchema3 (J.obj [("alpha", J.int 1)]) = true := by decide

/-- an explicit property value is checked against maximum (failing) -/
theorem default_doesNothing_alpha5_invalid :
    defaultSchema3 (J.obj [("alpha", J.int 5)]) = false := by decide

/-- missing properties are not filled in with the default -/
theorem default_doesNothing_missingAlpha_valid :
    defaultSchema3 (J.obj []) = true := by decide
