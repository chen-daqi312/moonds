/-!
# MODULE: inference_test_cases
SOURCES: internal/jsonschema/infer_test.go
The acceptance cases of `TestForType`: the exact schema inferred for each Go type, and the
requirement that every inferred schema resolves (is well formed).

## Source semantics
* `forType[T]` returns `For[T]()` and panics on error.
* Each table row compares the inferred schema with the wanted one, ignoring unexported fields:
  string, int, int16, the row named "uint32" (which actually instantiates `int16`), float64,
  bool, `map[string]int`, `map[string]any`, the tagged struct, and the "no sharing" struct.
* "These schemas should all resolve": every inferred schema passes `basicChecks`
  (never both Type and Types).

## Form template identifiers
forType[T] → forType; jsonschema.Schema → IS; For/ForType → typeSchema; reflect.Type → GoType;
struct field (json name, skipped, omitempty, type) → field tuple; Resolve success → wellFormed.
-/

namespace InferenceTestCases

/-- Go types used by the tests. -/
inductive GoType where
  | bool | int | int16 | uint32 | float64 | string | iface
  | complex | func | unsafePtr
  | ptr (t : GoType)
  | slice (t : GoType)
  | array (n : Nat) (t : GoType)
  | map (k v : GoType)
  | struct (fields : List (String × Bool × Bool × GoType))

/-- Inferred schema. -/
structure IS where
  ty : String := ""
  types : Option (List String) := none
  items : Option IS := none
  minItems : Option Nat := none
  maxItems : Option Nat := none
  additionalProperties : Option IS := none
  properties : Option (List (String × IS)) := none
  required : List String := []
  notS : Option IS := none

/-- `&jsonschema.Schema{Not: &jsonschema.Schema{}}`. -/
def falseIS : IS := { notS := some {} }

/-- Pointer nullability. -/
def nullable (s : IS) : IS := if s.ty ≠ "" then { s with types := some ["null", s.ty], ty := "" } else s

/-- Required field names. -/
def requiredOf : List (String × Bool × Bool × GoType) → List String
  | [] => []
  | (n, skip, oe, _) :: r => if skip = false ∧ oe = false then n :: requiredOf r else requiredOf r

/-- String keys. -/
def isStringKey : GoType → Bool
  | .string => true
  | _ => false

mutual
/-- `ForType`. -/
def typeSchema : GoType → Except String IS
  | .bool => .ok { ty := "boolean" }
  | .int | .int16 | .uint32 => .ok { ty := "integer" }
  | .float64 => .ok { ty := "number" }
  | .string => .ok { ty := "string" }
  | .iface => .ok {}
  | .complex | .func | .unsafePtr => .error "type is unsupported by jsonschema"
  | .ptr t => match typeSchema t with
    | .ok s => .ok (nullable s)
    | .error e => .error e
  | .slice t => match typeSchema t with
    | .ok s => .ok { ty := "array", items := some s }
    | .error e => .error e
  | .array n t => match typeSchema t with
    | .ok s => .ok { ty := "array", items := some s, minItems := some n, maxItems := some n }
    | .error e => .error e
  | .map k v =>
    if isStringKey k then
      match typeSchema v with
      | .ok s => .ok { ty := "object", additionalProperties := some s }
      | .error e => .error e
    else .error "unsupported map key type"
  | .struct fs => match fieldSchemas fs with
    | .ok ps => .ok { ty := "object", additionalProperties := some falseIS,
                      properties := if ps.isEmpty then none else some ps,
                      required := requiredOf fs }
    | .error e => .error e
/-- Struct properties. -/
def fieldSchemas : List (String × Bool × Bool × GoType) → Except String (List (String × IS))
  | [] => .ok []
  | (n, skip, _, t) :: r =>
    if skip then fieldSchemas r
    else match typeSchema t, fieldSchemas r with
      | .ok s, .ok ps => .ok ((n, s) :: ps)
      | .error e, _ => .error e
      | _, .error e => .error e
end

/-- `forType`: `none` models the panic. -/
def forType (t : GoType) : Option IS :=
  match typeSchema t with
  | .ok s => some s
  | .error _ => none

-- § helper

/-- "if err != nil { panic(err) }": forType panics exactly on inference errors. -/
theorem forType_panics : forType .func = none := rfl

/-- forType returns the inferred schema on success. -/
theorem forType_ok (t : GoType) (s : IS) (h : typeSchema t = .ok s) : forType t = some s := by
  simp [forType, h]

-- § table rows

/-- Row "string". -/
theorem row_string : forType .string = some { ty := "string" } := rfl
/-- Row "int". -/
theorem row_int : forType .int = some { ty := "integer" } := rfl
/-- Row "int16". -/
theorem row_int16 : forType .int16 = some { ty := "integer" } := rfl
/-- Row "uint32" — the source instantiates `forType[int16]()` under this name. -/
theorem row_uint32_as_written : forType .int16 = some { ty := "integer" } := rfl
/-- What the row name intends also holds: `uint32` → "integer". -/
theorem row_uint32_intended : forType .uint32 = some { ty := "integer" } := rfl
/-- Row "float64". -/
theorem row_float64 : forType .float64 = some { ty := "number" } := rfl
/-- Row "bool". -/
theorem row_bool : forType .bool = some { ty := "boolean" } := rfl
/-- Row "intmap". -/
theorem row_intmap :
    forType (.map .string .int) = some { ty := "object", additionalProperties := some { ty := "integer" } } := rfl
/-- Row "anymap". -/
theorem row_anymap :
    forType (.map .string .iface) = some { ty := "object", additionalProperties := some {} } := rfl

/-- Row "struct": `F int json:"f"`, `G []float64`, `P *bool`, `Skip json:"-"`,
`NoSkip json:",omitempty"`, unexported fields (also one tagged `json:"No"`) omitted. -/
theorem row_struct :
    forType (.struct [("f", false, false, .int), ("G", false, false, .slice .float64),
        ("P", false, false, .ptr .bool), ("Skip", true, false, .string),
        ("NoSkip", false, true, .string), ("unexported", true, false, .float64),
        ("No", true, false, .int)]) =
    some { ty := "object", additionalProperties := some falseIS,
           properties := some [("f", { ty := "integer" }),
                               ("G", { ty := "array", items := some { ty := "number" } }),
                               ("P", { types := some ["null", "boolean"] }),
                               ("NoSkip", { ty := "string" })],
           required := ["f", "G", "P"] } := by
  simp [forType, typeSchema, fieldSchemas, requiredOf, nullable]

/-- Row "no sharing": `struct{ X, Y int }`. -/
theorem row_no_sharing :
    forType (.struct [("X", false, false, .int), ("Y", false, false, .int)]) =
    some { ty := "object", additionalProperties := some falseIS,
           properties := some [("X", { ty := "integer" }), ("Y", { ty := "integer" })],
           required := ["X", "Y"] } := by
  simp [forType, typeSchema, fieldSchemas, requiredOf]

-- § resolvability

/-- The `basicChecks` condition that `Resolve` enforces first. -/
def wellFormed (s : IS) : Prop := s.ty = "" ∨ s.types = none

/-- "These schemas should all resolve": every inferred schema is well formed. -/
theorem inferred_wellFormed (t : GoType) (s : IS) (h : typeSchema t = .ok s) : wellFormed s := by
  unfold wellFormed
  cases t <;> simp only [typeSchema] at h
  all_goals (repeat' split at h)
  all_goals (try cases h)
  all_goals first
    | (right; rfl)
    | (left; rfl)
    | (left; unfold nullable; split <;> simp_all)

end InferenceTestCases
