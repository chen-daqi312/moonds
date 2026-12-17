/-!
# MODULE: schema_inference
SOURCES: internal/jsonschema/infer.go
Inference of a JSON Schema from a Go type (`For[T]` / `ForType`): primitive types map to
JSON types, containers to array/object schemas, structs to closed object schemas with
required non-omitempty fields, pointers to nullable schemas; incompatible types are errors.

## Source semantics
* string→"string", bool→"boolean", all signed/unsigned integers→"integer",
  float32/64→"number", interface→the unrestricted empty schema.
* Slices/arrays → "array" with `items` = schema of the element; arrays also pin
  minItems = maxItems = length.
* Maps need string keys (else "unsupported map key type") → "object" with
  `additionalProperties` = schema of the value.
* Structs → "object" with `additionalProperties` = falseSchema; each non-omitted field becomes a
  property under its JSON name; fields without omitempty/omitzero are required.
* Pointers are followed (any depth); if the pointee has a single Type it becomes
  `Types: ["null", T]` — applied once, so `**T` = `*T`; `*any` stays unrestricted.
* Functions, complex numbers and unsafe pointers are unsupported, and an error anywhere
  inside (element, value, field) makes the whole inference fail.
* `For[T]` is `ForType(reflect.TypeFor[T]())`.

## Form template identifiers
reflect.Type → GoType; struct field (json name, skipped, omitempty|omitzero, type) → Field tuple;
Schema (inferred fields) → IS; falseSchema → falseIS; typeSchema/ForType/For → typeSchema;
pointer loop + allowNull → nullable; required list → requiredOf.
-/

namespace SchemaInference

/-- Go types relevant to inference. A struct field is (JSON name, skipped, omitempty/omitzero, type). -/
inductive GoType where
  | bool | int | int16 | uint32 | float64 | string | iface
  | complex | func | unsafePtr
  | ptr (t : GoType)
  | slice (t : GoType)
  | array (n : Nat) (t : GoType)
  | map (k v : GoType)
  | struct (fields : List (String × Bool × Bool × GoType))

/-- The inferred schema. -/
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

/-- `falseSchema`: `{not: {}}`. -/
def falseIS : IS := { notS := some {} }

/-- "if allowNull && s.Type != """. -/
def nullable (s : IS) : IS := if s.ty ≠ "" then { s with types := some ["null", s.ty], ty := "" } else s

/-- Required names: non-skipped fields without omitempty/omitzero. -/
def requiredOf : List (String × Bool × Bool × GoType) → List String
  | [] => []
  | (n, skip, oe, _) :: r => if skip = false ∧ oe = false then n :: requiredOf r else requiredOf r

/-- Whether a key type is `string`. -/
def isStringKey : GoType → Bool
  | .string => true
  | _ => false

mutual
/-- `typeSchema`. -/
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
/-- The properties of a struct, skipping omitted fields. -/
def fieldSchemas : List (String × Bool × Bool × GoType) → Except String (List (String × IS))
  | [] => .ok []
  | (n, skip, _, t) :: r =>
    if skip then fieldSchemas r
    else match typeSchema t, fieldSchemas r with
      | .ok s, .ok ps => .ok ((n, s) :: ps)
      | .error e, _ => .error e
      | _, .error e => .error e
end

-- § primitives

/-- Test "string". -/
theorem infer_string : typeSchema .string = .ok { ty := "string" } := rfl
/-- Tests "int", "int16", "uint32": all integers are "integer". -/
theorem infer_ints : typeSchema .int = .ok { ty := "integer" } ∧ typeSchema .int16 = .ok { ty := "integer" } ∧
    typeSchema .uint32 = .ok { ty := "integer" } := ⟨rfl, rfl, rfl⟩
/-- Test "float64". -/
theorem infer_float : typeSchema .float64 = .ok { ty := "number" } := rfl
/-- Test "bool". -/
theorem infer_bool : typeSchema .bool = .ok { ty := "boolean" } := rfl
/-- "case reflect.Interface: // Unrestricted". -/
theorem infer_iface : typeSchema .iface = .ok {} := rfl

/-- "function types", "complex numbers", "unsafe pointers" are incompatible. -/
theorem infer_unsupported :
    typeSchema .func = .error "type is unsupported by jsonschema" ∧
    typeSchema .complex = .error "type is unsupported by jsonschema" ∧
    typeSchema .unsafePtr = .error "type is unsupported by jsonschema" := ⟨rfl, rfl, rfl⟩

-- § containers

/-- Test "intmap": `map[string]int`. -/
theorem infer_intmap :
    typeSchema (.map .string .int) = .ok { ty := "object", additionalProperties := some { ty := "integer" } } := rfl
/-- Test "anymap": `map[string]any` has an unrestricted value schema. -/
theorem infer_anymap :
    typeSchema (.map .string .iface) = .ok { ty := "object", additionalProperties := some {} } := rfl
/-- "maps with key other than 'string'" fail. -/
theorem infer_bad_key (v : GoType) : typeSchema (.map .int v) = .error "unsupported map key type" := rfl
/-- Slices are arrays of their element schema. -/
theorem infer_slice : typeSchema (.slice .float64) = .ok { ty := "array", items := some { ty := "number" } } := rfl
/-- Arrays pin minItems = maxItems = length. -/
theorem infer_array (n : Nat) :
    typeSchema (.array n .bool) =
    .ok { ty := "array", items := some { ty := "boolean" }, minItems := some n, maxItems := some n } := rfl

/-- An element error propagates ("computing element schema"). -/
theorem infer_slice_error (t : GoType) (e : String) (h : typeSchema t = .error e) :
    typeSchema (.slice t) = .error e := by simp [typeSchema, h]

/-- A map-value error propagates ("computing map value schema"). -/
theorem infer_map_error (t : GoType) (e : String) (h : typeSchema t = .error e) :
    typeSchema (.map .string t) = .error e := by simp [typeSchema, isStringKey, h]

-- § pointers

/-- Applying `nullable` twice is the same as once. -/
theorem nullable_idem (s : IS) : nullable (nullable s) = nullable s := by
  unfold nullable
  by_cases h : s.ty = ""
  · simp [h]
  · simp [h]

/-- "Follow pointers": `**T` infers like `*T`. -/
theorem infer_ptr_ptr (t : GoType) : typeSchema (.ptr (.ptr t)) = typeSchema (.ptr t) := by
  simp only [typeSchema]
  cases typeSchema t <;> simp [nullable_idem]

/-- "an explicit JSON "null" is allowed for the pointer": `*bool` → `["null","boolean"]`. -/
theorem infer_ptr_bool : typeSchema (.ptr .bool) = .ok { types := some ["null", "boolean"] } := by
  simp [typeSchema, nullable]

/-- `*any` stays unrestricted (no single Type to make nullable). -/
theorem infer_ptr_any : typeSchema (.ptr .iface) = .ok {} := by simp [typeSchema, nullable]

-- § structs

/-- "Fields that are marked omitempty are considered optional; all other fields become
required." -/
theorem requiredOf_mem (fs : List (String × Bool × Bool × GoType)) (n : String) (t : GoType) :
    (n, false, false, t) ∈ fs → n ∈ requiredOf fs := by
  induction fs with
  | nil => simp
  | cons f r ih =>
    intro h
    obtain ⟨n', o, e, t'⟩ := f
    simp only [List.mem_cons] at h
    unfold requiredOf
    rcases h with h | h
    · cases h; simp
    · split <;> simp [ih h]

/-- An omitempty field is never required (when names are distinct). -/
theorem requiredOf_omitempty (n : String) (t : GoType) :
    requiredOf [(n, false, true, t)] = [] := by simp [requiredOf]

/-- Test "struct": F (json "f"), G, P (*bool), Skip (json "-"), NoSkip (omitempty),
unexported fields omitted. -/
theorem infer_struct :
    typeSchema (.struct [("f", false, false, .int), ("G", false, false, .slice .float64),
        ("P", false, false, .ptr .bool), ("Skip", true, false, .string),
        ("NoSkip", false, true, .string), ("unexported", true, false, .float64),
        ("No", true, false, .int)]) =
    .ok { ty := "object", additionalProperties := some falseIS,
          properties := some [("f", { ty := "integer" }), ("G", { ty := "array", items := some { ty := "number" } }),
                              ("P", { types := some ["null", "boolean"] }), ("NoSkip", { ty := "string" })],
          required := ["f", "G", "P"] } := by
  simp [typeSchema, fieldSchemas, requiredOf, nullable]

/-- Test "no sharing": `struct{ X, Y int }` gets two independent integer properties. -/
theorem infer_no_sharing :
    typeSchema (.struct [("X", false, false, .int), ("Y", false, false, .int)]) =
    .ok { ty := "object", additionalProperties := some falseIS,
          properties := some [("X", { ty := "integer" }), ("Y", { ty := "integer" })],
          required := ["X", "Y"] } := by
  simp [typeSchema, fieldSchemas, requiredOf]

/-- "structs … disallow additionalProperties": every struct schema is closed. -/
theorem infer_struct_closed (fs : List (String × Bool × Bool × GoType)) (s : IS)
    (h : typeSchema (.struct fs) = .ok s) : s.ty = "object" ∧ s.additionalProperties = some falseIS := by
  simp only [typeSchema] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- An unsupported field type makes the struct fail. -/
theorem infer_struct_bad_field :
    typeSchema (.struct [("cb", false, false, .func)]) = .error "type is unsupported by jsonschema" := by
  simp [typeSchema, fieldSchemas]

/-- A struct without visible fields has no `properties` (nil map). -/
theorem infer_empty_struct :
    typeSchema (.struct [("hidden", true, false, .int)]) =
    .ok { ty := "object", additionalProperties := some falseIS } := by
  simp [typeSchema, fieldSchemas, requiredOf]

end SchemaInference
