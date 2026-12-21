/-!
# MODULE: type_schema_inference
SOURCES: internal/jsonschema/infer.go
Inference of a JSON schema from a Go type (`For[T]`, `ForType`, `typeSchema`):
scalars map to JSON types, slices/arrays to arrays, string-keyed maps and structs
to objects, pointers make the schema nullable, and incompatible types are errors.

## Source semantics
* bool → "boolean"; signed/unsigned ints and uintptr → "integer"; floats → "number";
  string → "string"; interface → unrestricted (empty schema).
* map with string key → "object" with `additionalProperties` = schema of the value type;
  any other key type is an error.
* slice/array → "array" with `items` = element schema; an array of length n also gets
  `minItems = maxItems = n`.
* struct → "object" with `additionalProperties: false`; each non-omitted field (by its JSON
  name) becomes a property; fields without omitempty/omitzero are required, in field order.
* Pointers are followed; if any pointer was followed and a single type is set, the
  schema becomes `types: ["null", T]`.
* func, complex, unsafe pointer, chan are unsupported; errors from element types propagate.
* `For[T]` is `ForType(TypeFor[T])`, which is `typeSchema`.

## Form template identifiers
* `reflect.Type` → `GoTy` (struct fields `FL`), `*Schema` → `S`
* `typeSchema`/`ForType`/`For` → `typeSchema`, pointer post-processing → `nullable`
* `falseSchema` → `S.falseS`
-/

namespace EinsteinOS.TypeInference

abbrev Str := List Char

-- § types and schemas

mutual
/-- Go types relevant to inference. -/
inductive GoTy where
  | bool | int | int8 | int16 | int32 | int64 | uint | uint8 | uint16 | uint32 | uint64 | uintptr
  | float32 | float64 | string | iface
  | ptr (t : GoTy)
  | slice (t : GoTy)
  | array (n : Nat) (t : GoTy)
  | map (k : GoTy) (v : GoTy)
  | struct_ (fs : FL)
  | func | complex | unsafePtr | chan
/-- Struct fields: JSON name, omitted (`json:"-"` or unexported), omitempty/omitzero, type. -/
inductive FL where
  | nil
  | cons (name : Str) (skip : Bool) (omitempty : Bool) (t : GoTy) (r : FL)
end

/-- The inferred schema. -/
inductive S where
  | mk (type : Str) (types : List Str) (items : Option S) (addl : Option S)
       (props : List (Str × S)) (required : List Str) (minItems maxItems : Option Nat) (notEmpty : Bool)

/-- An empty schema with a type. -/
def S.ofType (t : Str) : S := .mk t [] none none [] [] none none false

/-- The empty (unrestricted) schema. -/
def S.empty : S := .ofType []

/-- `falseSchema()` = {not: {}}. -/
def S.falseS : S := .mk [] [] none none [] [] none none true

/-- Accessors. -/
def S.type : S → Str | .mk t .. => t
def S.types : S → List Str | .mk _ ts .. => ts
def S.items : S → Option S | .mk _ _ i .. => i
def S.addl : S → Option S | .mk _ _ _ a .. => a
def S.props : S → List (Str × S) | .mk _ _ _ _ p .. => p
def S.required : S → List Str | .mk _ _ _ _ _ r .. => r
def S.minItems : S → Option Nat | .mk _ _ _ _ _ _ m _ _ => m
def S.maxItems : S → Option Nat | .mk _ _ _ _ _ _ _ m _ => m

/-- After following pointers: a single type T becomes ["null", T]. -/
def nullable : S → S
  | .mk t ts i a p r mn mx ne => if t ≠ [] then .mk [] ["null".toList, t] i a p r mn mx ne else .mk t ts i a p r mn mx ne

/-- Is the Go type a string (for map keys)? -/
def GoTy.isString : GoTy → Bool
  | .string => true
  | _ => false

-- § inference

mutual
/-- `typeSchema`. -/
def typeSchema : GoTy → Except Str S
  | .bool => .ok (.ofType "boolean".toList)
  | .int | .int8 | .int16 | .int32 | .int64 | .uint | .uint8 | .uint16 | .uint32 | .uint64 | .uintptr =>
    .ok (.ofType "integer".toList)
  | .float32 | .float64 => .ok (.ofType "number".toList)
  | .string => .ok (.ofType "string".toList)
  | .iface => .ok .empty
  | .ptr t => (typeSchema t).map nullable
  | .map k v =>
    if k.isString then
      match typeSchema v with
      | .ok sv => .ok (.mk "object".toList [] none (some sv) [] [] none none false)
      | .error e => .error ("computing map value schema: ".toList ++ e)
    else .error "unsupported map key type".toList
  | .slice t => match typeSchema t with
    | .ok st => .ok (.mk "array".toList [] (some st) none [] [] none none false)
    | .error e => .error ("computing element schema: ".toList ++ e)
  | .array n t => match typeSchema t with
    | .ok st => .ok (.mk "array".toList [] (some st) none [] [] (some n) (some n) false)
    | .error e => .error ("computing element schema: ".toList ++ e)
  | .struct_ fs => match fieldsSchema fs with
    | .ok (ps, req) => .ok (.mk "object".toList [] none (some .falseS) ps req none none false)
    | .error e => .error e
  | .func | .complex | .unsafePtr | .chan => .error "type is unsupported by jsonschema".toList
/-- Properties and required names of struct fields. -/
def fieldsSchema : FL → Except Str (List (Str × S) × List Str)
  | .nil => .ok ([], [])
  | .cons n skip oe t r =>
    if skip then fieldsSchema r
    else match typeSchema t, fieldsSchema r with
      | .ok s, .ok (ps, req) => .ok ((n, s) :: ps, if oe then req else n :: req)
      | .error e, _ => .error e
      | _, .error e => .error e
end

/-- `ForType` and `For[T]` are `typeSchema`. -/
def forType (t : GoTy) : Except Str S := typeSchema t

/-- For[T] is a convenience for ForType. -/
theorem forType_def (t : GoTy) : forType t = typeSchema t := rfl

-- § scalars

/-- bool has schema type "boolean". -/
theorem infer_bool : (typeSchema .bool).map S.type = .ok "boolean".toList := rfl

/-- Signed and unsigned integer types have schema type "integer". -/
theorem infer_ints :
    (typeSchema .int).map S.type = .ok "integer".toList ∧ (typeSchema .int16).map S.type = .ok "integer".toList ∧
    (typeSchema .uint32).map S.type = .ok "integer".toList ∧ (typeSchema .uintptr).map S.type = .ok "integer".toList :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Floating point types have schema type "number". -/
theorem infer_floats :
    (typeSchema .float32).map S.type = .ok "number".toList ∧ (typeSchema .float64).map S.type = .ok "number".toList :=
  ⟨rfl, rfl⟩

/-- strings have schema type "string". -/
theorem infer_string : (typeSchema .string).map S.type = .ok "string".toList := rfl

/-- Interfaces are unrestricted. -/
theorem infer_iface : (typeSchema .iface).map S.type = .ok [] := rfl

-- § containers

/-- Maps with string keys are objects whose additionalProperties is the value schema. -/
theorem infer_map (v : GoTy) (sv : S) (h : typeSchema v = .ok sv) :
    typeSchema (.map .string v) = .ok (.mk "object".toList [] none (some sv) [] [] none none false) := by
  simp [typeSchema, GoTy.isString, h]

/-- Maps with any other key type are rejected. -/
theorem infer_map_bad_key (v : GoTy) : ∃ e, typeSchema (.map .int v) = .error e := by
  simp [typeSchema, GoTy.isString]

/-- Slices are arrays whose items schema is the element schema. -/
theorem infer_slice (t : GoTy) (st : S) (h : typeSchema t = .ok st) :
    typeSchema (.slice t) = .ok (.mk "array".toList [] (some st) none [] [] none none false) := by
  simp [typeSchema, h]

/-- Arrays additionally fix the length: minItems = maxItems = n. -/
theorem infer_array (n : Nat) (t : GoTy) (st : S) (h : typeSchema t = .ok st) :
    (typeSchema (.array n t)).map (fun s => (s.minItems, s.maxItems)) = .ok (some n, some n) := by
  simp [typeSchema, h, Except.map, S.minItems, S.maxItems]

/-- Errors from element types propagate. -/
theorem infer_slice_error : ∃ e, typeSchema (.slice .func) = .error e := ⟨_, rfl⟩

/-- Structs are objects that disallow additional properties. -/
theorem infer_struct_closed (fs : FL) (ps : List (Str × S)) (req : List Str) (h : fieldsSchema fs = .ok (ps, req)) :
    (typeSchema (.struct_ fs)).map (fun s => (s.type, s.addl.isSome)) = .ok ("object".toList, true) := by
  simp [typeSchema, h, Except.map, S.type, S.addl]

/-- Omitted fields are skipped; non-omitempty fields are required, in order. -/
theorem infer_struct_fields :
    (typeSchema (.struct_ (.cons ['f'] false false .int (.cons ['s'] true false .string
        (.cons ['n'] false true .string .nil))))).map (fun s => (s.props.map Prod.fst, s.required))
      = .ok ([['f'], ['n']], [['f']]) := rfl

-- § pointers

/-- A pointer makes a typed schema nullable: ["null", T]. -/
theorem infer_ptr (t : GoTy) (st : S) (h : typeSchema t = .ok st) :
    typeSchema (.ptr t) = .ok (nullable st) := by
  simp [typeSchema, h, Except.map]

/-- *bool has types ["null", "boolean"] and no single type. -/
theorem infer_ptr_bool :
    (typeSchema (.ptr .bool)).map (fun s => (s.type, s.types)) = .ok ([], ["null".toList, "boolean".toList]) := rfl

/-- Following several pointers is the same as following one. -/
theorem nullable_idem (s : S) : nullable (nullable s) = nullable s := by
  cases s with
  | mk t ts i a p r mn mx ne => by_cases h : t = [] <;> simp [nullable, h]

/-- A pointer to an interface stays unrestricted (no single type to widen). -/
theorem infer_ptr_iface : (typeSchema (.ptr .iface)).map S.type = .ok [] := rfl

-- § unsupported

/-- Functions, complex numbers, unsafe pointers and channels are unsupported. -/
theorem infer_unsupported :
    (∃ e, typeSchema .func = .error e) ∧ (∃ e, typeSchema .complex = .error e) ∧
    (∃ e, typeSchema .unsafePtr = .error e) ∧ (∃ e, typeSchema .chan = .error e) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- An unsupported field type makes the whole struct unsupported. -/
theorem infer_struct_error : ∃ e, typeSchema (.struct_ (.cons ['f'] false false .complex .nil)) = .error e :=
  ⟨_, rfl⟩

/-- An omitted unsupported field is harmless. -/
theorem infer_struct_omitted_ok :
    (typeSchema (.struct_ (.cons ['f'] true false .complex .nil))).map S.type = .ok "object".toList := rfl

end EinsteinOS.TypeInference
