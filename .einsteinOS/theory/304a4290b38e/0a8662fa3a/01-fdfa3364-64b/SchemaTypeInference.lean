/-!
# MODULE: schema_type_inference
SOURCES: internal/jsonschema/infer.go
Builds the JSON schema that describes a Go type: scalars map to JSON type names, slices and
arrays to "array" with an item schema, string-keyed maps to "object" with an
additionalProperties schema, structs to closed objects, and pointers add "null".

## Source semantics
* strings ↦ "string"; bools ↦ "boolean"; every signed/unsigned integer kind ↦ "integer";
  floats ↦ "number"; interfaces are unrestricted (empty schema).
* `map[string]V` ↦ object with additionalProperties = schema(V); other key kinds error.
* `[]E` ↦ array with items = schema(E); `[n]E` additionally fixes minItems = maxItems = n.
* structs ↦ object, additionalProperties = the false schema `{not:{}}`, one property per
  non-omitted field (by JSON name), required = fields without omitempty/omitzero.
* `*T` (any depth) ↦ schema(T) with its single type t replaced by types ["null", t].
* functions, complex numbers, unsafe pointers, channels error, and errors propagate.
* `For[T]` is `ForType(T)`.

## Form template identifiers
reflect.Type → `GoType` (struct fields → `Fields`); *Schema result → `Out`;
typeSchema/ForType/For → `typeSchema`; struct field loop → `fieldsSchema`;
falseSchema → `Out.falseS`; allowNull rewrite → `Out.nullable`.
-/

namespace SchemaTypeInference

-- § Types and schemas

mutual
/-- The Go types `typeSchema` distinguishes. -/
inductive GoType where
  | bool | int | uint | uintptr | float | complex | string | iface | func | unsafePtr | chan
  | ptr (t : GoType) | slice (t : GoType) | array (n : Nat) (t : GoType)
  | map (key : GoType) (elem : GoType) | strct (fs : Fields)
/-- Struct fields: JSON name, whether omitted (`json:"-"` or unexported), whether
omitempty/omitzero, and type. -/
inductive Fields where
  | nil
  | cons (name : String) (skip : Bool) (omitempty : Bool) (t : GoType) (rest : Fields)
end

/-- The schema fields `typeSchema` can set. -/
inductive Out where
  | mk (type? : Option String) (types : Option (List String)) (items : Option Out)
       (addl : Option Out) (not : Option Out) (minItems maxItems : Option Nat)
       (props : List (String × Out)) (required : List String)
deriving Repr, Inhabited

/-- `new(Schema)`. -/
def Out.empty : Out := .mk none none none none none none none [] []
/-- `falseSchema()` = `{not: {}}`. -/
def Out.falseS : Out := .mk none none none none (some .empty) none none [] []
/-- Schema with just a type. -/
def Out.ofType (t : String) : Out := .mk (some t) none none none none none none [] []

/-- Accessors. -/
def Out.type? : Out → Option String | .mk t .. => t
def Out.types : Out → Option (List String) | .mk _ ts .. => ts
def Out.items : Out → Option Out | .mk _ _ i .. => i
def Out.addl : Out → Option Out | .mk _ _ _ a .. => a
def Out.minItems : Out → Option Nat | .mk _ _ _ _ _ m _ _ _ => m
def Out.maxItems : Out → Option Nat | .mk _ _ _ _ _ _ m _ _ => m
def Out.props : Out → List (String × Out) | .mk _ _ _ _ _ _ _ p _ => p
def Out.required : Out → List String | .mk _ _ _ _ _ _ _ _ r => r

/-- "if allowNull && s.Type != "" { s.Types = {"null", s.Type}; s.Type = "" }". -/
def Out.nullable : Out → Out
  | .mk (some t) _ i a n mi ma p r => .mk none (some ["null", t]) i a n mi ma p r
  | o => o

-- § Inference

mutual
/-- `typeSchema`. -/
def typeSchema : GoType → Except String Out
  | .bool => .ok (.ofType "boolean")
  | .int | .uint | .uintptr => .ok (.ofType "integer")
  | .float => .ok (.ofType "number")
  | .string => .ok (.ofType "string")
  | .iface => .ok .empty
  | .ptr t => (typeSchema t).map Out.nullable
  | .map k e =>
    match k with
    | .string => match typeSchema e with
      | .ok s => .ok (.mk (some "object") none none (some s) none none none [] [])
      | .error err => .error ("computing map value schema: " ++ err)
    | _ => .error "unsupported map key type"
  | .slice e => match typeSchema e with
    | .ok s => .ok (.mk (some "array") none (some s) none none none none [] [])
    | .error err => .error ("computing element schema: " ++ err)
  | .array n e => match typeSchema e with
    | .ok s => .ok (.mk (some "array") none (some s) none none (some n) (some n) [] [])
    | .error err => .error ("computing element schema: " ++ err)
  | .strct fs => match fieldsSchema fs with
    | .ok (ps, req) => .ok (.mk (some "object") none none (some .falseS) none none none ps req)
    | .error err => .error err
  | .complex | .func | .unsafePtr | .chan => .error "type is unsupported by jsonschema"
/-- The struct field loop: properties and required names, in field order. -/
def fieldsSchema : Fields → Except String (List (String × Out) × List String)
  | .nil => .ok ([], [])
  | .cons name skip omitempty t rest =>
    if skip then fieldsSchema rest
    else match typeSchema t, fieldsSchema rest with
      | .ok s, .ok (ps, req) => .ok ((name, s) :: ps, if omitempty then req else name :: req)
      | .error e, _ => .error e
      | _, .error e => .error e
end

/-- `For[T]()` / `ForType(t)`. -/
def forType (t : GoType) : Except String Out := typeSchema t

-- § Scalars

/-- `For` is a convenience for `ForType`. -/
theorem for_is_forType (t : GoType) : forType t = typeSchema t := rfl

/-- "strings have schema type "string"". -/
theorem infer_string : (typeSchema .string).toOption.map Out.type? = some (some "string") := rfl

/-- "bools have schema type "boolean"". -/
theorem infer_bool : (typeSchema .bool).toOption.map Out.type? = some (some "boolean") := rfl

/-- "signed and unsigned integer types have schema type "integer"". -/
theorem infer_ints : (typeSchema .int).toOption.map Out.type? = some (some "integer") ∧
    (typeSchema .uint).toOption.map Out.type? = some (some "integer") ∧
    (typeSchema .uintptr).toOption.map Out.type? = some (some "integer") := ⟨rfl, rfl, rfl⟩

/-- "floating point types have schema type "number"". -/
theorem infer_float : (typeSchema .float).toOption.map Out.type? = some (some "number") := rfl

/-- Interfaces are unrestricted: the empty schema. -/
theorem infer_iface : (typeSchema .iface).toOption.map Out.type? = some none := rfl

-- § Containers

/-- "slices … have schema type "array", and a corresponding schema for items". -/
theorem infer_slice (e : GoType) (s : Out) (h : typeSchema e = .ok s) :
    typeSchema (.slice e) = .ok (.mk (some "array") none (some s) none none none none [] []) := by
  simp [typeSchema, h]

/-- Arrays also fix the length: minItems = maxItems = n. -/
theorem infer_array (n : Nat) (e : GoType) (s : Out) (h : typeSchema e = .ok s) :
    (typeSchema (.array n e)).toOption.map (fun o => (o.minItems, o.maxItems)) = some (some n, some n) := by
  simp [typeSchema, h, Except.toOption, Out.minItems, Out.maxItems]

/-- "maps with string key have schema type "object", and corresponding schema for
additionalProperties". -/
theorem infer_map (e : GoType) (s : Out) (h : typeSchema e = .ok s) :
    typeSchema (.map .string e) = .ok (.mk (some "object") none none (some s) none none none [] []) := by
  simp [typeSchema, h]

/-- Maps with non-string keys are rejected. -/
theorem infer_map_bad_key (k e : GoType) (hk : k ≠ .string) :
    typeSchema (.map k e) = .error "unsupported map key type" := by
  cases k <;> simp_all [typeSchema]

/-- Element errors propagate out of slices. -/
theorem infer_slice_error (e : GoType) (err : String) (h : typeSchema e = .error err) :
    typeSchema (.slice e) = .error ("computing element schema: " ++ err) := by
  simp [typeSchema, h]

-- § Unsupported types

/-- "function types", "complex numbers", "unsafe pointers" (and channels) are errors. -/
theorem infer_unsupported :
    (typeSchema .func).toBool = false ∧ (typeSchema .complex).toBool = false ∧
    (typeSchema .unsafePtr).toBool = false ∧ (typeSchema .chan).toBool = false := ⟨rfl, rfl, rfl, rfl⟩

-- § Pointers

/-- "an explicit JSON "null" is allowed for the pointer": `*T` gets types ["null", T]. -/
theorem infer_ptr (t : GoType) (ty : String) (s : Out) (h : typeSchema t = .ok s) (hs : s.type? = some ty) :
    (typeSchema (.ptr t)).toOption.map Out.types = some (some ["null", ty]) := by
  cases s with
  | mk a b c d e f g p r =>
    simp [Out.type?] at hs; subst hs
    simp [typeSchema, h, Except.map, Out.nullable, Except.toOption, Out.types]

/-- Following pointers to any depth gives the same schema as one pointer. -/
theorem infer_ptr_ptr : (typeSchema (.ptr (.ptr .int))).toOption.map Out.types =
    (typeSchema (.ptr .int)).toOption.map Out.types := rfl

/-- A pointer to an interface stays unrestricted (no type to make nullable). -/
theorem infer_ptr_iface : (typeSchema (.ptr .iface)).toOption.map Out.types = some none := rfl

-- § Structs

/-- Names of the required fields: present and without omitempty/omitzero. -/
def reqOf : Fields → List String
  | .nil => []
  | .cons n o oe _ r => if o then reqOf r else if oe then reqOf r else n :: reqOf r

/-- "Fields that are marked "omitempty" are considered optional; all other fields become
required properties." -/
theorem fields_required : ∀ (fs : Fields) (ps : List (String × Out)) (req : List String),
    fieldsSchema fs = .ok (ps, req) → req = reqOf fs
  | .nil, ps, req, h => by simp [fieldsSchema] at h; simp [reqOf, h]
  | .cons n o oe t r, ps, req, h => by
    unfold fieldsSchema at h
    by_cases ho : o = true
    · simp [ho] at h; simp [reqOf, ho]; exact fields_required r ps req h
    · simp [ho] at h
      split at h
      · next s ps' req' hs hr =>
        simp at h; obtain ⟨-, rfl⟩ := h
        have := fields_required r ps' req' hr
        cases oe <;> simp [reqOf, ho, this]
      · simp at h
      · simp at h

/-- "structs … disallow additionalProperties": additionalProperties is the false schema. -/
theorem infer_struct_closed (fs : Fields) (s : Out) (h : typeSchema (.strct fs) = .ok s) :
    s.addl = some .falseS ∧ s.type? = some "object" := by
  simp only [typeSchema] at h; split at h
  · simp at h; subst h; exact ⟨rfl, rfl⟩
  · simp at h

/-- A struct's required list is exactly its non-optional fields. -/
theorem infer_struct_required (fs : Fields) (s : Out) (h : typeSchema (.strct fs) = .ok s) :
    s.required = reqOf fs := by
  simp only [typeSchema] at h; split at h
  · next ps req hf => simp at h; subst h; exact fields_required fs ps req hf
  · simp at h

/-- The TestForType struct: `F int "f"`, `G []float64`, `P *bool`, `Skip "-"`,
`NoSkip ",omitempty"`, two unexported fields. -/
def testStruct : GoType := .strct <|
  .cons "f" false false .int <| .cons "G" false false (.slice .float) <|
  .cons "P" false false (.ptr .bool) <| .cons "Skip" true false .string <|
  .cons "NoSkip" false true .string <| .cons "unexported" true false .float <|
  .cons "No" true false .int .nil

/-- A struct field of unsupported type makes the whole struct an error. -/
theorem struct_field_error : (typeSchema (.strct (.cons "F" false false .func .nil))).toBool = false := rfl

end SchemaTypeInference
