/-!
# MODULE: type_schema_inference
SOURCES: internal/jsonschema/infer.go
Construction of a JSON schema from a Go type (`For[T]`, `ForType`, `typeSchema`).

## Source semantics
* bool ↦ `boolean`; every signed/unsigned integer kind and uintptr ↦ `integer`;
  float32/float64 ↦ `number`; string ↦ `string`; an interface is unrestricted.
* A map must have string keys and becomes an `object` whose `additionalProperties`
  is the value schema; slices and arrays become `array` with an `items` schema, and an
  array of length n also gets `minItems = maxItems = n`.
* A struct becomes an `object` that forbids additional properties; its properties are
  its non-omitted fields under their JSON names, and every field not marked
  `omitempty` or `omitzero` is required, in declaration order.
* Pointers are followed; if any pointer was followed and the pointee has a single
  `type`, the result instead allows `["null", type]` (so `Type` and `Types` stay exclusive).
* Functions, complex numbers, channels and unsafe pointers are unsupported (error),
  and errors in element/field types propagate.

## Form template identifiers
reflect.Type → `GoType` (struct fields → `GoFields` with util.JSONInfo summarised as `FieldInfo`);
*Schema (inferred subset) → `IS` {ty, tys, items, additional, minItems, maxItems, props, required}
and `IS.falseS` for falseSchema(); typeSchema / ForType / For → `typeSchema` / `forType`;
the struct-field loop → `fieldsSchema`; the allowNull post-step → `addNull`.
-/

namespace EinsteinOS.Infer

-- § Go types

/-- What `util.FieldJSONInfo` reports for a struct field. -/
structure FieldInfo where
  omitted : Bool := false
  name : String
  omitempty : Bool := false
  omitzero : Bool := false

mutual
/-- `reflect.Type`, by kind. -/
inductive GoType where
  | bool
  | int (bits : Nat)
  | uint (bits : Nat)
  | uintptr
  | float (bits : Nat)
  | complex (bits : Nat)
  | iface
  | map (key val : GoType)
  | slice (elem : GoType)
  | array (n : Nat) (elem : GoType)
  | string
  | struct (fields : GoFields)
  | ptr (elem : GoType)
  | func
  | chan
  | unsafePtr
/-- The fields of a struct type, in declaration order. -/
inductive GoFields where
  | nil
  | cons (info : FieldInfo) (ty : GoType) (rest : GoFields)
end

-- § Inferred schemas

/-- The part of `Schema` that `typeSchema` produces. -/
inductive IS where
  | mk (ty : String) (tys : Option (List String)) (items : Option IS) (additional : Option IS)
      (minItems maxItems : Option Nat) (props : Option (List (String × IS)))
      (required : List String)
  | falseS

/-- `Type`. -/
def IS.ty : IS → String
  | .mk t .. => t
  | .falseS => ""
/-- `Types`. -/
def IS.tys : IS → Option (List String)
  | .mk _ ts .. => ts
  | .falseS => none
/-- `Items`. -/
def IS.items : IS → Option IS
  | .mk _ _ i .. => i
  | .falseS => none
/-- `AdditionalProperties`. -/
def IS.additional : IS → Option IS
  | .mk _ _ _ a .. => a
  | .falseS => none
/-- `MinItems`. -/
def IS.minItems : IS → Option Nat
  | .mk _ _ _ _ m .. => m
  | .falseS => none
/-- `MaxItems`. -/
def IS.maxItems : IS → Option Nat
  | .mk _ _ _ _ _ m .. => m
  | .falseS => none
/-- `Properties`. -/
def IS.props : IS → Option (List (String × IS))
  | .mk _ _ _ _ _ _ p _ => p
  | .falseS => none
/-- `Required`. -/
def IS.required : IS → List String
  | .mk _ _ _ _ _ _ _ r => r
  | .falseS => []

/-- A schema with only `type` set. -/
def typed (t : String) : IS := .mk t none none none none none none []

/-- The empty (unrestricted) schema. -/
def emptyS : IS := .mk "" none none none none none none []

/-- The allowNull post-step: `Types = ["null", Type]` when `Type` is set. -/
def addNull (s : IS) : IS :=
  match s with
  | .mk t _ i a mn mx p r => if t ≠ "" then .mk "" (some ["null", t]) i a mn mx p r else s
  | .falseS => .falseS

/-- Whether a type is `string` (the only allowed map key kind). -/
def GoType.isString : GoType → Bool
  | .string => true
  | _ => false

-- § typeSchema

mutual
/-- `typeSchema`. -/
def typeSchema : GoType → Except String IS
  | .ptr t => (typeSchema t).map addNull
  | .bool => .ok (typed "boolean")
  | .int _ => .ok (typed "integer")
  | .uint _ => .ok (typed "integer")
  | .uintptr => .ok (typed "integer")
  | .float _ => .ok (typed "number")
  | .iface => .ok emptyS
  | .map k v =>
    if k.isString then
      match typeSchema v with
      | .ok e => .ok (.mk "object" none none (some e) none none none [])
      | .error err => .error ("computing map value schema: " ++ err)
    else .error "unsupported map key type"
  | .slice e =>
    match typeSchema e with
    | .ok i => .ok (.mk "array" none (some i) none none none none [])
    | .error err => .error ("computing element schema: " ++ err)
  | .array n e =>
    match typeSchema e with
    | .ok i => .ok (.mk "array" none (some i) none (some n) (some n) none [])
    | .error err => .error ("computing element schema: " ++ err)
  | .string => .ok (typed "string")
  | .struct fs =>
    match fieldsSchema fs with
    | .ok (ps, req) =>
      .ok (.mk "object" none none (some .falseS) none none (if ps = [] then none else some ps) req)
    | .error err => .error err
  | .complex _ => .error "type is unsupported by jsonschema"
  | .func => .error "type is unsupported by jsonschema"
  | .chan => .error "type is unsupported by jsonschema"
  | .unsafePtr => .error "type is unsupported by jsonschema"
/-- The struct-field loop: properties and required names. -/
def fieldsSchema : GoFields → Except String (List (String × IS) × List String)
  | .nil => .ok ([], [])
  | .cons info t rest =>
    if info.omitted then fieldsSchema rest
    else
      match typeSchema t with
      | .error err => .error err
      | .ok s =>
        match fieldsSchema rest with
        | .error err => .error err
        | .ok (ps, req) =>
          .ok ((info.name, s) :: ps,
               if !info.omitempty && !info.omitzero then info.name :: req else req)
end

/-- `ForType` (and `For[T]` for the type `T`). -/
def forType (t : GoType) : Except String IS := typeSchema t

-- § Scalar kinds

/-- bool has schema type `boolean`. -/
theorem typeSchema_bool : typeSchema .bool = .ok (typed "boolean") := rfl

/-- Every signed integer kind has schema type `integer`. -/
theorem typeSchema_int (b : Nat) : typeSchema (.int b) = .ok (typed "integer") := rfl

/-- Every unsigned integer kind has schema type `integer`. -/
theorem typeSchema_uint (b : Nat) : typeSchema (.uint b) = .ok (typed "integer") := rfl

/-- uintptr has schema type `integer`. -/
theorem typeSchema_uintptr : typeSchema .uintptr = .ok (typed "integer") := rfl

/-- Floating point kinds have schema type `number`. -/
theorem typeSchema_float (b : Nat) : typeSchema (.float b) = .ok (typed "number") := rfl

/-- string has schema type `string`. -/
theorem typeSchema_string : typeSchema .string = .ok (typed "string") := rfl

/-- An interface is unrestricted: the empty schema. -/
theorem typeSchema_iface : typeSchema .iface = .ok emptyS := rfl

-- § Unsupported kinds

/-- Function types are unsupported. -/
theorem typeSchema_func : (typeSchema .func).toOption = none := rfl

/-- Complex numbers are unsupported. -/
theorem typeSchema_complex (b : Nat) : (typeSchema (.complex b)).toOption = none := rfl

/-- Channels are unsupported. -/
theorem typeSchema_chan : (typeSchema .chan).toOption = none := rfl

/-- Unsafe pointers are unsupported. -/
theorem typeSchema_unsafePtr : (typeSchema .unsafePtr).toOption = none := rfl

/-- Maps whose key is not a string are unsupported. -/
theorem typeSchema_map_bad_key (k v : GoType) (h : k.isString = false) :
    (typeSchema (.map k v)).toOption = none := by
  simp [typeSchema, h, Except.toOption]

-- § Composite kinds

/-- A map with string keys is an `object` whose additional properties follow the value type. -/
theorem typeSchema_map (v : GoType) (e : IS) (h : typeSchema v = .ok e) :
    typeSchema (.map .string v) = .ok (.mk "object" none none (some e) none none none []) := by
  simp [typeSchema, GoType.isString, h]

/-- A slice is an `array` whose items follow the element type. -/
theorem typeSchema_slice (t : GoType) (i : IS) (h : typeSchema t = .ok i) :
    typeSchema (.slice t) = .ok (.mk "array" none (some i) none none none none []) := by
  simp [typeSchema, h]

/-- A Go array of length n requires exactly n items. -/
theorem typeSchema_array (n : Nat) (t : GoType) (i : IS) (h : typeSchema t = .ok i) :
    ∃ s, typeSchema (.array n t) = .ok s ∧ s.minItems = some n ∧ s.maxItems = some n ∧
      s.ty = "array" ∧ s.items = some i :=
  ⟨.mk "array" none (some i) none (some n) (some n) none [], by simp [typeSchema, h],
    rfl, rfl, rfl, rfl⟩

/-- Errors in an element type propagate to the slice. -/
theorem typeSchema_slice_error (t : GoType) (h : (typeSchema t).toOption = none) :
    (typeSchema (.slice t)).toOption = none := by
  cases hs : typeSchema t with
  | ok i => simp [hs, Except.toOption] at h
  | error e => simp [typeSchema, hs, Except.toOption]

/-- Errors in a map value type propagate to the map. -/
theorem typeSchema_map_error (v : GoType) (h : (typeSchema v).toOption = none) :
    (typeSchema (.map .string v)).toOption = none := by
  cases hs : typeSchema v with
  | ok i => simp [hs, Except.toOption] at h
  | error e => simp [typeSchema, GoType.isString, hs, Except.toOption]

/-- A struct is an `object` that disallows additional properties. -/
theorem typeSchema_struct (fs : GoFields) (s : IS) (h : typeSchema (.struct fs) = .ok s) :
    s.ty = "object" ∧ s.additional = some .falseS := by
  simp only [typeSchema] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- A struct with no visible fields has no properties and no required names. -/
theorem typeSchema_struct_empty :
    typeSchema (.struct .nil) = .ok (.mk "object" none none (some .falseS) none none none []) := rfl

/-- A field without `omitempty`/`omitzero` is required. -/
theorem typeSchema_struct_required (n : String) :
    ((typeSchema (.struct (.cons { name := n } .string .nil))).toOption.map IS.required) =
      some [n] := rfl

/-- A field marked `omitempty` is optional. -/
theorem typeSchema_struct_omitempty (n : String) :
    ((typeSchema (.struct (.cons { name := n, omitempty := true } .string .nil))).toOption.map
      IS.required) = some [] := rfl

/-- A field marked `omitzero` is optional. -/
theorem typeSchema_struct_omitzero (n : String) :
    ((typeSchema (.struct (.cons { name := n, omitzero := true } .string .nil))).toOption.map
      IS.required) = some [] := rfl

/-- A field omitted from JSON is not a property, even if its type is unsupported. -/
theorem typeSchema_struct_omitted (n : String) :
    typeSchema (.struct (.cons { name := n, omitted := true } .func .nil)) =
      typeSchema (.struct .nil) := rfl

/-- A field's property schema is the schema of its type. -/
theorem typeSchema_struct_prop (n : String) :
    ((typeSchema (.struct (.cons { name := n } .bool .nil))).toOption.map IS.props) =
      some (some [(n, typed "boolean")]) := rfl

/-- An unsupported field type makes the whole struct unsupported. -/
theorem typeSchema_struct_bad_field (n : String) :
    (typeSchema (.struct (.cons { name := n } .func .nil))).toOption = none := rfl

mutual
/-- Every required name is the name of a property. -/
theorem fieldsSchema_required_sub :
    ∀ (fs : GoFields) (ps : List (String × IS)) (req : List String),
      fieldsSchema fs = .ok (ps, req) → ∀ r ∈ req, r ∈ ps.map Prod.fst
  | .nil, ps, req, h => by
    simp [fieldsSchema] at h; intro r hr; rw [h.2] at hr; simp at hr
  | .cons info t rest, ps, req, h => by
    simp only [fieldsSchema] at h
    split at h
    · exact fieldsSchema_required_sub rest ps req h
    · split at h
      · cases h
      · split at h
        · cases h
        · next s _ ps' req' hrest =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ih := fieldsSchema_required_sub rest ps' req' hrest
          intro r hr
          split at hr
          · simp only [List.mem_cons] at hr
            rcases hr with rfl | hr
            · simp
            · simp [ih r hr]
          · simp [ih r hr]
end

-- § Pointers

/-- A pointer to a typed value also allows `null`, via `Types`. -/
theorem typeSchema_ptr_int (b : Nat) :
    typeSchema (.ptr (.int b)) = .ok (.mk "" (some ["null", "integer"]) none none none none none []) := by
  simp [typeSchema, typed, addNull, Except.map]

/-- Following several pointers is the same as following one. -/
theorem typeSchema_ptr_ptr (t : GoType) : typeSchema (.ptr (.ptr t)) = typeSchema (.ptr t) := by
  simp only [typeSchema]
  cases typeSchema t with
  | error e => rfl
  | ok s =>
    simp only [Except.map]
    cases s with
    | falseS => rfl
    | mk ty tys i a mn mx p r =>
      by_cases h : ty ≠ ""
      · simp [addNull, h]
      · simp [addNull, h]

/-- A pointer to an interface stays unrestricted: `null` is added only to typed schemas. -/
theorem typeSchema_ptr_iface : typeSchema (.ptr .iface) = .ok emptyS := rfl

/-- `addNull` keeps `Type` and `Types` mutually exclusive. -/
theorem addNull_exclusive (s : IS) (h : ¬(s.ty ≠ "" ∧ s.tys.isSome)) :
    ¬((addNull s).ty ≠ "" ∧ (addNull s).tys.isSome) := by
  cases s with
  | falseS => simp [addNull, IS.ty]
  | mk t ts i a mn mx p r =>
    by_cases ht : t ≠ ""
    · simp [addNull, ht, IS.ty]
    · simp [addNull, ht, IS.ty] at h ⊢

mutual
/-- An inferred schema never sets both `Type` and `Types`. -/
theorem typeSchema_exclusive :
    ∀ (t : GoType) (s : IS), typeSchema t = .ok s → ¬(s.ty ≠ "" ∧ s.tys.isSome)
  | .ptr t, s, h => by
    simp only [typeSchema] at h
    cases ht : typeSchema t with
    | error e => simp [ht, Except.map] at h
    | ok s' =>
      simp [ht, Except.map] at h
      rw [← h]
      exact addNull_exclusive s' (typeSchema_exclusive t s' ht)
  | .map k v, s, h => by
    simp only [typeSchema] at h
    split at h
    · split at h
      · cases h; simp [IS.tys]
      · cases h
    · cases h
  | .slice e, s, h => by
    simp only [typeSchema] at h
    split at h
    · cases h; simp [IS.tys]
    · cases h
  | .array n e, s, h => by
    simp only [typeSchema] at h
    split at h
    · cases h; simp [IS.tys]
    · cases h
  | .struct fs, s, h => by
    simp only [typeSchema] at h
    split at h
    · cases h; simp [IS.tys]
    · cases h
  | .bool, s, h | .int _, s, h | .uint _, s, h | .uintptr, s, h | .float _, s, h
  | .iface, s, h | .string, s, h => by
    simp only [typeSchema, Except.ok.injEq] at h; subst h; simp [typed, emptyS, IS.tys]
  | .complex _, s, h | .func, s, h | .chan, s, h | .unsafePtr, s, h => by
    simp [typeSchema] at h
end

/-- `For[T]` is `ForType` of `T`. -/
theorem forType_eq (t : GoType) : forType t = typeSchema t := rfl

end EinsteinOS.Infer
