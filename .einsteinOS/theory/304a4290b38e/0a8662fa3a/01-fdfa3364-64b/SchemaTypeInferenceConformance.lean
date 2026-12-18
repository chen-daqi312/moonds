/-!
# MODULE: schema_type_inference_conformance
SOURCES: internal/jsonschema/infer_test.go
TestForType: the schemas inferred for string, ints, float64, bool, map[string]int, map[string]any, the tagged struct and struct{X, Y int}. Each test case of the Go test file is a theorem here, over the same model as the
module for internal/jsonschema/infer.go (definitions repeated so the file checks on its own).

## Source semantics
The expected results asserted by internal/jsonschema/infer_test.go, each stated as a theorem and proved by
evaluation in the kernel.

## Form template identifiers
reflect.Type → `GoType` (struct fields → `Fields`); *Schema result → `Out`;
typeSchema/ForType/For → `typeSchema`; struct field loop → `fieldsSchema`;
falseSchema → `Out.falseS`; allowNull rewrite → `Out.nullable`.
-/

namespace SchemaTypeInferenceConformance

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

/-- The TestForType struct: `F int "f"`, `G []float64`, `P *bool`, `Skip "-"`,
`NoSkip ",omitempty"`, two unexported fields. -/
def testStruct : GoType := .strct <|
  .cons "f" false false .int <| .cons "G" false false (.slice .float) <|
  .cons "P" false false (.ptr .bool) <| .cons "Skip" true false .string <|
  .cons "NoSkip" false true .string <| .cons "unexported" true false .float <|
  .cons "No" true false .int .nil

-- § Test cases

/-- `*bool` is `{types: ["null","boolean"]}` (the P field of TestForType). -/
theorem infer_ptr_bool : (typeSchema (.ptr .bool)).toOption.map Out.types = some (some ["null", "boolean"]) := rfl

/-- Its required properties are f, G, P. -/
theorem test_struct_required : (typeSchema testStruct).toOption.map Out.required = some ["f", "G", "P"] := rfl

/-- Its properties are f, G, P, NoSkip. -/
theorem test_struct_props : (typeSchema testStruct).toOption.map (fun o => o.props.map (·.1)) =
    some ["f", "G", "P", "NoSkip"] := rfl

/-- `G` gets `{type: "array", items: {type: "number"}}`. -/
theorem test_struct_G : (typeSchema testStruct).toOption.map
    (fun o => (o.props.lookup "G").map (fun g => (g.type?, g.items.map Out.type?))) =
    some (some (some "array", some (some "number"))) := rfl

/-- "no sharing": `struct{X, Y int}` gives X and Y each their own integer schema. -/
theorem test_no_sharing : (typeSchema (.strct (.cons "X" false false .int (.cons "Y" false false .int .nil)))).toOption.map
    (fun o => (o.props.map (fun p => (p.1, p.2.type?)), o.required)) =
    some ([("X", some "integer"), ("Y", some "integer")], ["X", "Y"]) := rfl

/-- `map[string]any` gets additionalProperties = the empty schema. -/
theorem test_anymap : (typeSchema (.map .string .iface)).toOption.map (fun o => o.addl.map Out.type?) =
    some (some none) := rfl

/-- `map[string]int` gets additionalProperties = `{type: "integer"}`. -/
theorem test_intmap : (typeSchema (.map .string .int)).toOption.map (fun o => o.addl.map Out.type?) =
    some (some (some "integer")) := rfl

end SchemaTypeInferenceConformance
