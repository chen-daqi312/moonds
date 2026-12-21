/-!
# MODULE: inference_test_cases
SOURCES: internal/jsonschema/infer_test.go
The table-driven cases of `TestForType`: the schema inferred for scalars, maps and
structs must equal the expected schema (ignoring unexported fields), and every
inferred schema must resolve.

## Source semantics
* `forType[T]` panics on inference error; each case compares `got` to `want`.
* string/int/int16/float64/bool give single-typed schemas (the case named "uint32"
  actually infers `int16`, and still expects "integer").
* `map[string]int` → object with integer additionalProperties; `map[string]any` → object
  with an empty additionalProperties schema.
* The struct case: `f` (renamed int), `G` ([]float64), `P` (*bool, nullable), `NoSkip`
  (omitempty, not required); `Skip` (`json:"-"`) and unexported fields are absent;
  required = f, G, P; additionalProperties = {not:{}}.
* "no sharing": `struct{X, Y int}` gives two separate integer property schemas.
* Every inferred schema resolves: in particular Type and Types are never both set,
  which `basicChecks` would reject.

## Form template identifiers
* `forType[T]` → `typeSchema` on `GoTy`, `*jsonschema.Schema` → `S`
* `Resolve` precondition used here → `typesExclusive`
-/

namespace EinsteinOS.InferenceTests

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


mutual
/-- Type and Types are never both set, anywhere in the schema (the `basicChecks` part of Resolve). -/
def typesExclusive : S → Bool
  | .mk t ts i a p _ _ _ _ => !(t ≠ [] && ts ≠ []) && optExclusive i && optExclusive a && listExclusive p
/-- On an optional subschema. -/
def optExclusive : Option S → Bool
  | none => true
  | some s => typesExclusive s
/-- On property subschemas. -/
def listExclusive : List (Str × S) → Bool
  | [] => true
  | (_, s) :: r => typesExclusive s && listExclusive r
end

/-- The struct of the "struct" case. -/
def caseStruct : GoTy :=
  .struct_ (.cons ['f'] false false .int
    (.cons ['G'] false false (.slice .float64)
    (.cons ['P'] false false (.ptr .bool)
    (.cons "Skip".toList true false .string
    (.cons "NoSkip".toList false true .string
    (.cons "unexported".toList true false .float64
    (.cons ['N', 'o'] true false .int .nil)))))))

-- § scalar cases

/-- case "string". -/
theorem case_string : typeSchema .string = .ok (.ofType "string".toList) := rfl

/-- case "int". -/
theorem case_int : typeSchema .int = .ok (.ofType "integer".toList) := rfl

/-- case "int16". -/
theorem case_int16 : typeSchema .int16 = .ok (.ofType "integer".toList) := rfl

/-- case "uint32" (which, as written, infers int16). -/
theorem case_uint32 : typeSchema .int16 = .ok (.ofType "integer".toList) ∧
    typeSchema .uint32 = .ok (.ofType "integer".toList) := ⟨rfl, rfl⟩

/-- case "float64". -/
theorem case_float64 : typeSchema .float64 = .ok (.ofType "number".toList) := rfl

/-- case "bool". -/
theorem case_bool : typeSchema .bool = .ok (.ofType "boolean".toList) := rfl

-- § map cases

/-- case "intmap". -/
theorem case_intmap :
    typeSchema (.map .string .int) =
      .ok (.mk "object".toList [] none (some (.ofType "integer".toList)) [] [] none none false) := rfl

/-- case "anymap". -/
theorem case_anymap :
    typeSchema (.map .string .iface) = .ok (.mk "object".toList [] none (some .empty) [] [] none none false) := rfl

-- § struct cases

/-- case "struct": properties f, G, P, NoSkip; required f, G, P; closed. -/
theorem case_struct :
    typeSchema caseStruct = .ok (.mk "object".toList [] none (some .falseS)
      [(['f'], .ofType "integer".toList),
       (['G'], .mk "array".toList [] (some (.ofType "number".toList)) none [] [] none none false),
       (['P'], .mk [] ["null".toList, "boolean".toList] none none [] [] none none false),
       ("NoSkip".toList, .ofType "string".toList)]
      [['f'], ['G'], ['P']] none none false) := rfl

/-- case "no sharing": X and Y each get their own integer schema, both required. -/
theorem case_no_sharing :
    typeSchema (.struct_ (.cons ['X'] false false .int (.cons ['Y'] false false .int .nil))) =
      .ok (.mk "object".toList [] none (some .falseS)
        [(['X'], .ofType "integer".toList), (['Y'], .ofType "integer".toList)] [['X'], ['Y']] none none false) := rfl

-- § all cases resolve

/-- Every case's schema passes the Type/Types exclusivity check of Resolve. -/
theorem cases_resolve :
    (typeSchema .string).map typesExclusive = .ok true ∧
    (typeSchema .int).map typesExclusive = .ok true ∧
    (typeSchema (GoTy.map .string .int)).map typesExclusive = .ok true ∧
    (typeSchema (GoTy.map .string .iface)).map typesExclusive = .ok true ∧
    (typeSchema caseStruct).map typesExclusive = .ok true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Pointer post-processing alone always yields Type/Types exclusivity at the top. -/
theorem nullable_exclusive (s : S) : (match nullable s with | .mk t ts .. => !(t ≠ [] && ts ≠ [])) = true := by
  cases s with
  | mk t ts i a p r mn mx ne =>
    by_cases h : t = []
    · simp [nullable, h]
    · simp [nullable, h]

end EinsteinOS.InferenceTests
