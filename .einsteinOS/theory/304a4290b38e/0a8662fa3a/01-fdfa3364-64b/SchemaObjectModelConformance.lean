/-!
# MODULE: schema_object_model_conformance
SOURCES: internal/jsonschema/schema_test.go
TestGoRoundTrip, TestJSONRoundTrip and TestUnmarshalErrors: type and boolean-schema round trips, null const, and integer-keyword parsing errors. Each test case of the Go test file is a theorem here, over the same model as the
module for internal/jsonschema/schema.go (definitions repeated so the file checks on its own).

## Source semantics
The expected results asserted by internal/jsonschema/schema_test.go, each stated as a theorem and proved by
evaluation in the kernel.

## Form template identifiers
Schema(core flags) → `Flags`; basicChecks → `basicChecks`; MarshalJSON's type field →
`marshalType`; UnmarshalJSON → `unmarshalTop` / `unmarshalType`; integer.UnmarshalJSON →
`unmarshalInt`; String → `describe`; every/everyChild/all → `every` / `allOf`
over `STree`/`SForest`; Ptr → `ptr`.
-/

namespace SchemaObjectModelConformance

deriving instance DecidableEq for Except

-- § Mutually exclusive keywords

/-- The fields that `basicChecks` looks at. -/
structure Flags where
  type? : Option String := none
  types : Option (List String) := none
  defs : Option (List String) := none
  definitions : Option (List String) := none
deriving DecidableEq, Repr

/-- `basicChecks`. -/
def basicChecks (s : Flags) : Except String Unit :=
  if s.type?.isSome ∧ s.types.isSome then .error "both Type and Types are set; at most one should be"
  else if s.defs.isSome ∧ s.definitions.isSome then .error "both Defs and Definitions are set; at most one should be"
  else .ok ()

-- § The "type" keyword

/-- JSON forms of the "type" keyword. -/
inductive TypeJson where
  | str (s : String) | arr (ss : List String) | other
deriving DecidableEq, Repr

/-- MarshalJSON: Type as a string, Types as an array, else omitted; inherits basicChecks. -/
def marshalType (s : Flags) : Except String (Option TypeJson) :=
  match basicChecks s with
  | .error e => .error e
  | .ok () => match s.type?, s.types with
    | some t, _ => if t = "" then .ok (s.types.map .arr) else .ok (some (.str t))
    | none, some ts => .ok (some (.arr ts))
    | none, none => .ok none

/-- UnmarshalJSON of "type": `"` ⇒ Type, `[` ⇒ Types, otherwise an error. -/
def unmarshalType : Option TypeJson → Except String Flags
  | none => .ok {}
  | some (.str s) => .ok { type? := if s = "" then none else some s }
  | some (.arr ss) => .ok { types := some ss }
  | some .other => .error "invalid value for \"type\""

-- § Boolean schemas

/-- The part of a schema a boolean reads into: whether it has `not: {}`. -/
inductive BoolRead where
  | emptySchema | falseSchema
deriving DecidableEq, Repr

/-- "A JSON boolean is a valid schema": true ↦ empty, false ↦ {not:{}}. -/
def unmarshalBool (b : Bool) : BoolRead := if b then .emptySchema else .falseSchema

-- § Const

/-- What `unmarshalAnyPtr` produces: absent, pointer to null, or pointer to a value. -/
inductive ConstRead where
  | absent | ptrToNull | ptrTo (v : String)
deriving DecidableEq, Repr

/-- `unmarshalAnyPtr`: empty raw ⇒ absent; `null` ⇒ pointer to nil; else the value. -/
def unmarshalConst (raw : Option String) : ConstRead :=
  match raw with
  | none => .absent
  | some r => if r = "null" then .ptrToNull else .ptrTo r

-- § Integer-valued keywords

/-- JSON number literals as `integer.UnmarshalJSON` sees them. -/
inductive NumLit where
  | intLit (i : Int)                   -- no decimal point, fits int64
  | decLit (num : Int) (den : Nat)     -- has a decimal point; value num/den
  | bigLit                             -- no decimal point, does not fit int64 (9e99)
  | strLit (hasDot : Bool)             -- a JSON string; whether it contains '.' ("1.5")
  | nullLit                            -- empty data
deriving DecidableEq, Repr

/-- `integer.UnmarshalJSON`. -/
def unmarshalInt : NumLit → Except String (Option Int)
  | .nullLit => .ok none
  | .strLit dot => if dot then .error "not a number" else .error "cannot be unmarshaled into an int"
  | .bigLit => .error "cannot be unmarshaled into an int"
  | .decLit n d =>
    if d = 0 then .error "not a number"
    else if n % (d : Int) ≠ 0 then .error "not an integer value"
    else let i := n / d
      if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok (some i)
  | .intLit i => if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok (some i)

-- § Test cases

/-- `{"type":1}` is rejected (TestUnmarshalErrors). -/
theorem unmarshal_type_number : unmarshalType (some .other) = .error "invalid value for \"type\"" := rfl

/-- Several types round-trip (`{Types: {"null","number"}}` in TestGoRoundTrip). -/
theorem roundtrip_types (ts : List String) :
    (marshalType { types := some ts }) >>= unmarshalType = .ok { types := some ts } := by
  simp [marshalType, basicChecks, unmarshalType, bind, Except.bind]

/-- `{"type":""}` reads as no type, so it is omitted when written back (`{}`). -/
theorem empty_type_omitted :
    ((unmarshalType (some (.str ""))) >>= marshalType) = .ok none := by
  simp [unmarshalType, marshalType, basicChecks, bind, Except.bind]

/-- `true` is the empty schema, which validates everything (written back as `{}`). -/
theorem true_is_empty : unmarshalBool true = .emptySchema := rfl

/-- `false` is the schema that validates nothing (written back as `{"not":{}}`). -/
theorem false_is_not_empty : unmarshalBool false = .falseSchema := rfl

/-- A JSON null const becomes a pointer to nil, not a nil pointer, so it round-trips. -/
theorem const_null : unmarshalConst (some "null") = .ptrToNull := rfl

/-- `{"minLength":1.0}` reads as 1 ("some floats are unmarshaled into ints"). -/
theorem int_one_point_zero : unmarshalInt (.decLit 10 10) = .ok (some 1) := by decide

/-- `{"minLength":1.5}` is "not an integer value" (all eight integer keywords). -/
theorem int_one_point_five : unmarshalInt (.decLit 15 10) = .error "not an integer value" := by decide

/-- MaxInt32+1 is "out of range" ("Ensure behavior is the same on both 32-bit and 64-bit"). -/
theorem int_out_of_range : unmarshalInt (.intLit 2147483648) = .error "integer is out of range" := by decide

/-- `{"minLength":9e99}`: "cannot be unmarshaled". -/
theorem int_huge : unmarshalInt .bigLit = .error "cannot be unmarshaled into an int" := rfl

/-- `{"minLength":"1.5"}`: "not a number". -/
theorem int_string : unmarshalInt (.strLit true) = .error "not a number" := rfl

end SchemaObjectModelConformance
