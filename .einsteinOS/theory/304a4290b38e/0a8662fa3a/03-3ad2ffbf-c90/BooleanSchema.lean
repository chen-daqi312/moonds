/-!
# MODULE: boolean_schema
SOURCES: internal/jsonschema/testdata/draft2020-12/boolean_schema.json
JSON Schema boolean schemas: `true` validates every instance unconditionally;
`false` rejects every instance unconditionally.

## Source semantics
- BoolSchema(true)  : ∀ v : J, boolValid true  v = true   (§ JSON Schema Core 4.3.2)
- BoolSchema(false) : ∀ v : J, boolValid false v = false
- Neither schema inspects the instance value; the result is purely the schema literal.

## Form template identifiers
boolean_true  → SchemaExpr.BoolTrue
boolean_false → SchemaExpr.BoolFalse
J.null        → JsonVal.Null
J.bool        → JsonVal.Bool
J.int         → JsonVal.Int
J.str         → JsonVal.Str
J.arr         → JsonVal.Arr
J.obj         → JsonVal.Obj
-/

-- § Core JSON value type

/-- A JSON value. Integer-valued numbers (whether written `2` or `2.0`) use `J.int`;
    non-integral fractions use `J.frac n d` representing `n/d` (d is the literal denominator). -/
inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J   -- n/d  (d ≥ 2 by convention)
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J


-- § Boolean schema: the entire validation is a constant function of the schema literal

/-- `boolValid s _` returns `s` for every instance, capturing the semantics of boolean schemas. -/
def boolValid (s : Bool) (_ : J) : Bool := s

-- § Tests: boolean schema 'true'

/-- boolean schema 'true' — number is valid -/
theorem bool_true_number_valid :
    boolValid true (J.int 1) = true := rfl

/-- boolean schema 'true' — string is valid -/
theorem bool_true_string_valid :
    boolValid true (J.str "foo") = true := rfl

/-- boolean schema 'true' — boolean true is valid -/
theorem bool_true_boolTrue_valid :
    boolValid true (J.bool true) = true := rfl

/-- boolean schema 'true' — boolean false is valid -/
theorem bool_true_boolFalse_valid :
    boolValid true (J.bool false) = true := rfl

/-- boolean schema 'true' — null is valid -/
theorem bool_true_null_valid :
    boolValid true J.null = true := rfl

/-- boolean schema 'true' — object is valid -/
theorem bool_true_object_valid :
    boolValid true (J.obj [("foo", J.str "bar")]) = true := rfl

/-- boolean schema 'true' — empty object is valid -/
theorem bool_true_emptyObject_valid :
    boolValid true (J.obj []) = true := rfl

/-- boolean schema 'true' — array is valid -/
theorem bool_true_array_valid :
    boolValid true (J.arr [J.str "foo"]) = true := rfl

/-- boolean schema 'true' — empty array is valid -/
theorem bool_true_emptyArray_valid :
    boolValid true (J.arr []) = true := rfl

-- § Tests: boolean schema 'false'

/-- boolean schema 'false' — number is invalid -/
theorem bool_false_number_invalid :
    boolValid false (J.int 1) = false := rfl

/-- boolean schema 'false' — string is invalid -/
theorem bool_false_string_invalid :
    boolValid false (J.str "foo") = false := rfl

/-- boolean schema 'false' — boolean true is invalid -/
theorem bool_false_boolTrue_invalid :
    boolValid false (J.bool true) = false := rfl

/-- boolean schema 'false' — boolean false is invalid -/
theorem bool_false_boolFalse_invalid :
    boolValid false (J.bool false) = false := rfl

/-- boolean schema 'false' — null is invalid -/
theorem bool_false_null_invalid :
    boolValid false J.null = false := rfl

/-- boolean schema 'false' — object is invalid -/
theorem bool_false_object_invalid :
    boolValid false (J.obj [("foo", J.str "bar")]) = false := rfl

/-- boolean schema 'false' — empty object is invalid -/
theorem bool_false_emptyObject_invalid :
    boolValid false (J.obj []) = false := rfl

/-- boolean schema 'false' — array is invalid -/
theorem bool_false_array_invalid :
    boolValid false (J.arr [J.str "foo"]) = false := rfl

/-- boolean schema 'false' — empty array is invalid -/
theorem bool_false_emptyArray_invalid :
    boolValid false (J.arr []) = false := rfl
