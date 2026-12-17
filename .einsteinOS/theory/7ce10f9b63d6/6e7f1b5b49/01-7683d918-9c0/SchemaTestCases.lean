/-!
# MODULE: schema_test_cases
SOURCES: internal/jsonschema/schema_test.go
The acceptance cases of `TestGoRoundTrip`, `TestJSONRoundTrip` and `TestUnmarshalErrors`:
JSON (un)marshaling of schemas, including boolean schemas, the dual `type` keyword, `const`
null, integer keywords, sorted map keys and dropped unknown fields.

## Source semantics
* `TestGoRoundTrip`: marshaling then unmarshaling gives back an Equal schema for Type null,
  Types [null, number], Type string + MinLength 20, Minimum 20.0, Items integer, Const 0,
  Const nil, Const [], Const {}, Default 1 and Default null.
* `TestJSONRoundTrip`: `true` → `{}`, `false` → `{"not":{}}`, empty fields (`"type":""`,
  `"enum":null`) are omitted, `minimum` 1 and 1.0 both print as 1, `minLength` 1.0 prints as 1,
  `$vocabulary` keys come out sorted, unknown fields are dropped.
* `TestUnmarshalErrors`: a bare number is not a schema ("cannot unmarshal number"),
  `"type":1` is invalid, 1.5 for any of the eight integer keywords is "not an integer value",
  MaxInt32+1 is "out of range", 9e99 "cannot be unmarshaled", the string "1.5" "not a number".
* `json()` renders the schema, or `<jsonschema.Schema:err>` when marshaling fails.

## Form template identifiers
JSON text → JJ (rendered by render); Schema → GS; UnmarshalJSON → unmarshal (fuel-indexed);
MarshalJSON → marshal; integer.UnmarshalJSON → unInt; integer keywords → intKeys; json() → jsonOf.
-/

namespace SchemaTestCases

/-- JSON values as they appear in the test texts. -/
inductive JJ where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | dec (n : Int) (d : Nat)
  | str (s : String)
  | arr (xs : List JJ)
  | obj (kvs : List (String × JJ))

/-- The schema fields exercised by the tests. -/
structure GS where
  ty : String := ""
  types : Option (List String) := none
  enum : Option (List JJ) := none
  const : Option (Option JJ) := none
  default : Option JJ := none
  minimum : Option (Int × Nat) := none
  ints : List (String × Int) := []
  items : Option GS := none
  notS : Option GS := none
  vocabulary : Option (List (String × Bool)) := none

/-- Integer-valued keywords. -/
def intKeys : List String :=
  ["minLength", "maxLength", "minItems", "maxItems", "minProperties", "maxProperties",
   "minContains", "maxContains"]

/-- Lookup. -/
def lookupKey (k : String) : List (String × JJ) → Option JJ
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

/-- `integer.UnmarshalJSON`. -/
def unInt : JJ → Except String Int
  | .int i =>
    if i < -9223372036854775808 ∨ i ≥ 9223372036854775808 then .error "cannot be unmarshaled into an int"
    else if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok i
  | .dec n d =>
    if n % (d : Int) ≠ 0 then .error "not an integer value"
    else if n / d < -2147483648 ∨ n / d > 2147483647 then .error "integer is out of range" else .ok (n / d)
  | _ => .error "not a number"

/-- A list of JSON strings. -/
def strList : List JJ → Option (List String)
  | [] => some []
  | .str s :: r => (strList r).map (s :: ·)
  | _ => none

/-- A `$vocabulary` object. -/
def boolMap : List (String × JJ) → List (String × Bool)
  | [] => []
  | (k, .bool b) :: r => (k, b) :: boolMap r
  | _ :: r => boolMap r

/-- Integer keywords present in an object, in `intKeys` order. -/
def readInts (kvs : List (String × JJ)) : List String → Except String (List (String × Int))
  | [] => .ok []
  | k :: ks => match lookupKey k kvs with
    | none => readInts kvs ks
    | some v => match unInt v, readInts kvs ks with
      | .ok i, .ok r => .ok ((k, i) :: r)
      | .error e, _ => .error e
      | _, .error e => .error e

/-- `Schema.UnmarshalJSON`. -/
def unmarshal : Nat → JJ → Except String GS
  | 0, _ => .error "too deep"
  | _ + 1, .bool true => .ok {}
  | _ + 1, .bool false => .ok { notS := some {} }
  | f + 1, .obj kvs => do
    let (ty, types) ← match lookupKey "type" kvs with
      | none => pure ("", none)
      | some (.str s) => pure (s, none)
      | some (.arr xs) => match strList xs with
        | some l => pure ("", some l)
        | none => throw "invalid value for \"type\""
      | some _ => throw "invalid value for \"type\""
    let enum := match lookupKey "enum" kvs with
      | some (.arr xs) => some xs
      | _ => none
    let const := match lookupKey "const" kvs with
      | none => none
      | some .null => some none
      | some v => some (some v)
    let default := lookupKey "default" kvs
    let minimum := match lookupKey "minimum" kvs with
      | some (.int i) => some (i, 1)
      | some (.dec n d) => some (n, d)
      | _ => none
    let ints ← readInts kvs intKeys
    let items ← match lookupKey "items" kvs with
      | none => pure none
      | some v => (unmarshal f v).map some
    let notS ← match lookupKey "not" kvs with
      | none => pure none
      | some v => (unmarshal f v).map some
    let vocabulary := match lookupKey "$vocabulary" kvs with
      | some (.obj m) => some (boolMap m)
      | _ => none
    pure { ty, types, enum, const, default, minimum, ints, items, notS, vocabulary }
  | _ + 1, .int _ => .error "cannot unmarshal number into Go value of type jsonschema.Schema"
  | _ + 1, .dec _ _ => .error "cannot unmarshal number into Go value of type jsonschema.Schema"
  | _ + 1, _ => .error "cannot unmarshal into Go value of type jsonschema.Schema"

/-- Sorted insertion by key. -/
def insertKey (p : String × Bool) : List (String × Bool) → List (String × Bool)
  | [] => [p]
  | q :: r => if decide (p.1.data < q.1.data) then p :: q :: r else q :: insertKey p r

/-- encoding/json sorts map keys. -/
def sortKeys : List (String × Bool) → List (String × Bool)
  | [] => []
  | p :: r => insertKey p (sortKeys r)

/-- A float that is integral is printed as an integer. -/
def numJ (n : Int) (d : Nat) : JJ := if n % (d : Int) = 0 then .int (n / d) else .dec n d

/-- `Schema.MarshalJSON` (empty fields omitted). -/
def marshal : GS → JJ
  | ⟨ty, types, enum, const, default, minimum, ints, items, notS, vocabulary⟩ =>
    .obj (
      (if ty ≠ "" then [("type", .str ty)] else match types with
        | some l => [("type", .arr (l.map .str))]
        | none => []) ++
      (match vocabulary with
        | some m => [("$vocabulary", .obj ((sortKeys m).map fun p => (p.1, .bool p.2)))]
        | none => []) ++
      (match enum with | some xs => [("enum", .arr xs)] | none => []) ++
      (match const with
        | some none => [("const", .null)]
        | some (some v) => [("const", v)]
        | none => []) ++
      (match default with | some v => [("default", v)] | none => []) ++
      (match minimum with | some (n, d) => [("minimum", numJ n d)] | none => []) ++
      ints.map (fun p => (p.1, .int p.2)) ++
      (match items with | some s => [("items", marshal s)] | none => []) ++
      (match notS with | some s => [("not", marshal s)] | none => []))

mutual
/-- JSON text. -/
def render : JJ → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int i => toString i
  | .dec n d => toString n ++ "/" ++ toString d
  | .str s => "\"" ++ s ++ "\""
  | .arr xs => "[" ++ renderList xs ++ "]"
  | .obj kvs => "{" ++ renderObj kvs ++ "}"
/-- Array items. -/
def renderList : List JJ → String
  | [] => ""
  | [x] => render x
  | x :: xs => render x ++ "," ++ renderList xs
/-- Object members. -/
def renderObj : List (String × JJ) → String
  | [] => ""
  | [(k, v)] => "\"" ++ k ++ "\":" ++ render v
  | (k, v) :: r => "\"" ++ k ++ "\":" ++ render v ++ "," ++ renderObj r
end

/-- Unmarshal then re-marshal to text (the body of TestJSONRoundTrip). -/
def roundText (j : JJ) : Except String String := (unmarshal 10 j).map (render ∘ marshal)

/-- Marshal then unmarshal (the body of TestGoRoundTrip). -/
def goRound (s : GS) : Except String GS := unmarshal 10 (marshal s)

/-- Equality of results for `Except` values. -/
def sameGS : Except String GS → GS → Prop
  | .ok g, s => g = s
  | .error _, _ => False

-- § TestGoRoundTrip

/-- `{Type: "null"}` round-trips. -/
theorem go_type_null : sameGS (goRound { ty := "null" }) { ty := "null" } := by rfl
/-- `{Types: ["null", "number"]}` round-trips. -/
theorem go_types : sameGS (goRound { types := some ["null", "number"] }) { types := some ["null", "number"] } := by rfl
/-- `{Type: "string", MinLength: 20}` round-trips. -/
theorem go_minLength :
    sameGS (goRound { ty := "string", ints := [("minLength", 20)] }) { ty := "string", ints := [("minLength", 20)] } := by rfl
/-- `{Minimum: 20.0}` round-trips. -/
theorem go_minimum : sameGS (goRound { minimum := some (20, 1) }) { minimum := some (20, 1) } := by rfl
/-- `{Items: {Type: "integer"}}` round-trips. -/
theorem go_items : sameGS (goRound { items := some { ty := "integer" } }) { items := some { ty := "integer" } } := by rfl
/-- `{Const: 0}` round-trips. -/
theorem go_const_0 : sameGS (goRound { const := some (some (.int 0)) }) { const := some (some (.int 0)) } := by rfl
/-- `{Const: nil}` round-trips: "Setting Const to a pointer to null will marshal properly"
and the special unmarshal case restores the pointer to nil. -/
theorem go_const_nil : sameGS (goRound { const := some none }) { const := some none } := by rfl
/-- `{Const: []int{}}` round-trips. -/
theorem go_const_arr : sameGS (goRound { const := some (some (.arr [])) }) { const := some (some (.arr [])) } := by rfl
/-- `{Const: map[string]any{}}` round-trips. -/
theorem go_const_obj : sameGS (goRound { const := some (some (.obj [])) }) { const := some (some (.obj [])) } := by rfl
/-- `{Default: 1}` round-trips. -/
theorem go_default_1 : sameGS (goRound { default := some (.int 1) }) { default := some (.int 1) } := by rfl
/-- `{Default: null}` round-trips (a RawMessage keeps "null"). -/
theorem go_default_null : sameGS (goRound { default := some .null }) { default := some .null } := by rfl

-- § TestJSONRoundTrip

/-- "boolean schemas become object schemas": `true` → `{}`. -/
theorem json_true : roundText (.bool true) = .ok "{}" := by rfl
/-- `false` → `{"not":{}}`. -/
theorem json_false : roundText (.bool false) = .ok "{\"not\":{}}" := by rfl
/-- "empty fields are omitted": `{"type":"", "enum":null}` → `{}`. -/
theorem json_empty_fields : roundText (.obj [("type", .str ""), ("enum", .null)]) = .ok "{}" := by rfl
/-- `{"minimum":1}` → `{"minimum":1}`. -/
theorem json_minimum_int : roundText (.obj [("minimum", .int 1)]) = .ok "{\"minimum\":1}" := by rfl
/-- "floating-point integers lose their fractional part": `{"minimum":1.0}` → `{"minimum":1}`. -/
theorem json_minimum_float : roundText (.obj [("minimum", .dec 10 10)]) = .ok "{\"minimum\":1}" := by rfl
/-- "some floats are unmarshaled into ints": `{"minLength":1.0}` → `{"minLength":1}`. -/
theorem json_minLength_float : roundText (.obj [("minLength", .dec 10 10)]) = .ok "{\"minLength\":1}" := by rfl
/-- "map keys are sorted": `$vocabulary` b,a → a,b. -/
theorem json_vocab_sorted :
    roundText (.obj [("$vocabulary", .obj [("b", .bool true), ("a", .bool false)])]) =
    .ok "{\"$vocabulary\":{\"a\":false,\"b\":true}}" := by rfl
/-- "unknown fields are dropped, unfortunately": `{"unk":0}` → `{}`. -/
theorem json_unknown_dropped : roundText (.obj [("unk", .int 0)]) = .ok "{}" := by rfl

-- § TestUnmarshalErrors

/-- `1`: "cannot unmarshal number". -/
theorem err_number :
    unmarshal 10 (.int 1) = .error "cannot unmarshal number into Go value of type jsonschema.Schema" := rfl

/-- `{"type":1}`: "invalid value for "type"". -/
theorem err_type : (unmarshal 10 (.obj [("type", .int 1)])).toOption.isNone = true ∧
    (match unmarshal 10 (.obj [("type", .int 1)]) with
      | .error e => e = "invalid value for \"type\"" | .ok _ => False) := by
  constructor <;> rfl

/-- The error of a failed unmarshal. -/
def errOf (r : Except String GS) : Option String :=
  match r with
  | .error e => some e
  | .ok _ => none

/-- `{"<k>":1.5}` for each of the eight integer keywords: "not an integer value". -/
theorem err_not_integer :
    intKeys.all (fun k => errOf (unmarshal 10 (.obj [(k, .dec 15 10)])) == some "not an integer value") = true := by
  decide

/-- `{"maxContains": MaxInt32+1}`: "out of range". -/
theorem err_out_of_range :
    errOf (unmarshal 10 (.obj [("maxContains", .int 2147483648)])) = some "integer is out of range" := by
  decide

/-- `{"minLength":9e99}`: "cannot be unmarshaled". -/
theorem err_too_big :
    errOf (unmarshal 10 (.obj [("minLength", .int 9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)])) =
    some "cannot be unmarshaled into an int" := by
  decide

/-- `{"minLength":"1.5"}`: "not a number". -/
theorem err_not_a_number :
    errOf (unmarshal 10 (.obj [("minLength", .str "1.5")])) = some "not a number" := by decide

-- § helpers

/-- `json()`: the marshaled text, or `<jsonschema.Schema:err>` on failure. -/
def jsonOf : Except String String → String
  | .ok t => t
  | .error e => "<jsonschema.Schema:" ++ e ++ ">"

/-- json() of a marshalable schema is its text. -/
theorem jsonOf_ok : jsonOf (.ok "{}") = "{}" := rfl
/-- json() of a failing schema is the diagnostic form. -/
theorem jsonOf_err (e : String) : jsonOf (.error e) = "<jsonschema.Schema:" ++ e ++ ">" := rfl

end SchemaTestCases
