/-!
# MODULE: schema_round_trip_tests
SOURCES: internal/jsonschema/schema_test.go
JSON (un)marshaling of schemas as exercised by the tests: Go values round-trip through
JSON (`TestGoRoundTrip`), JSON texts normalize to fixed forms (`TestJSONRoundTrip`),
malformed inputs produce the documented errors (`TestUnmarshalErrors`), and the
`json`/`jsonIndent` debugging helpers print schemas.

## Source semantics
* Go round trip: `{Type: null}`, `{Types: [null, number]}`, `{Type: string, MinLength: 20}`,
  `{Minimum: 20.0}`, `{Items: {Type: integer}}`, `Const` of 0 / nil / `[]` / `{}`, and
  `Default` of 1 / null all survive Marshal then Unmarshal (up to `Equal`).
* JSON round trip: `true` → `{}`; `false` → `{"not":{}}`; empty `type` and null `enum` are
  omitted; `1.0` prints as `1`; integer keywords given as `1.0` print as `1`; `$vocabulary`
  keys are printed sorted; unknown keys are dropped.
* Errors: a bare number cannot be unmarshaled into a schema; a non-string/array `type` is
  invalid; integer keywords reject fractions ("not an integer value"), int32 overflow
  ("out of range"), integer-form literals too large for int64 ("cannot be unmarshaled"),
  and strings with a dot ("not a number").
* `json()` falls back to `<jsonschema.Schema:err>` when marshaling fails.

## Form template identifiers
* JSON AST → `J` (numbers carry `hasDot`/`intLit` lexical flags), schema subset → `Sc`
* `Schema.MarshalJSON` → `marshal`, `Schema.UnmarshalJSON` → `unmarshal` (fuel), text → `print`
* `integer.UnmarshalJSON` → `unInt`, `Equal` for the round trip → structural equality
-/

namespace EinsteinOS.RoundTripTests

abbrev Str := List Char

-- § JSON

/-- A JSON value as decoded; numbers are n/d with lexical flags. -/
inductive J where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat) (hasDot : Bool) (intLit : Bool)
  | str (s : Str)
  | arr (xs : List J)
  | obj (kvs : List (Str × J))

/-- Is `c` in `s`? -/
def containsStr (s pat : Str) : Bool :=
  (List.range (s.length + 1)).any fun i => (s.drop i).take pat.length == pat

/-- Decimal digits of a natural number. -/
def digits (n : Nat) : Str :=
  let rec go : Nat → Nat → Str → Str
    | 0, _, acc => acc
    | f + 1, m, acc => if m < 10 then Char.ofNat (48 + m) :: acc else go f (m / 10) (Char.ofNat (48 + m % 10) :: acc)
  go (n + 1) n []

/-- Print an integral number (non-integral ones are printed as n/d, unused by the tests). -/
def printNum (n : Int) (d : Nat) : Str :=
  let q := if n % (d : Int) = 0 then n / (d : Int) else n
  let s := (if q < 0 then ['-'] else []) ++ digits q.natAbs
  if n % (d : Int) = 0 then s else s ++ '/' :: digits d

/-- Quote a string. -/
def quote (s : Str) : Str := '"' :: s ++ ['"']

mutual
/-- `json.Marshal` text of a value. -/
def print : J → Str
  | .null => "null".toList
  | .bool b => if b then "true".toList else "false".toList
  | .num n d _ _ => printNum n d
  | .str s => quote s
  | .arr xs => '[' :: printL xs ++ [']']
  | .obj kvs => '{' :: printO kvs ++ ['}']
/-- Array items. -/
def printL : List J → Str
  | [] => []
  | [x] => print x
  | x :: xs => print x ++ ',' :: printL xs
/-- Object members. -/
def printO : List (Str × J) → Str
  | [] => []
  | [(k, v)] => quote k ++ ':' :: print v
  | (k, v) :: r => quote k ++ ':' :: print v ++ ',' :: printO r
end

-- § schemas

/-- The schema fields the tests exercise. -/
inductive Sc where
  | mk (type : Str) (types : Option (List Str)) (minLength : Option Int) (minimum : Option (Int × Nat))
       (items : Option Sc) (not_ : Option Sc) (const : Option J) (default : Option J)
       (vocab : Option (List (Str × Bool)))

/-- The empty schema. -/
def Sc.empty : Sc := .mk [] none none none none none none none none

/-- Lexicographic key order. -/
def keyLe : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a = b then keyLe r s else a.toNat < b.toNat

/-- Insert by key. -/
def ins {β} (e : Str × β) : List (Str × β) → List (Str × β)
  | [] => [e]
  | x :: xs => if keyLe e.1 x.1 then e :: x :: xs else x :: ins e xs

/-- Sort by key (map keys are marshaled sorted). -/
def sortKeys {β} : List (Str × β) → List (Str × β)
  | [] => []
  | e :: es => ins e (sortKeys es)

mutual
/-- `MarshalJSON`: "type" first, then the other fields in struct order, omitting empty ones. -/
def marshal : Sc → J
  | .mk t ts ml mn it nt c d v =>
    .obj (
      (if t ≠ [] then [("type".toList, J.str t)] else match ts with
        | some l => [("type".toList, J.arr (l.map J.str))]
        | none => []) ++
      (match v with | some m => [("$vocabulary".toList, J.obj ((sortKeys m).map fun p => (p.1, J.bool p.2)))] | none => []) ++
      (match d with | some x => [("default".toList, x)] | none => []) ++
      (match c with | some x => [("const".toList, x)] | none => []) ++
      (match mn with | some q => [("minimum".toList, J.num q.1 q.2 false true)] | none => []) ++
      (match ml with | some i => [("minLength".toList, J.num i 1 false true)] | none => []) ++
      marshalOpt "items".toList it ++ marshalOpt "not".toList nt)
/-- An optional subschema field (omitted when nil). -/
def marshalOpt (k : Str) : Option Sc → List (Str × J)
  | none => []
  | some s => [(k, marshal s)]
end

/-- `integer.UnmarshalJSON`. -/
def unInt : J → Except Str Int
  | .num n d hasDot intLit =>
    if hasDot then
      if n % (d : Int) ≠ 0 then .error "not an integer value".toList
      else let i := n / (d : Int)
        if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range".toList else .ok i
    else if !intLit ∨ n < -9223372036854775808 ∨ n > 9223372036854775807 then
      .error "cannot be unmarshaled into an int".toList
    else if n < -2147483648 ∨ n > 2147483647 then .error "integer is out of range".toList
    else .ok n
  | .str s => if s.contains '.' then .error "not a number".toList else .error "cannot be unmarshaled into an int".toList
  | _ => .error "cannot be unmarshaled into an int".toList

/-- Booleans of a `$vocabulary` object. -/
def vocabOf : List (Str × J) → List (Str × Bool)
  | [] => []
  | (k, .bool b) :: r => (k, b) :: vocabOf r
  | _ :: r => vocabOf r

/-- Sequence an optional decoding. -/
def optE {α β} (o : Option α) (f : α → Except Str β) : Except Str (Option β) :=
  match o with
  | none => .ok none
  | some a => (f a).map some

/-- `UnmarshalJSON`, with fuel for nested schemas. -/
def unmarshal : Nat → J → Except Str Sc
  | 0, _ => .error "depth".toList
  | _ + 1, .bool true => .ok .empty
  | _ + 1, .bool false => .ok (.mk [] none none none none (some .empty) none none none)
  | f + 1, .obj kvs => do
    let (t, ts) ← match kvs.lookup "type".toList with
      | none => pure ([], none)
      | some (.str s) => pure (s, none)
      | some (.arr xs) => pure ([], some (xs.filterMap fun x => match x with | .str s => some s | _ => none))
      | some _ => throw "invalid value for \"type\"".toList
    let ml ← optE (kvs.lookup "minLength".toList) unInt
    let mn ← optE (kvs.lookup "minimum".toList) fun x => match x with
      | .num n d _ _ => pure (n, d)
      | _ => throw "cannot unmarshal into float64".toList
    let it ← optE (kvs.lookup "items".toList) (unmarshal f)
    let nt ← optE (kvs.lookup "not".toList) (unmarshal f)
    let v := (kvs.lookup "$vocabulary".toList).bind fun x => match x with
      | .obj m => some (vocabOf m)
      | _ => none
    pure (.mk t ts ml mn it nt (kvs.lookup "const".toList) (kvs.lookup "default".toList) v)
  | _ + 1, .num .. => .error "json: cannot unmarshal number into Go value of type jsonschema.schemaWithoutMethods".toList
  | _ + 1, _ => .error "json: cannot unmarshal into Go value of type jsonschema.schemaWithoutMethods".toList

/-- Marshal → text → (decode) → unmarshal: the round trip on schemas. -/
def roundTrip (s : Sc) : Except Str Sc := unmarshal 20 (marshal s)

-- § TestGoRoundTrip

/-- {Type: "null"} round-trips. -/
theorem go_type_null : roundTrip (.mk "null".toList none none none none none none none none) =
    .ok (.mk "null".toList none none none none none none none none) := rfl

/-- {Types: ["null", "number"]} round-trips. -/
theorem go_types : roundTrip (.mk [] (some ["null".toList, "number".toList]) none none none none none none none) =
    .ok (.mk [] (some ["null".toList, "number".toList]) none none none none none none none) := rfl

/-- {Type: "string", MinLength: 20} round-trips. -/
theorem go_minLength : roundTrip (.mk "string".toList none (some 20) none none none none none none) =
    .ok (.mk "string".toList none (some 20) none none none none none none) := rfl

/-- {Minimum: 20.0} round-trips. -/
theorem go_minimum : roundTrip (.mk [] none none (some (20, 1)) none none none none none) =
    .ok (.mk [] none none (some (20, 1)) none none none none none) := rfl

/-- {Items: {Type: "integer"}} round-trips. -/
theorem go_items :
    roundTrip (.mk [] none none none (some (.mk "integer".toList none none none none none none none none)) none none none none) =
    .ok (.mk [] none none none (some (.mk "integer".toList none none none none none none none none)) none none none none) := rfl

/-- Const 0, nil, [] and {} round-trip; in particular a null const stays present. -/
theorem go_consts :
    roundTrip (.mk [] none none none none none (some (.num 0 1 false true)) none none) =
      .ok (.mk [] none none none none none (some (.num 0 1 false true)) none none) ∧
    roundTrip (.mk [] none none none none none (some .null) none none) =
      .ok (.mk [] none none none none none (some .null) none none) ∧
    roundTrip (.mk [] none none none none none (some (.arr [])) none none) =
      .ok (.mk [] none none none none none (some (.arr [])) none none) ∧
    roundTrip (.mk [] none none none none none (some (.obj [])) none none) =
      .ok (.mk [] none none none none none (some (.obj [])) none none) := ⟨rfl, rfl, rfl, rfl⟩

/-- Default 1 and Default null round-trip. -/
theorem go_defaults :
    roundTrip (.mk [] none none none none none none (some (.num 1 1 false true)) none) =
      .ok (.mk [] none none none none none none (some (.num 1 1 false true)) none) ∧
    roundTrip (.mk [] none none none none none none (some .null) none) =
      .ok (.mk [] none none none none none none (some .null) none) := ⟨rfl, rfl⟩

/-- Without the special case, a pointer to null would decode as an absent const. -/
theorem const_null_needs_special_case :
    (fun (x : Option J) => match x with | some .null => (none : Option (Option J)) | y => some y) (some .null) = none := rfl

-- § TestJSONRoundTrip

/-- Unmarshal then marshal, as text. -/
def normalize (j : J) : Str :=
  match unmarshal 20 j with
  | .ok s => print (marshal s)
  | .error e => e

/-- true becomes {}. -/
theorem json_true : normalize (.bool true) = "{}".toList := by decide

/-- false becomes {"not":{}}. -/
theorem json_false : normalize (.bool false) = "{\"not\":{}}".toList := by decide

/-- Empty fields are omitted: {"type":"", "enum":null} becomes {}. -/
theorem json_empty_fields : normalize (.obj [("type".toList, .str []), ("enum".toList, .null)]) = "{}".toList := by
  decide

/-- {"minimum":1} is unchanged. -/
theorem json_minimum : normalize (.obj [("minimum".toList, .num 1 1 false true)]) = "{\"minimum\":1}".toList := by
  decide

/-- Floating-point integers lose their fractional part: {"minimum":1.0} prints as 1. -/
theorem json_minimum_float : normalize (.obj [("minimum".toList, .num 10 10 true false)]) = "{\"minimum\":1}".toList := by
  decide

/-- Some floats are unmarshaled into ints: {"minLength":1.0} prints as 1. -/
theorem json_minLength_float : normalize (.obj [("minLength".toList, .num 10 10 true false)]) = "{\"minLength\":1}".toList := by
  decide

/-- Map keys are sorted. -/
theorem json_vocab_sorted :
    normalize (.obj [("$vocabulary".toList, .obj [(['b'], .bool true), (['a'], .bool false)])]) =
      "{\"$vocabulary\":{\"a\":false,\"b\":true}}".toList := by decide

/-- Unknown fields are dropped. -/
theorem json_unknown_dropped : normalize (.obj [("unk".toList, .num 0 1 false true)]) = "{}".toList := by decide

-- § TestUnmarshalErrors

/-- The error text of unmarshaling. -/
def errOf (j : J) : Str :=
  match unmarshal 20 j with
  | .ok _ => []
  | .error e => e

/-- `1` cannot be unmarshaled into a schema. -/
theorem err_number : containsStr (errOf (.num 1 1 false true)) "cannot unmarshal number".toList = true := by decide

/-- {"type":1} is an invalid value for "type". -/
theorem err_type : containsStr (errOf (.obj [("type".toList, .num 1 1 false true)])) "invalid value for \"type\"".toList = true := by
  decide

/-- Every integer keyword rejects 1.5 with "not an integer value". -/
theorem err_fraction : containsStr (errOf (.obj [("minLength".toList, .num 15 10 true false)])) "not an integer value".toList = true ∧
    unInt (.num 15 10 true false) = .error "not an integer value".toList := by
  constructor
  · decide
  · rfl

/-- MaxInt32+1 is out of range. -/
theorem err_out_of_range : unInt (.num 2147483648 1 false true) = .error "integer is out of range".toList := rfl

/-- 9e99 has no decimal point, so it must parse as an int64, which it cannot. -/
theorem err_9e99 : unInt (.num (9 * 10 ^ 99) 1 false false) = .error "cannot be unmarshaled into an int".toList := rfl

/-- The string "1.5" contains a dot but is not a number. -/
theorem err_string : containsStr (errOf (.obj [("minLength".toList, .str "1.5".toList)])) "not a number".toList = true := by
  decide

/-- Integer-form literals within int32 are accepted. -/
theorem int_ok : unInt (.num 7 1 false true) = .ok 7 := rfl

-- § helpers

/-- `json()`: the text, or a placeholder when marshaling fails. -/
def jsonOf (r : Except Str Str) : Str :=
  match r with
  | .ok s => s
  | .error e => "<jsonschema.Schema:".toList ++ e ++ ['>']

/-- json() shows the marshaled text on success. -/
theorem jsonOf_ok (s : Str) : jsonOf (.ok s) = s := rfl

/-- json() shows <jsonschema.Schema:err> on failure. -/
theorem jsonOf_err (e : Str) : jsonOf (.error e) = "<jsonschema.Schema:".toList ++ e ++ ['>'] := rfl

end EinsteinOS.RoundTripTests
