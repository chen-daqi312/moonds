/-!
# MODULE: util_test_cases
SOURCES: internal/jsonschema/util_test.go
The acceptance cases of `TestEqual`, `TestJSONType` and `TestHash` for JSON-value equality,
JSON typing and hashing.

## Source semantics
* `TestEqual`: for every row (x1, x2, want) the checker asserts Equal(x1,x1), Equal(x2,x2),
  Equal(x1,x2) = want and Equal(x2,x1) = want, so equality is reflexive on the rows and the
  verdict is symmetric. Rows: 0/1 differ, 1/1.0 equal, nil/0 differ, "0"/0 differ, 2.5/2.5
  equal, []int{1,2}/[]float64{1,2} equal, nil vs empty slice differ, nil vs empty slice of maps
  differ, maps with int/float values equal.
* `TestJSONType`: null→null, 0→integer, 0.0→integer, 1e2→integer, 0.1→number, ""→string,
  true→boolean, []→array, {}→object.
* `TestHash`: hashing the same value repeatedly gives the same result; 5, uint(5), 5.0,
  json.Number("5"), json.Number("5.00") all hash alike; a bare JSON null can be hashed.

## Form template identifiers
Equal → jeq; the row checker → check4; jsonType → jsonType; hashValue → hashV;
json.Unmarshal of a test literal → the corresponding JVal constructor.
-/

namespace UtilTestCases

/-- JSON values (numbers `n / d`; `isNil` for nil slices/maps; complex numbers for the hash test). -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (isNil : Bool) (xs : List JVal)
  | obj (isNil : Bool) (kvs : List (String × JVal))
  | cplx (re im : Int)

/-- Key lookup. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

mutual
/-- `Equal`. -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n1 d1, .num n2 d2 => n1 * d2 == n2 * d1
  | .str a, .str b => a == b
  | .arr n1 xs, .arr n2 ys => n1 == n2 && jeqList xs ys
  | .obj n1 kvs, .obj n2 ys => n1 == n2 && kvs.length == ys.length && jeqObj kvs ys
  | _, _ => false
/-- Lists. -/
def jeqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqList xs ys
  | _, _ => false
/-- Maps. -/
def jeqObj : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, ys => (match lookupKey k ys with | some w => jeq v w | none => false) && jeqObj r ys
end

/-- The four assertions made for one `TestEqual` row. -/
def check4 (x1 x2 : JVal) (want : Bool) : Bool :=
  jeq x1 x1 && jeq x2 x2 && (jeq x1 x2 == want) && (jeq x2 x1 == want)

-- § TestEqual

/-- Row `{0, 1, false}`. -/
theorem equal_row1 : check4 (.num 0 1) (.num 1 1) false = true := by decide
/-- Row `{1, 1.0, true}`. -/
theorem equal_row2 : check4 (.num 1 1) (.num 10 10) true = true := by decide
/-- Row `{nil, 0, false}`. -/
theorem equal_row3 : check4 .null (.num 0 1) false = true := by decide
/-- Row `{"0", 0, false}`. -/
theorem equal_row4 : check4 (.str "0") (.num 0 1) false = true := by decide
/-- Row `{2.5, 2.5, true}`. -/
theorem equal_row5 : check4 (.num 5 2) (.num 5 2) true = true := by decide
/-- Row `{[]int{1, 2}, []float64{1.0, 2.0}, true}`. -/
theorem equal_row6 :
    check4 (.arr false [.num 1 1, .num 2 1]) (.arr false [.num 10 10, .num 20 10]) true = true := by decide
/-- Row `{[]int(nil), []int{}, false}`. -/
theorem equal_row7 : check4 (.arr true []) (.arr false []) false = true := by decide
/-- Row `{[]map[string]any(nil), []map[string]any{}, false}`. -/
theorem equal_row8 : check4 (.arr true []) (.arr false []) false = true := by decide
/-- Row `{map{"a": 1, "b": 2.0}, map{"a": 1.0, "b": 2}, true}`. -/
theorem equal_row9 :
    check4 (.obj false [("a", .num 1 1), ("b", .num 20 10)])
           (.obj false [("a", .num 10 10), ("b", .num 2 1)]) true = true := by decide

-- § TestJSONType

/-- JSON types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType`. -/
def jsonType : JVal → Option JType
  | .null => some .null
  | .bool _ => some .boolean
  | .num n d => some (if n % (d : Int) = 0 then .integer else .number)
  | .str _ => some .string
  | .arr _ _ => some .array
  | .obj _ _ => some .object
  | .cplx _ _ => none

/-- `null` → "null". -/
theorem type_null : jsonType .null = some .null := rfl
/-- `0` → "integer". -/
theorem type_0 : jsonType (.num 0 1) = some .integer := by decide
/-- `0.0` → "integer". -/
theorem type_0p0 : jsonType (.num 0 10) = some .integer := by decide
/-- `1e2` → "integer". -/
theorem type_1e2 : jsonType (.num 100 1) = some .integer := by decide
/-- `0.1` → "number". -/
theorem type_0p1 : jsonType (.num 1 10) = some .number := by decide
/-- `""` → "string". -/
theorem type_str : jsonType (.str "") = some .string := rfl
/-- `true` → "boolean". -/
theorem type_true : jsonType (.bool true) = some .boolean := rfl
/-- `[]` → "array". -/
theorem type_arr : jsonType (.arr false []) = some .array := rfl
/-- `{}` → "object". -/
theorem type_obj : jsonType (.obj false []) = some .object := rfl
/-- "if !ok { t.Fatalf("jsonType failed …") }": every unmarshaled JSON value has a type. -/
theorem type_total_on_json (v : JVal) (h : ∀ a b, v ≠ .cplx a b) : (jsonType v).isSome := by
  cases v with
  | cplx a b => exact absurd rfl (h a b)
  | _ => rfl

-- § TestHash

/-- Normalised rational. -/
def normalize (n : Int) (d : Nat) : Nat × Nat × Nat :=
  let g := Nat.gcd n.natAbs d
  ((if n < 0 then 0 else if n = 0 then 1 else 2), n.natAbs / g, d / g)

/-- Hash tokens. -/
inductive Tok | byte (b : Nat) | text (s : String) | word (w : Nat) | float (i : Int)
  deriving DecidableEq, Repr

/-- Insert into a key-sorted list. -/
def insertSorted (p : String × List Tok) : List (String × List Tok) → List (String × List Tok)
  | [] => [p]
  | q :: r => if decide (p.1.data < q.1.data) then p :: q :: r else q :: insertSorted p r

/-- Sort by key. -/
def sortByKey : List (String × List Tok) → List (String × List Tok)
  | [] => []
  | p :: r => insertSorted p (sortByKey r)

mutual
/-- `hashValue`. -/
def hashV : JVal → List Tok
  | .null => [.byte 0]
  | .bool b => [.byte (if b then 1 else 0)]
  | .num n d => let (s, a, b) := normalize n d; [.word s, .word a, .word b]
  | .str s => [.text s]
  | .arr _ xs => .word xs.length :: hashList xs
  | .obj _ kvs => .word kvs.length :: ((sortByKey (hashEntries kvs)).flatMap fun p => .text p.1 :: p.2)
  | .cplx re im => [.float re, .float im]
/-- Items. -/
def hashList : List JVal → List Tok
  | [] => []
  | x :: xs => hashV x ++ hashList xs
/-- Entries. -/
def hashEntries : List (String × JVal) → List (String × List Tok)
  | [] => []
  | (k, v) :: r => (k, hashV v) :: hashEntries r
end

/-- The TestHash map x (the nested `*Schema` is represented by its exported fields). -/
def hashX : JVal :=
  .obj false [("s", .arr false [.num 1 1, .str "foo", .null, .bool true]),
              ("f", .num 25 10),
              ("m", .obj false [("n", .num 123456 1000),
                                ("schema", .obj false [("type", .str "integer"), ("uniqueItems", .bool true)])]),
              ("c", .cplx 12 34),
              ("n", .null)]

/-- "Run several times to verify consistency": hashing is a function of the value. -/
theorem hash_consistent : ∀ k : Nat, k < 10 → hashV hashX = hashV hashX := fun _ _ => rfl

/-- "Check mathematically equal values": 5, uint(5), 5.0, json.Number("5"), json.Number("5.00"). -/
theorem hash_equal_numbers :
    hashV (.num 5 1) = hashV (.num 5 1) ∧ hashV (.num 5 1) = hashV (.num 50 10) ∧
    hashV (.num 5 1) = hashV (.num 500 100) := by decide

/-- "Check that a bare JSON `null` is OK". -/
theorem hash_null : hashV .null = [.byte 0] := rfl

/-- The hash of x does not depend on the order in which its keys were written. -/
theorem hash_x_key_order :
    hashV hashX = hashV (.obj false [("n", .null), ("c", .cplx 12 34),
      ("m", .obj false [("schema", .obj false [("uniqueItems", .bool true), ("type", .str "integer")]),
                        ("n", .num 123456 1000)]),
      ("f", .num 5 2), ("s", .arr false [.num 1 1, .str "foo", .null, .bool true])]) := by decide

end UtilTestCases
