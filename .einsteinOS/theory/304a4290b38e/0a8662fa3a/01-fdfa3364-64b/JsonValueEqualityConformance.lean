/-!
# MODULE: json_value_equality_conformance
SOURCES: internal/jsonschema/util_test.go
TestEqual, TestJSONType and TestHash: concrete equalities, type names and hash agreements for the JSON value model. Each test case of the Go test file is a theorem here, over the same model as the
module for internal/jsonschema/util.go (definitions repeated so the file checks on its own).

## Source semantics
The expected results asserted by internal/jsonschema/util_test.go, each stated as a theorem and proved by
evaluation in the kernel.

## Form template identifiers
Equal/equalValue → `jeq`; canonical byte stream written by hashValue → `enc`;
big.Rat normalisation → `normNum`; hashValue → `jhash`; jsonNumber → `jsonNumber`;
jsonType → `jsonType`; assert → `assertE`; reflect.Value of a JSON value → `Json`.
-/

namespace JsonValueEqualityConformance

-- § Values

/-- A Go value holding JSON: `num n d` is the exact rational `n / d` (`d > 0`) that
`jsonNumber` (big.Rat) would produce; `isNil` records Go's nil-vs-empty distinction;
`other` is a Go value of a kind that is not JSON (func, chan, …). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (isNil : Bool) (xs : List Json)
  | obj (isNil : Bool) (kv : List (String × Json))
  | other
deriving Repr, Inhabited

/-- One element of the canonical stream `hashValue` writes; lengths are written before
the contents of arrays and maps. -/
inductive Tok where
  | null | bool (b : Bool) | num (n : Int) (d : Nat) | str (s : String)
  | arr (isNil : Bool) (len : Nat) | obj (isNil : Bool) (len : Nat) | key (s : String)
  | other
deriving Repr, DecidableEq

-- § Canonical form

/-- big.Rat values are always normalised: divide numerator and denominator by their gcd. -/
def normNum (n : Int) (d : Nat) : Tok :=
  let g := Nat.gcd n.natAbs d
  if g = 0 then .num 0 1 else .num (n / g) (d / g)

/-- Insert one key/value stream into a key-sorted list. -/
def insertKey (p : String × List Tok) : List (String × List Tok) → List (String × List Tok)
  | [] => [p]
  | q :: qs => if decide (p.1 < q.1) then p :: q :: qs else q :: insertKey p qs

/-- "Sort the keys so the hash is deterministic." -/
def sortKeys : List (String × List Tok) → List (String × List Tok)
  | [] => []
  | p :: ps => insertKey p (sortKeys ps)

mutual
/-- The canonical stream of a value: numbers normalised, map keys sorted. -/
def enc : Json → List Tok
  | .null => [.null]
  | .bool b => [.bool b]
  | .num n d => [normNum n d]
  | .str s => [.str s]
  | .arr b xs => .arr b xs.length :: encL xs
  | .obj b kv => .obj b kv.length :: (sortKeys (encO kv)).flatMap (fun p => .key p.1 :: p.2)
  | .other => [.other]
/-- Streams of array items, in order. -/
def encL : List Json → List Tok
  | [] => []
  | x :: xs => enc x ++ encL xs
/-- Streams of map entries, before sorting. -/
def encO : List (String × Json) → List (String × List Tok)
  | [] => []
  | (k, v) :: r => (k, enc v) :: encO r
end

/-- `Equal`: two values are equal iff their canonical forms coincide. -/
def jeq (x y : Json) : Bool := decide (enc x = enc y)

/-- Fold of the canonical stream into a number (stand-in for maphash with a fixed seed). -/
def tokCode : Tok → Nat
  | .null => 1 | .bool b => if b then 3 else 2 | .num n d => 5 + 7 * n.natAbs + 11 * d
  | .str s => 13 + s.length | .arr b l => 17 + (if b then 1 else 0) + 19 * l
  | .obj b l => 23 + (if b then 1 else 0) + 29 * l | .key s => 31 + s.length | .other => 37

/-- `hashValue` followed by `Sum64`, modelled as a fold over what is written. -/
def jhash (x : Json) : Nat := (enc x).foldl (fun h t => h * 131 + tokCode t) 7

/-- `jsonNumber`: numbers convert to their rational; anything else yields `nil, false`. -/
def jsonNumber : Json → Option Tok
  | .num n d => some (normNum n d)
  | _ => none

/-- `jsonType`, with `none` for "not valid JSON". -/
def jsonType : Json → Option String
  | .null => some "null"
  | .bool _ => some "boolean"
  | .num n d => if n % (d : Int) = 0 then some "integer" else some "number"
  | .str _ => some "string"
  | .arr _ _ => some "array"
  | .obj _ _ => some "object"
  | .other => none

/-- `assert`: panics (here: an error) exactly when the condition is false. -/
def assertE (cond : Bool) (msg : String) : Except String Unit :=
  if cond then .ok () else .error ("assertion failed: " ++ msg)

-- § Test cases

/-- `{1, 1.0, true}`: an int and an integral float are equal. -/
theorem one_eq_one_point_zero : jeq (.num 1 1) (.num 10 10) = true := by decide

/-- `{0, 1, false}`: distinct numbers are unequal. -/
theorem zero_ne_one : jeq (.num 0 1) (.num 1 1) = false := by decide

/-- `{2.5, 2.5, true}`. -/
theorem two_point_five : jeq (.num 5 2) (.num 25 10) = true := by decide

/-- `json.Number("5.00")` equals `5` (it hashes the same in TestHash). -/
theorem five_point_zero_zero : jeq (.num 500 100) (.num 5 1) = true := by decide

/-- `{nil, 0, false}`: null differs from 0. -/
theorem null_ne_zero : jeq .null (.num 0 1) = false := by decide

/-- Two invalid values (JSON null) are equal: `x.IsValid() == y.IsValid()`. -/
theorem null_eq_null : jeq .null .null = true := by decide

/-- `{[]int(nil), []int{}, false}`: "if x.IsNil() != y.IsNil() return false". -/
theorem nil_slice_ne_empty : jeq (.arr true []) (.arr false []) = false := by decide

/-- `{[]int{1,2}, []float64{1.0,2.0}, true}`: element-wise mathematical comparison. -/
theorem ints_eq_floats :
    jeq (.arr false [.num 1 1, .num 2 1]) (.arr false [.num 10 10, .num 20 10]) = true := by
  decide

/-- Maps compare key by key, independent of order:
`{"a":1,"b":2.0}` equals `{"a":1.0,"b":2}`. -/
theorem maps_order_free :
    jeq (.obj false [("a", .num 1 1), ("b", .num 20 10)])
        (.obj false [("b", .num 2 1), ("a", .num 10 10)]) = true := by decide

/-- `{[]map(nil), []map{}, false}`. -/
theorem nil_map_slice_ne_empty : jeq (.arr true []) (.arr false []) = false := by decide

/-- The hash is deterministic ("Run several times to verify consistency"). -/
theorem hash_deterministic (x : Json) : jhash x = jhash x := rfl

/-- "We want 1.0 and 1 to hash the same." -/
theorem hash_one_one_point_zero : jhash (.num 1 1) = jhash (.num 10 10) := by decide

/-- TestHash: 5, uint(5), 5.0, "5", "5.00" all hash the same. -/
theorem hash_fives : jhash (.num 5 1) = jhash (.num 50 10) ∧ jhash (.num 5 1) = jhash (.num 500 100) := by
  decide

/-- An invalid value is "null". -/
theorem type_null : jsonType .null = some "null" := rfl

/-- `0` and `0.0` and `1e2` are "integer"; `0.1` is "number" (TestJSONType). -/
theorem type_numbers : jsonType (.num 0 1) = some "integer" ∧ jsonType (.num 0 10) = some "integer"
    ∧ jsonType (.num 100 1) = some "integer" ∧ jsonType (.num 1 10) = some "number" := by decide

/-- "Not v.IsNil(): a nil []any is still a JSON array." -/
theorem nil_slice_is_array : jsonType (.arr true []) = some "array" := rfl

/-- Strings, bools and maps get their JSON names. -/
theorem type_others : jsonType (.str "") = some "string" ∧ jsonType (.bool true) = some "boolean"
    ∧ jsonType (.obj false []) = some "object" := by decide

end JsonValueEqualityConformance
