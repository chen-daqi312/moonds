/-!
# MODULE: json_value_equality
SOURCES: internal/jsonschema/util.go
JSON-value semantics shared by validation: equality in the JSON Schema sense (numbers by
mathematical value, nil vs empty containers distinguished), the JSON type of a value, and a
hash that agrees with that equality (used for `uniqueItems`).

## Source semantics
* `equalValue` behaves like `reflect.DeepEqual` except that any two numbers are compared as
  rationals, so `1` equals `1.0` and `[]int{1,2}` equals `[]float64{1,2}`; values of different
  kinds are unequal (`nil` ≠ `0`, `"0"` ≠ `0`); a nil slice/map differs from an empty one;
  maps are equal when they have the same length and every key of one maps to an equal value
  in the other, independent of order.
* `jsonType` maps an invalid value to "null", integers and integral floats to "integer",
  other floats to "number", and bool/string/slice/map to boolean/string/array/object;
  a nil `[]any` is still an array.
* `jsonNumber` turns every numeric value into a normalised `big.Rat`.
* `hashValue` writes the same byte sequence for values that are `Equal`: numbers are written
  as (sign, |numerator|, denominator) of the normalised rational; map keys are sorted.
* `assert` panics exactly when its condition is false.

## Form template identifiers
reflect.Value of a JSON value → JVal; equalValue/Equal → jeq (with jeqList, jeqObj);
jsonType → jsonType : JVal → JType; jsonNumber → normalize; hashValue → hashV;
writeUint/WriteString/WriteByte → Tok; assert → assertB.
-/

namespace JsonValueEquality

/-- Go values that represent JSON. Numbers are `n / d` with `d > 0`; `isNil` marks a nil
slice or map. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : String)
  | arr (isNil : Bool) (xs : List JVal)
  | obj (isNil : Bool) (kvs : List (String × JVal))

/-- Key lookup in an object. -/
def lookupKey (k : String) : List (String × JVal) → Option JVal
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupKey k r

-- § equality

mutual
/-- `equalValue`. -/
def jeq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num n1 d1, .num n2 d2 => n1 * d2 == n2 * d1
  | .str a, .str b => a == b
  | .arr n1 xs, .arr n2 ys => n1 == n2 && jeqList xs ys
  | .obj n1 kvs, .obj n2 ys => n1 == n2 && kvs.length == ys.length && jeqObj kvs ys
  | _, _ => false
/-- Element-wise slice equality (lengths must agree). -/
def jeqList : List JVal → List JVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => jeq x y && jeqList xs ys
  | _, _ => false
/-- "for each key of x, y has the key and the values are equal". -/
def jeqObj : List (String × JVal) → List (String × JVal) → Bool
  | [], _ => true
  | (k, v) :: r, ys =>
    (match lookupKey k ys with
      | some w => jeq v w
      | none => false) && jeqObj r ys
end

/-- "numbers are compared according to mathematical equality". -/
theorem jeq_num (n1 n2 : Int) (d1 d2 : Nat) :
    jeq (.num n1 d1) (.num n2 d2) = true ↔ n1 * d2 = n2 * d1 := by
  simp [jeq]

/-- Scaling numerator and denominator gives an equal number (so `1 = 1.0 = 10/10`). -/
theorem jeq_num_scale (n : Int) (d k : Nat) : jeq (.num n d) (.num (n * k) (d * k)) = true := by
  simp only [jeq_num, Int.natCast_mul]
  simp [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]

/-- Test: `{0, 1, false}`. -/
theorem eq_0_1 : jeq (.num 0 1) (.num 1 1) = false := by decide
/-- Test: `{1, 1.0, true}`. -/
theorem eq_1_1p0 : jeq (.num 1 1) (.num 10 10) = true := by decide
/-- Test: `{nil, 0, false}` — different kinds are unequal. -/
theorem eq_nil_0 : jeq .null (.num 0 1) = false := by decide
/-- Test: `{"0", 0, false}`. -/
theorem eq_str_0 : jeq (.str "0") (.num 0 1) = false := by decide
/-- Test: `{2.5, 2.5, true}`. -/
theorem eq_2p5 : jeq (.num 5 2) (.num 25 10) = true := by decide
/-- Test: `[]int{1,2}` equals `[]float64{1.0,2.0}`. -/
theorem eq_int_float_slices :
    jeq (.arr false [.num 1 1, .num 2 1]) (.arr false [.num 10 10, .num 20 10]) = true := by decide
/-- Test: `[]int(nil)` differs from `[]int{}` ("x.IsNil() != y.IsNil()"). -/
theorem eq_nil_slice_empty : jeq (.arr true []) (.arr false []) = false := by decide
/-- Test: `[]map(nil)` differs from `[]map{}`. -/
theorem eq_nil_map_empty : jeq (.obj true []) (.obj false []) = false := by decide
/-- Test: maps `{"a":1,"b":2.0}` and `{"a":1.0,"b":2}` are equal; key order does not matter. -/
theorem eq_maps :
    jeq (.obj false [("a", .num 1 1), ("b", .num 20 10)])
        (.obj false [("b", .num 2 1), ("a", .num 10 10)]) = true := by decide
/-- The symmetric direction of the map test. -/
theorem eq_maps_symm :
    jeq (.obj false [("b", .num 2 1), ("a", .num 10 10)])
        (.obj false [("a", .num 1 1), ("b", .num 20 10)]) = true := by decide
/-- "if x.Len() != y.Len() { return false }" for slices. -/
theorem eq_slice_len : jeq (.arr false [.null]) (.arr false [.null, .null]) = false := by decide
/-- A map with an extra key is unequal ("x.Len() != y.Len()"). -/
theorem eq_map_len :
    jeq (.obj false [("a", .null)]) (.obj false [("a", .null), ("b", .null)]) = false := by decide
/-- A missing key makes maps unequal ("!vy.IsValid()"). -/
theorem eq_map_missing_key : jeq (.obj false [("a", .null)]) (.obj false [("b", .null)]) = false := by
  decide
/-- "if x.Kind() != y.Kind() { return false }": a string never equals a bool. -/
theorem eq_kind_mismatch (s : String) (b : Bool) : jeq (.str s) (.bool b) = false := rfl
/-- Strings compare by contents. -/
theorem eq_str (a b : String) : jeq (.str a) (.str b) = true ↔ a = b := by simp [jeq]
/-- Bools compare by value. -/
theorem eq_bool (a b : Bool) : jeq (.bool a) (.bool b) = true ↔ a = b := by simp [jeq]
/-- "if !x.IsValid() || !y.IsValid()": two invalid (null) values are equal. -/
theorem eq_null : jeq .null .null = true := rfl

-- § JSON types

/-- JSON Schema primitive types. -/
inductive JType | null | boolean | integer | number | string | array | object
  deriving DecidableEq, Repr

/-- `jsonType` (the `ok` result is always true for modelled values). -/
def jsonType : JVal → JType
  | .null => .null
  | .bool _ => .boolean
  | .num n d => if n % (d : Int) = 0 then .integer else .number
  | .str _ => .string
  | .arr _ _ => .array
  | .obj _ _ => .object

/-- "integral floats are integers". -/
theorem jsonType_num (n : Int) (d : Nat) :
    jsonType (.num n d) = .integer ↔ n % (d : Int) = 0 := by
  unfold jsonType; split <;> simp_all

/-- Every whole number (denominator 1) is an "integer". -/
theorem jsonType_int (n : Int) : jsonType (.num n 1) = .integer := by simp [jsonType]

/-- Test: `null` → "null". -/
theorem type_null : jsonType .null = .null := rfl
/-- Test: `0` and `0.0` → "integer". -/
theorem type_zero : jsonType (.num 0 1) = .integer ∧ jsonType (.num 0 10) = .integer := by decide
/-- Test: `1e2` → "integer". -/
theorem type_1e2 : jsonType (.num 100 1) = .integer := by decide
/-- Test: `0.1` → "number". -/
theorem type_0p1 : jsonType (.num 1 10) = .number := by decide
/-- Test: `""`, `true`, `[]`, `{}`. -/
theorem type_others : jsonType (.str "") = .string ∧ jsonType (.bool true) = .boolean ∧
    jsonType (.arr false []) = .array ∧ jsonType (.obj false []) = .object := by decide
/-- "Not v.IsNil(): a nil []any is still a JSON array". -/
theorem type_nil_slice : jsonType (.arr true []) = .array := rfl
/-- Equal numbers have the same JSON type (here: scaling preserves it). -/
theorem type_scale (n : Int) (d k : Nat) (hk : 0 < k) :
    jsonType (.num (n * k) (d * k)) = jsonType (.num n d) := by
  have hk' : (k : Int) ≠ 0 := by omega
  have hm : n * (k : Int) % ((d : Int) * k) = (k : Int) * (n % d) := by
    rw [Int.mul_comm n, Int.mul_comm (d : Int)]
    exact Int.mul_emod_mul_of_pos _ _ (by omega)
  simp only [jsonType, Int.natCast_mul, hm]
  by_cases h : n % (d : Int) = 0 <;> simp [h, hk', Int.mul_eq_zero] <;> omega

-- § normalisation and hashing

/-- `jsonNumber` as a normalised rational (sign tag, |numerator|, denominator). -/
def normalize (n : Int) (d : Nat) : Nat × Nat × Nat :=
  let g := Nat.gcd n.natAbs d
  ((if n < 0 then 0 else if n = 0 then 1 else 2), n.natAbs / g, d / g)

/-- Hash tokens written into `maphash.Hash`. -/
inductive Tok | byte (b : Nat) | text (s : String) | word (w : Nat)
  deriving DecidableEq, Repr

/-- Insert into a key-sorted list. -/
def insertSorted (p : String × List Tok) : List (String × List Tok) → List (String × List Tok)
  | [] => [p]
  | q :: r => if decide (p.1.data < q.1.data) then p :: q :: r else q :: insertSorted p r

/-- Sort by key ("Sort the keys so the hash is deterministic"). -/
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
/-- Items of a slice. -/
def hashList : List JVal → List Tok
  | [] => []
  | x :: xs => hashV x ++ hashList xs
/-- Map entries, hashed before sorting. -/
def hashEntries : List (String × JVal) → List (String × List Tok)
  | [] => []
  | (k, v) :: r => (k, hashV v) :: hashEntries r
end

/-- Test: "We want 1.0 and 1 to hash the same" — 5, uint(5), 5.0, "5", "5.00". -/
theorem hash_fives : hashV (.num 5 1) = hashV (.num 50 10) ∧ hashV (.num 5 1) = hashV (.num 500 100) := by
  decide

/-- Scaling a number does not change its hash (big.Rats are normalised). -/
theorem hash_num_scale (n : Int) (d k : Nat) (hk : 0 < k) :
    hashV (.num (n * k) (d * k)) = hashV (.num n d) := by
  have hk' : (0 : Int) < k := by omega
  have habs : (n * k).natAbs = n.natAbs * k := by simp [Int.natAbs_mul]
  have hneg : (n * k < 0) ↔ n < 0 := by
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have : 0 ≤ n * k := Int.mul_nonneg (by omega) (by omega)
      omega
    · intro h; exact Int.mul_neg_of_neg_of_pos h hk'
  have hzero : (n * k = 0) ↔ n = 0 := by
    simp [Int.mul_eq_zero]; omega
  simp only [hashV, normalize, habs, hneg, hzero, Nat.gcd_mul_right,
    Nat.mul_div_mul_right _ _ hk]

/-- "Sort the keys so the hash is deterministic": key order does not change the hash. -/
theorem hash_key_order :
    hashV (.obj false [("a", .num 1 1), ("b", .str "x")]) =
    hashV (.obj false [("b", .str "x"), ("a", .num 10 10)]) := by decide

/-- "Write the length": two consecutive maps differ from one merged map. -/
theorem hash_length_prefix :
    hashV (.arr false [.obj false [("a", .null)], .obj false [("b", .null)]]) ≠
    hashV (.arr false [.obj false [("a", .null), ("b", .null)]]) := by decide

/-- Distinct strings hash differently in the token model (no collision before mixing). -/
theorem hash_str_inj (a b : String) (h : hashV (.str a) = hashV (.str b)) : a = b := by
  simp [hashV] at h; exact h

-- § assert

/-- `assert`: `none` = returns normally, `some msg` = panics with "assertion failed: msg". -/
def assertB (cond : Bool) (msg : String) : Option String :=
  if cond then none else some ("assertion failed: " ++ msg)

/-- assert returns when the condition holds. -/
theorem assert_true (msg : String) : assertB true msg = none := rfl
/-- assert panics with the prefixed message when it does not. -/
theorem assert_false (msg : String) : assertB false msg = some ("assertion failed: " ++ msg) := rfl

end JsonValueEquality
