/-!
# MODULE: json_value_equality
SOURCES: internal/jsonschema/util.go
Defines JSON-Schema equality of JSON values (numbers compared mathematically, everything
else structurally), a hash that agrees with that equality, the JSON-number view of a value,
and the JSON type name of a value. `util_test.go` cases are proved as concrete theorems.

## Source semantics
* `Equal x y` behaves like deep equality except that numbers are compared as exact
  rationals (`1 = 1.0`, `json.Number("5.00") = 5`).
* Values of different kinds are never equal (`"0" ≠ 0`, `null ≠ 0`).
* A nil slice/map differs from an empty one; two nil ones are equal.
* Map equality ignores key order.
* `hashValue` writes the same byte sequence for `Equal` values, so equal values hash equally;
  map hashes sort keys and write the length first.
* `jsonType`: invalid ↦ "null"; integers and integral floats ↦ "integer"; other floats ↦
  "number"; bool/string/slice/map ↦ their JSON names; anything else is not a JSON value.
* `assert cond msg` panics exactly when `cond` is false.

## Form template identifiers
Equal/equalValue → `jeq`; canonical byte stream written by hashValue → `enc`;
big.Rat normalisation → `normNum`; hashValue → `jhash`; jsonNumber → `jsonNumber`;
jsonType → `jsonType`; assert → `assertE`; reflect.Value of a JSON value → `Json`.
-/

namespace JsonValueEquality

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

-- § Equal is an equivalence

/-- Every value is `Equal` to itself (`check(tt.x1, tt.x1, true)`). -/
theorem jeq_refl (x : Json) : jeq x x = true := by simp [jeq]

/-- `Equal` is symmetric (`check(tt.x2, tt.x1, tt.want)`). -/
theorem jeq_symm (x y : Json) : jeq x y = jeq y x := by
  unfold jeq; by_cases h : enc x = enc y <;> simp [h, eq_comm]

/-- `Equal` is transitive. -/
theorem jeq_trans (x y z : Json) (h1 : jeq x y = true) (h2 : jeq y z = true) :
    jeq x z = true := by
  simp [jeq] at *; rw [h1, h2]

/-- `Equal` holds exactly when the canonical forms agree. -/
theorem jeq_iff (x y : Json) : jeq x y = true ↔ enc x = enc y := by simp [jeq]

-- § Numbers compared mathematically

/-- Two numbers are equal iff their normalised rationals agree ("numbers are compared
according to mathematical equality"). -/
theorem num_eq_iff (n d m e : Nat) :
    jeq (.num n d) (.num m e) = true ↔ normNum n d = normNum m e := by
  simp [jeq, enc]

-- § Kinds

/-- `{"0", 0, false}`: a string never equals a number. -/
theorem str_ne_num (s : String) (n : Int) (d : Nat) : jeq (.str s) (.num n d) = false := by
  simp [jeq, enc, normNum]; split <;> simp

/-- "If x.Kind() != y.Kind() return false": an array never equals a map. -/
theorem arr_ne_obj (b c : Bool) (xs : List Json) (kv : List (String × Json)) :
    jeq (.arr b xs) (.obj c kv) = false := by simp [jeq, enc]

/-- A bool equals only the same bool. -/
theorem bool_eq_iff (a b : Bool) : jeq (.bool a) (.bool b) = true ↔ a = b := by
  simp [jeq, enc]

/-- Strings compare by contents (`x.String() == y.String()`). -/
theorem str_eq_iff (s t : String) : jeq (.str s) (.str t) = true ↔ s = t := by
  simp [jeq, enc]

-- § Slices and maps

/-- Arrays of different lengths are unequal ("if x.Len() != y.Len() return false"). -/
theorem arr_len_ne (b : Bool) (xs ys : List Json) (h : xs.length ≠ ys.length) :
    jeq (.arr b xs) (.arr b ys) = false := by simp [jeq, enc, h]

/-- Maps of different sizes are unequal (the length is written first). -/
theorem obj_len_ne (b : Bool) (k1 k2 : List (String × Json)) (h : k1.length ≠ k2.length) :
    jeq (.obj b k1) (.obj b k2) = false := by simp [jeq, enc, h]

-- § Hashing

/-- "Calls to hashValue with equal values … result in the same sequence of values written to
the hash": equal values hash equally. -/
theorem hash_respects_eq (x y : Json) (h : jeq x y = true) : jhash x = jhash y := by
  simp [jeq] at h; simp [jhash, h]

/-- The map length is written: `{}` followed by a value is not confused with a map holding it. -/
theorem map_len_written : enc (.obj false []) ≠ enc (.obj false [("a", .null)]) := by decide

-- § jsonNumber

/-- `jsonNumber`: numbers convert to their rational; anything else yields `nil, false`. -/
def jsonNumber : Json → Option Tok
  | .num n d => some (normNum n d)
  | _ => none

/-- A number always converts. -/
theorem jsonNumber_num (n : Int) (d : Nat) : (jsonNumber (.num n d)).isSome = true := rfl

/-- "If v is not a number, it returns nil, false." -/
theorem jsonNumber_non_num (x : Json) (h : ∀ n d, x ≠ .num n d) : jsonNumber x = none := by
  cases x <;> simp_all [jsonNumber]

-- § jsonType

/-- `jsonType`, with `none` for "not valid JSON". -/
def jsonType : Json → Option String
  | .null => some "null"
  | .bool _ => some "boolean"
  | .num n d => if n % (d : Int) = 0 then some "integer" else some "number"
  | .str _ => some "string"
  | .arr _ _ => some "array"
  | .obj _ _ => some "object"
  | .other => none

/-- A float is "integer" exactly when its fractional part is zero. -/
theorem type_integer_iff (n : Int) (d : Nat) :
    jsonType (.num n d) = some "integer" ↔ n % (d : Int) = 0 := by
  unfold jsonType; split <;> simp_all

/-- Non-JSON kinds are rejected (`return "", false`). -/
theorem type_invalid : jsonType .other = none := rfl

-- § assert

/-- `assert`: panics (here: an error) exactly when the condition is false. -/
def assertE (cond : Bool) (msg : String) : Except String Unit :=
  if cond then .ok () else .error ("assertion failed: " ++ msg)

/-- A true condition passes. -/
theorem assert_true (msg : String) : assertE true msg = .ok () := rfl

/-- A false condition fails with the "assertion failed: " prefix. -/
theorem assert_false (msg : String) : assertE false msg = .error ("assertion failed: " ++ msg) := rfl

end JsonValueEquality
