/-!
# MODULE: json_value_equality
SOURCES: internal/jsonschema/util.go
JSON-Schema equality of Go values (numbers compared mathematically, otherwise
deep equality), the JSON type of a value, the conversion of numbers to exact
rationals, an equality-respecting hash used by `uniqueItems`, and `assert`.

## Source semantics
* `equalValue`: two numbers are equal iff they are equal as rationals (`1` = `1.0`);
  otherwise kinds must agree; slices must agree on nil-ness, length and items;
  maps on nil-ness, size, and every key of `x` must be in `y` with an equal value;
  strings and bools compare directly.
* `jsonType`: invalid (nil) → "null"; ints → "integer"; floats with zero fractional
  part → "integer", other floats → "number"; bool, string, slice → array, map → object.
* `jsonNumber`: ints, uints, floats and `json.Number` become exact `big.Rat`s.
* `hashValue`: numbers write `sign+1`, normalized numerator and denominator (so
  mathematically equal numbers hash alike); arrays write length then items; maps
  write the length then keys in sorted order with their values; nil writes 0.
  Equal values (in the sense of `Equal`) produce the same write sequence.
* `assert cond msg` panics with "assertion failed: msg" when `cond` is false.

## Form template identifiers
* JSON value → `JV` (with `JL` list, `JO` object), number `n/d` → `num n d`
* `equalValue` → `jeq` (`leq`, `oeq` helpers), `jsonType` → `jsonType`
* `big.Rat` normal form → `normNum`, `hashValue` → `hash` producing `List Tok`
* `assert` → `assert`
-/

namespace EinsteinOS.ValueEquality

abbrev Str := List Char

-- § values

mutual
/-- A Go value representing JSON. `num n d` is the rational n/d (d > 0). -/
inductive JV where
  | null
  | bool (b : Bool)
  | num (n : Int) (d : Nat)
  | str (s : Str)
  | arr (isNil : Bool) (xs : JL)
  | obj (isNil : Bool) (m : JO)
/-- A slice body. -/
inductive JL where
  | nil
  | cons (v : JV) (r : JL)
/-- A map body (keys unique). -/
inductive JO where
  | nil
  | cons (k : Str) (v : JV) (r : JO)
end

/-- Map size. -/
def JO.len : JO → Nat
  | .nil => 0
  | .cons _ _ r => r.len + 1

/-- `MapIndex`. -/
def JO.find (k : Str) : JO → Option JV
  | .nil => none
  | .cons k' v r => if k = k' then some v else r.find k

/-- Slice length. -/
def JL.len : JL → Nat
  | .nil => 0
  | .cons _ r => r.len + 1

-- § equality

mutual
/-- `equalValue`. -/
def jeq : JV → JV → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a b, .num c d => a * d == c * b
  | .str a, .str b => a == b
  | .arr n1 xs, .arr n2 ys => n1 == n2 && leq xs ys
  | .obj n1 m1, .obj n2 m2 => n1 == n2 && m1.len == m2.len && oeq m1 m2
  | _, _ => false
/-- Slices: same length, pairwise equal. -/
def leq : JL → JL → Bool
  | .nil, .nil => true
  | .cons a r, .cons b s => jeq a b && leq r s
  | _, _ => false
/-- Maps: every key of the left is in the right with an equal value. -/
def oeq : JO → JO → Bool
  | .nil, _ => true
  | .cons k v r, m => (match m.find k with | some w => jeq v w | none => false) && oeq r m
end

/-- Numbers are compared according to mathematical equality. -/
theorem jeq_num_iff (a c : Int) (b d : Nat) : jeq (.num a b) (.num c d) = true ↔ a * d = c * b := by
  simp [jeq]

/-- 1 and 1.0 are equal. -/
theorem jeq_one_one_point_zero : jeq (.num 1 1) (.num 10 10) = true := by decide

/-- Scaling numerator and denominator does not change the number. -/
theorem jeq_num_scale (n : Int) (d : Nat) (k : Nat) :
    jeq (.num n d) (.num (k * n) (k * d)) = true := by
  simp only [jeq_num_iff, Int.natCast_mul]
  rw [Int.mul_comm (k : Int) n, Int.mul_assoc]

/-- Different kinds are unequal: nil is not 0. -/
theorem jeq_null_num (n : Int) (d : Nat) : jeq .null (.num n d) = false := rfl

/-- Different kinds are unequal: "0" is not 0. -/
theorem jeq_str_num (s : Str) (n : Int) (d : Nat) : jeq (.str s) (.num n d) = false := rfl

/-- Strings compare by their contents. -/
theorem jeq_str (a b : Str) : jeq (.str a) (.str b) = true ↔ a = b := by simp [jeq]

/-- Bools compare directly. -/
theorem jeq_bool (a b : Bool) : jeq (.bool a) (.bool b) = true ↔ a = b := by simp [jeq]

/-- Equality is reflexive on scalars. -/
theorem jeq_refl_scalar :
    jeq .null .null = true ∧ (∀ b, jeq (.bool b) (.bool b) = true) ∧
    (∀ n d, jeq (.num n d) (.num n d) = true) ∧ (∀ s, jeq (.str s) (.str s) = true) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> intros <;> simp [jeq]

/-- A nil slice differs from an empty slice. -/
theorem jeq_nil_vs_empty_slice : jeq (.arr true .nil) (.arr false .nil) = false := rfl

/-- Slices of different lengths differ. -/
theorem jeq_slice_length (v : JV) : jeq (.arr false (.cons v .nil)) (.arr false .nil) = false := by
  simp [jeq, leq]

/-- Slice items are compared with number semantics: [1,2] = [1.0,2.0]. -/
theorem jeq_slice_numbers :
    jeq (.arr false (.cons (.num 1 1) (.cons (.num 2 1) .nil)))
        (.arr false (.cons (.num 2 2) (.cons (.num 4 2) .nil))) = true := by decide

/-- Map equality ignores key order and compares values numerically. -/
theorem jeq_map_order :
    jeq (.obj false (.cons ['a'] (.num 1 1) (.cons ['b'] (.num 2 1) .nil)))
        (.obj false (.cons ['b'] (.num 2 1) (.cons ['a'] (.num 1 1) .nil))) = true := by decide

/-- Maps of different sizes differ. -/
theorem jeq_map_size :
    jeq (.obj false (.cons ['a'] .null .nil)) (.obj false .nil) = false := by decide

/-- A key of x missing from y makes the maps differ. -/
theorem jeq_map_missing_key :
    jeq (.obj false (.cons ['a'] .null .nil)) (.obj false (.cons ['b'] .null .nil)) = false := by
  decide

/-- A nil map differs from an empty map. -/
theorem jeq_nil_vs_empty_map : jeq (.obj true .nil) (.obj false .nil) = false := rfl

-- § jsonType

/-- `jsonType`. -/
def jsonType : JV → Str
  | .null => "null".toList
  | .bool _ => "boolean".toList
  | .num n d => if n % (d : Int) = 0 then "integer".toList else "number".toList
  | .str _ => "string".toList
  | .arr _ _ => "array".toList
  | .obj _ _ => "object".toList

/-- nil (invalid) has type "null". -/
theorem jsonType_null : jsonType .null = "null".toList := rfl

/-- A number with zero fractional part is an "integer" (0.0, 1e2). -/
theorem jsonType_integral : jsonType (.num 0 1) = "integer".toList ∧ jsonType (.num 100 1) = "integer".toList := by
  decide

/-- A number with a fractional part is a "number" (0.1). -/
theorem jsonType_fractional : jsonType (.num 1 10) = "number".toList := by decide

/-- The type of a number is "integer" exactly when its fractional part is zero. -/
theorem jsonType_num (n : Int) (d : Nat) :
    jsonType (.num n d) = (if n % (d : Int) = 0 then "integer".toList else "number".toList) := rfl

/-- Even a nil slice is a JSON array. -/
theorem jsonType_nil_slice : jsonType (.arr true .nil) = "array".toList := rfl

/-- Maps are objects; strings, bools as named. -/
theorem jsonType_others (m : JO) (s : Str) (b : Bool) :
    jsonType (.obj false m) = "object".toList ∧ jsonType (.str s) = "string".toList ∧
    jsonType (.bool b) = "boolean".toList := ⟨rfl, rfl, rfl⟩

-- § jsonNumber normal form

/-- `big.Rat` normalization: sign, reduced |numerator|, reduced denominator. -/
def normNum (n : Int) (d : Nat) : Int × Nat × Nat :=
  let g := Nat.gcd n.natAbs d
  (if n < 0 then -1 else if n = 0 then 0 else 1, n.natAbs / g, d / g)

/-- Normalization is invariant under scaling by a positive factor (big.Rats are normalized). -/
theorem normNum_scale (n : Int) (d k : Nat) (hk : 0 < k) :
    normNum (k * n) (k * d) = normNum n d := by
  have hk' : (0 : Int) < k := by omega
  simp only [normNum, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  have h1 : k * n.natAbs / (k * Nat.gcd n.natAbs d) = n.natAbs / Nat.gcd n.natAbs d :=
    Nat.mul_div_mul_left _ _ hk
  have h2 : k * d / (k * Nat.gcd n.natAbs d) = d / Nat.gcd n.natAbs d :=
    Nat.mul_div_mul_left _ _ hk
  rw [h1, h2]
  congr 1
  by_cases hn : n < 0
  · have : (k : Int) * n < 0 := Int.mul_neg_of_pos_of_neg hk' hn
    simp [hn, this]
  · by_cases hz : n = 0
    · subst hz; simp
    · have hp : 0 < n := by omega
      have : 0 < (k : Int) * n := Int.mul_pos hk' hp
      have h3 : ¬ (k : Int) * n < 0 := by omega
      have h4 : (k : Int) * n ≠ 0 := by omega
      simp [hn, hz, h3, h4]

-- § hashing

/-- The units written to the hash. -/
inductive Tok where
  | u64 (n : Nat)
  | int (i : Int)
  | byte (n : Nat)
  | text (s : Str)
  deriving DecidableEq

/-- Lexicographic order on keys. -/
def keyLe : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a = b then keyLe r s else a.toNat < b.toNat

/-- Insertion of a hashed entry by key (for sorting map keys). -/
def insertEntry (e : Str × List Tok) : List (Str × List Tok) → List (Str × List Tok)
  | [] => [e]
  | x :: xs => if keyLe e.1 x.1 then e :: x :: xs else x :: insertEntry e xs

/-- Sort hashed entries by key. -/
def sortEntries : List (Str × List Tok) → List (Str × List Tok)
  | [] => []
  | e :: es => insertEntry e (sortEntries es)

mutual
/-- `hashValue`: the sequence of writes. -/
def hash : JV → List Tok
  | .null => [.byte 0]
  | .bool b => [.byte (if b then 1 else 0)]
  | .num n d => let r := normNum n d; [.int (r.1 + 1), .u64 r.2.1, .u64 r.2.2]
  | .str s => [.text s]
  | .arr _ xs => .u64 xs.len :: hashL xs
  | .obj _ m => .u64 m.len :: ((sortEntries (hashO m)).flatMap fun e => .text e.1 :: e.2)
/-- Items, in order. -/
def hashL : JL → List Tok
  | .nil => []
  | .cons v r => hash v ++ hashL r
/-- Entries, before sorting. -/
def hashO : JO → List (Str × List Tok)
  | .nil => []
  | .cons k v r => (k, hash v) :: hashO r
end

/-- Mathematically equal numbers hash identically (1.0 and 1 hash the same). -/
theorem hash_num_scale (n : Int) (d k : Nat) (hk : 0 < k) :
    hash (.num (k * n) (k * d)) = hash (.num n d) := by
  simp only [hash, normNum_scale n d k hk]

/-- 5, 5.0 and "5.00" all hash alike. -/
theorem hash_five : hash (.num 5 1) = hash (.num 50 10) ∧ hash (.num 5 1) = hash (.num 500 100) := by
  decide

/-- Hashing is deterministic: the same map hashes the same regardless of key order. -/
theorem hash_map_order :
    hash (.obj false (.cons ['b'] (.num 2 1) (.cons ['a'] (.num 1 1) .nil))) =
    hash (.obj false (.cons ['a'] (.num 1 1) (.cons ['b'] (.num 4 2) .nil))) := by decide

/-- The length prefix distinguishes [[a],[b]] from [[a,b]]. -/
theorem hash_length_prefix :
    hash (.arr false (.cons (.arr false (.cons (.str ['a']) .nil)) (.cons (.arr false (.cons (.str ['b']) .nil)) .nil))) ≠
    hash (.arr false (.cons (.arr false (.cons (.str ['a']) (.cons (.str ['b']) .nil))) .nil)) := by decide

/-- Hash collisions are possible (nil and false), which is why equal hashes are re-checked with Equal. -/
theorem hash_collision_null_false : hash .null = hash (.bool false) ∧ jeq .null (.bool false) = false :=
  ⟨rfl, rfl⟩

-- § assert

/-- `assert`: nothing on success, panic message on failure. -/
def assert (cond : Bool) (msg : Str) : Except Str Unit :=
  if cond then .ok () else .error ("assertion failed: ".toList ++ msg)

/-- A true assertion does nothing. -/
theorem assert_true (msg : Str) : assert true msg = .ok () := rfl

/-- A false assertion panics with "assertion failed: " followed by the message. -/
theorem assert_false (msg : Str) : assert false msg = .error ("assertion failed: ".toList ++ msg) := rfl

end EinsteinOS.ValueEquality
