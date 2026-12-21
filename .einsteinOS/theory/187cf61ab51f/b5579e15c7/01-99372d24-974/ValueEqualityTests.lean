/-!
# MODULE: value_equality_tests
SOURCES: internal/jsonschema/util_test.go
The utility tests: the `Equal` table (each pair checked reflexively and in both
directions), `jsonType` on decoded JSON texts, and `hashValue` determinism,
number normalization across representations, and acceptance of a bare null.

## Source semantics
* `TestEqual`: 0≠1; 1=1.0; nil≠0; "0"≠0; 2.5=2.5; []int{1,2}=[]float64{1,2};
  nil slice ≠ empty slice (also for slices of maps); {a:1,b:2.0}={a:1.0,b:2}.
  For every row: x1=x1, x2=x2, and Equal(x1,x2)=Equal(x2,x1)=want.
* `TestJSONType`: null→null, 0/0.0/1e2→integer, 0.1→number, ""→string, true→boolean,
  []→array, {}→object.
* `TestHash`: hashing the same value repeatedly gives the same result; 5, uint(5), 5.0,
  json.Number("5") and json.Number("5.00") hash alike; a decoded `null` can be hashed.

## Form template identifiers
* Go value → `JV` (with `cplx` for complex numbers), `Equal` → `jeq`, `jsonType` → `jsonType`,
  `hashValue` → `hash`
* the table rows → `row` / `rowOk`
-/

namespace EinsteinOS.ValueEqualityTests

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
  | cplx (re im : Nat)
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

-- § jsonType

/-- `jsonType`. -/
def jsonType : JV → Str
  | .null => "null".toList
  | .bool _ => "boolean".toList
  | .num n d => if n % (d : Int) = 0 then "integer".toList else "number".toList
  | .str _ => "string".toList
  | .arr _ _ => "array".toList
  | .obj _ _ => "object".toList
  | .cplx _ _ => []

-- § numbers

/-- `big.Rat` normalization: sign, reduced |numerator|, reduced denominator. -/
def normNum (n : Int) (d : Nat) : Int × Nat × Nat :=
  let g := Nat.gcd n.natAbs d
  (if n < 0 then -1 else if n = 0 then 0 else 1, n.natAbs / g, d / g)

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
  | .cplx re im => [.u64 re, .u64 im]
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


-- § TestEqual

/-- One table row checked the way the test does. -/
def rowOk (x1 x2 : JV) (want : Bool) : Bool :=
  jeq x1 x1 && jeq x2 x2 && jeq x1 x2 == want && jeq x2 x1 == want

/-- Shorthand for integers. -/
def i (n : Int) : JV := .num n 1

/-- Shorthand for a non-nil slice. -/
def sl (xs : List JV) : JV := .arr false (xs.foldr JL.cons .nil)

/-- {0, 1, false}. -/
theorem equal_0_1 : rowOk (i 0) (i 1) false = true := by decide

/-- {1, 1.0, true}. -/
theorem equal_1_1f : rowOk (i 1) (.num 10 10) true = true := by decide

/-- {nil, 0, false}. -/
theorem equal_nil_0 : rowOk .null (i 0) false = true := by decide

/-- {"0", 0, false}. -/
theorem equal_str0_0 : rowOk (.str ['0']) (i 0) false = true := by decide

/-- {2.5, 2.5, true}. -/
theorem equal_2_5 : rowOk (.num 5 2) (.num 5 2) true = true := by decide

/-- {[]int{1, 2}, []float64{1.0, 2.0}, true}. -/
theorem equal_slices : rowOk (sl [i 1, i 2]) (sl [.num 10 10, .num 20 10]) true = true := by decide

/-- {[]int(nil), []int{}, false}. -/
theorem equal_nil_slice : rowOk (.arr true .nil) (.arr false .nil) false = true := by decide

/-- {[]map[string]any(nil), []map[string]any{}, false}. -/
theorem equal_nil_map_slice : rowOk (.arr true .nil) (sl []) false = true := by decide

/-- {map{a:1, b:2.0}, map{a:1.0, b:2}, true}. -/
theorem equal_maps :
    rowOk (.obj false (.cons ['a'] (i 1) (.cons ['b'] (.num 20 10) .nil)))
          (.obj false (.cons ['a'] (.num 10 10) (.cons ['b'] (i 2) .nil))) true = true := by decide

-- § TestJSONType

/-- null → "null". -/
theorem type_null : jsonType .null = "null".toList := rfl

/-- 0, 0.0 and 1e2 → "integer". -/
theorem type_integers :
    jsonType (.num 0 1) = "integer".toList ∧ jsonType (.num 0 10) = "integer".toList ∧
    jsonType (.num 100 1) = "integer".toList := by decide

/-- 0.1 → "number". -/
theorem type_number : jsonType (.num 1 10) = "number".toList := by decide

/-- "" → "string", true → "boolean", [] → "array", {} → "object". -/
theorem type_others :
    jsonType (.str []) = "string".toList ∧ jsonType (.bool true) = "boolean".toList ∧
    jsonType (sl []) = "array".toList ∧ jsonType (.obj false .nil) = "object".toList := ⟨rfl, rfl, rfl, rfl⟩

-- § TestHash

/-- The test's composite value (the embedded *Schema is represented by its exported fields). -/
def hashSample : JV :=
  .obj false (.cons ['s'] (sl [i 1, .str "foo".toList, .null, .bool true])
    (.cons ['f'] (.num 5 2)
    (.cons ['m'] (.obj false (.cons ['n'] (.num 123456 1000)
        (.cons "schema".toList (.obj false (.cons "Type".toList (.str "integer".toList)
          (.cons "UniqueItems".toList (.bool true) .nil))) .nil)))
    (.cons ['c'] (.cplx 12 34)
    (.cons ['n'] .null .nil)))))

/-- Hashing is consistent: running it again (any number of times) gives the same result. -/
theorem hash_consistent (k : Nat) : (List.replicate k (hash hashSample)).all (· == hash hashSample) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ]

/-- 5, uint(5), 5.0, json.Number("5") and json.Number("5.00") all hash the same. -/
theorem hash_fives :
    hash (i 5) = hash (.num 5 1) ∧ hash (i 5) = hash (.num 50 10) ∧ hash (i 5) = hash (.num 500 100) := by decide

/-- A bare JSON null can be hashed. -/
theorem hash_null : hash .null = [.byte 0] := rfl

/-- Map key order does not matter for the sample. -/
theorem hash_sample_key_order :
    hash (.obj false (.cons ['n'] .null (.cons ['f'] (.num 5 2) .nil))) =
    hash (.obj false (.cons ['f'] (.num 5 2) (.cons ['n'] .null .nil))) := by decide

end EinsteinOS.ValueEqualityTests
