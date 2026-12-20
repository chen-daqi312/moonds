/-!
# MODULE: json_value_equality
SOURCES: internal/jsonschema/util.go
Equality, hashing and JSON-type classification of Go values that represent JSON
values, as required by `enum`, `const`, `uniqueItems` and `type`.

## Source semantics
* `Equal` is `reflect.DeepEqual` except that numbers are compared by mathematical
  value: any two values for which `jsonNumber` succeeds are equal iff their `big.Rat`s
  are equal (so `1` and `1.0` are equal).
* Invalid (nil interface) values are equal only to each other; values of different
  kinds are unequal; a nil slice differs from an empty slice; slices compare
  element-wise; maps compare key-wise; structs must have the same type and compare
  their exported fields (unexported fields are ignored).
* `jsonNumber` succeeds for ints, uints, floats and parseable `json.Number`s; a
  `json.Number` that does not parse (e.g. `1e9999999`) is a Go string, so it is then
  compared, hashed and typed as a string.
* `hashValue` writes equal values (in the sense of `Equal`) identically: numbers are
  written in normalized `big.Rat` form, arrays and maps with a length prefix, maps in
  sorted key order, and structs as their exported field values only.
* `equalValue` compares functions only when both are nil and of the same type (functions of
  different types are unequal; otherwise it panics) and panics on any other non-JSON kind;
  `hashValue` panics on functions, channels and maps with non-string keys, and writes a
  complex number as its real then imaginary part.
* `jsonType` maps nil to `null`, ints/uints and integral floats to `integer`, other
  floats to `number`, bool/string to `boolean`/`string`, slices and arrays to `array`,
  and maps and structs to `object`.

## Form template identifiers
reflect.Value (JSON) → `JVal` {invalid, bool, num, str, arr isNil, obj isNil, strct type fields};
Go numeric kinds → `GoNum` {int, uint, float, jnum (json.Number text, parse result)};
big.Rat → `Rat` (normalized, so equal rationals are identical); jsonNumber → `numOf`;
equalValue → `equalV` (+ `equalL` for slices, `equalO` for maps and struct fields);
hashValue → `hashV` (+ `hashL`, `hashO`, `hashF` for struct fields) emitting `Tok`s; jsonType → `jsonType`.
Maps are modelled in the sorted-key canonical order that `hashValue` writes them in;
struct fields are the exported fields in declaration order; the non-JSON kinds are
`OtherKind`, with panics as `Except.error` (`equalOther`, `hashOther`).
-/

namespace EinsteinOS.JsonValue

-- § Values

/-- The numeric Go kinds that `jsonNumber` understands. -/
inductive GoNum where
  | int (i : Int)
  | uint (n : Nat)
  | float (r : Rat)
  | jnum (text : String) (parsed : Option Rat)

mutual
/-- A Go value representing a JSON value. -/
inductive JVal where
  | invalid
  | bool (b : Bool)
  | num (g : GoNum)
  | str (s : String)
  | arr (isNil : Bool) (xs : JList)
  | obj (isNil : Bool) (kv : JObj)
  | strct (typeName : String) (fields : JObj)
/-- The elements of a slice. -/
inductive JList where
  | nil
  | cons (x : JVal) (xs : JList)
/-- The entries of a map with string keys, in key order. -/
inductive JObj where
  | nil
  | cons (k : String) (v : JVal) (r : JObj)
end

/-- `jsonNumber` on a numeric kind. -/
def GoNum.toRat? : GoNum → Option Rat
  | .int i => some i
  | .uint n => some n
  | .float r => some r
  | .jnum _ v => v

/-- `jsonNumber`: the value as a `big.Rat`, or `none` if it is not a number. -/
def numOf : JVal → Option Rat
  | .num g => g.toRat?
  | _ => none

/-- The text of a value of Go string kind (strings and unparseable `json.Number`s). -/
def strText : JVal → Option String
  | .str s => some s
  | .num (.jnum t none) => some t
  | _ => none

-- § Equality

mutual
/-- `equalValue`. -/
def equalV : JVal → JVal → Bool
  | .invalid, .invalid => true
  | .invalid, _ => false
  | _, .invalid => false
  | .arr n1 xs, .arr n2 ys => n1 == n2 && equalL xs ys
  | .obj n1 a, .obj n2 b => n1 == n2 && equalO a b
  | .strct t1 a, .strct t2 b => t1 == t2 && equalO a b
  | .bool a, .bool b => a == b
  | x, y =>
    match numOf x, numOf y with
    | some a, some b => decide (a = b)
    | _, _ =>
      match strText x, strText y with
      | some s, some t => s == t
      | _, _ => false
/-- Element-wise slice equality (unequal lengths are unequal). -/
def equalL : JList → JList → Bool
  | .nil, .nil => true
  | .cons x xs, .cons y ys => equalV x y && equalL xs ys
  | _, _ => false
/-- Key-wise map equality. -/
def equalO : JObj → JObj → Bool
  | .nil, .nil => true
  | .cons k v r, .cons k' v' r' => k == k' && equalV v v' && equalO r r'
  | _, _ => false
end

/-- `Equal(x, y)`. -/
def Equal (x y : JVal) : Bool := equalV x y

mutual
/-- Every value is equal to itself. -/
theorem equalV_refl : ∀ x : JVal, equalV x x = true
  | .invalid => rfl
  | .bool b => by simp [equalV]
  | .num g => by
    cases g with
    | int i => simp [equalV, numOf, GoNum.toRat?]
    | uint n => simp [equalV, numOf, GoNum.toRat?]
    | float r => simp [equalV, numOf, GoNum.toRat?]
    | jnum t v => cases v <;> simp [equalV, numOf, GoNum.toRat?, strText]
  | .str s => by simp [equalV, numOf, strText]
  | .arr n xs => by simp [equalV, equalL_refl xs]
  | .obj n o => by simp [equalV, equalO_refl o]
  | .strct t o => by simp [equalV, equalO_refl o]
/-- Every slice is equal to itself. -/
theorem equalL_refl : ∀ x : JList, equalL x x = true
  | .nil => rfl
  | .cons x xs => by simp [equalL, equalV_refl x, equalL_refl xs]
/-- Every map is equal to itself. -/
theorem equalO_refl : ∀ x : JObj, equalO x x = true
  | .nil => rfl
  | .cons k v r => by simp [equalO, equalV_refl v, equalO_refl r]
end

/-- An invalid value (nil interface) is equal exactly to another invalid value. -/
theorem equal_invalid_iff (y : JVal) : equalV .invalid y = true ↔ y = .invalid := by
  cases y <;> simp [equalV]

/-- Two numbers are equal exactly when their rational values are equal. -/
theorem equal_num (g h : GoNum) (a b : Rat) (ha : g.toRat? = some a) (hb : h.toRat? = some b) :
    equalV (.num g) (.num h) = decide (a = b) := by
  simp [equalV, numOf, ha, hb]

/-- Numbers compare by value regardless of Go kind: an int equals the float of the same value. -/
theorem equal_int_float (i : Int) : equalV (.num (.int i)) (.num (.float i)) = true := by
  simp [equalV, numOf, GoNum.toRat?]

/-- A uint equals the int of the same value. -/
theorem equal_uint_int (n : Nat) : equalV (.num (.uint n)) (.num (.int n)) = true := by
  simp [equalV, numOf, GoNum.toRat?]; rfl

/-- A parseable `json.Number` equals any number of the same value. -/
theorem equal_jnum_parsed (t : String) (r : Rat) :
    equalV (.num (.jnum t (some r))) (.num (.float r)) = true := by
  simp [equalV, numOf, GoNum.toRat?]

/-- An unparseable `json.Number` is a Go string, so it equals the string with the same text. -/
theorem equal_jnum_unparsed_str (t : String) :
    equalV (.num (.jnum t none)) (.str t) = true := by
  simp [equalV, numOf, GoNum.toRat?, strText]

/-- An unparseable `json.Number` is not equal to any genuine number. -/
theorem equal_jnum_unparsed_int (t : String) (i : Int) :
    equalV (.num (.jnum t none)) (.num (.int i)) = false := by
  simp [equalV, numOf, GoNum.toRat?, strText]

/-- Values of different kinds are unequal: a boolean is never equal to a string. -/
theorem equal_bool_str (b : Bool) (s : String) : equalV (.bool b) (.str s) = false := by
  simp [equalV, numOf, strText]

/-- A number is never equal to a string. -/
theorem equal_num_str (i : Int) (s : String) : equalV (.num (.int i)) (.str s) = false := by
  simp [equalV, numOf, strText, GoNum.toRat?]

/-- An array is never equal to an object. -/
theorem equal_arr_obj (n m : Bool) (xs : JList) (o : JObj) :
    equalV (.arr n xs) (.obj m o) = false := by
  simp [equalV, numOf, strText]

/-- A nil slice differs from an empty (non-nil) slice. -/
theorem equal_nil_slice_empty : equalV (.arr true .nil) (.arr false .nil) = false := by
  simp [equalV]

/-- A nil map differs from an empty (non-nil) map. -/
theorem equal_nil_map_empty : equalV (.obj true .nil) (.obj false .nil) = false := by
  simp [equalV]

/-- Slices of different lengths are unequal. -/
theorem equal_length_mismatch (x : JVal) :
    equalV (.arr false .nil) (.arr false (.cons x .nil)) = false := by
  simp [equalV, equalL]

/-- Strings compare by content. -/
theorem equal_str (s t : String) : equalV (.str s) (.str t) = (s == t) := by
  simp [equalV, numOf, strText]

/-- Booleans compare by value. -/
theorem equal_bool (a b : Bool) : equalV (.bool a) (.bool b) = (a == b) := by
  simp [equalV]

/-- Maps with a key whose values differ are unequal. -/
theorem equal_obj_value (k : String) (v w : JVal) (h : equalV v w = false) :
    equalV (.obj false (.cons k v .nil)) (.obj false (.cons k w .nil)) = false := by
  simp [equalV, equalO, h]

/-- Structs compare field by field (exported fields only). -/
theorem equal_strct (t : String) (a b : JObj) : equalV (.strct t a) (.strct t b) = equalO a b := by
  simp [equalV]

/-- Structs of different types are unequal. -/
theorem equal_strct_type (t u : String) (a b : JObj) (h : t ≠ u) :
    equalV (.strct t a) (.strct u b) = false := by
  simp [equalV, h]

/-- A struct is never equal to a map, even with the same entries. -/
theorem equal_strct_obj (t : String) (n : Bool) (a : JObj) : equalV (.strct t a) (.obj n a) = false := by
  simp [equalV, numOf, strText]

-- § Hashing

/-- The data written to a `maphash.Hash`. -/
inductive Tok where
  | num (r : Rat)
  | byte (b : Nat)
  | str (s : String)
  | len (n : Nat)

mutual
/-- Number of elements of a slice. -/
def lenL : JList → Nat
  | .nil => 0
  | .cons _ xs => lenL xs + 1
end

/-- Number of entries of a map. -/
def lenO : JObj → Nat
  | .nil => 0
  | .cons _ _ r => lenO r + 1

mutual
/-- `hashValue`: the sequence written for a value. -/
def hashV : JVal → List Tok
  | .num g =>
    match g.toRat? with
    | some r => [.num r]
    | none => match g with
      | .jnum t _ => [.str t]
      | _ => []
  | .invalid => [.byte 0]
  | .bool b => [.byte (if b then 1 else 0)]
  | .str s => [.str s]
  | .arr _ xs => .len (lenL xs) :: hashL xs
  | .obj _ o => .len (lenO o) :: hashO o
  | .strct _ fs => hashF fs
/-- The elements of a slice, in order. -/
def hashL : JList → List Tok
  | .nil => []
  | .cons x xs => hashV x ++ hashL xs
/-- Each key followed by its value, in key order. -/
def hashO : JObj → List Tok
  | .nil => []
  | .cons k v r => .str k :: (hashV v ++ hashO r)
/-- The exported fields of a struct: their values only, in field order. -/
def hashF : JObj → List Tok
  | .nil => []
  | .cons _ v r => hashV v ++ hashF r
end

/-- Equal slices have equal length. -/
theorem lenL_of_equalL : ∀ (xs ys : JList), equalL xs ys = true → lenL xs = lenL ys
  | .nil, .nil, _ => rfl
  | .cons _ xs, .cons _ ys, h => by
    simp only [equalL, Bool.and_eq_true] at h
    simp [lenL, lenL_of_equalL xs ys h.2]
  | .nil, .cons _ _, h => by simp [equalL] at h
  | .cons _ _, .nil, h => by simp [equalL] at h

/-- Equal maps have equal size. -/
theorem lenO_of_equalO : ∀ (a b : JObj), equalO a b = true → lenO a = lenO b
  | .nil, .nil, _ => rfl
  | .cons _ _ r, .cons _ _ r', h => by
    simp only [equalO, Bool.and_eq_true] at h
    simp [lenO, lenO_of_equalO r r' h.2]
  | .nil, .cons _ _ _, h => by simp [equalO] at h
  | .cons _ _ _, .nil, h => by simp [equalO] at h

/-- `1` and `1.0` hash the same: numbers are hashed by their normalized rational value. -/
theorem hash_int_float (i : Int) : hashV (.num (.int i)) = hashV (.num (.float i)) := by
  simp [hashV, GoNum.toRat?]

/-- An unparseable `json.Number` hashes like the string with the same text. -/
theorem hash_jnum_unparsed (t : String) : hashV (.num (.jnum t none)) = hashV (.str t) := by
  simp [hashV, GoNum.toRat?]

/-- A value that is a number has no string text. -/
theorem strText_of_toRat (g : GoNum) (r : Rat) (h : g.toRat? = some r) :
    strText (.num g) = none := by
  cases g with
  | jnum t p => cases p <;> simp_all [strText, GoNum.toRat?]
  | _ => rfl

/-- What `hashValue` writes for a numeric kind: the rational if it parses, else the text. -/
theorem hash_num_eq (g : GoNum) :
    hashV (.num g) = (match g.toRat? with
      | some r => [Tok.num r]
      | none => match strText (.num g) with
        | some t => [Tok.str t]
        | none => []) := by
  cases g with
  | jnum t p => cases p <;> rfl
  | _ => rfl

/-- How `equalValue` compares two numeric kinds: by value if both parse, else as strings. -/
theorem equal_num_eq (g h : GoNum) :
    equalV (.num g) (.num h) = (match g.toRat?, h.toRat? with
      | some a, some b => decide (a = b)
      | _, _ => match strText (.num g), strText (.num h) with
        | some s, some t => s == t
        | _, _ => false) := by
  simp only [equalV, numOf]

/-- Equal scalar numbers hash identically. -/
theorem hash_num_congr (g h : GoNum) (e : equalV (.num g) (.num h) = true) :
    hashV (.num g) = hashV (.num h) := by
  rw [hash_num_eq, hash_num_eq]
  rw [equal_num_eq] at e
  cases hg : g.toRat? with
  | none =>
    cases hh : h.toRat? with
    | none =>
      simp only [hg, hh] at e ⊢
      cases hs : strText (.num g) <;> cases ht : strText (.num h) <;> simp_all
    | some b =>
      have := strText_of_toRat h b hh
      simp only [hg, hh, this] at e ⊢
      cases hs : strText (.num g) <;> simp_all
  | some a =>
    cases hh : h.toRat? with
    | none =>
      have := strText_of_toRat g a hg
      simp only [hg, hh, this] at e ⊢
      cases ht : strText (.num h) <;> simp_all
    | some b => simp_all

mutual
/-- Calls to `hashValue` with equal values write the same sequence. -/
theorem hashV_congr : ∀ (x y : JVal), equalV x y = true → hashV x = hashV y
  | .invalid, .invalid, _ => rfl
  | .num g, .num h, e => hash_num_congr g h e
  | .num g, .str s, e => by
    cases g with
    | jnum t p => cases p <;> simp_all [equalV, hashV, numOf, strText, GoNum.toRat?]
    | _ => simp_all [equalV, numOf, strText, GoNum.toRat?]
  | .str s, .num g, e => by
    cases g with
    | jnum t p => cases p <;> simp_all [equalV, hashV, numOf, strText, GoNum.toRat?]
    | _ => simp_all [equalV, numOf, strText, GoNum.toRat?]
  | .str s, .str t, e => by simp_all [equalV, hashV, numOf, strText]
  | .bool a, .bool b, e => by simp_all [equalV, hashV]
  | .arr n xs, .arr m ys, e => by
    simp only [equalV, Bool.and_eq_true] at e
    simp [hashV, lenL_of_equalL xs ys e.2, hashL_congr xs ys e.2]
  | .obj n a, .obj m b, e => by
    simp only [equalV, Bool.and_eq_true] at e
    simp [hashV, lenO_of_equalO a b e.2, hashO_congr a b e.2]
  | .strct t a, .strct u b, e => by
    simp only [equalV, Bool.and_eq_true] at e
    simp [hashV, hashF_congr a b e.2]
  | .invalid, .bool _, e | .invalid, .num _, e | .invalid, .str _, e
  | .invalid, .arr _ _, e | .invalid, .obj _ _, e | .invalid, .strct _ _, e
  | .bool _, .invalid, e | .num _, .invalid, e | .str _, .invalid, e
  | .arr _ _, .invalid, e | .obj _ _, .invalid, e | .strct _ _, .invalid, e => by
    simp [equalV] at e
  | .num g, .strct _ _, e | .strct _ _, .num g, e => by
    cases g <;> (try (rename_i p; cases p)) <;> simp [equalV, numOf, strText, GoNum.toRat?] at e
  | .bool _, .strct _ _, e | .strct _ _, .bool _, e
  | .str _, .strct _ _, e | .strct _ _, .str _, e
  | .arr _ _, .strct _ _, e | .strct _ _, .arr _ _, e
  | .obj _ _, .strct _ _, e | .strct _ _, .obj _ _, e => by
    simp [equalV, numOf, strText] at e
  | .bool _, .num g, e | .num g, .bool _, e => by
    cases g <;> (try (rename_i p; cases p)) <;> simp [equalV, numOf, strText, GoNum.toRat?] at e
  | .num g, .arr _ _, e | .arr _ _, .num g, e
  | .num g, .obj _ _, e | .obj _ _, .num g, e => by
    cases g <;> (try (rename_i p; cases p)) <;> simp [equalV, numOf, strText, GoNum.toRat?] at e
  | .bool _, .str _, e | .str _, .bool _, e
  | .bool _, .arr _ _, e | .arr _ _, .bool _, e
  | .bool _, .obj _ _, e | .obj _ _, .bool _, e
  | .str _, .arr _ _, e | .arr _ _, .str _, e
  | .str _, .obj _ _, e | .obj _ _, .str _, e
  | .arr _ _, .obj _ _, e | .obj _ _, .arr _ _, e => by
    simp [equalV, numOf, strText] at e
/-- Equal slices hash identically. -/
theorem hashL_congr : ∀ (xs ys : JList), equalL xs ys = true → hashL xs = hashL ys
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, e => by
    simp only [equalL, Bool.and_eq_true] at e
    simp [hashL, hashV_congr x y e.1, hashL_congr xs ys e.2]
  | .nil, .cons _ _, e => by simp [equalL] at e
  | .cons _ _, .nil, e => by simp [equalL] at e
/-- Equal maps hash identically. -/
theorem hashO_congr : ∀ (a b : JObj), equalO a b = true → hashO a = hashO b
  | .nil, .nil, _ => rfl
  | .cons k v r, .cons k' v' r', e => by
    simp only [equalO, Bool.and_eq_true, beq_iff_eq] at e
    simp [hashO, e.1.1, hashV_congr v v' e.1.2, hashO_congr r r' e.2]
  | .nil, .cons _ _ _, e => by simp [equalO] at e
  | .cons _ _ _, .nil, e => by simp [equalO] at e
/-- Structs with equal fields hash identically. -/
theorem hashF_congr : ∀ (a b : JObj), equalO a b = true → hashF a = hashF b
  | .nil, .nil, _ => rfl
  | .cons k v r, .cons k' v' r', e => by
    simp only [equalO, Bool.and_eq_true, beq_iff_eq] at e
    simp [hashF, hashV_congr v v' e.1.2, hashF_congr r r' e.2]
  | .nil, .cons _ _ _, e => by simp [equalO] at e
  | .cons _ _ _, .nil, e => by simp [equalO] at e
end

/-- Contrapositive used by `uniqueItems`: values with different hashes are unequal. -/
theorem unequal_of_hash_ne (x y : JVal) (h : hashV x ≠ hashV y) : equalV x y = false := by
  cases e : equalV x y
  · rfl
  · exact absurd (hashV_congr x y e) h

/-- A struct writes only its field values: field names and field count are not hashed. -/
theorem hash_strct (t : String) (k : String) (v : JVal) :
    hashV (.strct t (.cons k v .nil)) = hashV v := by
  simp [hashV, hashF]

/-- The length prefix separates `[[]]` from `[]`. -/
theorem hash_length_prefix :
    hashV (.arr false .nil) ≠ hashV (.arr false (.cons (.arr false .nil) .nil)) := by
  simp [hashV, lenL]

-- § JSON types

/-- `jsonType`: the JSON Schema type name of a value. -/
def jsonType : JVal → String
  | .invalid => "null"
  | .num (.int _) => "integer"
  | .num (.uint _) => "integer"
  | .num (.float r) => if r.den = 1 then "integer" else "number"
  | .num (.jnum _ _) => "string"
  | .bool _ => "boolean"
  | .str _ => "string"
  | .arr _ _ => "array"
  | .obj _ _ => "object"
  | .strct _ _ => "object"

/-- A nil value has type `null`. -/
theorem jsonType_invalid : jsonType .invalid = "null" := rfl

/-- Every Go integer has type `integer`. -/
theorem jsonType_int (i : Int) : jsonType (.num (.int i)) = "integer" := rfl

/-- Every Go unsigned integer has type `integer`. -/
theorem jsonType_uint (n : Nat) : jsonType (.num (.uint n)) = "integer" := rfl

/-- A float with no fractional part has type `integer`. -/
theorem jsonType_float_integral (r : Rat) (h : r.den = 1) :
    jsonType (.num (.float r)) = "integer" := by simp [jsonType, h]

/-- A float with a fractional part has type `number`. -/
theorem jsonType_float_fractional (r : Rat) (h : r.den ≠ 1) :
    jsonType (.num (.float r)) = "number" := by simp [jsonType, h]

/-- A `json.Number` has Go string kind, so `jsonType` calls it a `string`. -/
theorem jsonType_jnum (t : String) (p : Option Rat) : jsonType (.num (.jnum t p)) = "string" := rfl

/-- Booleans have type `boolean`. -/
theorem jsonType_bool (b : Bool) : jsonType (.bool b) = "boolean" := rfl

/-- Strings have type `string`. -/
theorem jsonType_str (s : String) : jsonType (.str s) = "string" := rfl

/-- A nil slice is still a JSON array. -/
theorem jsonType_nil_slice (xs : JList) : jsonType (.arr true xs) = "array" := rfl

/-- Maps have type `object`. -/
theorem jsonType_obj (n : Bool) (o : JObj) : jsonType (.obj n o) = "object" := rfl

/-- Structs have type `object`. -/
theorem jsonType_strct (t : String) (fs : JObj) : jsonType (.strct t fs) = "object" := rfl

/-- `jsonType` only ever returns one of the seven JSON Schema type names. -/
theorem jsonType_range (v : JVal) :
    jsonType v ∈ ["null", "boolean", "object", "array", "number", "string", "integer"] := by
  cases v with
  | num g => cases g with
    | float r => by_cases h : r.den = 1 <;> simp [jsonType, h]
    | _ => simp [jsonType]
  | _ => simp [jsonType]

-- § assert

/-- `assert(cond, msg)`: panics when the condition fails. -/
def assertOk (cond : Bool) : Except String Unit :=
  if cond then .ok () else .error "assertion failed"

/-- `assert` succeeds exactly when its condition holds. -/
theorem assertOk_iff (c : Bool) : (assertOk c).toOption = some () ↔ c = true := by
  cases c <;> simp [assertOk, Except.toOption]

-- § Kinds that are not JSON

/-- Go kinds outside the JSON model, as seen by `equalValue` and `hashValue`. -/
inductive OtherKind where
  | func (typeId : Nat) (isNil : Bool)
  | chan
  | complex (re im : Rat)
  | mapNonStringKey

/-- `equalValue` on two values of these kinds (`.error` is a panic). -/
def equalOther : OtherKind → OtherKind → Except String Bool
  | .func t1 n1, .func t2 n2 =>
    if t1 ≠ t2 then .ok false
    else if n1 && n2 then .ok true
    else .error "cannot compare functions"
  | _, _ => .error "unsupported kind"

/-- Functions of different types are unequal. -/
theorem equalOther_func_types (t1 t2 : Nat) (n1 n2 : Bool) (h : t1 ≠ t2) :
    equalOther (.func t1 n1) (.func t2 n2) = .ok false := by simp [equalOther, h]

/-- Two nil functions of the same type are equal. -/
theorem equalOther_func_nil (t : Nat) : equalOther (.func t true) (.func t true) = .ok true := by
  simp [equalOther]

/-- Comparing a non-nil function panics. -/
theorem equalOther_func_panic (t : Nat) (n : Bool) :
    (equalOther (.func t false) (.func t n)).toOption = none := by
  simp [equalOther, Except.toOption]

/-- Comparing channels panics ("unsupported kind"). -/
theorem equalOther_chan : (equalOther .chan .chan).toOption = none := rfl

/-- Comparing complex numbers panics: they are not JSON numbers. -/
theorem equalOther_complex (a b c d : Rat) :
    (equalOther (.complex a b) (.complex c d)).toOption = none := rfl

/-- `hashValue` on these kinds (`.error` is a panic). -/
def hashOther : OtherKind → Except String (List Tok)
  | .complex re im => .ok [.num re, .num im]
  | .func _ _ => .error "unsupported kind"
  | .chan => .error "unsupported kind"
  | .mapNonStringKey => .error "map with non-string key"

/-- Hashing a function panics. -/
theorem hashOther_func (t : Nat) (n : Bool) : (hashOther (.func t n)).toOption = none := rfl

/-- Hashing a channel panics. -/
theorem hashOther_chan : (hashOther .chan).toOption = none := rfl

/-- Hashing a map whose key type is not string panics. -/
theorem hashOther_map_key : (hashOther .mapNonStringKey).toOption = none := rfl

/-- A complex number is hashed as its real part then its imaginary part. -/
theorem hashOther_complex (re im : Rat) : hashOther (.complex re im) = .ok [.num re, .num im] := rfl

/-- Swapping real and imaginary parts changes the hash data. -/
theorem hashOther_complex_order (a b : Rat) (h : a ≠ b) :
    hashOther (.complex a b) ≠ hashOther (.complex b a) := by
  simp [hashOther, h]

end EinsteinOS.JsonValue
