/-!
# MODULE: json_pointer_navigation
SOURCES: internal/jsonschema/json_pointer.go
RFC 6901 JSON Pointers as used by the JSON Schema resolver: segment escaping
(`~` ↦ `~0`, `/` ↦ `~1`), splitting a pointer into segments, array-index segment
checks, and dereferencing a pointer inside a schema tree.

## Source semantics
* `escapeJSONPointerSegment` / `unescapeJSONPointerSegment` are `strings.NewReplacer`
  rewrites; unescaping is a single left-to-right pass, so `~01` decodes to `~1`
  (never to `/`), and unescape ∘ escape is the identity.
* `parseJSONPointer ""` is the empty segment list (the root); any other pointer must
  begin with `/`; the rest is split on every `/` without coalescing, so a trailing
  `/` yields a final empty segment; segments are unescaped only if `~` occurs.
* An array segment must not be `-`, must not have leading zeroes, must parse with
  `strconv.Atoi` (which accepts an optional sign) and must be in bounds.
* `lookupSchemaField "type"` returns `Type` when it is non-zero, otherwise `Types`.
* `dereferenceJSONPointer` walks schema fields, slices and maps and succeeds only if
  it ends on a schema.

## Form template identifiers
escapeJSONPointerSegment → `escape`; unescapeJSONPointerSegment → `unescape`;
strings.Split(ptr[1:], "/") → `splitSlash`; parseJSONPointer → `parse`;
the array case of dereferenceJSONPointer → `arraySegment` (strconv.Atoi → `atoi`);
lookupSchemaField("type") → `lookupType`; dereferenceJSONPointer → `deref`
over `Node` (Schema struct = `Node.schema`, []*Schema = `Node.slice`,
map[string]*Schema = `Node.map`, any other Go value = `Node.other`).
Text is modelled as `List Char` (Go string bytes, ASCII for the special characters).
-/

namespace EinsteinOS.JsonPointer

-- § Segment escaping

/-- `escapeJSONPointerSegment`: replace `~` by `~0` and `/` by `~1`. -/
def escape : List Char → List Char
  | [] => []
  | c :: cs =>
    if c = '~' then '~' :: '0' :: escape cs
    else if c = '/' then '~' :: '1' :: escape cs
    else c :: escape cs

/-- `unescapeJSONPointerSegment`: one left-to-right pass of `~0 ↦ ~`, `~1 ↦ /`. -/
def unescape : List Char → List Char
  | [] => []
  | [c] => [c]
  | c :: d :: cs =>
    if c = '~' ∧ d = '0' then '~' :: unescape cs
    else if c = '~' ∧ d = '1' then '/' :: unescape cs
    else c :: unescape (d :: cs)

/-- Unescaping undoes escaping: every segment survives a round trip. -/
theorem unescape_escape : ∀ s : List Char, unescape (escape s) = s
  | [] => rfl
  | c :: cs => by
    by_cases h1 : c = '~'
    · subst h1; simp [escape, unescape, unescape_escape cs]
    · by_cases h2 : c = '/'
      · subst h2; simp [escape, unescape, unescape_escape cs]
      · have ih := unescape_escape cs
        simp only [escape, h1, h2, ite_false]
        cases hcs : escape cs with
        | nil => rw [hcs] at ih; simp [unescape, ← ih]
        | cons d ds =>
          rw [hcs] at ih
          simp [unescape, h1, ih]

/-- An escaped segment never contains `/`, so it cannot be split by the parser. -/
theorem slash_not_mem_escape : ∀ s : List Char, '/' ∉ escape s
  | [] => by simp [escape]
  | c :: cs => by
    have ih := slash_not_mem_escape cs
    by_cases h1 : c = '~'
    · simp [escape, h1, ih]
    · by_cases h2 : c = '/'
      · simp [escape, h2, ih]
      · simp [escape, h1, h2, ih]; exact fun h => h2 h.symm

/-- Escaping is the identity on segments containing neither `~` nor `/`. -/
theorem escape_eq_self : ∀ s : List Char, '~' ∉ s → '/' ∉ s → escape s = s
  | [] => fun _ _ => rfl
  | c :: cs => by
    intro h1 h2
    simp only [List.mem_cons, not_or] at h1 h2
    simp [escape, Ne.symm h1.1, Ne.symm h2.1, escape_eq_self cs h1.2 h2.2]

/-- Unescaping is the identity on segments that contain no `~`. -/
theorem unescape_eq_self : ∀ s : List Char, '~' ∉ s → unescape s = s
  | [] => fun _ => rfl
  | [c] => fun _ => rfl
  | c :: d :: cs => by
    intro h
    have hc : c ≠ '~' := fun e => h (by simp [e])
    have ht : '~' ∉ d :: cs := fun e => h (List.mem_cons_of_mem _ e)
    simp [unescape, hc, unescape_eq_self (d :: cs) ht]

/-- Escaping never shortens a segment. -/
theorem length_le_escape : ∀ s : List Char, s.length ≤ (escape s).length
  | [] => by simp [escape]
  | c :: cs => by
    have ih := length_le_escape cs
    by_cases h1 : c = '~'
    · simp [escape, h1]; omega
    · by_cases h2 : c = '/'
      · simp [escape, h2]; omega
      · simp [escape, h1, h2]; omega

/-- The unescaper is single-pass: `~01` decodes to `~1`, not to `/`. -/
theorem unescape_single_pass : unescape ['~', '0', '1'] = ['~', '1'] := by decide

/-- Escaping `a/b~c` gives `a~1b~0c` (the RFC 6901 example encoding). -/
theorem escape_example : escape "a/b~c".toList = "a~1b~0c".toList := by decide

/-- Escape is not a left inverse of unescape: `~2` unescapes to itself but escapes to `~02`. -/
theorem escape_unescape_not_id : escape (unescape ['~', '2']) ≠ ['~', '2'] := by decide

-- § Splitting a pointer into segments

/-- `strings.Split(s, "/")`: split at every `/`, keeping empty segments. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '/' then [] :: splitSlash cs
    else (c :: (splitSlash cs).headD []) :: (splitSlash cs).tail

/-- Splitting always yields at least one segment. -/
theorem splitSlash_ne_nil : ∀ s : List Char, splitSlash s ≠ []
  | [] => by simp [splitSlash]
  | c :: cs => by by_cases h : c = '/' <;> simp [splitSlash, h]

/-- A string without `/` is a single segment. -/
theorem splitSlash_of_no_slash : ∀ s : List Char, '/' ∉ s → splitSlash s = [s]
  | [] => fun _ => rfl
  | c :: cs => by
    intro h
    simp only [List.mem_cons, not_or] at h
    simp [splitSlash, Ne.symm h.1, splitSlash_of_no_slash cs h.2]

/-- Splitting `x ++ "/" ++ y` where `x` has no `/` puts `x` first and splits `y` after it. -/
theorem splitSlash_append_slash :
    ∀ (x y : List Char), '/' ∉ x → splitSlash (x ++ '/' :: y) = x :: splitSlash y
  | [], y => fun _ => by simp [splitSlash]
  | c :: cs, y => by
    intro h
    simp only [List.mem_cons, not_or] at h
    simp [splitSlash, Ne.symm h.1, splitSlash_append_slash cs y h.2]

/-- Unlike file paths, consecutive slashes are not coalesced. -/
theorem splitSlash_no_coalesce : splitSlash ['/', '/'] = [[], [], []] := by decide

/-- No segment produced by splitting contains `/`. -/
theorem slash_not_mem_of_mem_splitSlash :
    ∀ (s seg : List Char), seg ∈ splitSlash s → '/' ∉ seg
  | [], seg => by simp [splitSlash]; intro h; subst h; simp
  | c :: cs, seg => by
    intro hm
    have ih := slash_not_mem_of_mem_splitSlash cs
    by_cases h : c = '/'
    · simp [splitSlash, h] at hm
      rcases hm with rfl | hm
      · simp
      · exact ih _ hm
    · simp only [splitSlash, h, ite_false, List.mem_cons] at hm
      rcases hm with rfl | hm
      · cases hs : splitSlash cs with
        | nil => exact absurd hs (splitSlash_ne_nil cs)
        | cons hd tl =>
          have := ih hd (by simp [hs])
          simp [List.headD, Ne.symm h, this]
      · cases hs : splitSlash cs with
        | nil => simp [hs] at hm
        | cons hd tl => rw [hs] at hm; exact ih _ (by simp [hs]; exact Or.inr hm)

-- § Parsing

/-- `parseJSONPointer`: `""` is the root; otherwise a leading `/` is required. -/
def parse (ptr : List Char) : Except String (List (List Char)) :=
  match ptr with
  | [] => .ok []
  | c :: cs =>
    if c ≠ '/' then .error "JSON Pointer does not begin with '/'"
    else if '~' ∈ ptr then .ok ((splitSlash cs).map unescape)
    else .ok (splitSlash cs)

/-- The empty pointer refers to the root: it has no segments. -/
theorem parse_empty : parse [] = .ok [] := rfl

/-- A non-empty pointer that does not begin with `/` is rejected. -/
theorem parse_no_leading_slash (c : Char) (cs : List Char) (h : c ≠ '/') :
    (parse (c :: cs)).toOption = none := by simp [parse, h, Except.toOption]

/-- A final `/` yields a final empty segment: `"/"` is the single segment `""`. -/
theorem parse_slash : (parse ['/']).toOption = some [[]] := by decide

/-- `"//"` has two empty segments. -/
theorem parse_double_slash : (parse ['/', '/']).toOption = some [[], []] := by decide

/-- `~1` inside a segment is unescaped to `/` rather than splitting it. -/
theorem parse_escaped_slash : (parse "/a~1b".toList).toOption = some ["a/b".toList] := by decide

/-- The encoding of a segment list as a pointer: `/` before each escaped segment. -/
def pointerOf (segs : List (List Char)) : List Char :=
  (segs.map (fun a => '/' :: escape a)).flatten

/-- Splitting a `/`-free head followed by encoded segments recovers the escaped segments. -/
theorem splitSlash_pointerOf :
    ∀ (x : List Char) (rest : List (List Char)), '/' ∉ x →
      splitSlash (x ++ pointerOf rest) = x :: rest.map escape
  | x, [], h => by simp [pointerOf, splitSlash_of_no_slash x h]
  | x, b :: r, h => by
    have : pointerOf (b :: r) = '/' :: (escape b ++ pointerOf r) := by
      simp [pointerOf]
    rw [this, splitSlash_append_slash x _ h,
      splitSlash_pointerOf (escape b) r (slash_not_mem_escape b)]
    simp

/-- An escaped segment without `~` was already free of `~` and `/`, so it equals the original. -/
theorem escape_eq_of_no_tilde (a : List Char) (h : '~' ∉ escape a) : escape a = a := by
  have := unescape_eq_self (escape a) h
  rw [unescape_escape] at this
  exact this.symm

/-- Parsing the encoding of any non-empty segment list returns exactly those segments. -/
theorem parse_pointerOf (a : List Char) (rest : List (List Char)) :
    parse (pointerOf (a :: rest)) = .ok (a :: rest) := by
  have hp : pointerOf (a :: rest) = '/' :: (escape a ++ pointerOf rest) := by
    simp [pointerOf]
  have hs := splitSlash_pointerOf (escape a) rest (slash_not_mem_escape a)
  rw [hp]
  simp only [parse]
  split
  · next h => exact absurd rfl h
  · split
    · rw [hs]; simp [Function.comp_def, unescape_escape]
    · next hno =>
      rw [hs]
      have hall : ∀ b ∈ a :: rest, escape b = b := by
        intro b hb
        apply escape_eq_of_no_tilde
        intro ht; apply hno
        simp only [List.mem_cons] at hb ⊢
        right
        simp only [List.mem_append]
        rcases hb with rfl | hb
        · exact Or.inl ht
        · right
          simp only [pointerOf, List.mem_flatten, List.mem_map]
          exact ⟨_, ⟨b, hb, rfl⟩, List.mem_cons_of_mem _ ht⟩
      have h1 := hall a (by simp)
      have h2 : rest.map escape = rest := by
        conv => rhs; rw [← List.map_id rest]
        exact List.map_congr_left (fun b hb => hall b (by simp [hb]))
      simp [h1, h2]

-- § Array segments

/-- Digits of a decimal numeral, most significant first. -/
def digitsVal : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if '0' ≤ c ∧ c ≤ '9' then digitsVal cs (acc * 10 + (c.toNat - '0'.toNat)) else none

/-- `strconv.Atoi`: an optional sign followed by at least one decimal digit. -/
def atoi : List Char → Option Int
  | [] => none
  | c :: cs =>
    if c = '-' then (if cs = [] then none else (digitsVal cs 0).map (fun n => -(n : Int)))
    else if c = '+' then (if cs = [] then none else (digitsVal cs 0).map (fun n => (n : Int)))
    else (digitsVal (c :: cs) 0).map (fun n => (n : Int))

/-- The slice/array case of `dereferenceJSONPointer`: the index named by a segment. -/
def arraySegment (seg : List Char) (len : Nat) : Except String Nat :=
  if seg = ['-'] then .error "the JSON Pointer array segment '-' is not supported"
  else if seg.length > 1 ∧ seg.head? = some '0' then .error "segment has leading zeroes"
  else match atoi seg with
    | none => .error "invalid int"
    | some n => if n < 0 ∨ n ≥ len then .error "index out of bounds" else .ok n.toNat

/-- The array segment `-` (one past the end) is not supported. -/
theorem arraySegment_dash (len : Nat) : (arraySegment ['-'] len).toOption = none := by
  simp [arraySegment, Except.toOption]

/-- Segments with leading zeroes are rejected. -/
theorem arraySegment_leading_zero : (arraySegment ['0', '1'] 5).toOption = none := by decide

/-- Segment `0` selects the first element of a non-empty array. -/
theorem arraySegment_zero : (arraySegment ['0'] 3).toOption = some 0 := by decide

/-- A non-numeric segment is an invalid int. -/
theorem arraySegment_non_numeric : (arraySegment ['x'] 3).toOption = none := by decide

/-- Negative indices are rejected. -/
theorem arraySegment_negative : (arraySegment ['-', '1'] 3).toOption = none := by decide

/-- Because `strconv.Atoi` accepts a `+` sign, `+1` selects index 1. -/
theorem arraySegment_plus_sign : (arraySegment ['+', '1'] 3).toOption = some 1 := by decide

/-- An index equal to the length is out of bounds. -/
theorem arraySegment_at_len : (arraySegment ['3'] 3).toOption = none := by decide

/-- Every accepted index is in bounds. -/
theorem arraySegment_lt (seg : List Char) (len n : Nat) (h : arraySegment seg len = .ok n) :
    n < len := by
  unfold arraySegment at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · next m _ hb =>
          simp only [Except.ok.injEq] at h
          omega

/-- An empty array admits no index at all. -/
theorem arraySegment_empty (seg : List Char) : ∀ n, arraySegment seg 0 ≠ .ok n :=
  fun n h => by have := arraySegment_lt seg 0 n h; omega

-- § The "type" field

/-- What `lookupSchemaField` returns for the JSON name `type`. -/
inductive TypeField where
  | single (t : String)
  | multi (ts : Option (List String))
  deriving DecidableEq

/-- `lookupSchemaField(v, "type")`: `Type` if non-zero, else `Types`. -/
def lookupType (typ : String) (types : Option (List String)) : TypeField :=
  if typ ≠ "" then .single typ else .multi types

/-- When `Type` is set, `type` refers to it. -/
theorem lookupType_single (t : String) (ts : Option (List String)) (h : t ≠ "") :
    lookupType t ts = .single t := by simp [lookupType, h]

/-- When `Type` is empty, `type` refers to `Types`. -/
theorem lookupType_multi (ts : Option (List String)) : lookupType "" ts = .multi ts := by
  simp [lookupType]

-- § Dereferencing

/-- The Go values a pointer can traverse. -/
inductive Node where
  | schema (fields : List (List Char × Node))
  | slice (items : List Node)
  | map (entries : List (List Char × Node))
  | other

/-- The `schema` node, if it is one. -/
def Node.isSchema : Node → Bool
  | .schema _ => true
  | _ => false

/-- Association-list lookup. -/
def lookup (k : List Char) : List (List Char × Node) → Option Node
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookup k r

/-- `dereferenceJSONPointer` after parsing: follow each segment, then require a schema. -/
def walk (v : Node) : List (List Char) → Except String Node
  | [] => if v.isSchema then .ok v else .error "does not refer to a schema"
  | seg :: segs =>
    match v with
    | .schema fields =>
      match lookup seg fields with
      | some c => walk c segs
      | none => .error "no schema field"
    | .slice items =>
      match arraySegment seg items.length with
      | .ok i => match items[i]? with
        | some c => walk c segs
        | none => .error "index out of bounds"
      | .error e => .error e
    | .map entries =>
      match lookup seg entries with
      | some c => walk c segs
      | none => .error "no key in map"
    | .other => .error "value is not a schema, slice or map"

/-- `dereferenceJSONPointer s ptr`: parse, then walk from the root schema. -/
def deref (root : Node) (ptr : List Char) : Except String Node :=
  match parse ptr with
  | .ok segs => walk root segs
  | .error e => .error e

/-- A successful dereference always ends on a schema. -/
theorem walk_isSchema : ∀ (v : Node) (segs : List (List Char)) (r : Node),
    walk v segs = .ok r → r.isSchema = true
  | v, [], r, h => by
    simp only [walk] at h
    split at h
    · cases h; assumption
    · cases h
  | v, seg :: segs, r, h => by
    simp only [walk] at h
    split at h
    · split at h
      · exact walk_isSchema _ _ _ h
      · cases h
    · split at h
      · split at h
        · exact walk_isSchema _ _ _ h
        · cases h
      · cases h
    · split at h
      · exact walk_isSchema _ _ _ h
      · cases h
    · cases h

/-- The empty pointer dereferences to the root schema itself. -/
theorem deref_root (fs : List (List Char × Node)) :
    deref (.schema fs) [] = .ok (.schema fs) := rfl

/-- A pointer that ends on a non-schema value is an error. -/
theorem walk_end_non_schema : ∃ e, walk .other [] = .error e := ⟨_, rfl⟩

/-- Navigation through a nil (absent) value fails: an `other` node has no children. -/
theorem walk_other (seg : List Char) (segs : List (List Char)) :
    ∃ e, walk .other (seg :: segs) = .error e := ⟨_, rfl⟩

/-- A schema field lookup that finds the field continues from that field's value. -/
theorem walk_field (fs : List (List Char × Node)) (seg : List Char) (c : Node)
    (segs : List (List Char)) (h : lookup seg fs = some c) :
    walk (.schema fs) (seg :: segs) = walk c segs := by
  simp [walk, h]

end EinsteinOS.JsonPointer
