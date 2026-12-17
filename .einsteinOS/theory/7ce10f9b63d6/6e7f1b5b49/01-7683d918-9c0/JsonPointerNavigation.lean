/-!
# MODULE: json_pointer_navigation
SOURCES: internal/jsonschema/json_pointer.go
RFC 6901 JSON Pointers as used by the JSON Schema resolver: escaping and unescaping of
pointer segments, splitting a pointer into segments, validating array-index segments,
and dereferencing a pointer inside a schema tree.

## Source semantics
* `escapeJSONPointerSegment` replaces `~` by `~0` and `/` by `~1`; `unescapeJSONPointerSegment`
  inverts it, so unescape ∘ escape = id, and an escaped segment never contains `/`.
* `parseJSONPointer ""` is the root (no segments); a non-empty pointer must start with `/`;
  segments are split on every `/` without coalescing, so a trailing `/` yields a final empty
  segment; unescaping is only needed (and only changes anything) when `~` occurs.
* An array segment must not be `-`, must not have leading zeroes, must parse as an integer,
  and must be in bounds.
* `dereferenceJSONPointer` walks schema fields, slice items and map keys; it fails on unknown
  fields, missing keys, nil references, and when the final value is not a schema.

## Form template identifiers
escapeJSONPointerSegment → escapeSeg; unescapeJSONPointerSegment → unescapeSeg;
strings.Split(ptr[1:], "/") → splitSlash; parseJSONPointer → parsePointer;
array-segment checks in dereferenceJSONPointer → arrayIndex;
reflect.Value kinds (Pointer/Struct, Slice, Map) → PNode.{schema, slice, map, other, nilRef};
lookupSchemaField → field lookup in PNode.schema; dereferenceJSONPointer → deref.
-/

namespace JsonPointerNavigation

-- § escaping

/-- `jsonPointerEscaper`: `~` ↦ `~0`, `/` ↦ `~1`. -/
def escapeSeg : List Char → List Char
  | [] => []
  | c :: r =>
    if c = '~' then '~' :: '0' :: escapeSeg r
    else if c = '/' then '~' :: '1' :: escapeSeg r
    else c :: escapeSeg r

mutual
/-- `jsonPointerUnescaper`: left-to-right, non-overlapping `~0` ↦ `~`, `~1` ↦ `/`. -/
def unescapeSeg : List Char → List Char
  | [] => []
  | c :: r => if c = '~' then unescTilde r else c :: unescapeSeg r
/-- Continuation after reading a `~`. -/
def unescTilde : List Char → List Char
  | [] => ['~']
  | d :: r =>
    if d = '0' then '~' :: unescapeSeg r
    else if d = '1' then '/' :: unescapeSeg r
    else '~' :: (if d = '~' then unescTilde r else d :: unescapeSeg r)
end

/-- A character other than `~` is copied unchanged by the unescaper. -/
theorem unescapeSeg_cons_of_ne {c : Char} (h : c ≠ '~') (r : List Char) :
    unescapeSeg (c :: r) = c :: unescapeSeg r := by
  simp [unescapeSeg, h]

/-- "unescapeJSONPointerSegment inverts escapeJSONPointerSegment": unescape ∘ escape = id. -/
theorem unescape_escape (s : List Char) : unescapeSeg (escapeSeg s) = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    by_cases h1 : c = '~'
    · subst h1; simp [escapeSeg, unescapeSeg, unescTilde, ih]
    · by_cases h2 : c = '/'
      · subst h2; simp [escapeSeg, unescapeSeg, unescTilde, ih]
      · simp [escapeSeg, h1, h2, unescapeSeg_cons_of_ne h1, ih]

/-- "the simple escaping rules allow one to include a slash in a segment":
an escaped segment contains no `/`. -/
theorem slash_not_mem_escape (s : List Char) : '/' ∉ escapeSeg s := by
  induction s with
  | nil => simp [escapeSeg]
  | cons c s ih =>
    by_cases h1 : c = '~'
    · simp [escapeSeg, h1, ih]
    · by_cases h2 : c = '/'
      · simp [escapeSeg, h2, ih]
      · simp [escapeSeg, h1, h2, ih]; exact fun h => h2 h.symm

/-- "if strings.Contains(ptr, "~") … unescape": without `~` unescaping is the identity,
so skipping it is sound. -/
theorem unescape_of_no_tilde (s : List Char) (h : '~' ∉ s) : unescapeSeg s = s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    have hc : c ≠ '~' := fun e => h (e ▸ List.mem_cons_self ..)
    have hs : '~' ∉ s := fun m => h (List.mem_cons_of_mem _ m)
    rw [unescapeSeg_cons_of_ne hc, ih hs]

/-- Test-suite example: the property name `~1` is written `~01` in a path (TestPaths). -/
theorem escape_tilde_one : escapeSeg "~1".toList = "~01".toList := by rfl

/-- An unknown escape such as `~2` is left untouched by the replacer. -/
theorem unescape_unknown_escape : unescapeSeg "~2".toList = "~2".toList := by rfl

-- § splitting

/-- Prepend a character to the first segment. -/
def consHead (c : Char) : List (List Char) → List (List Char)
  | [] => [[c]]
  | s :: ss => (c :: s) :: ss

/-- `strings.Split(x, "/")`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: r => if c = '/' then [] :: splitSlash r else consHead c (splitSlash r)

/-- Number of `/` characters. -/
def slashCount : List Char → Nat
  | [] => 0
  | c :: r => (if c = '/' then 1 else 0) + slashCount r

/-- `strings.Join(segs, "/")`. -/
def joinSlash : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: ts => s ++ '/' :: joinSlash (t :: ts)

/-- Split never returns an empty list of segments. -/
theorem splitSlash_ne_nil (s : List Char) : splitSlash s ≠ [] := by
  cases s with
  | nil => simp [splitSlash]
  | cons c r =>
    unfold splitSlash
    split
    · simp
    · cases splitSlash r <;> simp [consHead]

/-- "consecutive slashes are not coalesced": there is exactly one more segment than slashes. -/
theorem splitSlash_length (s : List Char) : (splitSlash s).length = slashCount s + 1 := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    unfold splitSlash slashCount
    by_cases h : c = '/'
    · simp [h, ih]; omega
    · simp only [h, if_false]
      have hne := splitSlash_ne_nil r
      revert ih hne
      cases splitSlash r with
      | nil => intro _ hne; exact absurd rfl hne
      | cons s ss => intro ih _; simp [consHead] at *; omega

/-- Joining the segments with `/` gives back the original text (Split is lossless). -/
theorem join_splitSlash (s : List Char) : joinSlash (splitSlash s) = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    have hne := splitSlash_ne_nil r
    unfold splitSlash
    by_cases h : c = '/'
    · subst h; simp only [if_true]
      revert ih hne
      cases splitSlash r with
      | nil => intro _ hne; exact absurd rfl hne
      | cons t ts => intro ih _; simp [joinSlash, ih]
    · simp only [h, if_false]
      revert ih hne
      cases splitSlash r with
      | nil => intro _ hne; exact absurd rfl hne
      | cons t ts =>
        intro ih _
        cases ts with
        | nil => simp [consHead, joinSlash] at *; exact ih
        | cons u us => simp [consHead, joinSlash] at *; exact ih

-- § parsing

/-- `parseJSONPointer`. -/
def parsePointer : List Char → Except String (List (List Char))
  | [] => .ok []
  | c :: r =>
    if c = '/' then .ok ((splitSlash r).map unescapeSeg)
    else .error "JSON Pointer does not begin with '/'"

/-- "If the path is empty, it refers to the root value": no segments. -/
theorem parse_empty : parsePointer [] = .ok [] := rfl

/-- "a non-empty pointer must begin with '/'". -/
theorem parse_requires_slash (c : Char) (r : List Char) (h : c ≠ '/') :
    parsePointer (c :: r) = .error "JSON Pointer does not begin with '/'" := by
  simp [parsePointer, h]

/-- "Split … gets a final "/" right": `/` is one empty segment. -/
theorem parse_single_slash : parsePointer "/".toList = .ok [[]] := by rfl

/-- "consecutive slashes are not coalesced": `//` has two empty segments. -/
theorem parse_double_slash : parsePointer "//".toList = .ok [[], []] := by rfl

/-- Doc example: `/points/1/x` selects `points`, `1`, `x`. -/
theorem parse_points_example :
    parsePointer "/points/1/x".toList = .ok ["points".toList, "1".toList, "x".toList] := by
  rfl

/-- Escapes are undone per segment: `/a~1b/~0` is `["a/b", "~"]`. -/
theorem parse_unescapes : parsePointer "/a~1b/~0".toList = .ok ["a/b".toList, "~".toList] := by
  rfl

/-- A successful parse of a non-empty pointer has `slashCount` segments. -/
theorem parse_segment_count (r : List Char) :
    ∃ segs, parsePointer ('/' :: r) = .ok segs ∧ segs.length = slashCount r + 1 := by
  refine ⟨(splitSlash r).map unescapeSeg, by simp [parsePointer], ?_⟩
  simp [splitSlash_length]

-- § array segments

/-- Decimal digits to a natural number; `none` on empty or non-digit input. -/
def parseNat : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- The array branch of `dereferenceJSONPointer`. -/
def arrayIndex (seg : List Char) (len : Nat) : Except String Nat :=
  if seg = ['-'] then .error "the JSON Pointer array segment '-' is not supported"
  else if seg.length > 1 ∧ seg.head? = some '0' then .error "segment has leading zeroes"
  else match parseNat seg with
    | none => .error "invalid int"
    | some n => if n < len then .ok n else .error "index is out of bounds"

/-- "index n is out of bounds" is reported, so every accepted index is in bounds. -/
theorem arrayIndex_lt {seg : List Char} {len n : Nat} (h : arrayIndex seg len = .ok n) :
    n < len := by
  unfold arrayIndex at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; assumption
        · cases h

/-- "the JSON Pointer array segment '-' is not supported". -/
theorem arrayIndex_dash (len : Nat) :
    arrayIndex ['-'] len = .error "the JSON Pointer array segment '-' is not supported" := rfl

/-- "segment has leading zeroes": `01` is rejected even when index 1 exists. -/
theorem arrayIndex_leading_zero : arrayIndex "01".toList 5 = .error "segment has leading zeroes" := by
  rfl

/-- The single digit `0` is not a leading zero. -/
theorem arrayIndex_zero : arrayIndex "0".toList 1 = .ok 0 := by rfl

/-- "invalid int": non-numeric segments fail. -/
theorem arrayIndex_not_int : arrayIndex "x".toList 3 = .error "invalid int" := by rfl

/-- "out of bounds for array of length": index 2 in a length-2 array fails. -/
theorem arrayIndex_oob : arrayIndex "2".toList 2 = .error "index is out of bounds" := by rfl

-- § dereferencing

/-- The reflected values met while walking a schema. -/
inductive PNode where
  | schema (fields : List (String × PNode))
  | slice (items : List PNode)
  | map (entries : List (String × PNode))
  | nilRef
  | other

/-- Find a named entry. -/
def lookupEntry (k : String) : List (String × PNode) → Option PNode
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupEntry k r

/-- Positional lookup. -/
def nthNode : List PNode → Nat → Option PNode
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthNode xs n

/-- `dereferenceJSONPointer` over already-parsed segments. -/
def deref : List (List Char) → PNode → Except String PNode
  | [], v => match v with
    | .schema f => .ok (.schema f)
    | _ => .error "does not refer to a schema"
  | seg :: segs, v => match v with
    | .schema f => match lookupEntry (String.mk seg) f with
      | some c => deref segs c
      | none => .error "no schema field"
    | .slice xs => match arrayIndex seg xs.length with
      | .ok n => match nthNode xs n with
        | some c => deref segs c
        | none => .error "index is out of bounds"
      | .error e => .error e
    | .map es => match lookupEntry (String.mk seg) es with
      | some c => deref segs c
      | none => .error "no key in map"
    | .nilRef => .error "navigated to nil reference"
    | .other => .error "is not a schema, slice or map"

/-- The empty pointer dereferences to the schema itself. -/
theorem deref_root (f : List (String × PNode)) : deref [] (.schema f) = .ok (.schema f) := rfl

/-- "does not refer to a schema": a pointer ending on a non-schema fails. -/
theorem deref_end_non_schema (xs : List PNode) :
    deref [] (.slice xs) = .error "does not refer to a schema" := rfl

/-- "navigated to nil reference". -/
theorem deref_nil (seg : List Char) (segs : List (List Char)) :
    deref (seg :: segs) .nilRef = .error "navigated to nil reference" := rfl

/-- "no schema field": an unknown field name fails. -/
theorem deref_unknown_field (seg : List Char) (segs) (f : List (String × PNode))
    (h : lookupEntry (String.mk seg) f = none) :
    deref (seg :: segs) (.schema f) = .error "no schema field" := by
  simp [deref, h]

/-- "no key in map". -/
theorem deref_missing_key (seg : List Char) (segs) (es : List (String × PNode))
    (h : lookupEntry (String.mk seg) es = none) :
    deref (seg :: segs) (.map es) = .error "no key in map" := by
  simp [deref, h]

/-- Every successful dereference ends on a schema. -/
theorem deref_ok_schema : ∀ (segs : List (List Char)) (v r : PNode),
    deref segs v = .ok r → ∃ f, r = .schema f
  | [], v, r, h => by
    cases v <;> simp [deref] at h
    exact ⟨_, h.symm⟩
  | seg :: segs, v, r, h => by
    cases v with
    | schema f =>
      simp only [deref] at h; split at h
      · exact deref_ok_schema segs _ r h
      · cases h
    | slice xs =>
      simp only [deref] at h; split at h
      · split at h
        · exact deref_ok_schema segs _ r h
        · cases h
      · cases h
    | map es =>
      simp only [deref] at h; split at h
      · exact deref_ok_schema segs _ r h
      · cases h
    | nilRef => cases h
    | other => cases h

/-- Example `/prefixItems/1/items` navigates field, slice index, field. -/
theorem deref_example :
    deref ["prefixItems".toList, "1".toList, "items".toList]
      (.schema [("prefixItems", .slice [.schema [], .schema [("items", .schema [])]])])
      = .ok (.schema []) := by
  rfl

end JsonPointerNavigation
