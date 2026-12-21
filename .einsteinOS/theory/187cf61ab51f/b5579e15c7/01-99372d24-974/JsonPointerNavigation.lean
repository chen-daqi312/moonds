/-!
# MODULE: json_pointer_navigation
SOURCES: internal/jsonschema/json_pointer.go
RFC 6901 JSON Pointers over schema trees: segment escaping (`~` ↦ `~0`, `/` ↦ `~1`),
splitting a pointer into segments without coalescing slashes, and dereferencing a
pointer through schema fields, slices and maps, ending only at a schema.

## Source semantics
* `escapeJSONPointerSegment` replaces `~` by `~0` and `/` by `~1`; `unescapeJSONPointerSegment`
  is the left-to-right inverse (`strings.Replacer`: earliest match wins, `~0` before `~1`).
* `parseJSONPointer ""` is the empty segment list; any other pointer must start with `/`;
  the rest is split on every `/` (consecutive slashes are not coalesced, a final `/`
  yields a final empty segment); segments are unescaped.
* Array segments: `-` is unsupported, leading zeroes are rejected, the integer must be
  in bounds. Map segments must be present keys. Struct segments must name a schema field.
* `dereferenceJSONPointer` succeeds only when the final value is a `*Schema`.
* `lookupSchemaField "type"` returns `Type` if non-zero, else `Types`.

## Form template identifiers
* `escapeJSONPointerSegment` → `escape`, `unescapeJSONPointerSegment` → `unescape`
* `strings.Split(ptr[1:], "/")` → `splitSlash`, `parseJSONPointer` → `parse`
* array-segment branch → `parseIndex`, `dereferenceJSONPointer` → `deref`
* `lookupSchemaField` → `lookupField`, `reflect.Value` kinds → `Node`
-/

namespace EinsteinOS.JsonPointer

abbrev Str := List Char

-- § escaping

/-- `escapeJSONPointerSegment`: `~` ↦ `~0`, `/` ↦ `~1`, everything else unchanged. -/
def escape : Str → Str
  | [] => []
  | c :: r =>
    if c = '~' then '~' :: '0' :: escape r
    else if c = '/' then '~' :: '1' :: escape r
    else c :: escape r

/-- `unescapeJSONPointerSegment`: left-to-right, `~0` ↦ `~`, `~1` ↦ `/`. -/
def unescape : Str → Str
  | [] => []
  | '~' :: '0' :: r => '~' :: unescape r
  | '~' :: '1' :: r => '/' :: unescape r
  | c :: r => c :: unescape r

/-- "~" is escaped as "~0". -/
theorem escape_tilde : escape ['~'] = ['~', '0'] := by decide

/-- "/" is escaped as "~1". -/
theorem escape_slash : escape ['/'] = ['~', '1'] := by decide

/-- Other characters are left alone by escaping. -/
theorem escape_other (c : Char) (r : Str) (h1 : c ≠ '~') (h2 : c ≠ '/') :
    escape (c :: r) = c :: escape r := by
  simp [escape, h1, h2]

/-- An escaped segment never contains a slash, so it can be placed between slashes. -/
theorem escape_no_slash (s : Str) : '/' ∉ escape s := by
  induction s with
  | nil => simp [escape]
  | cons c r ih =>
    by_cases h1 : c = '~'
    · simp [escape, h1, ih]
    · by_cases h2 : c = '/'
      · simp [escape, h2, ih]
      · simp [escape, h1, h2, ih]; exact fun h => h2 h.symm

/-- Unescaping passes over any character that is not `~`. -/
theorem unescape_cons_ne (c : Char) (r : Str) (h : c ≠ '~') :
    unescape (c :: r) = c :: unescape r := by
  rw [unescape.eq_def]; split <;> simp_all

/-- Unescaping inverts escaping: every segment round-trips. -/
theorem unescape_escape (s : Str) : unescape (escape s) = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    by_cases h1 : c = '~'
    · subst h1; simp only [escape, ↓reduceIte]; rw [unescape.eq_2, ih]
    · by_cases h2 : c = '/'
      · subst h2; simp only [escape, ↓reduceIte, show ('/' : Char) ≠ '~' by decide]; rw [unescape.eq_3, ih]
      · rw [escape_other c r h1 h2, unescape_cons_ne c _ h1, ih]

/-- `~0` is matched before `~1`: "~01" unescapes to "~1", not to "/". -/
theorem unescape_replacer_order : unescape ['~', '0', '1'] = ['~', '1'] := by decide

/-- A segment without `~` is unchanged by unescaping (why Go skips it when no `~` occurs). -/
theorem unescape_no_tilde (s : Str) (h : '~' ∉ s) : unescape s = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    have hc : c ≠ '~' := fun e => h (by simp [e])
    have hr : '~' ∉ r := fun m => h (by simp [m])
    rw [unescape_cons_ne c r hc, ih hr]

-- § splitting

/-- `strings.Split(s, "/")`: split on every slash; never coalesces. -/
def splitSlash : Str → List Str
  | [] => [[]]
  | c :: r =>
    if c = '/' then [] :: splitSlash r
    else match splitSlash r with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

/-- `parseJSONPointer`. -/
def parse : Str → Except Str (List Str)
  | [] => .ok []
  | c :: r => if c = '/' then .ok ((splitSlash r).map unescape) else .error "does not begin with '/'".toList

/-- Splitting always yields at least one segment. -/
theorem splitSlash_ne_nil (s : Str) : splitSlash s ≠ [] := by
  induction s with
  | nil => simp [splitSlash]
  | cons c r ih =>
    unfold splitSlash; split
    · simp
    · split <;> simp

/-- There is exactly one more segment than there are slashes (nothing is coalesced). -/
theorem splitSlash_length (s : Str) : (splitSlash s).length = s.count '/' + 1 := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    unfold splitSlash
    by_cases h : c = '/'
    · subst h; simp [ih]
    · simp only [h, ite_false]
      have hc : List.count '/' (c :: r) = List.count '/' r := by
        have hb : (c == '/') = false := by simp [h]
        simp [List.count_cons, hb]
      rw [hc]
      split
      · rename_i e; exact absurd e (splitSlash_ne_nil r)
      · rename_i hd tl e; rw [e] at ih; simpa using ih

/-- The empty pointer refers to the root: no segments. -/
theorem parse_empty : parse [] = .ok [] := rfl

/-- A non-empty pointer that does not start with '/' is rejected. -/
theorem parse_needs_slash (c : Char) (r : Str) (h : c ≠ '/') :
    ∃ e, parse (c :: r) = .error e := by
  simp [parse, h]

/-- "/points/1/x" splits into its three segments. -/
theorem parse_example :
    parse ['/','p','o','i','n','t','s','/','1','/','x'] = .ok [['p','o','i','n','t','s'], ['1'], ['x']] := rfl

/-- A final "/" produces a final empty segment. -/
theorem parse_trailing_slash : parse ['/', 'a', '/'] = .ok [['a'], []] := rfl

/-- Consecutive slashes are not coalesced. -/
theorem parse_double_slash : parse ['/', '/'] = .ok [[], []] := rfl

/-- "/" alone is the pointer to the empty-named member. -/
theorem parse_single_slash : parse ['/'] = .ok [[]] := rfl

/-- Escapes are undone per segment: "/~1/~0" names the segments "/" and "~". -/
theorem parse_unescapes : parse ['/', '~', '1', '/', '~', '0'] = .ok [['/'], ['~']] := rfl

/-- Successful parses of a "/"-pointer have `count '/'` segments. -/
theorem parse_length (r : Str) :
    parse ('/' :: r) = .ok ((splitSlash r).map unescape) ∧
    ((splitSlash r).map unescape).length = r.count '/' + 1 := by
  refine ⟨by simp [parse], by simp [splitSlash_length]⟩

-- § array segments

/-- Decimal value of a digit string (`strconv.Atoi` restricted to non-negative digits). -/
def digitsVal : Str → Option Nat
  | [] => none
  | s => s.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- The array branch of `dereferenceJSONPointer`. -/
def parseIndex (seg : Str) (len : Nat) : Except Str Nat :=
  if seg = ['-'] then .error "'-' not supported".toList
  else if seg.length > 1 ∧ seg.head? = some '0' then .error "leading zeroes".toList
  else match digitsVal seg with
    | none => .error "invalid int".toList
    | some n => if n < len then .ok n else .error "out of bounds".toList

/-- The '-' array segment is not supported. -/
theorem parseIndex_dash (len : Nat) : ∃ e, parseIndex ['-'] len = .error e := by
  simp [parseIndex]

/-- Leading zeroes are rejected. -/
theorem parseIndex_leading_zero : ∃ e, parseIndex ['0', '1'] 10 = .error e := ⟨_, rfl⟩

/-- A lone "0" is a valid index into a non-empty array. -/
theorem parseIndex_zero : parseIndex ['0'] 1 = .ok 0 := rfl

/-- Non-integers are rejected. -/
theorem parseIndex_not_int : ∃ e, parseIndex ['x'] 10 = .error e := ⟨_, rfl⟩

/-- An index equal to the length is out of bounds. -/
theorem parseIndex_out_of_bounds : ∃ e, parseIndex ['3'] 3 = .error e := ⟨_, rfl⟩

/-- Every accepted index is in bounds. -/
theorem parseIndex_in_bounds (seg : Str) (len n : Nat) (h : parseIndex seg len = .ok n) :
    n < len := by
  unfold parseIndex at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h; assumption
  · cases h

-- § dereferencing

/-- The reflected values a pointer can walk through. -/
inductive Node where
  | schema (fields : List (Str × Node))
  | slice (items : List Node)
  | map (entries : List (Str × Node))
  | other

/-- A node is a schema. -/
def Node.isSchema : Node → Bool
  | .schema _ => true
  | _ => false

/-- One navigation step. -/
def step (n : Node) (seg : Str) : Except Str Node :=
  match n with
  | .schema fs => match fs.lookup seg with
    | some v => .ok v
    | none => .error "no schema field".toList
  | .slice xs => match parseIndex seg xs.length with
    | .ok i => match xs[i]? with
      | some v => .ok v
      | none => .error "out of bounds".toList
    | .error e => .error e
  | .map kvs => match kvs.lookup seg with
    | some v => .ok v
    | none => .error "no key in map".toList
  | .other => .error "not a schema, slice or map".toList

/-- Walk all segments, then require the result to be a schema. -/
def deref (n : Node) : List Str → Except Str Node
  | [] => if n.isSchema then .ok n else .error "does not refer to a schema".toList
  | seg :: rest => match step n seg with
    | .ok m => deref m rest
    | .error e => .error e

/-- The empty pointer applied to a schema yields that schema. -/
theorem deref_root (fs : List (Str × Node)) : deref (.schema fs) [] = .ok (.schema fs) := rfl

/-- Successful dereferences always end at a schema. -/
theorem deref_is_schema (n r : Node) (segs : List Str) (h : deref n segs = .ok r) :
    r.isSchema = true := by
  induction segs generalizing n with
  | nil =>
    simp only [deref] at h
    split at h
    · cases h; assumption
    · cases h
  | cons s rest ih =>
    simp only [deref] at h
    split at h
    · exact ih _ h
    · cases h

/-- A pointer ending at a non-schema value is an error. -/
theorem deref_non_schema (xs : List Node) : ∃ e, deref (.slice xs) [] = .error e := ⟨_, rfl⟩

/-- A missing struct field is an error. -/
theorem deref_missing_field : ∃ e, deref (.schema []) [['x']] = .error e := ⟨_, rfl⟩

/-- A missing map key is an error. -/
theorem deref_missing_key :
    ∃ e, deref (.schema [("properties".toList, .map [])]) ["properties".toList, ['a']] = .error e :=
  ⟨_, rfl⟩

/-- Pointers navigate fields, then slice items: "/prefixItems/0" reaches the first item. -/
theorem deref_prefix_items :
    deref (.schema [("prefixItems".toList, .slice [.schema []])]) ["prefixItems".toList, ['0']]
      = .ok (.schema []) := rfl

/-- `lookupSchemaField "type"`: `Type` when it is set, otherwise `Types`. -/
def lookupType (typ : Str) (types : Option (List Str)) : Sum Str (Option (List Str)) :=
  if typ ≠ [] then .inl typ else .inr types

/-- A non-empty `Type` is what "type" refers to. -/
theorem lookupType_type (t : Str) (ts : Option (List Str)) (h : t ≠ []) :
    lookupType t ts = .inl t := by simp [lookupType, h]

/-- An empty `Type` falls through to `Types`. -/
theorem lookupType_types (ts : Option (List Str)) : lookupType [] ts = .inr ts := rfl

end EinsteinOS.JsonPointer
