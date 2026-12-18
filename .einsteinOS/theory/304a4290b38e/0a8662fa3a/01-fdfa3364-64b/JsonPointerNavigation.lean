/-!
# MODULE: json_pointer_navigation
SOURCES: internal/jsonschema/json_pointer.go
RFC 6901 JSON Pointers over schemas: escaping and unescaping of segments, splitting a
pointer into segments, and walking a schema by segments to the subschema they name.

## Source semantics
* Escaping replaces `~` by `~0` and `/` by `~1`; unescaping undoes it, so an escaped segment
  contains no `/` and round-trips.
* The empty pointer has no segments; a non-empty pointer must start with `/`; segments are
  split on every `/` (no coalescing, a final `/` yields a final empty segment); segments are
  unescaped only when the pointer contains `~` (which is sound because unescaping a
  `~`-free segment is the identity).
* Dereferencing walks schema fields by JSON name (`type` names Type or Types), slices by
  decimal index without leading zeroes (`-` unsupported, bounds checked), maps by key, and
  succeeds only if it ends on a schema.

## Form template identifiers
escapeJSONPointerSegment → `escapeSeg`; unescapeJSONPointerSegment → `unescapeSeg`;
parseJSONPointer → `parsePtr`; strings.Split on '/' → `splitSlash`;
dereferenceJSONPointer → `deref`; lookupSchemaField → `lookupField`;
reflect.Value cursor → `Cursor`; *Schema graph → arena `Arena` indexed by `Nat`.
-/

namespace JsonPointerNavigation

deriving instance DecidableEq for Except

-- § Segment escaping

/-- Escape one character. -/
def escChar : Char → List Char
  | '~' => ['~', '0']
  | '/' => ['~', '1']
  | c => [c]

/-- `escapeJSONPointerSegment`: `~` ↦ `~0`, `/` ↦ `~1`. -/
def escapeSeg (s : List Char) : List Char := s.flatMap escChar

/-- `unescapeJSONPointerSegment`: `~0` ↦ `~`, `~1` ↦ `/`, scanning left to right. -/
def unescapeSeg : List Char → List Char
  | '~' :: '0' :: r => '~' :: unescapeSeg r
  | '~' :: '1' :: r => '/' :: unescapeSeg r
  | c :: r => c :: unescapeSeg r
  | [] => []

/-- Escaping then unescaping gives back the segment. -/
theorem unescape_escape (s : List Char) : unescapeSeg (escapeSeg s) = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    simp only [escapeSeg, List.flatMap_cons] at *
    by_cases h1 : c = '~'
    · subst h1; simp [escChar, unescapeSeg, ih]
    · by_cases h2 : c = '/'
      · subst h2; simp [escChar, unescapeSeg, ih]
      · have : escChar c = [c] := by unfold escChar; split <;> simp_all
        rw [this]; cases hr : List.flatMap escChar r with
        | nil => simp [hr] at ih; subst ih; simp [unescapeSeg]
        | cons d t =>
          rw [hr] at ih
          show unescapeSeg (c :: d :: t) = c :: r
          unfold unescapeSeg <;> simp_all

/-- An escaped segment contains no `/`, so it can sit between slashes. -/
theorem escape_no_slash (s : List Char) : '/' ∉ escapeSeg s := by
  induction s with
  | nil => simp [escapeSeg]
  | cons c r ih =>
    simp only [escapeSeg, List.flatMap_cons, List.mem_append, not_or] at *
    refine ⟨?_, ih⟩
    unfold escChar; split <;> simp_all [eq_comm]

/-- Characters other than `~` and `/` are left alone. -/
theorem escape_plain (s : List Char) (h : ∀ c ∈ s, c ≠ '~' ∧ c ≠ '/') : escapeSeg s = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    simp only [escapeSeg, List.flatMap_cons] at *
    have hc := h c (by simp)
    have : escChar c = [c] := by unfold escChar; split <;> simp_all
    rw [this, ih (fun x hx => h x (by simp [hx]))]; rfl

/-- Unescaping a segment without `~` is the identity (justifies skipping it). -/
theorem unescape_no_tilde (s : List Char) (h : '~' ∉ s) : unescapeSeg s = s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    have hc : c ≠ '~' := fun e => h (e ▸ List.mem_cons_self)
    have hr : '~' ∉ r := fun m => h (List.mem_cons_of_mem _ m)
    unfold unescapeSeg <;> simp_all

/-- TestPaths: the property key `~1` escapes to `~01`. -/
theorem escape_tilde_one : escapeSeg "~1".toList = "~01".toList := by decide

-- § Parsing

/-- `strings.Split(_, "/")`: every slash separates, none coalesced. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    match splitSlash r with
    | [] => [[c]]
    | seg :: segs => if c = '/' then [] :: seg :: segs else (c :: seg) :: segs

/-- `parseJSONPointer`. -/
def parsePtr (p : List Char) : Except String (List (List Char)) :=
  match p with
  | [] => .ok []
  | '/' :: r => .ok ((splitSlash r).map unescapeSeg)
  | _ => .error "JSON Pointer does not begin with '/'"

/-- Split always yields at least one segment. -/
theorem splitSlash_ne_nil (s : List Char) : splitSlash s ≠ [] := by
  cases s with
  | nil => simp [splitSlash]
  | cons c r => simp only [splitSlash]; split <;> (try split) <;> simp

/-- Split yields one more segment than there are slashes. -/
theorem splitSlash_length (s : List Char) : (splitSlash s).length = s.count '/' + 1 := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    simp only [splitSlash]
    split
    · next h => exact absurd h (splitSlash_ne_nil r)
    · next seg segs h =>
      rw [h] at ih; simp at ih
      by_cases hc : c = '/' <;> simp [hc, ih]

/-- No segment produced by split contains a slash. -/
theorem splitSlash_no_slash (s : List Char) : ∀ seg ∈ splitSlash s, '/' ∉ seg := by
  induction s with
  | nil => simp [splitSlash]
  | cons c r ih =>
    simp only [splitSlash]
    split
    · next h => exact absurd h (splitSlash_ne_nil r)
    · next seg segs h =>
      rw [h] at ih
      by_cases hc : c = '/'
      · simp only [hc, ite_true]; intro x hx; simp at hx
        rcases hx with rfl | hx
        · simp
        · exact ih x (by simpa using hx)
      · simp only [hc, ite_false]; intro x hx; simp at hx
        rcases hx with rfl | hx
        · have := ih seg (by simp); simp [this]; exact fun e => hc e.symm
        · exact ih x (by simp [hx])

/-- "If the path is empty, it refers to the root value": no segments. -/
theorem parse_empty : parsePtr [] = .ok [] := rfl

/-- A pointer not beginning with `/` is rejected. -/
theorem parse_no_slash (c : Char) (r : List Char) (h : c ≠ '/') : (parsePtr (c :: r)).toBool = false := by
  unfold parsePtr; split <;> simp_all [Except.toBool]

/-- "Split … gets a final "/" right": `/` is one empty segment. -/
theorem parse_slash : parsePtr "/".toList = .ok [[]] := by decide

/-- "Consecutive slashes are not coalesced": `//` is two empty segments. -/
theorem parse_double_slash : parsePtr "//".toList = .ok [[], []] := by decide

/-- The example pointer `/points/1/x` has segments `points`, `1`, `x`. -/
theorem parse_points : parsePtr "/points/1/x".toList = .ok ["points".toList, "1".toList, "x".toList] := by
  decide

/-- Escaped slashes and tildes come back unescaped: `/a~1b/~0` ↦ `a/b`, `~`. -/
theorem parse_escaped : parsePtr "/a~1b/~0".toList = .ok ["a/b".toList, "~".toList] := by decide

-- § Dereferencing

/-- What a schema field holds. -/
inductive Field where
  | one (child : Option Nat)                 -- *Schema (nil = none)
  | many (children : List Nat)               -- []*Schema
  | keyed (children : List (String × Nat))   -- map[string]*Schema
  | scalar                                   -- any non-schema field (e.g. Type)
deriving Repr, DecidableEq

/-- A schema node: its fields by JSON name. -/
structure Node where
  fields : List (String × Field) := []
deriving Repr

/-- The schema graph, schemas addressed by index. -/
abbrev Arena := List Node

/-- Where a walk currently is (`reflect.Value` kinds). -/
inductive Cursor where
  | schema (i : Nat) | nilPtr | list (xs : List Nat) | map (kv : List (String × Nat)) | other
deriving Repr, DecidableEq

/-- `lookupSchemaField`: the field with the JSON name, if any. -/
def lookupField (n : Node) (name : String) : Option Field :=
  if name = "type" then some .scalar else (n.fields.find? (·.1 = name)).map (·.2)

/-- Turn a field into a cursor. -/
def Field.cursor : Field → Cursor
  | .one (some i) => .schema i | .one none => .nilPtr
  | .many xs => .list xs | .keyed kv => .map kv | .scalar => .other

/-- Decimal digits, no sign (strconv.Atoi on a signed value only leads to another error). -/
def parseIndex (s : List Char) : Option Nat :=
  if s ≠ [] ∧ s.all Char.isDigit then
    some (s.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)
  else none

/-- One step of the walk. -/
def step (a : Arena) (c : Cursor) (seg : List Char) : Except String Cursor :=
  match c with
  | .nilPtr => .error "navigated to nil reference"
  | .schema i =>
    match lookupField (a.getD i {}) (String.ofList seg) with
    | some f => .ok f.cursor
    | none => .error "no schema field"
  | .list xs =>
    if seg = ['-'] then .error "the JSON Pointer array segment '-' is not supported"
    else if seg.length > 1 ∧ seg.head? = some '0' then .error "segment has leading zeroes"
    else match parseIndex seg with
      | none => .error "invalid int"
      | some n => match xs[n]? with
        | some j => .ok (.schema j)
        | none => .error "index out of bounds"
  | .map kv =>
    match kv.find? (·.1 = String.ofList seg) with
    | some p => .ok (.schema p.2)
    | none => .error "no key in map"
  | .other => .error "value is not a schema, slice or map"

/-- Walk all segments. -/
def walk (a : Arena) : Cursor → List (List Char) → Except String Cursor
  | c, [] => .ok c
  | c, s :: ss => match step a c s with
    | .ok c' => walk a c' ss
    | .error e => .error e

/-- `dereferenceJSONPointer`; `none` is a nil `*Schema` result. -/
def deref (a : Arena) (root : Nat) (ptr : List Char) : Except String (Option Nat) :=
  match parsePtr ptr with
  | .error e => .error e
  | .ok segs => match walk a (.schema root) segs with
    | .ok (.schema i) => .ok (some i)
    | .ok .nilPtr => .ok none
    | .ok _ => .error "does not refer to a schema"
    | .error e => .error e

/-- The empty pointer names the schema itself. -/
theorem deref_empty (a : Arena) (r : Nat) : deref a r [] = .ok (some r) := rfl

/-- `type` never leads to a schema: it names Type or Types. -/
theorem lookup_type (n : Node) : lookupField n "type" = some .scalar := by simp [lookupField]

/-- The `-` array segment is rejected. -/
theorem step_dash (a : Arena) (xs : List Nat) : step a (.list xs) ['-'] =
    .error "the JSON Pointer array segment '-' is not supported" := by simp [step]

/-- Leading zeroes are rejected. -/
theorem step_leading_zero (a : Arena) (xs : List Nat) (r : List Char) (hr : r ≠ []) :
    step a (.list xs) ('0' :: r) = .error "segment has leading zeroes" := by
  have : ('0' :: r) ≠ ['-'] := by simp
  cases r with
  | nil => exact absurd rfl hr
  | cons d t => simp [step]

/-- Indexing beyond the slice is an error. -/
theorem step_oob (a : Arena) (xs : List Nat) (seg : List Char) (n : Nat) (hd : seg ≠ ['-'])
    (hz : ¬ (seg.length > 1 ∧ seg.head? = some '0')) (hp : parseIndex seg = some n)
    (hn : xs.length ≤ n) : step a (.list xs) seg = .error "index out of bounds" := by
  simp [step, hd, hz, hp, List.getElem?_eq_none hn]

/-- In-bounds indexing reaches the item. -/
theorem step_index (a : Arena) (xs : List Nat) (seg : List Char) (n : Nat) (hd : seg ≠ ['-'])
    (hz : ¬ (seg.length > 1 ∧ seg.head? = some '0')) (hp : parseIndex seg = some n)
    (hn : n < xs.length) : step a (.list xs) seg = .ok (.schema xs[n]) := by
  simp [step, hd, hz, hp, hn]

/-- A missing map key is an error. -/
theorem step_missing_key (a : Arena) (kv : List (String × Nat)) (seg : List Char)
    (h : kv.find? (·.1 = String.ofList seg) = none) : step a (.map kv) seg = .error "no key in map" := by
  simp [step, h]

/-- Walking past a nil pointer fails. -/
theorem step_nil (a : Arena) (seg : List Char) : step a .nilPtr seg = .error "navigated to nil reference" := rfl

/-- Example arena: root (0) has `properties` = {a ↦ 1}, `items` ↦ 2, `prefixItems` = [3, 4]. -/
def ex : Arena :=
  [ { fields := [("properties", .keyed [("a", 1)]), ("items", .one (some 2)), ("prefixItems", .many [3, 4])] },
    {}, {}, {}, {} ]

/-- `/properties/a` reaches schema 1. -/
theorem ex_props : deref ex 0 "/properties/a".toList = .ok (some 1) := by decide

/-- `/prefixItems/1` reaches schema 4. -/
theorem ex_prefix : deref ex 0 "/prefixItems/1".toList = .ok (some 4) := by decide

/-- `/prefixItems/2` is out of bounds. -/
theorem ex_oob : deref ex 0 "/prefixItems/2".toList = .error "index out of bounds" := by decide

/-- `/prefixItems/01` has a leading zero. -/
theorem ex_zero : deref ex 0 "/prefixItems/01".toList = .error "segment has leading zeroes" := by decide

/-- `/type` does not refer to a schema. -/
theorem ex_type : deref ex 0 "/type".toList = .error "does not refer to a schema" := by decide

/-- `/nope` is not a schema field. -/
theorem ex_nofield : deref ex 0 "/nope".toList = .error "no schema field" := by decide

/-- A pointer must begin with `/`. -/
theorem ex_noslash : deref ex 0 "items".toList = .error "JSON Pointer does not begin with '/'" := by decide

end JsonPointerNavigation
