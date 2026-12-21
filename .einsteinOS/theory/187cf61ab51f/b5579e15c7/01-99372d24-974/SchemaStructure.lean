/-!
# MODULE: schema_structure
SOURCES: internal/jsonschema/schema.go
The JSON Schema object: nil-vs-empty field semantics, the Type/Types and
Defs/Definitions exclusivity checks, boolean schemas, JSON (un)marshaling of
`type`, `const` and integer-valued keywords, the short description `String`,
and the deterministic preorder traversal of subschemas (`every`, `all`, `children`).

## Source semantics
* Nil slices/maps are absent; empty ones are present (`Enum: nil` accepts everything,
  `Enum: []` rejects everything).
* `basicChecks`: Type and Types together is an error; Defs and Definitions together is an error.
* `falseSchema() = {Not: {}}` validates nothing; JSON `true` unmarshals to `{}`, `false` to it.
* `"type"`: a string goes to `Type`, an array to `Types`, anything else is
  `invalid value for "type"`; marshaling emits whichever is set.
* `const: null` unmarshals to a present pointer to nil (not to an absent const).
* Integer keywords: a value with a decimal point must be integral ("not an integer value");
  all must fit in int32 ("integer is out of range").
* `String`: the URI if non-empty, else quoted base URI with `cmp.Or(Anchor, DynamicAnchor)`,
  else the JSON-pointer path, else `<anonymous schema>`.
* `every` applies f in preorder and stops at the first false; children are visited by
  field, in JSON-name order, map entries in sorted key order. `all`/`children` iterate those.
* `Ptr x` points to a fresh copy of x; `ResolvedRef` returns the resolved `$ref` target.

## Form template identifiers
* `Schema` tree → `Sch` (fields `FL`, slices `SL`, maps `ML`), node identity → `id`
* `every/all` → `all` (preorder id list) and `every`, `children` → `children`
* `basicChecks` → `basicChecks`, `falseSchema` → `falseSchema`, `UnmarshalJSON` → `unmarshalBool`,
  `unmarshalType`, `unmarshalConst`, `integer.UnmarshalJSON` → `unmarshalInteger`
* `String` → `describe`
-/

namespace EinsteinOS.SchemaStructure

abbrev Str := List Char

-- § nil versus empty

/-- An `enum` check: nil is absent (accepts), a present list requires membership. -/
def enumOk (enum : Option (List Nat)) (x : Nat) : Bool :=
  match enum with
  | none => true
  | some l => l.contains x

/-- `Schema{Enum: nil}` is equivalent to the empty schema: it validates every instance. -/
theorem enum_nil_accepts (x : Nat) : enumOk none x = true := rfl

/-- `Schema{Enum: []any{}}` vacuously rejects every instance. -/
theorem enum_empty_rejects (x : Nat) : enumOk (some []) x = false := rfl

-- § basic checks

/-- The fields checked by `basicChecks`. -/
structure Shape where
  type : Str := []
  types : Option (List Str) := none
  defs : Option (List Str) := none
  definitions : Option (List Str) := none

/-- `basicChecks`. -/
def basicChecks (s : Shape) : Except Str Unit :=
  if s.type ≠ [] ∧ s.types.isSome then .error "both Type and Types are set".toList
  else if s.defs.isSome ∧ s.definitions.isSome then .error "both Defs and Definitions are set".toList
  else .ok ()

/-- Type and Types are mutually exclusive. -/
theorem basicChecks_type_types (t : Str) (ts : List Str) (h : t ≠ []) (d1 d2 : Option (List Str)) :
    ∃ e, basicChecks ⟨t, some ts, d1, d2⟩ = .error e := by
  simp [basicChecks, h]

/-- Defs and Definitions (its deprecated synonym) are mutually exclusive. -/
theorem basicChecks_defs (ts : Option (List Str)) (a b : List Str) :
    ∃ e, basicChecks ⟨[], ts, some a, some b⟩ = .error e := by
  simp [basicChecks]

/-- Otherwise the basic checks pass. -/
theorem basicChecks_ok (s : Shape) (h1 : s.type = [] ∨ s.types = none)
    (h2 : s.defs = none ∨ s.definitions = none) : basicChecks s = .ok () := by
  unfold basicChecks
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

-- § boolean schemas

/-- A schema fragment large enough for boolean schemas: `Not` and an enum. -/
inductive BS where
  | empty
  | not (s : BS)
  deriving DecidableEq

/-- Validation of such fragments: `{}` accepts, `not s` inverts. -/
def BS.accepts : BS → Bool
  | .empty => true
  | .not s => !s.accepts

/-- `falseSchema`. -/
def falseSchema : BS := .not .empty

/-- falseSchema fails to validate any value. -/
theorem falseSchema_rejects : falseSchema.accepts = false := rfl

/-- `UnmarshalJSON` on a JSON boolean. -/
def unmarshalBool (b : Bool) : BS := if b then .empty else falseSchema

/-- true is the empty schema, which validates everything. -/
theorem unmarshal_true : unmarshalBool true = .empty ∧ (unmarshalBool true).accepts = true := ⟨rfl, rfl⟩

/-- false is the schema that validates nothing, i.e. {"not":{}}. -/
theorem unmarshal_false : unmarshalBool false = .not .empty ∧ (unmarshalBool false).accepts = false :=
  ⟨rfl, rfl⟩

-- § the "type" keyword

/-- Raw JSON for "type". -/
inductive RawType where
  | str (s : Str)
  | arr (ss : List Str)
  | other

/-- Unmarshal "type": string → Type, array → Types, otherwise an error. -/
def unmarshalType : RawType → Except Str (Str ⊕ List Str)
  | .str s => .ok (.inl s)
  | .arr ss => .ok (.inr ss)
  | .other => .error "invalid value for \"type\"".toList

/-- A JSON string unmarshals into Type. -/
theorem unmarshalType_str (s : Str) : unmarshalType (.str s) = .ok (.inl s) := rfl

/-- A JSON array unmarshals into Types. -/
theorem unmarshalType_arr (ss : List Str) : unmarshalType (.arr ss) = .ok (.inr ss) := rfl

/-- Anything else (e.g. `{"type":1}`) is an invalid value for "type". -/
theorem unmarshalType_other : ∃ e, unmarshalType .other = .error e := ⟨_, rfl⟩

/-- MarshalJSON: emit Type if set, else Types if present, else omit "type". -/
def marshalType (t : Str) (ts : Option (List Str)) : Option (Str ⊕ List Str) :=
  if t ≠ [] then some (.inl t) else ts.map .inr

/-- Feed a marshaled "type" back into the unmarshaler. -/
def reparse : Str ⊕ List Str → Except Str (Str ⊕ List Str)
  | .inl s => unmarshalType (.str s)
  | .inr ss => unmarshalType (.arr ss)

/-- Marshaling then unmarshaling "type" round-trips Type. -/
theorem type_roundtrip (t : Str) (h : t ≠ []) (ts : Option (List Str)) :
    (marshalType t ts).map reparse = some (.ok (.inl t)) := by
  simp [marshalType, h, reparse, unmarshalType]

/-- Marshaling then unmarshaling "type" round-trips Types when Type is empty. -/
theorem types_roundtrip (ts : List Str) :
    (marshalType [] (some ts)).map reparse = some (.ok (.inr ts)) := rfl

-- § const

/-- Raw const: absent, literally `null`, or some other value. -/
inductive RawConst where
  | absent
  | null
  | val (n : Nat)

/-- Decoded const: `none` = absent; `some none` = pointer to null; `some (some v)`. -/
def unmarshalConst : RawConst → Option (Option Nat)
  | .absent => none
  | .null => some none
  | .val n => some (some n)

/-- `"const": null` yields a present pointer to nil, not an absent const. -/
theorem const_null_present : unmarshalConst .null = some none ∧ unmarshalConst .null ≠ unmarshalConst .absent :=
  ⟨rfl, by simp [unmarshalConst]⟩

/-- An omitted const stays absent. -/
theorem const_absent : unmarshalConst .absent = none := rfl

-- § integer-valued keywords

/-- Raw number literal: an integer literal, or one with a decimal point as n/d. -/
inductive RawNum where
  | int (i : Int)
  | dec (n : Int) (d : Nat)

/-- `integer.UnmarshalJSON`. -/
def unmarshalInteger : RawNum → Except Str Int
  | .int i => if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range".toList else .ok i
  | .dec n d =>
    if n % (d : Int) ≠ 0 then .error "not an integer value".toList
    else
      let i := n / (d : Int)
      if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range".toList else .ok i

/-- A float with a zero fractional part is accepted: `{"minLength":1.0}` gives 1. -/
theorem unmarshalInteger_one_point_zero : unmarshalInteger (.dec 10 10) = .ok 1 := rfl

/-- A float with a fractional part is "not an integer value". -/
theorem unmarshalInteger_fraction : unmarshalInteger (.dec 15 10) = .error "not an integer value".toList := rfl

/-- Values beyond int32 are out of range, on every platform. -/
theorem unmarshalInteger_range : unmarshalInteger (.int 2147483648) = .error "integer is out of range".toList := rfl

/-- Every accepted integer fits in int32. -/
theorem unmarshalInteger_fits (r : RawNum) (i : Int) (h : unmarshalInteger r = .ok i) :
    -2147483648 ≤ i ∧ i ≤ 2147483647 := by
  cases r with
  | int j =>
    simp only [unmarshalInteger] at h
    split at h
    · cases h
    · cases h; omega
  | dec n d =>
    simp only [unmarshalInteger] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; omega

-- § description

/-- `String`. -/
def describe (uri anchor dynAnchor baseUri path : Str) : Str :=
  if uri ≠ [] then uri
  else
    let a := if anchor ≠ [] then anchor else dynAnchor
    if a ≠ [] then '"' :: baseUri ++ "\", anchor ".toList ++ a
    else if path ≠ [] then path
    else "<anonymous schema>".toList

/-- A schema with a URI is described by it. -/
theorem describe_uri (u a d b p : Str) (h : u ≠ []) : describe u a d b p = u := by
  simp [describe, h]

/-- Without URI or anchors, the path is used. -/
theorem describe_path (b p : Str) (h : p ≠ []) : describe [] [] [] b p = p := by
  simp [describe, h]

/-- With nothing at all, the schema is anonymous. -/
theorem describe_anonymous (b : Str) : describe [] [] [] b [] = "<anonymous schema>".toList := by
  simp [describe]

/-- `cmp.Or`: the anchor wins over the dynamic anchor. -/
theorem describe_anchor_first (b p : Str) :
    describe [] ['a'] ['d'] b p = '"' :: b ++ "\", anchor ".toList ++ ['a'] := by
  simp [describe]

-- § traversal

mutual
/-- A schema tree; `id` identifies the node. Field groups are in JSON-name order. -/
inductive Sch where
  | node (id : Nat) (fs : FL)
/-- The schema-valued fields of a node. -/
inductive FL where
  | nil
  | single (c : Sch) (r : FL)
  | slice (cs : SL) (r : FL)
  | map (kvs : ML) (r : FL)
/-- A `[]*Schema` field. -/
inductive SL where
  | nil
  | cons (c : Sch) (r : SL)
/-- A `map[string]*Schema` field. -/
inductive ML where
  | nil
  | cons (k : Str) (c : Sch) (r : ML)
end

/-- Lexicographic key order. -/
def keyLe : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a = b then keyLe r s else a.toNat < b.toNat

/-- Insert by key. -/
def ins {β} (e : Str × β) : List (Str × β) → List (Str × β)
  | [] => [e]
  | x :: xs => if keyLe e.1 x.1 then e :: x :: xs else x :: ins e xs

/-- Sort by key (`slices.Sorted(maps.Keys(m))`). -/
def sortKeys {β} : List (Str × β) → List (Str × β)
  | [] => []
  | e :: es => ins e (sortKeys es)

mutual
/-- `all`: preorder node ids. -/
def all : Sch → List Nat
  | .node i fs => i :: allF fs
/-- Over the fields. -/
def allF : FL → List Nat
  | .nil => []
  | .single c r => all c ++ allF r
  | .slice cs r => allS cs ++ allF r
  | .map kvs r => (sortKeys (allM kvs)).flatMap Prod.snd ++ allF r
/-- Over a slice, in index order. -/
def allS : SL → List Nat
  | .nil => []
  | .cons c r => all c ++ allS r
/-- Over a map, with keys (sorted later). -/
def allM : ML → List (Str × List Nat)
  | .nil => []
  | .cons k c r => (k, all c) :: allM r
end

/-- Root id of a node. -/
def Sch.id : Sch → Nat
  | .node i _ => i

mutual
/-- Immediate children's ids (per field group). -/
def childrenF : FL → List Nat
  | .nil => []
  | .single c r => c.id :: childrenF r
  | .slice cs r => childrenS cs ++ childrenF r
  | .map kvs r => (sortKeys (childrenM kvs)).map Prod.snd ++ childrenF r
/-- Over a slice. -/
def childrenS : SL → List Nat
  | .nil => []
  | .cons c r => c.id :: childrenS r
/-- Over a map. -/
def childrenM : ML → List (Str × Nat)
  | .nil => []
  | .cons k c r => (k, c.id) :: childrenM r
end

/-- `children`. -/
def children : Sch → List Nat
  | .node _ fs => childrenF fs

/-- `every f s`: f holds on s and, preorder, on every subschema (stops at the first false). -/
def every (f : Nat → Bool) (s : Sch) : Bool := (all s).all f

/-- Preorder: the schema itself is visited first. -/
theorem all_head (s : Sch) : (all s).head? = some s.id := by
  cases s; rfl

/-- every requires f on the root. -/
theorem every_root (f : Nat → Bool) (s : Sch) (h : every f s = true) : f s.id = true := by
  cases s with
  | node i fs => simp [every, all, Sch.id] at h ⊢; exact h.1

/-- every holds iff f holds on all visited schemas. -/
theorem every_iff (f : Nat → Bool) (s : Sch) : every f s = true ↔ ∀ x ∈ all s, f x = true := by
  simp [every]

/-- A leaf yields only itself; it has no children. -/
theorem leaf_all (i : Nat) : all (.node i .nil) = [i] ∧ children (.node i .nil) = [] := ⟨rfl, rfl⟩

/-- Map children are visited in sorted key order ("p" before "~1"), as TestPaths expects. -/
theorem map_sorted_order :
    all (.node 0 (.map (.cons ['~', '1'] (.node 1 .nil) (.cons ['p'] (.node 2 .nil) .nil)) .nil)) = [0, 2, 1] := by
  decide

/-- Slices are visited in index order, nested subschemas right after their parent. -/
theorem slice_preorder :
    all (.node 0 (.slice (.cons (.node 1 .nil) (.cons (.node 2 (.single (.node 3 .nil) .nil)) .nil)) .nil))
      = [0, 1, 2, 3] := by decide

/-- children lists only immediate children, sorted the same way. -/
theorem children_example :
    children (.node 0 (.map (.cons ['b'] (.node 1 (.single (.node 3 .nil) .nil)) (.cons ['a'] (.node 2 .nil) .nil)) .nil))
      = [2, 1] := by decide

-- § helpers

/-- `Ptr`. -/
def Ptr {α} (x : α) : Option α := some x

/-- Ptr returns a pointer to a variable holding x. -/
theorem ptr_value {α} (x : α) : Ptr x = some x := rfl

/-- `ResolvedRef` returns the stored resolved ref (nil when there is no $ref or before resolution). -/
def resolvedRef (stored : Option Nat) : Option Nat := stored

/-- ResolvedRef is nil for an unresolved schema. -/
theorem resolvedRef_unresolved : resolvedRef none = none := rfl

end EinsteinOS.SchemaStructure
