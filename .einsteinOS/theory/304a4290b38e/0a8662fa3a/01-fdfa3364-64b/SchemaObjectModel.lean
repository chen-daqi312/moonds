/-!
# MODULE: schema_object_model
SOURCES: internal/jsonschema/schema.go
The JSON Schema object: which keyword combinations are well formed, how `type` and boolean
schemas and integer-valued keywords are read from and written to JSON, how a schema is
described in messages, and the preorder traversal of a schema and its subschemas.

## Source semantics
* `Type` (one type) and `Types` (several) are mutually exclusive; so are `$defs` and
  `definitions`. `basicChecks` rejects both-set and marshalling inherits that check.
* JSON `true` reads as the empty schema, `false` as `{not:{}}` (the false schema).
* `"type"` is read as Type when it is a JSON string, as Types when it is an array, and is
  an error otherwise; it is written back the same way (Types if set, else Type, else absent).
* A JSON null `const` becomes a pointer to nil (so it round-trips).
* Integer keywords accept integral numbers (also written with a decimal point) within
  int32; fractional values, non-numbers and out-of-range values are errors.
* `String()` prefers the URI, then the anchor, then the JSON-pointer path, else
  `<anonymous schema>`.
* `every f` applies `f` preorder and stops at the first `false`; `all` / `children` iterate
  the same traversal; map-valued children are visited in sorted key order.

## Form template identifiers
Schema(core flags) → `Flags`; basicChecks → `basicChecks`; MarshalJSON's type field →
`marshalType`; UnmarshalJSON → `unmarshalTop` / `unmarshalType`; integer.UnmarshalJSON →
`unmarshalInt`; String → `describe`; every/everyChild/all → `every` / `allOf`
over `STree`/`SForest`; Ptr → `ptr`.
-/

namespace SchemaObjectModel

deriving instance DecidableEq for Except

-- § Mutually exclusive keywords

/-- The fields that `basicChecks` looks at. -/
structure Flags where
  type? : Option String := none
  types : Option (List String) := none
  defs : Option (List String) := none
  definitions : Option (List String) := none
deriving DecidableEq, Repr

/-- `basicChecks`. -/
def basicChecks (s : Flags) : Except String Unit :=
  if s.type?.isSome ∧ s.types.isSome then .error "both Type and Types are set; at most one should be"
  else if s.defs.isSome ∧ s.definitions.isSome then .error "both Defs and Definitions are set; at most one should be"
  else .ok ()

/-- "the Type and Types fields are mutually exclusive". -/
theorem both_types_rejected (s : Flags) (h1 : s.type?.isSome) (h2 : s.types.isSome) :
    basicChecks s = .error "both Type and Types are set; at most one should be" := by
  simp [basicChecks, h1, h2]

/-- `$defs` and its deprecated synonym `definitions` cannot both be set. -/
theorem both_defs_rejected (s : Flags) (h0 : s.type? = none) (h1 : s.defs.isSome) (h2 : s.definitions.isSome) :
    basicChecks s = .error "both Defs and Definitions are set; at most one should be" := by
  simp [basicChecks, h0, h1, h2]

/-- A schema with at most one of each pair passes. -/
theorem basic_ok (s : Flags) (h1 : s.type? = none ∨ s.types = none) (h2 : s.defs = none ∨ s.definitions = none) :
    basicChecks s = .ok () := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [basicChecks, h1, h2]

-- § The "type" keyword

/-- JSON forms of the "type" keyword. -/
inductive TypeJson where
  | str (s : String) | arr (ss : List String) | other
deriving DecidableEq, Repr

/-- MarshalJSON: Type as a string, Types as an array, else omitted; inherits basicChecks. -/
def marshalType (s : Flags) : Except String (Option TypeJson) :=
  match basicChecks s with
  | .error e => .error e
  | .ok () => match s.type?, s.types with
    | some t, _ => if t = "" then .ok (s.types.map .arr) else .ok (some (.str t))
    | none, some ts => .ok (some (.arr ts))
    | none, none => .ok none

/-- UnmarshalJSON of "type": `"` ⇒ Type, `[` ⇒ Types, otherwise an error. -/
def unmarshalType : Option TypeJson → Except String Flags
  | none => .ok {}
  | some (.str s) => .ok { type? := if s = "" then none else some s }
  | some (.arr ss) => .ok { types := some ss }
  | some .other => .error "invalid value for \"type\""

/-- Marshalling a schema with both Type and Types fails. -/
theorem marshal_both_fails (t : String) (ts : List String) :
    (marshalType { type? := some t, types := some ts }).toBool = false := by
  simp [marshalType, basicChecks, Except.toBool]

/-- A single type round-trips. -/
theorem roundtrip_type (t : String) (ht : t ≠ "") :
    (marshalType { type? := some t }) >>= unmarshalType = .ok { type? := some t } := by
  simp [marshalType, basicChecks, ht, unmarshalType, bind, Except.bind]

-- § Boolean schemas

/-- The part of a schema a boolean reads into: whether it has `not: {}`. -/
inductive BoolRead where
  | emptySchema | falseSchema
deriving DecidableEq, Repr

/-- "A JSON boolean is a valid schema": true ↦ empty, false ↦ {not:{}}. -/
def unmarshalBool (b : Bool) : BoolRead := if b then .emptySchema else .falseSchema

-- § Const

/-- What `unmarshalAnyPtr` produces: absent, pointer to null, or pointer to a value. -/
inductive ConstRead where
  | absent | ptrToNull | ptrTo (v : String)
deriving DecidableEq, Repr

/-- `unmarshalAnyPtr`: empty raw ⇒ absent; `null` ⇒ pointer to nil; else the value. -/
def unmarshalConst (raw : Option String) : ConstRead :=
  match raw with
  | none => .absent
  | some r => if r = "null" then .ptrToNull else .ptrTo r

/-- An absent const stays absent. -/
theorem const_absent : unmarshalConst none = .absent := rfl

/-- A null const is distinguishable from an absent one. -/
theorem const_null_ne_absent : unmarshalConst (some "null") ≠ unmarshalConst none := by decide

-- § Integer-valued keywords

/-- JSON number literals as `integer.UnmarshalJSON` sees them. -/
inductive NumLit where
  | intLit (i : Int)                   -- no decimal point, fits int64
  | decLit (num : Int) (den : Nat)     -- has a decimal point; value num/den
  | bigLit                             -- no decimal point, does not fit int64 (9e99)
  | strLit (hasDot : Bool)             -- a JSON string; whether it contains '.' ("1.5")
  | nullLit                            -- empty data
deriving DecidableEq, Repr

/-- `integer.UnmarshalJSON`. -/
def unmarshalInt : NumLit → Except String (Option Int)
  | .nullLit => .ok none
  | .strLit dot => if dot then .error "not a number" else .error "cannot be unmarshaled into an int"
  | .bigLit => .error "cannot be unmarshaled into an int"
  | .decLit n d =>
    if d = 0 then .error "not a number"
    else if n % (d : Int) ≠ 0 then .error "not an integer value"
    else let i := n / d
      if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok (some i)
  | .intLit i => if i < -2147483648 ∨ i > 2147483647 then .error "integer is out of range" else .ok (some i)

/-- Every accepted value lies within int32. -/
theorem int_in_range (l : NumLit) (i : Int) (h : unmarshalInt l = .ok (some i)) :
    -2147483648 ≤ i ∧ i ≤ 2147483647 := by
  cases l with
  | intLit j => simp [unmarshalInt] at h; split at h <;> simp_all <;> omega
  | decLit n d =>
    simp only [unmarshalInt] at h
    split at h; · simp at h
    split at h; · simp at h
    split at h <;> simp_all <;> omega
  | bigLit => simp [unmarshalInt] at h
  | strLit s => simp [unmarshalInt] at h; split at h <;> simp at h
  | nullLit => simp [unmarshalInt] at h

/-- An accepted decimal-point literal had no fractional part. -/
theorem int_integral (n : Int) (d : Nat) (i : Int) (h : unmarshalInt (.decLit n d) = .ok (some i)) :
    n % (d : Int) = 0 := by
  simp only [unmarshalInt] at h
  split at h; · simp at h
  split at h; · simp at h
  · next h2 => simpa using h2

/-- Empty data does nothing. -/
theorem int_nothing : unmarshalInt .nullLit = .ok none := rfl

-- § Ptr

/-- `Ptr(x)`: a fresh pointer whose value is `x` (here: `some x`). -/
def ptr {α : Type} (x : α) : Option α := some x

/-- Dereferencing `Ptr(x)` gives `x`. -/
theorem ptr_deref {α : Type} (x : α) : ptr x = some x := rfl

-- § Describing a schema

/-- The fields `String()` consults. -/
structure Desc where
  uri : Option String := none
  anchor : String := ""
  dynamicAnchor : String := ""
  baseUri : String := ""
  path : String := ""

/-- `String()`. -/
def describe (d : Desc) : String :=
  match d.uri with
  | some u => if u ≠ "" then u else rest d
  | none => rest d
where rest (d : Desc) : String :=
  let a := if d.anchor ≠ "" then d.anchor else d.dynamicAnchor
  if a ≠ "" then "\"" ++ d.baseUri ++ "\", anchor " ++ a
  else if d.path ≠ "" then d.path else "<anonymous schema>"

/-- A non-empty URI wins. -/
theorem describe_uri (d : Desc) (u : String) (h : d.uri = some u) (hu : u ≠ "") : describe d = u := by
  simp [describe, h, hu]

/-- Without a URI, the anchor (or else the dynamic anchor) is used, with the base URI. -/
theorem describe_anchor (d : Desc) (h : d.uri = none) (ha : d.anchor ≠ "") :
    describe d = "\"" ++ d.baseUri ++ "\", anchor " ++ d.anchor := by
  simp [describe, describe.rest, h, ha]

/-- Without URI or anchors, the path is used. -/
theorem describe_path (d : Desc) (h : d.uri = none) (ha : d.anchor = "") (hd : d.dynamicAnchor = "")
    (hp : d.path ≠ "") : describe d = d.path := by
  simp [describe, describe.rest, h, ha, hd, hp]

/-- With nothing at all: `<anonymous schema>`. -/
theorem describe_anon : describe {} = "<anonymous schema>" := by decide

-- § Traversal

mutual
/-- A schema with its immediate children; each child is labelled by its path segment(s). -/
inductive STree where
  | node (id : Nat) (kids : SForest)
/-- Children, already in visiting order (fields by JSON name, map keys sorted). -/
inductive SForest where
  | nil
  | cons (seg : String) (t : STree) (rest : SForest)
end

mutual
/-- `every f`: preorder, stopping at the first `false`. -/
def every (f : Nat → Bool) : STree → Bool
  | .node i ks => f i && everyF f ks
/-- `everyChild` lifted over every child's subtree. -/
def everyF (f : Nat → Bool) : SForest → Bool
  | .nil => true
  | .cons _ t r => every f t && everyF f r
end

mutual
/-- `all`: the preorder sequence of schemas. -/
def allOf : STree → List Nat
  | .node i ks => i :: allOfF ks
/-- Concatenated preorders of the children. -/
def allOfF : SForest → List Nat
  | .nil => []
  | .cons _ t r => allOf t ++ allOfF r
end

mutual
/-- `every f` is `f` holding for each element of `all`. -/
theorem every_eq_all (f : Nat → Bool) : ∀ t : STree, every f t = (allOf t).all f
  | .node i ks => by simp [every, allOf, everyF_eq_all f ks]
/-- The same over a forest. -/
theorem everyF_eq_all (f : Nat → Bool) : ∀ ks : SForest, everyF f ks = (allOfF ks).all f
  | .nil => rfl
  | .cons _ t r => by simp [everyF, allOfF, every_eq_all f t, everyF_eq_all f r]
end

/-- "applies f preorder … including s": the root comes first. -/
theorem all_head (i : Nat) (ks : SForest) : (allOf (.node i ks)).head? = some i := rfl

/-- "It stops when f returns false": a false root ends the walk. -/
theorem every_stops (f : Nat → Bool) (i : Nat) (ks : SForest) (h : f i = false) :
    every f (.node i ks) = false := by simp [every, h]

/-- `children` yields exactly the immediate children, in order. -/
def children : SForest → List Nat
  | .nil => []
  | .cons _ (.node i _) r => i :: children r

/-- Paths in error messages: "root" for the root, else the JSON pointer from the root. -/
def paths (p : String) : STree → List (Nat × String)
  | .node i ks => (i, if p = "" then "root" else p) :: pathsF p ks
where pathsF (p : String) : SForest → List (Nat × String)
  | .nil => []
  | .cons seg t r => paths (p ++ "/" ++ seg) t ++ pathsF p r

/-- The TestPaths schema, in sorted visiting order: root(0) has contains(1) with
properties p(2) and `~1`(3, escaped `~01`), and prefixItems 0(4), 1(5) with items(6). -/
def testPathsTree : STree :=
  .node 0 <|
    .cons "contains" (.node 1 (.cons "properties/p" (.node 2 .nil) (.cons "properties/~01" (.node 3 .nil) .nil))) <|
    .cons "prefixItems/0" (.node 4 .nil) <|
    .cons "prefixItems/1" (.node 5 (.cons "items" (.node 6 .nil) .nil)) .nil

/-- TestPaths: the preorder with paths, maps visited in sorted order. -/
theorem test_paths : paths "" testPathsTree =
    [(0, "root"), (1, "/contains"), (2, "/contains/properties/p"), (3, "/contains/properties/~01"),
     (4, "/prefixItems/0"), (5, "/prefixItems/1"), (6, "/prefixItems/1/items")] := by decide

/-- Map keys are sorted before visiting: `p` precedes `~1`. -/
theorem sorted_keys_p_tilde : decide ("p" < "~1") = true := by decide

end SchemaObjectModel
