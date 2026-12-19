/-!
# MODULE: items_array_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/items.json
The `items` keyword of draft 2020-12 (with `prefixItems` and `$ref`), checked against every case of the official suite file.

## Source semantics
- `items` applies its subschema to every array element at index ≥ length of the sibling `prefixItems` (0 if absent).
- Non-arrays (including JavaScript pseudo-arrays, i.e. objects) are ignored.
- `items: true` accepts every array; `items: false` accepts only arrays with no elements beyond `prefixItems`.
- `items` only looks at a *sibling* `prefixItems`, never one inside an applicator such as `allOf`.
- `$ref` to `#/$defs/...` behaves as its (non-recursive) target, so nesting validates recursively.

## Form template identifiers
- JSON instance value → `Json` (null | bool | num | str | arr | obj); JSON number → `Num` (exact decimal m·10^e)
- schema document → `Schema` (`bool` boolean schema | `obj` ordered keyword list); keyword → `Kw`
- validator entry point (Go `Schema.Validate` / C++ `jsonschema::validate`) → `valid : Schema → Json → Bool`
- per-keyword check → `evalKw`; annotation set (evaluated property names) → `Option (List String)` result of `evalS`
- test group (`description`,`schema`,`tests`) → `gNN_schema` + group theorem `gNN_<description>`
- test case (`description`,`data`,`valid`) → theorem `gNN_tMM_<description>` : `valid gNN_schema data = valid`
- `items` → `Kw.items`, `prefixItems` → `Kw.prefixItems`, `$ref` → `Kw.ref` (resolved target), start index → `sibPrefixLen`
-/
namespace EinsteinOS.JsonSchema.ItemsArrayValidation

-- § Core semantics (draft 2020-12 validator model)

/-- A JSON number as an exact decimal `m * 10^e` (no floating point rounding). -/
structure Num where
  m : Int
  e : Int

namespace Num
/-- Bring two decimals to their common (smallest) exponent. -/
def align (a b : Num) : Int × Int :=
  let e := min a.e b.e
  (a.m * Int.ofNat (10 ^ (a.e - e).toNat), b.m * Int.ofNat (10 ^ (b.e - e).toNat))
/-- Numeric equality (`1` equals `1.0`). -/
def eq (a b : Num) : Bool := let p := align a b; p.1 == p.2
/-- Strict numeric order. -/
def lt (a b : Num) : Bool := let p := align a b; decide (p.1 < p.2)
/-- Non-strict numeric order. -/
def le (a b : Num) : Bool := let p := align a b; decide (p.1 ≤ p.2)
/-- A number has zero fractional part (`1.0` and `1e308` are integers). -/
def isInt (a : Num) : Bool :=
  if 0 ≤ a.e then true else a.m % Int.ofNat (10 ^ (-a.e).toNat) == 0
/-- `x` is an exact multiple of `d` (exact rational division, never overflows). -/
def multipleOf (x d : Num) : Bool :=
  let p := align x d; p.2 != 0 && p.1 % p.2 == 0
/-- A natural number as a decimal. -/
def ofNat (k : Nat) : Num := ⟨Int.ofNat k, 0⟩
end Num

/-- JSON instances. Objects are ordered key/value lists. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))

/-- The regular-expression fragment used by `pattern`/`patternProperties` (ECMA-262 subset). -/
inductive Re where
  | chr (c : Char)
  | any
  | digit
  | seq (a b : Re)
  | star (a : Re)
  | plus (a : Re)

/-- A pattern: regex plus `^`/`$` anchors. Unanchored patterns match anywhere. -/
structure Pattern where
  re : Re
  anchorStart : Bool
  anchorEnd : Bool

/-- All remainders left after `r` matches a prefix of the input (backtracking, fuel-bounded). -/
def reStep : Nat → Re → List Char → List (List Char)
  | 0, _, _ => []
  | _+1, .chr c, s => match s with
    | d :: t => if c == d then [t] else []
    | [] => []
  | _+1, .any, s => match s with
    | _ :: t => [t]
    | [] => []
  | _+1, .digit, s => match s with
    | d :: t => if '0' ≤ d && d ≤ '9' then [t] else []
    | [] => []
  | n+1, .seq a b, s => (reStep n a s).flatMap (fun r => reStep n b r)
  | n+1, .star a, s =>
      s :: ((reStep n a s).filter (fun r => r.length < s.length)).flatMap (fun r => reStep n (.star a) r)
  | n+1, .plus a, s =>
      ((reStep n a s).filter (fun r => r.length < s.length)).flatMap (fun r => reStep n (.star a) r)

/-- All suffixes of a list (start positions of an unanchored search). -/
def suffixes : List Char → List (List Char)
  | [] => [[]]
  | c :: t => (c :: t) :: suffixes t

/-- Does the pattern match the string (search semantics, case sensitive)? -/
def Pattern.test (p : Pattern) (s : String) : Bool :=
  let cs := s.toList
  let fuel := 16 + 8 * cs.length
  let starts := if p.anchorStart then [cs] else suffixes cs
  starts.any (fun st => (reStep fuel p.re st).any (fun r => !p.anchorEnd || r.isEmpty))

mutual
/-- A JSON Schema: a boolean schema or an ordered keyword list (serialization order kept). -/
inductive Schema where
  | bool (b : Bool)
  | obj (kws : List Kw)
/-- Draft 2020-12 keywords covered by this module family. `ref` holds its resolved target. -/
inductive Kw where
  | type (ts : List String)
  | const (v : Json)
  | enum (vs : List Json)
  | minimum (n : Num)
  | maximum (n : Num)
  | exclusiveMinimum (n : Num)
  | exclusiveMaximum (n : Num)
  | multipleOf (n : Num)
  | minLength (n : Num)
  | maxLength (n : Num)
  | pattern (p : Pattern)
  | minItems (n : Num)
  | maxItems (n : Num)
  | items (s : Schema)
  | prefixItems (ss : List Schema)
  | contains (s : Schema)
  | minContains (n : Num)
  | maxContains (n : Num)
  | required (ks : List String)
  | properties (ps : List (String × Schema))
  | patternProperties (ps : List (Pattern × Schema))
  | additionalProperties (s : Schema)
  | propertyNames (s : Schema)
  | minProperties (n : Num)
  | maxProperties (n : Num)
  | allOf (ss : List Schema)
  | anyOf (ss : List Schema)
  | oneOf (ss : List Schema)
  | notK (s : Schema)
  | ifK (s : Schema)
  | thenK (s : Schema)
  | elseK (s : Schema)
  | unevaluatedProperties (s : Schema)
  | ref (target : Schema)
end

/-- Key lookup in a JSON object. -/
def lookup (k : String) (kvs : List (String × Json)) : Option Json :=
  (kvs.find? (fun p => p.1 == k)).map (·.2)

/-- JSON equality used by `const`/`enum`: numbers compare numerically, objects ignore key order. -/
def jeq : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .null, .null => true
  | _+1, .bool a, .bool b => a == b
  | _+1, .num a, .num b => Num.eq a b
  | _+1, .str a, .str b => a == b
  | n+1, .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all (fun p => jeq n p.1 p.2)
  | n+1, .obj a, .obj b =>
      a.length == b.length && a.all (fun p => match lookup p.1 b with
        | some w => jeq n p.2 w
        | none => false)
  | _, _, _ => false

/-- Instance type test for the `type` keyword. -/
def hasType (t : String) : Json → Bool
  | .null => t == "null"
  | .bool _ => t == "boolean"
  | .num n => t == "number" || (t == "integer" && n.isInt)
  | .str _ => t == "string"
  | .arr _ => t == "array"
  | .obj _ => t == "object"

/-- Conjunction of results, unioning annotations (evaluated property names). -/
def allOk (rs : List (Option (List String))) : Option (List String) :=
  rs.foldl (fun acc r => match acc, r with
    | some a, some b => some (a ++ b)
    | _, _ => none) (some [])

/-- A guard: valid with no annotation, or invalid. -/
def guard' (b : Bool) : Option (List String) := if b then some [] else none

/-- Sibling lookups used by adjacent-keyword semantics. -/
def sibPrefixLen : List Kw → Nat
  | [] => 0
  | .prefixItems ss :: _ => ss.length
  | _ :: t => sibPrefixLen t
def sibMinContains : List Kw → Option Num
  | [] => none
  | .minContains n :: _ => some n
  | _ :: t => sibMinContains t
def sibMaxContains : List Kw → Option Num
  | [] => none
  | .maxContains n :: _ => some n
  | _ :: t => sibMaxContains t
def sibThen : List Kw → Option Schema
  | [] => none
  | .thenK s :: _ => some s
  | _ :: t => sibThen t
def sibElse : List Kw → Option Schema
  | [] => none
  | .elseK s :: _ => some s
  | _ :: t => sibElse t
def sibPropNames : List Kw → List String
  | [] => []
  | .properties ps :: t => ps.map (·.1) ++ sibPropNames t
  | _ :: t => sibPropNames t
def sibPatterns : List Kw → List Pattern
  | [] => []
  | .patternProperties ps :: t => ps.map (·.1) ++ sibPatterns t
  | _ :: t => sibPatterns t

mutual
/-- Evaluate a schema: `some evaluatedProps` when valid, `none` when invalid. -/
def evalS : Nat → Schema → Json → Option (List String)
  | 0, _, _ => none
  | _+1, .bool b, _ => guard' b
  | n+1, .obj kws, j =>
      match allOk (kws.map (fun k => evalKw n kws k j)) with
      | none => none
      | some ann =>
        match j with
        | .obj kvs =>
          let rest := kvs.filter (fun p => !ann.contains p.1)
          allOk (kws.map (fun k => match k with
            | .unevaluatedProperties s =>
                allOk (rest.map (fun p => (evalS n s p.2).map (fun _ => [p.1])))
            | _ => some []))
          |>.map (ann ++ ·)
        | _ => some ann
/-- Evaluate one keyword `k` of the object schema whose keyword list is `sib`. -/
def evalKw : Nat → List Kw → Kw → Json → Option (List String)
  | 0, _, _, _ => none
  | n+1, sib, k, j =>
    match k, j with
    | .type ts, j => guard' (ts.any (fun t => hasType t j))
    | .const v, j => guard' (jeq 64 v j)
    | .enum vs, j => guard' (vs.any (fun v => jeq 64 v j))
    | .minimum m, .num x => guard' (Num.le m x)
    | .maximum m, .num x => guard' (Num.le x m)
    | .exclusiveMinimum m, .num x => guard' (Num.lt m x)
    | .exclusiveMaximum m, .num x => guard' (Num.lt x m)
    | .multipleOf d, .num x => guard' (Num.multipleOf x d)
    | .minLength m, .str s => guard' (Num.le m (Num.ofNat s.length))
    | .maxLength m, .str s => guard' (Num.le (Num.ofNat s.length) m)
    | .pattern p, .str s => guard' (p.test s)
    | .minItems m, .arr xs => guard' (Num.le m (Num.ofNat xs.length))
    | .maxItems m, .arr xs => guard' (Num.le (Num.ofNat xs.length) m)
    | .items s, .arr xs =>
        allOk ((xs.drop (sibPrefixLen sib)).map (fun x => (evalS n s x).map (fun _ => [])))
    | .prefixItems ss, .arr xs =>
        allOk ((ss.zip xs).map (fun p => (evalS n p.1 p.2).map (fun _ => [])))
    | .contains s, .arr xs =>
        let c := (xs.filter (fun x => (evalS n s x).isSome)).length
        let lo := (sibMinContains sib).getD (Num.ofNat 1)
        guard' (Num.le lo (Num.ofNat c) &&
          match sibMaxContains sib with
          | some hi => Num.le (Num.ofNat c) hi
          | none => true)
    | .required ks, .obj kvs => guard' (ks.all (fun k => (lookup k kvs).isSome))
    | .properties ps, .obj kvs =>
        allOk (kvs.map (fun p => match ps.find? (fun q => q.1 == p.1) with
          | some q => (evalS n q.2 p.2).map (fun _ => [p.1])
          | none => some []))
    | .patternProperties ps, .obj kvs =>
        allOk (kvs.map (fun p => allOk (ps.map (fun q =>
          if q.1.test p.1 then (evalS n q.2 p.2).map (fun _ => [p.1]) else some []))))
    | .additionalProperties s, .obj kvs =>
        allOk (kvs.map (fun p =>
          if (sibPropNames sib).contains p.1 || (sibPatterns sib).any (fun q => q.test p.1) then some []
          else (evalS n s p.2).map (fun _ => [p.1])))
    | .propertyNames s, .obj kvs =>
        allOk (kvs.map (fun p => (evalS n s (.str p.1)).map (fun _ => [])))
    | .minProperties m, .obj kvs => guard' (Num.le m (Num.ofNat kvs.length))
    | .maxProperties m, .obj kvs => guard' (Num.le (Num.ofNat kvs.length) m)
    | .allOf ss, j => allOk (ss.map (fun s => evalS n s j))
    | .anyOf ss, j =>
        let rs := ss.map (fun s => evalS n s j)
        if rs.any Option.isSome then some (rs.flatMap (fun r => r.getD [])) else none
    | .oneOf ss, j =>
        match ss.filterMap (fun s => evalS n s j) with
        | [a] => some a
        | _ => none
    | .notK s, j => guard' (evalS n s j).isNone
    | .ifK c, j =>
        match evalS n c j with
        | some a => match sibThen sib with
          | some t => (evalS n t j).map (a ++ ·)
          | none => some a
        | none => match sibElse sib with
          | some e => evalS n e j
          | none => some []
    | .ref t, j => evalS n t j
    | _, _ => some []
end

/-- Validation verdict of a schema on an instance. -/
def valid (s : Schema) (j : Json) : Bool := (evalS 96 s j).isSome

-- § Core lemmas (boolean and empty schemas)

/-- The boolean schema `true` accepts every instance. -/
theorem valid_bool_true (j : Json) : valid (.bool true) j = true := rfl

/-- The boolean schema `false` rejects every instance. -/
theorem valid_bool_false (j : Json) : valid (.bool false) j = false := rfl

/-- The empty object schema `{}` accepts every instance. -/
theorem valid_empty (j : Json) : valid (.obj []) j = true := by
  cases j <;> rfl

-- § a schema given for items

/-- Schema of group 1: "a schema given for items" (`$ref` targets inlined). -/
def g01_schema : Schema :=
  .obj [.items (.obj [.type ["integer"]])]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "a schema given for items" · "valid items": the instance is valid. -/
theorem g01_t01_validItems :
    valid g01_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "a schema given for items" · "wrong type of items": the instance is invalid. -/
theorem g01_t02_wrongTypeOfItems :
    valid g01_schema (.arr [.num ⟨1, 0⟩, .str "x"]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "a schema given for items" · "ignores non-arrays": the instance is valid. -/
theorem g01_t03_ignoresNonArrays :
    valid g01_schema (.obj [("foo", .str "bar")]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "a schema given for items" · "JavaScript pseudo-array is valid": the instance is valid. -/
theorem g01_t04_javascriptPseudoArrayIsValid :
    valid g01_schema (.obj [("0", .str "invalid"), ("length", .num ⟨1, 0⟩)]) = true := by decide

/-- Group sentence "a schema given for items": all 4 test verdicts of this group hold together. -/
theorem g01_aSchemaGivenForItems :
    (valid g01_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = true) ∧
    (valid g01_schema (.arr [.num ⟨1, 0⟩, .str "x"]) = false) ∧
    (valid g01_schema (.obj [("foo", .str "bar")]) = true) ∧
    (valid g01_schema (.obj [("0", .str "invalid"), ("length", .num ⟨1, 0⟩)]) = true) :=
  ⟨g01_t01_validItems, g01_t02_wrongTypeOfItems, g01_t03_ignoresNonArrays, g01_t04_javascriptPseudoArrayIsValid⟩

-- § items with boolean schema (true)

/-- Schema of group 2: "items with boolean schema (true)" (`$ref` targets inlined). -/
def g02_schema : Schema :=
  .obj [.items (.bool true)]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with boolean schema (true)" · "any array is valid": the instance is valid. -/
theorem g02_t01_anyArrayIsValid :
    valid g02_schema (.arr [.num ⟨1, 0⟩, .str "foo", .bool true]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with boolean schema (true)" · "empty array is valid": the instance is valid. -/
theorem g02_t02_emptyArrayIsValid :
    valid g02_schema (.arr []) = true := by decide

/-- Group sentence "items with boolean schema (true)": all 2 test verdicts of this group hold together. -/
theorem g02_itemsWithBooleanSchemaTrue :
    (valid g02_schema (.arr [.num ⟨1, 0⟩, .str "foo", .bool true]) = true) ∧
    (valid g02_schema (.arr []) = true) :=
  ⟨g02_t01_anyArrayIsValid, g02_t02_emptyArrayIsValid⟩

-- § items with boolean schema (false)

/-- Schema of group 3: "items with boolean schema (false)" (`$ref` targets inlined). -/
def g03_schema : Schema :=
  .obj [.items (.bool false)]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with boolean schema (false)" · "any non-empty array is invalid": the instance is invalid. -/
theorem g03_t01_anyNonEmptyArrayIsInvalid :
    valid g03_schema (.arr [.num ⟨1, 0⟩, .str "foo", .bool true]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with boolean schema (false)" · "empty array is valid": the instance is valid. -/
theorem g03_t02_emptyArrayIsValid :
    valid g03_schema (.arr []) = true := by decide

/-- Group sentence "items with boolean schema (false)": all 2 test verdicts of this group hold together. -/
theorem g03_itemsWithBooleanSchemaFalse :
    (valid g03_schema (.arr [.num ⟨1, 0⟩, .str "foo", .bool true]) = false) ∧
    (valid g03_schema (.arr []) = true) :=
  ⟨g03_t01_anyNonEmptyArrayIsInvalid, g03_t02_emptyArrayIsValid⟩

-- § items and subitems

/-- Schema of group 4: "items and subitems" (`$ref` targets inlined). -/
def g04_schema : Schema :=
  .obj [.type ["array"], .items (.bool false), .prefixItems [.obj [.ref (.obj [.type ["array"], .items (.bool false), .prefixItems [.obj [.ref (.obj [.type ["object"], .required ["foo"]])], .obj [.ref (.obj [.type ["object"], .required ["foo"]])]]])], .obj [.ref (.obj [.type ["array"], .items (.bool false), .prefixItems [.obj [.ref (.obj [.type ["object"], .required ["foo"]])], .obj [.ref (.obj [.type ["object"], .required ["foo"]])]]])], .obj [.ref (.obj [.type ["array"], .items (.bool false), .prefixItems [.obj [.ref (.obj [.type ["object"], .required ["foo"]])], .obj [.ref (.obj [.type ["object"], .required ["foo"]])]]])]]]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items and subitems" · "valid items": the instance is valid. -/
theorem g04_t01_validItems :
    valid g04_schema (.arr [.arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items and subitems" · "too many items": the instance is invalid. -/
theorem g04_t02_tooManyItems :
    valid g04_schema (.arr [.arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items and subitems" · "too many sub-items": the instance is invalid. -/
theorem g04_t03_tooManySubItems :
    valid g04_schema (.arr [.arr [.obj [("foo", .null)], .obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items and subitems" · "wrong item": the instance is invalid. -/
theorem g04_t04_wrongItem :
    valid g04_schema (.arr [.obj [("foo", .null)], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items and subitems" · "wrong sub-item": the instance is invalid. -/
theorem g04_t05_wrongSubItem :
    valid g04_schema (.arr [.arr [.obj [], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items and subitems" · "fewer items is valid": the instance is valid. -/
theorem g04_t06_fewerItemsIsValid :
    valid g04_schema (.arr [.arr [.obj [("foo", .null)]], .arr [.obj [("foo", .null)]]]) = true := by decide

/-- Group sentence "items and subitems": all 6 test verdicts of this group hold together. -/
theorem g04_itemsAndSubitems :
    (valid g04_schema (.arr [.arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = true) ∧
    (valid g04_schema (.arr [.arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false) ∧
    (valid g04_schema (.arr [.arr [.obj [("foo", .null)], .obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false) ∧
    (valid g04_schema (.arr [.obj [("foo", .null)], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false) ∧
    (valid g04_schema (.arr [.arr [.obj [], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]], .arr [.obj [("foo", .null)], .obj [("foo", .null)]]]) = false) ∧
    (valid g04_schema (.arr [.arr [.obj [("foo", .null)]], .arr [.obj [("foo", .null)]]]) = true) :=
  ⟨g04_t01_validItems, g04_t02_tooManyItems, g04_t03_tooManySubItems, g04_t04_wrongItem, g04_t05_wrongSubItem, g04_t06_fewerItemsIsValid⟩

-- § nested items

/-- Schema of group 5: "nested items" (`$ref` targets inlined). -/
def g05_schema : Schema :=
  .obj [.type ["array"], .items (.obj [.type ["array"], .items (.obj [.type ["array"], .items (.obj [.type ["array"], .items (.obj [.type ["number"]])])])])]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "nested items" · "valid nested array": the instance is valid. -/
theorem g05_t01_validNestedArray :
    valid g05_schema (.arr [.arr [.arr [.arr [.num ⟨1, 0⟩]], .arr [.arr [.num ⟨2, 0⟩], .arr [.num ⟨3, 0⟩]]], .arr [.arr [.arr [.num ⟨4, 0⟩], .arr [.num ⟨5, 0⟩], .arr [.num ⟨6, 0⟩]]]]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "nested items" · "nested array with invalid type": the instance is invalid. -/
theorem g05_t02_nestedArrayWithInvalidType :
    valid g05_schema (.arr [.arr [.arr [.arr [.str "1"]], .arr [.arr [.num ⟨2, 0⟩], .arr [.num ⟨3, 0⟩]]], .arr [.arr [.arr [.num ⟨4, 0⟩], .arr [.num ⟨5, 0⟩], .arr [.num ⟨6, 0⟩]]]]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "nested items" · "not deep enough": the instance is invalid. -/
theorem g05_t03_notDeepEnough :
    valid g05_schema (.arr [.arr [.arr [.num ⟨1, 0⟩], .arr [.num ⟨2, 0⟩], .arr [.num ⟨3, 0⟩]], .arr [.arr [.num ⟨4, 0⟩], .arr [.num ⟨5, 0⟩], .arr [.num ⟨6, 0⟩]]]) = false := by decide

/-- Group sentence "nested items": all 3 test verdicts of this group hold together. -/
theorem g05_nestedItems :
    (valid g05_schema (.arr [.arr [.arr [.arr [.num ⟨1, 0⟩]], .arr [.arr [.num ⟨2, 0⟩], .arr [.num ⟨3, 0⟩]]], .arr [.arr [.arr [.num ⟨4, 0⟩], .arr [.num ⟨5, 0⟩], .arr [.num ⟨6, 0⟩]]]]) = true) ∧
    (valid g05_schema (.arr [.arr [.arr [.arr [.str "1"]], .arr [.arr [.num ⟨2, 0⟩], .arr [.num ⟨3, 0⟩]]], .arr [.arr [.arr [.num ⟨4, 0⟩], .arr [.num ⟨5, 0⟩], .arr [.num ⟨6, 0⟩]]]]) = false) ∧
    (valid g05_schema (.arr [.arr [.arr [.num ⟨1, 0⟩], .arr [.num ⟨2, 0⟩], .arr [.num ⟨3, 0⟩]], .arr [.arr [.num ⟨4, 0⟩], .arr [.num ⟨5, 0⟩], .arr [.num ⟨6, 0⟩]]]) = false) :=
  ⟨g05_t01_validNestedArray, g05_t02_nestedArrayWithInvalidType, g05_t03_notDeepEnough⟩

-- § prefixItems with no additional items allowed

/-- Schema of group 6: "prefixItems with no additional items allowed" (`$ref` targets inlined). -/
def g06_schema : Schema :=
  .obj [.prefixItems [.obj [], .obj [], .obj []], .items (.bool false)]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems with no additional items allowed" · "empty array": the instance is valid. -/
theorem g06_t01_emptyArray :
    valid g06_schema (.arr []) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems with no additional items allowed" · "fewer number of items present (1)": the instance is valid. -/
theorem g06_t02_fewerNumberOfItemsPresent1 :
    valid g06_schema (.arr [.num ⟨1, 0⟩]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems with no additional items allowed" · "fewer number of items present (2)": the instance is valid. -/
theorem g06_t03_fewerNumberOfItemsPresent2 :
    valid g06_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems with no additional items allowed" · "equal number of items present": the instance is valid. -/
theorem g06_t04_equalNumberOfItemsPresent :
    valid g06_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems with no additional items allowed" · "additional items are not permitted": the instance is invalid. -/
theorem g06_t05_additionalItemsAreNotPermitted :
    valid g06_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩, .num ⟨4, 0⟩]) = false := by decide

/-- Group sentence "prefixItems with no additional items allowed": all 5 test verdicts of this group hold together. -/
theorem g06_prefixitemsWithNoAdditionalItemsAllowed :
    (valid g06_schema (.arr []) = true) ∧
    (valid g06_schema (.arr [.num ⟨1, 0⟩]) = true) ∧
    (valid g06_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩]) = true) ∧
    (valid g06_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = true) ∧
    (valid g06_schema (.arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩, .num ⟨4, 0⟩]) = false) :=
  ⟨g06_t01_emptyArray, g06_t02_fewerNumberOfItemsPresent1, g06_t03_fewerNumberOfItemsPresent2, g06_t04_equalNumberOfItemsPresent, g06_t05_additionalItemsAreNotPermitted⟩

-- § items does not look in applicators, valid case

/-- Schema of group 7: "items does not look in applicators, valid case" (`$ref` targets inlined). -/
def g07_schema : Schema :=
  .obj [.allOf [.obj [.prefixItems [.obj [.minimum ⟨3, 0⟩]]]], .items (.obj [.minimum ⟨5, 0⟩])]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items does not look in applicators, valid case" · "prefixItems in allOf does not constrain items, invalid case": the instance is invalid. -/
theorem g07_t01_prefixitemsInAllOfDoesNotConstrainItemsInvalidCase :
    valid g07_schema (.arr [.num ⟨3, 0⟩, .num ⟨5, 0⟩]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items does not look in applicators, valid case" · "prefixItems in allOf does not constrain items, valid case": the instance is valid. -/
theorem g07_t02_prefixitemsInAllOfDoesNotConstrainItemsValidCase :
    valid g07_schema (.arr [.num ⟨5, 0⟩, .num ⟨5, 0⟩]) = true := by decide

/-- Group sentence "items does not look in applicators, valid case": all 2 test verdicts of this group hold together. -/
theorem g07_itemsDoesNotLookInApplicatorsValidCase :
    (valid g07_schema (.arr [.num ⟨3, 0⟩, .num ⟨5, 0⟩]) = false) ∧
    (valid g07_schema (.arr [.num ⟨5, 0⟩, .num ⟨5, 0⟩]) = true) :=
  ⟨g07_t01_prefixitemsInAllOfDoesNotConstrainItemsInvalidCase, g07_t02_prefixitemsInAllOfDoesNotConstrainItemsValidCase⟩

-- § prefixItems validation adjusts the starting index for items

/-- Schema of group 8: "prefixItems validation adjusts the starting index for items" (`$ref` targets inlined). -/
def g08_schema : Schema :=
  .obj [.prefixItems [.obj [.type ["string"]]], .items (.obj [.type ["integer"]])]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems validation adjusts the starting index for items" · "valid items": the instance is valid. -/
theorem g08_t01_validItems :
    valid g08_schema (.arr [.str "x", .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "prefixItems validation adjusts the starting index for items" · "wrong type of second item": the instance is invalid. -/
theorem g08_t02_wrongTypeOfSecondItem :
    valid g08_schema (.arr [.str "x", .str "y"]) = false := by decide

/-- Group sentence "prefixItems validation adjusts the starting index for items": all 2 test verdicts of this group hold together. -/
theorem g08_prefixitemsValidationAdjustsTheStartingIndexForItems :
    (valid g08_schema (.arr [.str "x", .num ⟨2, 0⟩, .num ⟨3, 0⟩]) = true) ∧
    (valid g08_schema (.arr [.str "x", .str "y"]) = false) :=
  ⟨g08_t01_validItems, g08_t02_wrongTypeOfSecondItem⟩

-- § items with heterogeneous array

/-- Schema of group 9: "items with heterogeneous array" (`$ref` targets inlined). -/
def g09_schema : Schema :=
  .obj [.prefixItems [.obj []], .items (.bool false)]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with heterogeneous array" · "heterogeneous invalid instance": the instance is invalid. -/
theorem g09_t01_heterogeneousInvalidInstance :
    valid g09_schema (.arr [.str "foo", .str "bar", .num ⟨37, 0⟩]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with heterogeneous array" · "valid instance": the instance is valid. -/
theorem g09_t02_validInstance :
    valid g09_schema (.arr [.null]) = true := by decide

/-- Group sentence "items with heterogeneous array": all 2 test verdicts of this group hold together. -/
theorem g09_itemsWithHeterogeneousArray :
    (valid g09_schema (.arr [.str "foo", .str "bar", .num ⟨37, 0⟩]) = false) ∧
    (valid g09_schema (.arr [.null]) = true) :=
  ⟨g09_t01_heterogeneousInvalidInstance, g09_t02_validInstance⟩

-- § items with null instance elements

/-- Schema of group 10: "items with null instance elements" (`$ref` targets inlined). -/
def g10_schema : Schema :=
  .obj [.items (.obj [.type ["null"]])]

/-- internal/jsonschema/testdata/draft2020-12/items.json · "items with null instance elements" · "allows null elements": the instance is valid. -/
theorem g10_t01_allowsNullElements :
    valid g10_schema (.arr [.null]) = true := by decide

/-- Group sentence "items with null instance elements": all 1 test verdicts of this group hold together. -/
theorem g10_itemsWithNullInstanceElements :
    valid g10_schema (.arr [.null]) = true :=
  g10_t01_allowsNullElements

end EinsteinOS.JsonSchema.ItemsArrayValidation
