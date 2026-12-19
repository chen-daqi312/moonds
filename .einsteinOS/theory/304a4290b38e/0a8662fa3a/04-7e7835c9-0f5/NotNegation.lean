/-!
# MODULE: not_negation
SOURCES: internal/jsonschema/testdata/draft2020-12/not.json
The `not` keyword (negation of a subschema), checked against every case of the official suite file.

## Source semantics
- An instance is valid against `not S` iff it is invalid against `S`.
- `not {}` and `not true` reject everything; `not false` accepts everything; `not not {}` accepts everything.
- `properties: {foo: {not: {}}}` forbids the property `foo`.
- Annotations are still produced inside `not` (e.g. by `anyOf`/`properties`) and are visible to a sibling `unevaluatedProperties`, even though `not` discards them.

## Form template identifiers
- JSON instance value → `Json` (null | bool | num | str | arr | obj); JSON number → `Num` (exact decimal m·10^e)
- schema document → `Schema` (`bool` boolean schema | `obj` ordered keyword list); keyword → `Kw`
- validator entry point (Go `Schema.Validate` / C++ `jsonschema::validate`) → `valid : Schema → Json → Bool`
- per-keyword check → `evalKw`; annotation set (evaluated property names) → `Option (List String)` result of `evalS`
- test group (`description`,`schema`,`tests`) → `gNN_schema` + group theorem `gNN_<description>`
- test case (`description`,`data`,`valid`) → theorem `gNN_tMM_<description>` : `valid gNN_schema data = valid`
- `not` → `Kw.notK`, `anyOf` → `Kw.anyOf` (unions annotations of passing branches), `unevaluatedProperties` → `Kw.unevaluatedProperties` (evaluated after its siblings)
-/
namespace EinsteinOS.JsonSchema.NotNegation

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

-- § not

/-- Schema of group 1: "not" (`$ref` targets inlined). -/
def g01_schema : Schema :=
  .obj [.notK (.obj [.type ["integer"]])]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not" · "allowed": the instance is valid. -/
theorem g01_t01_allowed :
    valid g01_schema (.str "foo") = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not" · "disallowed": the instance is invalid. -/
theorem g01_t02_disallowed :
    valid g01_schema (.num ⟨1, 0⟩) = false := by decide

/-- Group sentence "not": all 2 test verdicts of this group hold together. -/
theorem g01_not :
    (valid g01_schema (.str "foo") = true) ∧
    (valid g01_schema (.num ⟨1, 0⟩) = false) :=
  ⟨g01_t01_allowed, g01_t02_disallowed⟩

-- § not multiple types

/-- Schema of group 2: "not multiple types" (`$ref` targets inlined). -/
def g02_schema : Schema :=
  .obj [.notK (.obj [.type ["integer", "boolean"]])]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not multiple types" · "valid": the instance is valid. -/
theorem g02_t01_valid :
    valid g02_schema (.str "foo") = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not multiple types" · "mismatch": the instance is invalid. -/
theorem g02_t02_mismatch :
    valid g02_schema (.num ⟨1, 0⟩) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not multiple types" · "other mismatch": the instance is invalid. -/
theorem g02_t03_otherMismatch :
    valid g02_schema (.bool true) = false := by decide

/-- Group sentence "not multiple types": all 3 test verdicts of this group hold together. -/
theorem g02_notMultipleTypes :
    (valid g02_schema (.str "foo") = true) ∧
    (valid g02_schema (.num ⟨1, 0⟩) = false) ∧
    (valid g02_schema (.bool true) = false) :=
  ⟨g02_t01_valid, g02_t02_mismatch, g02_t03_otherMismatch⟩

-- § not more complex schema

/-- Schema of group 3: "not more complex schema" (`$ref` targets inlined). -/
def g03_schema : Schema :=
  .obj [.notK (.obj [.type ["object"], .properties [("foo", .obj [.type ["string"]])]])]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not more complex schema" · "match": the instance is valid. -/
theorem g03_t01_match :
    valid g03_schema (.num ⟨1, 0⟩) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not more complex schema" · "other match": the instance is valid. -/
theorem g03_t02_otherMatch :
    valid g03_schema (.obj [("foo", .num ⟨1, 0⟩)]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "not more complex schema" · "mismatch": the instance is invalid. -/
theorem g03_t03_mismatch :
    valid g03_schema (.obj [("foo", .str "bar")]) = false := by decide

/-- Group sentence "not more complex schema": all 3 test verdicts of this group hold together. -/
theorem g03_notMoreComplexSchema :
    (valid g03_schema (.num ⟨1, 0⟩) = true) ∧
    (valid g03_schema (.obj [("foo", .num ⟨1, 0⟩)]) = true) ∧
    (valid g03_schema (.obj [("foo", .str "bar")]) = false) :=
  ⟨g03_t01_match, g03_t02_otherMatch, g03_t03_mismatch⟩

-- § forbidden property

/-- Schema of group 4: "forbidden property" (`$ref` targets inlined). -/
def g04_schema : Schema :=
  .obj [.properties [("foo", .obj [.notK (.obj [])])]]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbidden property" · "property present": the instance is invalid. -/
theorem g04_t01_propertyPresent :
    valid g04_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩)]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbidden property" · "property absent": the instance is valid. -/
theorem g04_t02_propertyAbsent :
    valid g04_schema (.obj [("bar", .num ⟨1, 0⟩), ("baz", .num ⟨2, 0⟩)]) = true := by decide

/-- Group sentence "forbidden property": all 2 test verdicts of this group hold together. -/
theorem g04_forbiddenProperty :
    (valid g04_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩)]) = false) ∧
    (valid g04_schema (.obj [("bar", .num ⟨1, 0⟩), ("baz", .num ⟨2, 0⟩)]) = true) :=
  ⟨g04_t01_propertyPresent, g04_t02_propertyAbsent⟩

-- § forbid everything with empty schema

/-- Schema of group 5: "forbid everything with empty schema" (`$ref` targets inlined). -/
def g05_schema : Schema :=
  .obj [.notK (.obj [])]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "number is invalid": the instance is invalid. -/
theorem g05_t01_numberIsInvalid :
    valid g05_schema (.num ⟨1, 0⟩) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "string is invalid": the instance is invalid. -/
theorem g05_t02_stringIsInvalid :
    valid g05_schema (.str "foo") = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "boolean true is invalid": the instance is invalid. -/
theorem g05_t03_booleanTrueIsInvalid :
    valid g05_schema (.bool true) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "boolean false is invalid": the instance is invalid. -/
theorem g05_t04_booleanFalseIsInvalid :
    valid g05_schema (.bool false) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "null is invalid": the instance is invalid. -/
theorem g05_t05_nullIsInvalid :
    valid g05_schema (.null) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "object is invalid": the instance is invalid. -/
theorem g05_t06_objectIsInvalid :
    valid g05_schema (.obj [("foo", .str "bar")]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "empty object is invalid": the instance is invalid. -/
theorem g05_t07_emptyObjectIsInvalid :
    valid g05_schema (.obj []) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "array is invalid": the instance is invalid. -/
theorem g05_t08_arrayIsInvalid :
    valid g05_schema (.arr [.str "foo"]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with empty schema" · "empty array is invalid": the instance is invalid. -/
theorem g05_t09_emptyArrayIsInvalid :
    valid g05_schema (.arr []) = false := by decide

/-- Group sentence "forbid everything with empty schema": all 9 test verdicts of this group hold together. -/
theorem g05_forbidEverythingWithEmptySchema :
    (valid g05_schema (.num ⟨1, 0⟩) = false) ∧
    (valid g05_schema (.str "foo") = false) ∧
    (valid g05_schema (.bool true) = false) ∧
    (valid g05_schema (.bool false) = false) ∧
    (valid g05_schema (.null) = false) ∧
    (valid g05_schema (.obj [("foo", .str "bar")]) = false) ∧
    (valid g05_schema (.obj []) = false) ∧
    (valid g05_schema (.arr [.str "foo"]) = false) ∧
    (valid g05_schema (.arr []) = false) :=
  ⟨g05_t01_numberIsInvalid, g05_t02_stringIsInvalid, g05_t03_booleanTrueIsInvalid, g05_t04_booleanFalseIsInvalid, g05_t05_nullIsInvalid, g05_t06_objectIsInvalid, g05_t07_emptyObjectIsInvalid, g05_t08_arrayIsInvalid, g05_t09_emptyArrayIsInvalid⟩

-- § forbid everything with boolean schema true

/-- Schema of group 6: "forbid everything with boolean schema true" (`$ref` targets inlined). -/
def g06_schema : Schema :=
  .obj [.notK (.bool true)]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "number is invalid": the instance is invalid. -/
theorem g06_t01_numberIsInvalid :
    valid g06_schema (.num ⟨1, 0⟩) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "string is invalid": the instance is invalid. -/
theorem g06_t02_stringIsInvalid :
    valid g06_schema (.str "foo") = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "boolean true is invalid": the instance is invalid. -/
theorem g06_t03_booleanTrueIsInvalid :
    valid g06_schema (.bool true) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "boolean false is invalid": the instance is invalid. -/
theorem g06_t04_booleanFalseIsInvalid :
    valid g06_schema (.bool false) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "null is invalid": the instance is invalid. -/
theorem g06_t05_nullIsInvalid :
    valid g06_schema (.null) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "object is invalid": the instance is invalid. -/
theorem g06_t06_objectIsInvalid :
    valid g06_schema (.obj [("foo", .str "bar")]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "empty object is invalid": the instance is invalid. -/
theorem g06_t07_emptyObjectIsInvalid :
    valid g06_schema (.obj []) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "array is invalid": the instance is invalid. -/
theorem g06_t08_arrayIsInvalid :
    valid g06_schema (.arr [.str "foo"]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "forbid everything with boolean schema true" · "empty array is invalid": the instance is invalid. -/
theorem g06_t09_emptyArrayIsInvalid :
    valid g06_schema (.arr []) = false := by decide

/-- Group sentence "forbid everything with boolean schema true": all 9 test verdicts of this group hold together. -/
theorem g06_forbidEverythingWithBooleanSchemaTrue :
    (valid g06_schema (.num ⟨1, 0⟩) = false) ∧
    (valid g06_schema (.str "foo") = false) ∧
    (valid g06_schema (.bool true) = false) ∧
    (valid g06_schema (.bool false) = false) ∧
    (valid g06_schema (.null) = false) ∧
    (valid g06_schema (.obj [("foo", .str "bar")]) = false) ∧
    (valid g06_schema (.obj []) = false) ∧
    (valid g06_schema (.arr [.str "foo"]) = false) ∧
    (valid g06_schema (.arr []) = false) :=
  ⟨g06_t01_numberIsInvalid, g06_t02_stringIsInvalid, g06_t03_booleanTrueIsInvalid, g06_t04_booleanFalseIsInvalid, g06_t05_nullIsInvalid, g06_t06_objectIsInvalid, g06_t07_emptyObjectIsInvalid, g06_t08_arrayIsInvalid, g06_t09_emptyArrayIsInvalid⟩

-- § allow everything with boolean schema false

/-- Schema of group 7: "allow everything with boolean schema false" (`$ref` targets inlined). -/
def g07_schema : Schema :=
  .obj [.notK (.bool false)]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "number is valid": the instance is valid. -/
theorem g07_t01_numberIsValid :
    valid g07_schema (.num ⟨1, 0⟩) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "string is valid": the instance is valid. -/
theorem g07_t02_stringIsValid :
    valid g07_schema (.str "foo") = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "boolean true is valid": the instance is valid. -/
theorem g07_t03_booleanTrueIsValid :
    valid g07_schema (.bool true) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "boolean false is valid": the instance is valid. -/
theorem g07_t04_booleanFalseIsValid :
    valid g07_schema (.bool false) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "null is valid": the instance is valid. -/
theorem g07_t05_nullIsValid :
    valid g07_schema (.null) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "object is valid": the instance is valid. -/
theorem g07_t06_objectIsValid :
    valid g07_schema (.obj [("foo", .str "bar")]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "empty object is valid": the instance is valid. -/
theorem g07_t07_emptyObjectIsValid :
    valid g07_schema (.obj []) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "array is valid": the instance is valid. -/
theorem g07_t08_arrayIsValid :
    valid g07_schema (.arr [.str "foo"]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "allow everything with boolean schema false" · "empty array is valid": the instance is valid. -/
theorem g07_t09_emptyArrayIsValid :
    valid g07_schema (.arr []) = true := by decide

/-- Group sentence "allow everything with boolean schema false": all 9 test verdicts of this group hold together. -/
theorem g07_allowEverythingWithBooleanSchemaFalse :
    (valid g07_schema (.num ⟨1, 0⟩) = true) ∧
    (valid g07_schema (.str "foo") = true) ∧
    (valid g07_schema (.bool true) = true) ∧
    (valid g07_schema (.bool false) = true) ∧
    (valid g07_schema (.null) = true) ∧
    (valid g07_schema (.obj [("foo", .str "bar")]) = true) ∧
    (valid g07_schema (.obj []) = true) ∧
    (valid g07_schema (.arr [.str "foo"]) = true) ∧
    (valid g07_schema (.arr []) = true) :=
  ⟨g07_t01_numberIsValid, g07_t02_stringIsValid, g07_t03_booleanTrueIsValid, g07_t04_booleanFalseIsValid, g07_t05_nullIsValid, g07_t06_objectIsValid, g07_t07_emptyObjectIsValid, g07_t08_arrayIsValid, g07_t09_emptyArrayIsValid⟩

-- § double negation

/-- Schema of group 8: "double negation" (`$ref` targets inlined). -/
def g08_schema : Schema :=
  .obj [.notK (.obj [.notK (.obj [])])]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "double negation" · "any value is valid": the instance is valid. -/
theorem g08_t01_anyValueIsValid :
    valid g08_schema (.str "foo") = true := by decide

/-- Group sentence "double negation": all 1 test verdicts of this group hold together. -/
theorem g08_doubleNegation :
    valid g08_schema (.str "foo") = true :=
  g08_t01_anyValueIsValid

-- § collect annotations inside a 'not', even if collection is disabled

/-- Schema of group 9: "collect annotations inside a 'not', even if collection is disabled" (`$ref` targets inlined). -/
def g09_schema : Schema :=
  .obj [.notK (.obj [.anyOf [.bool true, .obj [.properties [("foo", .bool true)]]], .unevaluatedProperties (.bool false)])]

/-- internal/jsonschema/testdata/draft2020-12/not.json · "collect annotations inside a 'not', even if collection is disabled" · "unevaluated property": the instance is valid. -/
theorem g09_t01_unevaluatedProperty :
    valid g09_schema (.obj [("bar", .num ⟨1, 0⟩)]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/not.json · "collect annotations inside a 'not', even if collection is disabled" · "annotations are still collected inside a 'not'": the instance is invalid. -/
theorem g09_t02_annotationsAreStillCollectedInsideANot :
    valid g09_schema (.obj [("foo", .num ⟨1, 0⟩)]) = false := by decide

/-- Group sentence "collect annotations inside a 'not', even if collection is disabled": all 2 test verdicts of this group hold together. -/
theorem g09_collectAnnotationsInsideANotEvenIfCollectionIsDisabled :
    (valid g09_schema (.obj [("bar", .num ⟨1, 0⟩)]) = true) ∧
    (valid g09_schema (.obj [("foo", .num ⟨1, 0⟩)]) = false) :=
  ⟨g09_t01_unevaluatedProperty, g09_t02_annotationsAreStillCollectedInsideANot⟩

end EinsteinOS.JsonSchema.NotNegation
