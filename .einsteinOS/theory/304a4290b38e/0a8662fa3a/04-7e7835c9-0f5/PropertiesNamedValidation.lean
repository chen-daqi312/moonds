/-!
# MODULE: properties_named_validation
SOURCES: internal/jsonschema/testdata/draft2020-12/properties.json
The `properties` keyword and its interaction with `patternProperties`/`additionalProperties`, checked against every case of the official suite file.

## Source semantics
- Each present member named in `properties` must validate against its subschema; absent and other members are not constrained by it.
- `patternProperties` applies in addition to `properties` for matching names.
- `additionalProperties` applies only to members matched by neither `properties` nor `patternProperties`.
- Property names are exact strings, including escaped characters and JavaScript-special names (`__proto__`, `toString`, `constructor`).

## Form template identifiers
- JSON instance value → `Json` (null | bool | num | str | arr | obj); JSON number → `Num` (exact decimal m·10^e)
- schema document → `Schema` (`bool` boolean schema | `obj` ordered keyword list); keyword → `Kw`
- validator entry point (Go `Schema.Validate` / C++ `jsonschema::validate`) → `valid : Schema → Json → Bool`
- per-keyword check → `evalKw`; annotation set (evaluated property names) → `Option (List String)` result of `evalS`
- test group (`description`,`schema`,`tests`) → `gNN_schema` + group theorem `gNN_<description>`
- test case (`description`,`data`,`valid`) → theorem `gNN_tMM_<description>` : `valid gNN_schema data = valid`
- `properties` → `Kw.properties`, `additionalProperties` → `Kw.additionalProperties` using `sibPropNames`/`sibPatterns`
-/
namespace EinsteinOS.JsonSchema.PropertiesNamedValidation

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

-- § object properties validation

/-- Schema of group 1: "object properties validation" (`$ref` targets inlined). -/
def g01_schema : Schema :=
  .obj [.properties [("foo", .obj [.type ["integer"]]), ("bar", .obj [.type ["string"]])]]

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "object properties validation" · "both properties present and valid is valid": the instance is valid. -/
theorem g01_t01_bothPropertiesPresentAndValidIsValid :
    valid g01_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .str "baz")]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "object properties validation" · "one property invalid is invalid": the instance is invalid. -/
theorem g01_t02_onePropertyInvalidIsInvalid :
    valid g01_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .obj [])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "object properties validation" · "both properties invalid is invalid": the instance is invalid. -/
theorem g01_t03_bothPropertiesInvalidIsInvalid :
    valid g01_schema (.obj [("foo", .arr []), ("bar", .obj [])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "object properties validation" · "doesn't invalidate other properties": the instance is valid. -/
theorem g01_t04_doesnTInvalidateOtherProperties :
    valid g01_schema (.obj [("quux", .arr [])]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "object properties validation" · "ignores arrays": the instance is valid. -/
theorem g01_t05_ignoresArrays :
    valid g01_schema (.arr []) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "object properties validation" · "ignores other non-objects": the instance is valid. -/
theorem g01_t06_ignoresOtherNonObjects :
    valid g01_schema (.num ⟨12, 0⟩) = true := by decide

/-- Group sentence "object properties validation": all 6 test verdicts of this group hold together. -/
theorem g01_objectPropertiesValidation :
    (valid g01_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .str "baz")]) = true) ∧
    (valid g01_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .obj [])]) = false) ∧
    (valid g01_schema (.obj [("foo", .arr []), ("bar", .obj [])]) = false) ∧
    (valid g01_schema (.obj [("quux", .arr [])]) = true) ∧
    (valid g01_schema (.arr []) = true) ∧
    (valid g01_schema (.num ⟨12, 0⟩) = true) :=
  ⟨g01_t01_bothPropertiesPresentAndValidIsValid, g01_t02_onePropertyInvalidIsInvalid, g01_t03_bothPropertiesInvalidIsInvalid, g01_t04_doesnTInvalidateOtherProperties, g01_t05_ignoresArrays, g01_t06_ignoresOtherNonObjects⟩

-- § properties, patternProperties, additionalProperties interaction

/-- Schema of group 2: "properties, patternProperties, additionalProperties interaction" (`$ref` targets inlined). -/
def g02_schema : Schema :=
  .obj [.properties [("foo", .obj [.type ["array"], .maxItems ⟨3, 0⟩]), ("bar", .obj [.type ["array"]])], .patternProperties [((⟨(.seq (.chr 'f') (.seq .any (.chr 'o'))), false, false⟩ : Pattern), .obj [.minItems ⟨2, 0⟩])], .additionalProperties (.obj [.type ["integer"]])]

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "property validates property": the instance is valid. -/
theorem g02_t01_propertyValidatesProperty :
    valid g02_schema (.obj [("foo", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩])]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "property invalidates property": the instance is invalid. -/
theorem g02_t02_propertyInvalidatesProperty :
    valid g02_schema (.obj [("foo", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩, .num ⟨4, 0⟩])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "patternProperty invalidates property": the instance is invalid. -/
theorem g02_t03_patternpropertyInvalidatesProperty :
    valid g02_schema (.obj [("foo", .arr [])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "patternProperty validates nonproperty": the instance is valid. -/
theorem g02_t04_patternpropertyValidatesNonproperty :
    valid g02_schema (.obj [("fxo", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩])]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "patternProperty invalidates nonproperty": the instance is invalid. -/
theorem g02_t05_patternpropertyInvalidatesNonproperty :
    valid g02_schema (.obj [("fxo", .arr [])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "additionalProperty ignores property": the instance is valid. -/
theorem g02_t06_additionalpropertyIgnoresProperty :
    valid g02_schema (.obj [("bar", .arr [])]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "additionalProperty validates others": the instance is valid. -/
theorem g02_t07_additionalpropertyValidatesOthers :
    valid g02_schema (.obj [("quux", .num ⟨3, 0⟩)]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties, patternProperties, additionalProperties interaction" · "additionalProperty invalidates others": the instance is invalid. -/
theorem g02_t08_additionalpropertyInvalidatesOthers :
    valid g02_schema (.obj [("quux", .str "foo")]) = false := by decide

/-- Group sentence "properties, patternProperties, additionalProperties interaction": all 8 test verdicts of this group hold together. -/
theorem g02_propertiesPatternPropertiesAdditionalPropertiesInteraction :
    (valid g02_schema (.obj [("foo", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩])]) = true) ∧
    (valid g02_schema (.obj [("foo", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩, .num ⟨4, 0⟩])]) = false) ∧
    (valid g02_schema (.obj [("foo", .arr [])]) = false) ∧
    (valid g02_schema (.obj [("fxo", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩])]) = true) ∧
    (valid g02_schema (.obj [("fxo", .arr [])]) = false) ∧
    (valid g02_schema (.obj [("bar", .arr [])]) = true) ∧
    (valid g02_schema (.obj [("quux", .num ⟨3, 0⟩)]) = true) ∧
    (valid g02_schema (.obj [("quux", .str "foo")]) = false) :=
  ⟨g02_t01_propertyValidatesProperty, g02_t02_propertyInvalidatesProperty, g02_t03_patternpropertyInvalidatesProperty, g02_t04_patternpropertyValidatesNonproperty, g02_t05_patternpropertyInvalidatesNonproperty, g02_t06_additionalpropertyIgnoresProperty, g02_t07_additionalpropertyValidatesOthers, g02_t08_additionalpropertyInvalidatesOthers⟩

-- § properties with boolean schema

/-- Schema of group 3: "properties with boolean schema" (`$ref` targets inlined). -/
def g03_schema : Schema :=
  .obj [.properties [("foo", .bool true), ("bar", .bool false)]]

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with boolean schema" · "no property present is valid": the instance is valid. -/
theorem g03_t01_noPropertyPresentIsValid :
    valid g03_schema (.obj []) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with boolean schema" · "only 'true' property present is valid": the instance is valid. -/
theorem g03_t02_onlyTruePropertyPresentIsValid :
    valid g03_schema (.obj [("foo", .num ⟨1, 0⟩)]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with boolean schema" · "only 'false' property present is invalid": the instance is invalid. -/
theorem g03_t03_onlyFalsePropertyPresentIsInvalid :
    valid g03_schema (.obj [("bar", .num ⟨2, 0⟩)]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with boolean schema" · "both properties present is invalid": the instance is invalid. -/
theorem g03_t04_bothPropertiesPresentIsInvalid :
    valid g03_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩)]) = false := by decide

/-- Group sentence "properties with boolean schema": all 4 test verdicts of this group hold together. -/
theorem g03_propertiesWithBooleanSchema :
    (valid g03_schema (.obj []) = true) ∧
    (valid g03_schema (.obj [("foo", .num ⟨1, 0⟩)]) = true) ∧
    (valid g03_schema (.obj [("bar", .num ⟨2, 0⟩)]) = false) ∧
    (valid g03_schema (.obj [("foo", .num ⟨1, 0⟩), ("bar", .num ⟨2, 0⟩)]) = false) :=
  ⟨g03_t01_noPropertyPresentIsValid, g03_t02_onlyTruePropertyPresentIsValid, g03_t03_onlyFalsePropertyPresentIsInvalid, g03_t04_bothPropertiesPresentIsInvalid⟩

-- § properties with escaped characters

/-- Schema of group 4: "properties with escaped characters" (`$ref` targets inlined). -/
def g04_schema : Schema :=
  .obj [.properties [("foo\nbar", .obj [.type ["number"]]), ("foo\"bar", .obj [.type ["number"]]), ("foo\\bar", .obj [.type ["number"]]), ("foo\rbar", .obj [.type ["number"]]), ("foo\tbar", .obj [.type ["number"]]), ("foo\x0cbar", .obj [.type ["number"]])]]

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with escaped characters" · "object with all numbers is valid": the instance is valid. -/
theorem g04_t01_objectWithAllNumbersIsValid :
    valid g04_schema (.obj [("foo\nbar", .num ⟨1, 0⟩), ("foo\"bar", .num ⟨1, 0⟩), ("foo\\bar", .num ⟨1, 0⟩), ("foo\rbar", .num ⟨1, 0⟩), ("foo\tbar", .num ⟨1, 0⟩), ("foo\x0cbar", .num ⟨1, 0⟩)]) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with escaped characters" · "object with strings is invalid": the instance is invalid. -/
theorem g04_t02_objectWithStringsIsInvalid :
    valid g04_schema (.obj [("foo\nbar", .str "1"), ("foo\"bar", .str "1"), ("foo\\bar", .str "1"), ("foo\rbar", .str "1"), ("foo\tbar", .str "1"), ("foo\x0cbar", .str "1")]) = false := by decide

/-- Group sentence "properties with escaped characters": all 2 test verdicts of this group hold together. -/
theorem g04_propertiesWithEscapedCharacters :
    (valid g04_schema (.obj [("foo\nbar", .num ⟨1, 0⟩), ("foo\"bar", .num ⟨1, 0⟩), ("foo\\bar", .num ⟨1, 0⟩), ("foo\rbar", .num ⟨1, 0⟩), ("foo\tbar", .num ⟨1, 0⟩), ("foo\x0cbar", .num ⟨1, 0⟩)]) = true) ∧
    (valid g04_schema (.obj [("foo\nbar", .str "1"), ("foo\"bar", .str "1"), ("foo\\bar", .str "1"), ("foo\rbar", .str "1"), ("foo\tbar", .str "1"), ("foo\x0cbar", .str "1")]) = false) :=
  ⟨g04_t01_objectWithAllNumbersIsValid, g04_t02_objectWithStringsIsInvalid⟩

-- § properties with null valued instance properties

/-- Schema of group 5: "properties with null valued instance properties" (`$ref` targets inlined). -/
def g05_schema : Schema :=
  .obj [.properties [("foo", .obj [.type ["null"]])]]

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties with null valued instance properties" · "allows null values": the instance is valid. -/
theorem g05_t01_allowsNullValues :
    valid g05_schema (.obj [("foo", .null)]) = true := by decide

/-- Group sentence "properties with null valued instance properties": all 1 test verdicts of this group hold together. -/
theorem g05_propertiesWithNullValuedInstanceProperties :
    valid g05_schema (.obj [("foo", .null)]) = true :=
  g05_t01_allowsNullValues

-- § properties whose names are Javascript object property names

-- comment: Ensure JS implementations don't universally consider e.g. __proto__ to always be present in an object.
/-- Schema of group 6: "properties whose names are Javascript object property names" (`$ref` targets inlined). -/
def g06_schema : Schema :=
  .obj [.properties [("__proto__", .obj [.type ["number"]]), ("toString", .obj [.properties [("length", .obj [.type ["string"]])]]), ("constructor", .obj [.type ["number"]])]]

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "ignores arrays": the instance is valid. -/
theorem g06_t01_ignoresArrays :
    valid g06_schema (.arr []) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "ignores other non-objects": the instance is valid. -/
theorem g06_t02_ignoresOtherNonObjects :
    valid g06_schema (.num ⟨12, 0⟩) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "none of the properties mentioned": the instance is valid. -/
theorem g06_t03_noneOfThePropertiesMentioned :
    valid g06_schema (.obj []) = true := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "__proto__ not valid": the instance is invalid. -/
theorem g06_t04_protoNotValid :
    valid g06_schema (.obj [("__proto__", .str "foo")]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "toString not valid": the instance is invalid. -/
theorem g06_t05_tostringNotValid :
    valid g06_schema (.obj [("toString", .obj [("length", .num ⟨37, 0⟩)])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "constructor not valid": the instance is invalid. -/
theorem g06_t06_constructorNotValid :
    valid g06_schema (.obj [("constructor", .obj [("length", .num ⟨37, 0⟩)])]) = false := by decide

/-- internal/jsonschema/testdata/draft2020-12/properties.json · "properties whose names are Javascript object property names" · "all present and valid": the instance is valid. -/
theorem g06_t07_allPresentAndValid :
    valid g06_schema (.obj [("__proto__", .num ⟨12, 0⟩), ("toString", .obj [("length", .str "foo")]), ("constructor", .num ⟨37, 0⟩)]) = true := by decide

/-- Group sentence "properties whose names are Javascript object property names": all 7 test verdicts of this group hold together. -/
theorem g06_propertiesWhoseNamesAreJavascriptObjectPropertyNames :
    (valid g06_schema (.arr []) = true) ∧
    (valid g06_schema (.num ⟨12, 0⟩) = true) ∧
    (valid g06_schema (.obj []) = true) ∧
    (valid g06_schema (.obj [("__proto__", .str "foo")]) = false) ∧
    (valid g06_schema (.obj [("toString", .obj [("length", .num ⟨37, 0⟩)])]) = false) ∧
    (valid g06_schema (.obj [("constructor", .obj [("length", .num ⟨37, 0⟩)])]) = false) ∧
    (valid g06_schema (.obj [("__proto__", .num ⟨12, 0⟩), ("toString", .obj [("length", .str "foo")]), ("constructor", .num ⟨37, 0⟩)]) = true) :=
  ⟨g06_t01_ignoresArrays, g06_t02_ignoresOtherNonObjects, g06_t03_noneOfThePropertiesMentioned, g06_t04_protoNotValid, g06_t05_tostringNotValid, g06_t06_constructorNotValid, g06_t07_allPresentAndValid⟩

end EinsteinOS.JsonSchema.PropertiesNamedValidation
