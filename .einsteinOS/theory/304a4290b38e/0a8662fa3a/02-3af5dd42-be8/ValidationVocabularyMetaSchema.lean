/-!
# MODULE: validation_vocabulary_meta_schema
SOURCES: internal/jsonschema/meta-schemas/draft2020-12/meta/validation.json
Models the JSON Schema draft 2020-12 "Validation vocabulary meta-schema": the set of
schema documents whose validation keywords (type, const, enum, numeric bounds, length /
item / property counts, pattern, uniqueItems, contains bounds, required,
dependentRequired) are well formed. Each keyword constraint is a decidable Boolean check.

## Source semantics
* The meta-schema is identified by `$schema` = the 2020-12 schema URI, `$id` =
  `.../meta/validation`, `$dynamicAnchor` = `meta`, and is titled
  "Validation vocabulary meta-schema".
* A schema is an object or a boolean; any other JSON value is rejected.
* `type` is either one of the seven simple type names, or a non-empty array of
  simple type names without duplicates.
* `const` accepts every value; `enum` must be an array whose items are unconstrained.
* `multipleOf` is a number strictly greater than 0; `maximum`, `exclusiveMaximum`,
  `minimum`, `exclusiveMinimum` are arbitrary numbers.
* `maxLength`, `maxItems`, `maxContains`, `maxProperties` are non-negative integers;
  `minLength`, `minItems`, `minProperties` are non-negative integers with default 0;
  `minContains` is a non-negative integer with default 1.
* `pattern` is a string (its `format: regex` is an annotation only, not asserted).
* `uniqueItems` is a boolean with default false.
* `required` is a string array: an array of strings without duplicates, default `[]`.
* `dependentRequired` is an object whose every value is a string array.
* Keywords not listed under `properties` are unconstrained by this vocabulary.

## Form template identifiers
* `J`                         ↔ JSON value (C++: `moonds::json::Value`)
* `simpleTypes`               ↔ `$defs/simpleTypes`
* `nonNegativeInteger`        ↔ `$defs/nonNegativeInteger`
* `nonNegativeIntegerDefault0`↔ `$defs/nonNegativeIntegerDefault0`
* `stringArray`               ↔ `$defs/stringArray`
* `keywordValid k v`          ↔ `properties[k]` applied to `v`
* `schemaValid`               ↔ the whole meta-schema (`validate_validation_vocab`)
* `defaultOf`                 ↔ `default` annotations
-/

namespace EinsteinOS.ValidationVocabularyMetaSchema

/-- JSON values. `frac n d` is a non-integral number `n / d` (with `d > 1`). -/
inductive J where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | frac (num : Int) (den : Nat)
  | str (s : String)
  | arr (xs : List J)
  | obj (kvs : List (String × J))

-- § identity

def schemaURI : String := "https://json-schema.org/draft/2020-12/schema"
def idURI : String := "https://json-schema.org/draft/2020-12/meta/validation"
def dynamicAnchor : String := "meta"
def title : String := "Validation vocabulary meta-schema"

/-- `$schema` is the draft 2020-12 meta-schema URI. -/
theorem schema_uri_is_2020_12 :
    schemaURI = "https://json-schema.org/draft/2020-12/schema" := rfl

/-- `$id` places this document under `meta/validation` of the same draft. -/
theorem id_is_meta_validation :
    idURI = "https://json-schema.org/draft/2020-12/meta/validation" := rfl

/-- `$dynamicAnchor` is `meta`, so it joins the dynamic scope of the 2020-12 meta-schema. -/
theorem dynamic_anchor_is_meta : dynamicAnchor = "meta" := rfl

/-- The title is "Validation vocabulary meta-schema". -/
theorem title_value : title = "Validation vocabulary meta-schema" := rfl

-- § helpers

/-- No duplicates in a list of strings. -/
def uniq : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && uniq xs

def asStr : J → Option String
  | .str s => some s
  | _ => none

/-- All items are strings (returns them), otherwise `none`. -/
def strs : List J → Option (List String)
  | [] => some []
  | x :: xs =>
    match asStr x, strs xs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

def isNumber : J → Bool
  | .int _ => true
  | .frac _ _ => true
  | _ => false

def isPositive : J → Bool
  | .int i => decide (0 < i)
  | .frac n _ => decide (0 < n)
  | _ => false

def isBool : J → Bool
  | .bool _ => true
  | _ => false

def isStr : J → Bool
  | .str _ => true
  | _ => false

/-- Every JSON value is exactly one of the 7 constructors of `J`
(null, bool, int, frac, str, arr, obj) — the form template `J ↔ JSON value`. -/
theorem J_classification (v : J) :
    v = .null ∨ (∃ b, v = .bool b) ∨ (∃ i, v = .int i) ∨ (∃ n d, v = .frac n d) ∨
    (∃ s, v = .str s) ∨ (∃ xs, v = .arr xs) ∨ (∃ kvs, v = .obj kvs) := by
  cases v with
  | null => exact Or.inl rfl
  | bool b => exact Or.inr (.inl ⟨b, rfl⟩)
  | int i => exact Or.inr (.inr (.inl ⟨i, rfl⟩))
  | frac n d => exact Or.inr (.inr (.inr (.inl ⟨n, d, rfl⟩)))
  | str s => exact Or.inr (.inr (.inr (.inr (.inl ⟨s, rfl⟩))))
  | arr xs => exact Or.inr (.inr (.inr (.inr (.inr (.inl ⟨xs, rfl⟩)))))
  | obj kvs => exact Or.inr (.inr (.inr (.inr (.inr (.inr ⟨kvs, rfl⟩)))))

/-- `isBool` accepts booleans: a boolean value is a valid `uniqueItems` value. -/
theorem isBool_bool (b : Bool) : isBool (.bool b) = true := rfl

/-- Full characterisation of `isBool`: true iff the value is a boolean. -/
theorem isBool_iff (v : J) : isBool v = true ↔ ∃ b, v = .bool b := by
  cases v with
  | bool b => simp [isBool]
  | _ => simp [isBool]

/-- `isStr` accepts strings: a string value is a valid `pattern` value. -/
theorem isStr_str (s : String) : isStr (.str s) = true := rfl

/-- Full characterisation of `isStr`: true iff the value is a string. -/
theorem isStr_iff (v : J) : isStr v = true ↔ ∃ s, v = .str s := by
  cases v with
  | str s => simp [isStr]
  | _ => simp [isStr]

/-- The empty list has no duplicates: `uniq [] = true`. -/
theorem uniq_nil : uniq [] = true := rfl

/-- `strs` on the empty list returns `some []`. -/
theorem strs_nil : strs [] = some [] := rfl

/-- `uniq` on a non-empty list: if the head already appears in the tail, the list has
a duplicate and `uniq` returns false. -/
theorem uniq_cons_mem (x : String) (xs : List String) (h : x ∈ xs) :
    uniq (x :: xs) = false := by
  simp only [uniq, Bool.and_eq_false_iff]; left; simp [h]

/-- `uniq` on a non-empty list: if the head does not appear in the tail and the tail is
unique, the whole list is unique. -/
theorem uniq_cons_not_mem (x : String) (xs : List String)
    (hx : x ∉ xs) (ht : uniq xs = true) : uniq (x :: xs) = true := by
  simp only [uniq, Bool.and_eq_true]; exact ⟨by simp [hx], ht⟩

/-- `strs` on a string cons: when the tail converts successfully, the whole list does too. -/
theorem strs_cons_str (s : String) (xs : List J) (ss : List String)
    (h : strs xs = some ss) : strs (.str s :: xs) = some (s :: ss) := by
  simp [strs, asStr, h]

/-- `strs` on a non-string cons always fails. -/
theorem strs_cons_non_str (xs : List J) (j : J) (hj : asStr j = none) :
    strs (j :: xs) = none := by simp [strs, hj]

/-- `strs` succeeds only when every item is a string. -/
theorem strs_some_all_str :
    ∀ (xs : List J) (ss : List String), strs xs = some ss → ∀ x ∈ xs, ∃ s, x = .str s
  | [], _, _, x, hx => by simp at hx
  | y :: ys, ss, h, x, hx => by
    cases y with
    | str s =>
      cases hr : strs ys with
      | none => simp [strs, asStr, hr] at h
      | some ts =>
        cases hx with
        | head => exact ⟨s, rfl⟩
        | tail _ hx' => exact strs_some_all_str ys ts hr x hx'
    | _ => simp [strs, asStr] at h

-- § $defs

/-- The seven simple types. -/
def simpleTypes : List String :=
  ["array", "boolean", "integer", "null", "number", "object", "string"]

/-- `$defs/simpleTypes`: an enum of exactly seven names. -/
theorem simpleTypes_count : simpleTypes.length = 7 := rfl

/-- The simple type names are pairwise distinct. -/
theorem simpleTypes_unique : uniq simpleTypes = true := by decide

/-- The seven names exactly match those in the `$defs/simpleTypes` enum. -/
theorem simpleTypes_exactly :
    simpleTypes = ["array", "boolean", "integer", "null", "number", "object", "string"] := rfl

/-- The meta-schema's own `type` keyword value: `["object", "boolean"]`. -/
def metaSchemaOwnType : J := .arr [.str "object", .str "boolean"]

/-- `$defs/nonNegativeInteger`: an integer with minimum 0. -/
def nonNegativeInteger : J → Bool
  | .int i => decide (0 ≤ i)
  | _ => false

/-- `$defs/nonNegativeIntegerDefault0`: same constraint (a `$ref`), plus default 0. -/
def nonNegativeIntegerDefault0 : J → Bool := nonNegativeInteger

/-- `nonNegativeIntegerDefault0` accepts exactly what `nonNegativeInteger` accepts. -/
theorem default0_same_constraint (v : J) :
    nonNegativeIntegerDefault0 v = nonNegativeInteger v := rfl

/-- `nonNegativeInteger` accepts an integer iff it is `≥ 0`. -/
theorem nonNegativeInteger_int (i : Int) :
    nonNegativeInteger (.int i) = true ↔ 0 ≤ i := by
  simp [nonNegativeInteger]

/-- `nonNegativeInteger` requires type integer: non-integral numbers are rejected. -/
theorem nonNegativeInteger_rejects_frac (n : Int) (d : Nat) :
    nonNegativeInteger (.frac n d) = false := rfl

/-- `nonNegativeInteger` rejects every non-number. -/
theorem nonNegativeInteger_rejects_str (s : String) :
    nonNegativeInteger (.str s) = false := rfl

/-- `nonNegativeInteger` rejects `null` (`type: integer` excludes null). -/
theorem nonNegativeInteger_rejects_null : nonNegativeInteger .null = false := rfl

/-- `nonNegativeInteger` rejects booleans (`type: integer` excludes booleans). -/
theorem nonNegativeInteger_rejects_bool (b : Bool) :
    nonNegativeInteger (.bool b) = false := rfl

/-- `nonNegativeInteger` rejects arrays (`type: integer` excludes arrays). -/
theorem nonNegativeInteger_rejects_arr (xs : List J) :
    nonNegativeInteger (.arr xs) = false := rfl

/-- `nonNegativeInteger` rejects objects (`type: integer` excludes objects). -/
theorem nonNegativeInteger_rejects_obj (kvs : List (String × J)) :
    nonNegativeInteger (.obj kvs) = false := rfl

/-- Full characterisation of `nonNegativeInteger`: true iff integer with value ≥ 0. -/
theorem nonNegativeInteger_iff (v : J) :
    nonNegativeInteger v = true ↔ ∃ i, v = .int i ∧ 0 ≤ i := by
  cases v with
  | int i => simp [nonNegativeInteger]
  | _ => simp [nonNegativeInteger]

/-- `nonNegativeInteger` explicitly rejects negative integers (`minimum: 0` is a lower bound). -/
theorem nonNegativeInteger_rejects_negative (i : Int) (h : i < 0) :
    nonNegativeInteger (.int i) = false := by
  simp [nonNegativeInteger, Int.not_le.mpr h]

/-- `nonNegativeInteger` accepts zero (the boundary value). -/
theorem nonNegativeInteger_zero_ok : nonNegativeInteger (.int 0) = true := rfl

/-- `isNumber` accepts integers (they are numbers). -/
theorem isNumber_int (i : Int) : isNumber (.int i) = true := rfl

/-- `isNumber` accepts fractions (they are numbers). -/
theorem isNumber_frac (n : Int) (d : Nat) : isNumber (.frac n d) = true := rfl

/-- Full characterisation of `isNumber`: true iff int or frac. -/
theorem isNumber_iff (v : J) : isNumber v = true ↔ (∃ i, v = .int i) ∨ (∃ n d, v = .frac n d) := by
  cases v with
  | int i => simp [isNumber]
  | frac n d => simp [isNumber]
  | _ => simp [isNumber]

/-- `$defs/stringArray`: an array of strings with `uniqueItems: true`. -/
def stringArray : J → Bool
  | .arr xs =>
    match strs xs with
    | some ss => uniq ss
    | none => false
  | _ => false

/-- `$defs/stringArray` enforces `uniqueItems: true`: when `strs xs = some ss`, the
result of `stringArray (.arr xs)` IS `uniq ss`. -/
theorem stringArray_arr_eq_uniq (xs : List J) (ss : List String)
    (h : strs xs = some ss) : stringArray (.arr xs) = uniq ss := by
  simp [stringArray, h]

/-- `$defs/stringArray` accepts an array iff items are strings AND no duplicates. -/
theorem stringArray_arr_iff (xs : List J) :
    stringArray (.arr xs) = true ↔
    ∃ ss, strs xs = some ss ∧ uniq ss = true := by
  simp only [stringArray]
  cases h : strs xs with
  | none => simp
  | some ss => exact ⟨fun hv => ⟨ss, rfl, hv⟩, fun ⟨ss', hss', hv⟩ => by
      injection hss'; subst_vars; exact hv⟩

/-- `$defs/stringArray`'s `"items": {"type": "string"}` constraint — contrapositive:
if any item is not a string, the array is rejected. -/
theorem stringArray_rejects_non_string_item (xs : List J) (i : J)
    (hi : i ∈ xs) (hns : ∀ s, i ≠ .str s) :
    stringArray (.arr xs) = false := by
  cases h : stringArray (.arr xs) with
  | false => rfl
  | true =>
    simp only [stringArray] at h
    cases hst : strs xs with
    | none => simp [hst] at h
    | some ss =>
      have hval : uniq ss = true := by simpa [hst] using h
      obtain ⟨s, hs⟩ := strs_some_all_str xs ss hst i hi
      exact absurd hs (hns s)

/-- A valid string array contains only strings. -/
theorem stringArray_items_are_strings (xs : List J) (h : stringArray (.arr xs) = true) :
    ∀ x ∈ xs, ∃ s, x = .str s := by
  unfold stringArray at h
  cases hs : strs xs with
  | none => simp [hs] at h
  | some ss => exact strs_some_all_str xs ss hs

/-- A string array rejects duplicated strings. -/
theorem stringArray_rejects_duplicates (s : String) :
    stringArray (.arr [.str s, .str s]) = false := by
  simp [stringArray, strs, asStr, uniq]

/-- The empty array (the default `[]`) is a valid string array. -/
theorem stringArray_empty_ok : stringArray (.arr []) = true := rfl

/-- A string array must be an array. -/
theorem stringArray_requires_array (s : String) : stringArray (.str s) = false := rfl

-- § keyword validators

/-- `properties/type`. -/
def typeKw : J → Bool
  | .str s => simpleTypes.contains s
  | .arr xs =>
    match strs xs with
    | some ss => !ss.isEmpty && ss.all (fun s => simpleTypes.contains s) && uniq ss
    | none => false
  | _ => false

/-- `type` as a single name: accepted iff it is a simple type. -/
theorem type_string_iff (s : String) :
    typeKw (.str s) = true ↔ s ∈ simpleTypes := by
  simp [typeKw]

/-- Every simple type name is a valid `type`. -/
theorem type_each_simple_ok : ∀ s ∈ simpleTypes, typeKw (.str s) = true := by
  intro s hs; exact (type_string_iff s).2 hs

/-- A name outside the enum (e.g. "float") is not a valid `type`. -/
theorem type_rejects_unknown_name : typeKw (.str "float") = false := by decide

/-- `type` as an array must have at least one item (`minItems: 1`). -/
theorem type_array_nonempty (xs : List J) (h : typeKw (.arr xs) = true) : xs ≠ [] := by
  intro hx; subst hx; simp [typeKw, strs] at h

/-- `type` as an array must not repeat a name (`uniqueItems: true`). -/
theorem type_array_rejects_duplicates :
    typeKw (.arr [.str "null", .str "null"]) = false := by decide

/-- `type` as an array must only contain simple type names. -/
theorem type_array_rejects_unknown :
    typeKw (.arr [.str "string", .str "float"]) = false := by decide

/-- `type` as an array: items must be strings. -/
theorem type_array_items_are_strings (xs : List J) (h : typeKw (.arr xs) = true) :
    ∀ x ∈ xs, ∃ s, x = .str s := by
  unfold typeKw at h
  cases hs : strs xs with
  | none => simp [hs] at h
  | some ss => exact strs_some_all_str xs ss hs

/-- A non-empty, duplicate-free array of simple types is a valid `type`. -/
theorem type_array_example :
    typeKw (.arr [.str "string", .str "null"]) = true := by decide

/-- `type` is either a string or an array (`anyOf`); a number is rejected. -/
theorem type_rejects_number (i : Int) : typeKw (.int i) = false := rfl

/-- `type` as a fraction is also rejected (not a string, not an array). -/
theorem type_rejects_frac (n : Int) (d : Nat) : typeKw (.frac n d) = false := rfl

/-- `null` is not a valid `type` value. -/
theorem type_rejects_null : typeKw .null = false := rfl

/-- A boolean is not a valid `type` value. -/
theorem type_rejects_bool (b : Bool) : typeKw (.bool b) = false := rfl

/-- The meta-schema's own `type: ["object","boolean"]` is itself a valid `type` value. -/
theorem metaSchemaOwnType_valid : typeKw metaSchemaOwnType = true := by
  simp only [typeKw, metaSchemaOwnType, strs, asStr, simpleTypes]
  decide

/-- An object is not a valid `type` value (only strings and arrays are). -/
theorem type_rejects_obj (kvs : List (String × J)) : typeKw (.obj kvs) = false := rfl

/-- A string that is NOT one of the seven simple type names is rejected by `type`. -/
theorem type_rejects_non_simple_name (s : String) (h : s ∉ simpleTypes) :
    typeKw (.str s) = false := by
  cases hr : typeKw (.str s) with
  | false => rfl
  | true => exact absurd ((type_string_iff s).mp hr) h

/-- `type` only accepts strings and arrays; for every other constructor the result is false. -/
theorem type_only_string_or_array (v : J) (h : typeKw v = true) :
    (∃ s, v = .str s) ∨ (∃ xs, v = .arr xs) := by
  cases v with
  | str s => exact .inl ⟨s, rfl⟩
  | arr xs => exact .inr ⟨xs, rfl⟩
  | _ => simp [typeKw] at h

/-- `properties/enum`: an array; its items are unconstrained (`items: true`). -/
def enumKw : J → Bool
  | .arr _ => true
  | _ => false

/-- Keyword checks, one per entry of `properties`; unlisted keywords are unconstrained. -/
def keywordValid (k : String) (v : J) : Bool :=
  if k = "type" then typeKw v
  else if k = "const" then true
  else if k = "enum" then enumKw v
  else if k = "multipleOf" then isNumber v && isPositive v
  else if k = "maximum" ∨ k = "exclusiveMaximum" ∨ k = "minimum" ∨ k = "exclusiveMinimum"
    then isNumber v
  else if k = "maxLength" ∨ k = "maxItems" ∨ k = "maxContains" ∨ k = "maxProperties"
    then nonNegativeInteger v
  else if k = "minLength" ∨ k = "minItems" ∨ k = "minProperties"
    then nonNegativeIntegerDefault0 v
  else if k = "minContains" then nonNegativeInteger v
  else if k = "pattern" then isStr v
  else if k = "uniqueItems" then isBool v
  else if k = "required" then stringArray v
  else if k = "dependentRequired" then
    match v with
    | .obj kvs => kvs.all (fun p => stringArray p.2)
    | _ => false
  else true

/-- The keywords named under `properties`. -/
def knownKeywords : List String :=
  ["type", "const", "enum", "multipleOf", "maximum", "exclusiveMaximum", "minimum",
   "exclusiveMinimum", "maxLength", "minLength", "pattern", "maxItems", "minItems",
   "uniqueItems", "maxContains", "minContains", "maxProperties", "minProperties",
   "required", "dependentRequired"]

/-- The vocabulary lists exactly twenty keywords. -/
theorem knownKeywords_count : knownKeywords.length = 20 := rfl

/-- The twenty keyword names are pairwise distinct (`knownKeywords` has no duplicates). -/
theorem knownKeywords_nodup : knownKeywords.Nodup := by decide

/-- `type` is checked by `typeKw`. -/
theorem kw_type (v : J) : keywordValid "type" v = typeKw v := by
  simp [keywordValid]

/-- `const: true` — every value is a valid `const`. -/
theorem kw_const_any (v : J) : keywordValid "const" v = true := by
  simp [keywordValid]

/-- `enum` must be an array. -/
theorem kw_enum_array_only (v : J) : keywordValid "enum" v = true ↔ ∃ xs, v = .arr xs := by
  cases v <;> simp [keywordValid, enumKw]

/-- `enum` items are unconstrained (`items: true`): any array, even of mixed values. -/
theorem kw_enum_items_any (xs : List J) : keywordValid "enum" (.arr xs) = true := by
  simp [keywordValid, enumKw]

/-- `enum` rejects every non-array value (a string, number, object, etc. is not valid). -/
theorem kw_enum_rejects_non_array (v : J) (h : keywordValid "enum" v = true) :
    ∃ xs, v = .arr xs := by
  exact (kw_enum_array_only v).1 h

/-- `enum` with mixed-type items is valid: `items: true` means any JSON values are allowed. -/
theorem kw_enum_mixed_example :
    keywordValid "enum" (.arr [.str "a", .int 1, .null, .bool false]) = true := by
  simp [keywordValid, enumKw]

/-- `multipleOf` is a number with `exclusiveMinimum: 0`. -/
theorem kw_multipleOf (v : J) :
    keywordValid "multipleOf" v = (isNumber v && isPositive v) := by
  simp [keywordValid]

/-- `isPositive` on an integer: true iff strictly greater than 0 (`exclusiveMinimum: 0`). -/
theorem isPositive_int_iff (i : Int) : isPositive (.int i) = true ↔ 0 < i := by
  simp [isPositive]

/-- `isPositive` on a fraction: true iff the numerator is positive. -/
theorem isPositive_frac_iff (n : Int) (d : Nat) : isPositive (.frac n d) = true ↔ 0 < n := by
  simp [isPositive]

/-- `isPositive` rejects non-numbers: null, bool, string, array, object all give false. -/
theorem isPositive_non_number_false (v : J) (h : isNumber v = false) :
    isPositive v = false := by cases v <;> simp_all [isNumber, isPositive]

/-- `multipleOf` rejects arrays (not a number). -/
theorem kw_multipleOf_rejects_arr (xs : List J) :
    keywordValid "multipleOf" (.arr xs) = false := by simp [keywordValid, isNumber]

/-- `multipleOf` rejects objects (not a number). -/
theorem kw_multipleOf_rejects_obj (kvs : List (String × J)) :
    keywordValid "multipleOf" (.obj kvs) = false := by simp [keywordValid, isNumber]

/-- `multipleOf` rejects `null` (not a number). -/
theorem kw_multipleOf_rejects_null : keywordValid "multipleOf" .null = false := by
  simp [keywordValid, isNumber]

/-- `multipleOf` rejects booleans (not a number). -/
theorem kw_multipleOf_rejects_bool (b : Bool) :
    keywordValid "multipleOf" (.bool b) = false := by simp [keywordValid, isNumber]

/-- `multipleOf` rejects strings (not a number). -/
theorem kw_multipleOf_rejects_str (s : String) :
    keywordValid "multipleOf" (.str s) = false := by simp [keywordValid, isNumber]

/-- `multipleOf` rejects negative numbers (must be strictly positive). -/
theorem kw_multipleOf_rejects_negative (i : Int) (h : i < 0) :
    keywordValid "multipleOf" (.int i) = false := by
  simp [keywordValid, isNumber, isPositive, Int.not_lt.mpr (Int.le_of_lt h)]

/-- `multipleOf: 0` is rejected (the minimum is exclusive). -/
theorem kw_multipleOf_rejects_zero : keywordValid "multipleOf" (.int 0) = false := by
  simp [keywordValid, isNumber, isPositive]

/-- `multipleOf` may be non-integral, e.g. 1/2. -/
theorem kw_multipleOf_fraction : keywordValid "multipleOf" (.frac 1 2) = true := by
  simp [keywordValid, isNumber, isPositive]

/-- `multipleOf` accepts any positive integer. -/
theorem kw_multipleOf_positive_int (i : Int) (h : 0 < i) :
    keywordValid "multipleOf" (.int i) = true := by
  simp [keywordValid, isNumber, isPositive, h]

/-- `maximum` is any number (the full characterisation, matching `kw_minimum` etc.). -/
theorem kw_maximum (v : J) : keywordValid "maximum" v = isNumber v := by
  simp [keywordValid]

/-- `maximum` is any number, including a negative one. -/
theorem kw_maximum_any_number (i : Int) : keywordValid "maximum" (.int i) = true := by
  simp [keywordValid, isNumber]

/-- `maximum` also accepts fractional numbers. -/
theorem kw_maximum_any_frac (n : Int) (d : Nat) :
    keywordValid "maximum" (.frac n d) = true := by
  simp [keywordValid, isNumber]

/-- `maximum` rejects `null` (not a number). -/
theorem kw_maximum_rejects_null : keywordValid "maximum" .null = false := by
  simp [keywordValid, isNumber]

/-- `maximum` rejects booleans (not a number). -/
theorem kw_maximum_rejects_bool (b : Bool) : keywordValid "maximum" (.bool b) = false := by
  simp [keywordValid, isNumber]

/-- `maximum` rejects strings (not a number). -/
theorem kw_maximum_rejects_string (s : String) : keywordValid "maximum" (.str s) = false := by
  simp [keywordValid, isNumber]

/-- `maximum` rejects arrays (not a number). -/
theorem kw_maximum_rejects_arr (xs : List J) :
    keywordValid "maximum" (.arr xs) = false := by simp [keywordValid, isNumber]

/-- `maximum` rejects objects (not a number). -/
theorem kw_maximum_rejects_obj (kvs : List (String × J)) :
    keywordValid "maximum" (.obj kvs) = false := by simp [keywordValid, isNumber]

/-- `exclusiveMaximum` is any number (the full characterisation). -/
theorem kw_exclusiveMaximum (v : J) : keywordValid "exclusiveMaximum" v = isNumber v := by
  simp [keywordValid]

/-- `minimum` is any number. -/
theorem kw_minimum (v : J) : keywordValid "minimum" v = isNumber v := by
  simp [keywordValid]

/-- `exclusiveMinimum` is any number. -/
theorem kw_exclusiveMinimum (v : J) : keywordValid "exclusiveMinimum" v = isNumber v := by
  simp [keywordValid]

/-- `exclusiveMaximum` rejects arrays (not a number). -/
theorem kw_exclusiveMaximum_rejects_arr (xs : List J) :
    keywordValid "exclusiveMaximum" (.arr xs) = false := by simp [keywordValid, isNumber]

/-- `exclusiveMaximum` rejects objects (not a number). -/
theorem kw_exclusiveMaximum_rejects_obj (kvs : List (String × J)) :
    keywordValid "exclusiveMaximum" (.obj kvs) = false := by simp [keywordValid, isNumber]

/-- `exclusiveMaximum` accepts any integer. -/
theorem kw_exclusiveMaximum_int (i : Int) :
    keywordValid "exclusiveMaximum" (.int i) = true := by simp [keywordValid, isNumber]

/-- `exclusiveMaximum` accepts fractional numbers. -/
theorem kw_exclusiveMaximum_frac (n : Int) (d : Nat) :
    keywordValid "exclusiveMaximum" (.frac n d) = true := by simp [keywordValid, isNumber]

/-- `minimum` rejects arrays (not a number). -/
theorem kw_minimum_rejects_arr (xs : List J) :
    keywordValid "minimum" (.arr xs) = false := by simp [keywordValid, isNumber]

/-- `minimum` rejects objects (not a number). -/
theorem kw_minimum_rejects_obj (kvs : List (String × J)) :
    keywordValid "minimum" (.obj kvs) = false := by simp [keywordValid, isNumber]

/-- `minimum` accepts any integer. -/
theorem kw_minimum_int (i : Int) : keywordValid "minimum" (.int i) = true := by
  simp [keywordValid, isNumber]

/-- `minimum` accepts fractional numbers. -/
theorem kw_minimum_frac (n : Int) (d : Nat) :
    keywordValid "minimum" (.frac n d) = true := by simp [keywordValid, isNumber]

/-- `exclusiveMinimum` rejects arrays (not a number). -/
theorem kw_exclusiveMinimum_rejects_arr (xs : List J) :
    keywordValid "exclusiveMinimum" (.arr xs) = false := by simp [keywordValid, isNumber]

/-- `exclusiveMinimum` rejects objects (not a number). -/
theorem kw_exclusiveMinimum_rejects_obj (kvs : List (String × J)) :
    keywordValid "exclusiveMinimum" (.obj kvs) = false := by simp [keywordValid, isNumber]

/-- `exclusiveMinimum` accepts any integer. -/
theorem kw_exclusiveMinimum_int (i : Int) :
    keywordValid "exclusiveMinimum" (.int i) = true := by simp [keywordValid, isNumber]

/-- `exclusiveMinimum` accepts fractional numbers. -/
theorem kw_exclusiveMinimum_frac (n : Int) (d : Nat) :
    keywordValid "exclusiveMinimum" (.frac n d) = true := by simp [keywordValid, isNumber]

/-- `exclusiveMaximum` rejects `null`. -/
theorem kw_exclusiveMaximum_rejects_null : keywordValid "exclusiveMaximum" .null = false := by
  simp [keywordValid, isNumber]

/-- `exclusiveMaximum` rejects booleans. -/
theorem kw_exclusiveMaximum_rejects_bool (b : Bool) :
    keywordValid "exclusiveMaximum" (.bool b) = false := by simp [keywordValid, isNumber]

/-- `minimum` rejects `null`. -/
theorem kw_minimum_rejects_null : keywordValid "minimum" .null = false := by
  simp [keywordValid, isNumber]

/-- `minimum` rejects booleans. -/
theorem kw_minimum_rejects_bool (b : Bool) : keywordValid "minimum" (.bool b) = false := by
  simp [keywordValid, isNumber]

/-- `exclusiveMinimum` rejects `null`. -/
theorem kw_exclusiveMinimum_rejects_null : keywordValid "exclusiveMinimum" .null = false := by
  simp [keywordValid, isNumber]

/-- `exclusiveMinimum` rejects booleans. -/
theorem kw_exclusiveMinimum_rejects_bool (b : Bool) :
    keywordValid "exclusiveMinimum" (.bool b) = false := by simp [keywordValid, isNumber]

/-- `exclusiveMinimum` rejects strings. -/
theorem kw_exclusiveMinimum_rejects_string (s : String) :
    keywordValid "exclusiveMinimum" (.str s) = false := by simp [keywordValid, isNumber]

/-- Numeric bounds must be numbers: a string is rejected. -/
theorem kw_minimum_rejects_string (s : String) :
    keywordValid "minimum" (.str s) = false := by
  simp [keywordValid, isNumber]

/-- `maxLength` is a non-negative integer. -/
theorem kw_maxLength (v : J) : keywordValid "maxLength" v = nonNegativeInteger v := by
  simp [keywordValid]

/-- `minLength` is a non-negative integer (default 0). -/
theorem kw_minLength (v : J) : keywordValid "minLength" v = nonNegativeInteger v := by
  simp [keywordValid, nonNegativeIntegerDefault0]

/-- `minLength` uses `$defs/nonNegativeIntegerDefault0` (the `$ref` that carries `default: 0`). -/
theorem kw_minLength_uses_default0 (v : J) :
    keywordValid "minLength" v = nonNegativeIntegerDefault0 v := by simp [keywordValid]

/-- `minLength: -1` is rejected. -/
theorem kw_minLength_rejects_negative : keywordValid "minLength" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeIntegerDefault0, nonNegativeInteger]

/-- `maxLength: -1` is rejected (minimum 0 from `nonNegativeInteger`). -/
theorem kw_maxLength_rejects_negative : keywordValid "maxLength" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeInteger]

/-- `maxItems: -1` is rejected. -/
theorem kw_maxItems_rejects_negative : keywordValid "maxItems" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeInteger]

/-- `maxContains: -1` is rejected. -/
theorem kw_maxContains_rejects_negative : keywordValid "maxContains" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeInteger]

/-- `maxProperties: -1` is rejected. -/
theorem kw_maxProperties_rejects_negative : keywordValid "maxProperties" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeInteger]

/-- `pattern` is a string. -/
theorem kw_pattern (v : J) : keywordValid "pattern" v = isStr v := by
  simp [keywordValid]

/-- `pattern` rejects fractional numbers (not a string). -/
theorem kw_pattern_rejects_frac (n : Int) (d : Nat) :
    keywordValid "pattern" (.frac n d) = false := by simp [keywordValid, isStr]

/-- `pattern` rejects objects (not a string). -/
theorem kw_pattern_rejects_obj (kvs : List (String × J)) :
    keywordValid "pattern" (.obj kvs) = false := by simp [keywordValid, isStr]

/-- `pattern` rejects an integer (not a string). -/
theorem kw_pattern_rejects_int (i : Int) : keywordValid "pattern" (.int i) = false := by
  simp [keywordValid, isStr]

/-- `pattern` rejects a boolean (not a string). -/
theorem kw_pattern_rejects_bool (b : Bool) : keywordValid "pattern" (.bool b) = false := by
  simp [keywordValid, isStr]

/-- `pattern` rejects `null` (not a string). -/
theorem kw_pattern_rejects_null : keywordValid "pattern" .null = false := by
  simp [keywordValid, isStr]

/-- `pattern` rejects arrays (not a string). -/
theorem kw_pattern_rejects_arr (xs : List J) : keywordValid "pattern" (.arr xs) = false := by
  simp [keywordValid, isStr]

/-- `uniqueItems` rejects `null` (not a boolean). -/
theorem kw_uniqueItems_rejects_null : keywordValid "uniqueItems" .null = false := by
  simp [keywordValid, isBool]

/-- `uniqueItems` rejects arrays (not a boolean). -/
theorem kw_uniqueItems_rejects_arr (xs : List J) : keywordValid "uniqueItems" (.arr xs) = false := by
  simp [keywordValid, isBool]

/-- `format: regex` is an annotation: any string, even a malformed regex, is accepted. -/
theorem kw_pattern_format_not_asserted : keywordValid "pattern" (.str "(") = true := by
  simp [keywordValid, isStr]

/-- `maxItems` is a non-negative integer. -/
theorem kw_maxItems (v : J) : keywordValid "maxItems" v = nonNegativeInteger v := by
  simp [keywordValid]

/-- `minItems` is a non-negative integer (default 0). -/
theorem kw_minItems (v : J) : keywordValid "minItems" v = nonNegativeInteger v := by
  simp [keywordValid, nonNegativeIntegerDefault0]

/-- `minItems` uses `$defs/nonNegativeIntegerDefault0`. -/
theorem kw_minItems_uses_default0 (v : J) :
    keywordValid "minItems" v = nonNegativeIntegerDefault0 v := by simp [keywordValid]

/-- `minItems: -1` is rejected (non-negative integer required). -/
theorem kw_minItems_rejects_negative : keywordValid "minItems" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeIntegerDefault0, nonNegativeInteger]

/-- `minContains: -1` is rejected (non-negative integer required). -/
theorem kw_minContains_rejects_negative : keywordValid "minContains" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeInteger]

/-- `minProperties: -1` is rejected (non-negative integer required). -/
theorem kw_minProperties_rejects_negative : keywordValid "minProperties" (.int (-1)) = false := by
  simp [keywordValid, nonNegativeIntegerDefault0, nonNegativeInteger]

/-- `uniqueItems` is a boolean. -/
theorem kw_uniqueItems (v : J) : keywordValid "uniqueItems" v = isBool v := by
  simp [keywordValid]

/-- `uniqueItems` rejects fractional numbers (not a boolean). -/
theorem kw_uniqueItems_rejects_frac (n : Int) (d : Nat) :
    keywordValid "uniqueItems" (.frac n d) = false := by simp [keywordValid, isBool]

/-- `uniqueItems` rejects objects (not a boolean). -/
theorem kw_uniqueItems_rejects_obj (kvs : List (String × J)) :
    keywordValid "uniqueItems" (.obj kvs) = false := by simp [keywordValid, isBool]

/-- `uniqueItems` rejects a number (not a boolean). -/
theorem kw_uniqueItems_rejects_number (i : Int) :
    keywordValid "uniqueItems" (.int i) = false := by
  simp [keywordValid, isBool]

/-- `uniqueItems` rejects a string (not a boolean). -/
theorem kw_uniqueItems_rejects_string (s : String) :
    keywordValid "uniqueItems" (.str s) = false := by
  simp [keywordValid, isBool]

/-- `maxContains` is a non-negative integer. -/
theorem kw_maxContains (v : J) : keywordValid "maxContains" v = nonNegativeInteger v := by
  simp [keywordValid]

/-- `minContains` is a non-negative integer (so 0 is allowed, though the default is 1). -/
theorem kw_minContains (v : J) : keywordValid "minContains" v = nonNegativeInteger v := by
  simp [keywordValid]

/-- `minContains: 0` is valid. -/
theorem kw_minContains_zero_ok : keywordValid "minContains" (.int 0) = true := by
  simp [keywordValid, nonNegativeInteger]

/-- `maxProperties` is a non-negative integer. -/
theorem kw_maxProperties (v : J) : keywordValid "maxProperties" v = nonNegativeInteger v := by
  simp [keywordValid]

/-- `minProperties` is a non-negative integer (default 0). -/
theorem kw_minProperties (v : J) : keywordValid "minProperties" v = nonNegativeInteger v := by
  simp [keywordValid, nonNegativeIntegerDefault0]

/-- `minProperties` uses `$defs/nonNegativeIntegerDefault0`. -/
theorem kw_minProperties_uses_default0 (v : J) :
    keywordValid "minProperties" v = nonNegativeIntegerDefault0 v := by simp [keywordValid]

/-- `required` is a string array. -/
theorem kw_required (v : J) : keywordValid "required" v = stringArray v := by
  simp [keywordValid]

/-- `required` rejects a repeated property name. -/
theorem kw_required_rejects_duplicates :
    keywordValid "required" (.arr [.str "a", .str "a"]) = false := by
  simp [keywordValid, stringArray, strs, asStr, uniq]

/-- `dependentRequired` is an object whose every value is a string array. -/
theorem kw_dependentRequired (kvs : List (String × J)) :
    keywordValid "dependentRequired" (.obj kvs) = kvs.all (fun p => stringArray p.2) := by
  simp [keywordValid]

/-- `dependentRequired` must be an object. -/
theorem kw_dependentRequired_requires_object (xs : List J) :
    keywordValid "dependentRequired" (.arr xs) = false := by
  simp [keywordValid]

/-- `dependentRequired` rejects `null` (must be an object). -/
theorem kw_dependentRequired_rejects_null :
    keywordValid "dependentRequired" .null = false := rfl

/-- `dependentRequired` rejects booleans (must be an object). -/
theorem kw_dependentRequired_rejects_bool (b : Bool) :
    keywordValid "dependentRequired" (.bool b) = false := rfl

/-- `dependentRequired` rejects integers (must be an object). -/
theorem kw_dependentRequired_rejects_int (i : Int) :
    keywordValid "dependentRequired" (.int i) = false := rfl

/-- `dependentRequired` rejects fractions (must be an object). -/
theorem kw_dependentRequired_rejects_frac (n : Int) (d : Nat) :
    keywordValid "dependentRequired" (.frac n d) = false := rfl

/-- `dependentRequired` rejects strings (must be an object). -/
theorem kw_dependentRequired_rejects_string (s : String) :
    keywordValid "dependentRequired" (.str s) = false := rfl

/-- An empty `dependentRequired` object (no entries yet) is valid. -/
theorem kw_dependentRequired_empty_ok :
    keywordValid "dependentRequired" (.obj []) = true := by simp [keywordValid]

/-- `additionalProperties` semantics: adding a new entry with a valid `stringArray` value
keeps the whole `dependentRequired` keyword valid. -/
theorem kw_dependentRequired_add_valid (kvs : List (String × J)) (k : String) (v : J)
    (h : keywordValid "dependentRequired" (.obj kvs) = true) (hv : stringArray v = true) :
    keywordValid "dependentRequired" (.obj ((k, v) :: kvs)) = true := by
  simp only [keywordValid]  at *
  rwa [List.all_cons, hv, Bool.true_and]

/-- `dependentRequired` requires EVERY property value to be a string array:
one bad value is enough to reject the whole keyword ("every value" is universal). -/
theorem kw_dependentRequired_one_bad_rejects (kvs : List (String × J))
    (k : String) (v : J) (hmem : (k, v) ∈ kvs) (hbad : stringArray v = false) :
    keywordValid "dependentRequired" (.obj kvs) = false := by
  simp only [keywordValid]
  cases h : kvs.all (fun p => stringArray p.2) with
  | false => rfl
  | true =>
    have := List.all_eq_true.mp h (k, v) hmem
    simp [hbad] at this

/-- `dependentRequired` rejects a value that is not a string array. -/
theorem kw_dependentRequired_rejects_bad_value :
    keywordValid "dependentRequired" (.obj [("a", .str "b")]) = false := by
  simp [keywordValid, stringArray]

/-- Keywords outside `properties` are unconstrained by this vocabulary. -/
theorem kw_unknown_unconstrained (k : String) (v : J) (h : k ∉ knownKeywords) :
    keywordValid k v = true := by
  simp only [knownKeywords, List.mem_cons, List.not_mem_nil, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, -⟩ := h
  simp [keywordValid, *]

-- § schema

/-- The meta-schema: `type: ["object", "boolean"]` plus the `properties` checks. -/
def schemaValid : J → Bool
  | .bool _ => true
  | .obj kvs => kvs.all (fun p => keywordValid p.1 p.2)
  | _ => false

/-- A valid schema is an object or a boolean. -/
theorem schema_object_or_boolean (v : J) (h : schemaValid v = true) :
    (∃ b, v = .bool b) ∨ (∃ kvs, v = .obj kvs) := by
  cases v with
  | bool b => exact .inl ⟨b, rfl⟩
  | obj kvs => exact .inr ⟨kvs, rfl⟩
  | _ => simp [schemaValid] at h

/-- Boolean schemas (`true` / `false`) are always valid. -/
theorem schema_bool_ok (b : Bool) : schemaValid (.bool b) = true := rfl

/-- The empty object schema `{}` is valid. -/
theorem schema_empty_object_ok : schemaValid (.obj []) = true := rfl

/-- An object schema is valid iff each of its keywords is valid. -/
theorem schema_object_iff (kvs : List (String × J)) :
    schemaValid (.obj kvs) = true ↔ ∀ p ∈ kvs, keywordValid p.1 p.2 = true := by
  simp [schemaValid]

/-- A string is not a schema. -/
theorem schema_rejects_string (s : String) : schemaValid (.str s) = false := rfl

/-- `null` is not a valid schema. -/
theorem schema_rejects_null : schemaValid .null = false := rfl

/-- A JSON integer is not a valid schema. -/
theorem schema_rejects_int (i : Int) : schemaValid (.int i) = false := rfl

/-- A JSON fraction is not a valid schema. -/
theorem schema_rejects_frac (n : Int) (d : Nat) : schemaValid (.frac n d) = false := rfl

/-- A JSON array is not a valid schema. -/
theorem schema_rejects_arr (xs : List J) : schemaValid (.arr xs) = false := rfl

/-- One bad keyword invalidates the whole object schema. -/
theorem schema_bad_keyword (kvs : List (String × J)) (k : String) (v : J)
    (hm : (k, v) ∈ kvs) (hb : keywordValid k v = false) : schemaValid (.obj kvs) = false := by
  cases h : schemaValid (.obj kvs) with
  | false => rfl
  | true => have := (schema_object_iff kvs).1 h (k, v) hm; simp_all

-- § defaults

/-- `default` annotations declared by the vocabulary. -/
def defaultOf (k : String) : Option J :=
  if k = "minLength" ∨ k = "minItems" ∨ k = "minProperties" then some (.int 0)
  else if k = "uniqueItems" then some (.bool false)
  else if k = "minContains" then some (.int 1)
  else if k = "required" then some (.arr [])
  else none

/-- `minLength` defaults to 0. -/
theorem default_minLength : defaultOf "minLength" = some (.int 0) := by simp [defaultOf]

/-- `minItems` defaults to 0. -/
theorem default_minItems : defaultOf "minItems" = some (.int 0) := by simp [defaultOf]

/-- `minProperties` defaults to 0. -/
theorem default_minProperties : defaultOf "minProperties" = some (.int 0) := by
  simp [defaultOf]

/-- `uniqueItems` defaults to false. -/
theorem default_uniqueItems : defaultOf "uniqueItems" = some (.bool false) := by
  simp [defaultOf]

/-- `minContains` defaults to 1. -/
theorem default_minContains : defaultOf "minContains" = some (.int 1) := by
  simp [defaultOf]

/-- `required` (a `stringArray`) defaults to `[]`. -/
theorem default_required : defaultOf "required" = some (.arr []) := by simp [defaultOf]

/-- `maxLength` has no default. -/
theorem default_maxLength_none : defaultOf "maxLength" = none := by simp [defaultOf]

/-- `maxItems` has no default. -/
theorem default_maxItems_none : defaultOf "maxItems" = none := by simp [defaultOf]

/-- `maxContains` has no default. -/
theorem default_maxContains_none : defaultOf "maxContains" = none := by simp [defaultOf]

/-- `maxProperties` has no default. -/
theorem default_maxProperties_none : defaultOf "maxProperties" = none := by simp [defaultOf]

/-- `type` has no declared `default` annotation. -/
theorem default_type_none : defaultOf "type" = none := by simp [defaultOf]

/-- `const` has no declared `default` annotation. -/
theorem default_const_none : defaultOf "const" = none := by simp [defaultOf]

/-- `enum` has no declared `default` annotation. -/
theorem default_enum_none : defaultOf "enum" = none := by simp [defaultOf]

/-- `multipleOf` has no declared `default` annotation. -/
theorem default_multipleOf_none : defaultOf "multipleOf" = none := by simp [defaultOf]

/-- `maximum` has no declared `default` annotation. -/
theorem default_maximum_none : defaultOf "maximum" = none := by simp [defaultOf]

/-- `exclusiveMaximum` has no declared `default` annotation. -/
theorem default_exclusiveMaximum_none : defaultOf "exclusiveMaximum" = none := by simp [defaultOf]

/-- `minimum` has no declared `default` annotation. -/
theorem default_minimum_none : defaultOf "minimum" = none := by simp [defaultOf]

/-- `exclusiveMinimum` has no declared `default` annotation. -/
theorem default_exclusiveMinimum_none : defaultOf "exclusiveMinimum" = none := by simp [defaultOf]

/-- `pattern` has no declared `default` annotation. -/
theorem default_pattern_none : defaultOf "pattern" = none := by simp [defaultOf]

/-- `dependentRequired` has no declared `default` annotation. -/
theorem default_dependentRequired_none : defaultOf "dependentRequired" = none := by simp [defaultOf]

/-- Every declared default is itself valid for its keyword. -/
theorem defaults_are_valid (k : String) (d : J) (h : defaultOf k = some d) :
    keywordValid k d = true := by
  unfold defaultOf at h
  by_cases h1 : k = "minLength" ∨ k = "minItems" ∨ k = "minProperties"
  · simp only [h1, ite_true, Option.some.injEq] at h
    subst h
    rcases h1 with rfl | rfl | rfl <;>
      simp [keywordValid, nonNegativeIntegerDefault0, nonNegativeInteger]
  · simp only [h1, ite_false] at h
    by_cases h2 : k = "uniqueItems"
    · subst h2; simp at h; subst h; simp [keywordValid, isBool]
    · by_cases h3 : k = "minContains"
      · subst h3; simp at h; subst h; simp [keywordValid, nonNegativeInteger]
      · by_cases h4 : k = "required"
        · subst h4; simp at h; subst h; simp [keywordValid, stringArray, strs, uniq]
        · simp [h2, h3, h4] at h

/-- `stringArray` rejects an integer (must be an array). -/
theorem stringArray_rejects_int (i : Int) : stringArray (.int i) = false := rfl

/-- `stringArray` rejects `null` (must be an array). -/
theorem stringArray_rejects_null : stringArray .null = false := rfl

/-- `stringArray` rejects booleans (must be an array). -/
theorem stringArray_rejects_bool (b : Bool) : stringArray (.bool b) = false := rfl

/-- `stringArray` rejects fractions (must be an array). -/
theorem stringArray_rejects_frac (n : Int) (d : Nat) : stringArray (.frac n d) = false := rfl

/-- `stringArray` rejects objects (must be an array). -/
theorem stringArray_rejects_obj (kvs : List (String × J)) : stringArray (.obj kvs) = false := rfl

/-- An empty array is not a valid `type` value: `minItems: 1` forbids the empty array. -/
theorem type_rejects_empty_array : typeKw (.arr []) = false := by
  simp [typeKw, strs]

/-- The meta-schema's `type: ["object","boolean"]` constraint: every valid schema is
exactly one of the two accepted JSON types (object or boolean). -/
theorem schemaValid_respects_type_constraint (v : J) (h : schemaValid v = true) :
    (∃ b, v = .bool b) ∨ (∃ kvs, v = .obj kvs) := schema_object_or_boolean v h

-- § completeness theorems

/-- `minContains` has `default: 1` while `minItems` has `default: 0`; their defaults differ,
reflecting that `minContains` uses an inline default, not `nonNegativeIntegerDefault0`. -/
theorem minContains_default_differs_from_minItems :
    defaultOf "minContains" ≠ defaultOf "minItems" := by
  simp only [defaultOf]
  intro h
  -- defaultOf "minContains" = some (.int 1), defaultOf "minItems" = some (.int 0)
  -- so this is some (.int 1) = some (.int 0) which injects to .int 1 = .int 0
  exact absurd (J.int.inj (Option.some.inj h)) (by decide)

/-- A `dependentRequired` with a valid non-empty entry is accepted. -/
theorem kw_dependentRequired_valid_entry :
    keywordValid "dependentRequired" (.obj [("a", .arr [.str "b"])]) = true := by
  simp [keywordValid, stringArray, strs, asStr, uniq]

/-- `format` is an annotation keyword from the Format-Annotation vocabulary, not from
this Validation vocabulary; `keywordValid` treats it as unconstrained. -/
theorem kw_format_unconstrained (v : J) : keywordValid "format" v = true := by
  have hf : "format" ∉ knownKeywords := by decide
  exact kw_unknown_unconstrained "format" v hf

/-- `$schema`, `$id`, `$dynamicAnchor` are meta-schema identity keywords, not validation
keywords; they are unconstrained by this vocabulary. -/
theorem kw_identity_unconstrained (k : String)
    (h : k = "$schema" ∨ k = "$id" ∨ k = "$dynamicAnchor") (v : J) :
    keywordValid k v = true := by
  obtain rfl | rfl | rfl := h <;>
    exact kw_unknown_unconstrained _ v (by decide)

/-- Full characterisation: a schema is valid iff it is a boolean or an object whose
every keyword value satisfies the per-keyword constraint. -/
theorem schemaValid_iff (v : J) :
    schemaValid v = true ↔
    (∃ b, v = .bool b) ∨
    (∃ kvs, v = .obj kvs ∧ ∀ p ∈ kvs, keywordValid p.1 p.2 = true) := by
  cases v with
  | bool b => simp [schemaValid]
  | obj kvs => simp [schemaValid]
  | null | int _ | frac _ _ | str _ | arr _ => simp [schemaValid]

/-- `typeKw` for a string: accepts iff the name is in `simpleTypes`. -/
theorem typeKw_str_iff (s : String) : typeKw (.str s) = true ↔ s ∈ simpleTypes := by
  simp [typeKw]

/-- `typeKw` for an array: accepts iff the array's items are all simple type name strings
(no duplicates, at least one item). -/
theorem typeKw_arr_iff (xs : List J) :
    typeKw (.arr xs) = true ↔
    ∃ ss, strs xs = some ss ∧
      (!ss.isEmpty && ss.all (fun s => simpleTypes.contains s) && uniq ss) = true := by
  constructor
  · intro h
    simp only [typeKw] at h
    cases hst : strs xs with
    | none => simp [hst] at h
    | some ss =>
        simp only [hst] at h
        exact ⟨ss, rfl, h⟩
  · rintro ⟨ss, hst, hv⟩
    simp only [typeKw, hst, hv]

/-- Full anyOf characterisation: `typeKw v = true` iff `v` is a simple type name string
OR a valid non-empty duplicate-free array of simple type names. -/
theorem typeKw_iff (v : J) :
    typeKw v = true ↔
    (∃ s ∈ simpleTypes, v = .str s) ∨
    (∃ xs ss, v = .arr xs ∧ strs xs = some ss ∧
      (!ss.isEmpty && ss.all (fun s => simpleTypes.contains s) && uniq ss) = true) := by
  constructor
  · intro h
    cases v with
    | str s => exact Or.inl ⟨s, (typeKw_str_iff s).mp h, rfl⟩
    | arr xs =>
      obtain ⟨ss, hss, hv⟩ := (typeKw_arr_iff xs).mp h
      exact Or.inr ⟨xs, ss, rfl, hss, hv⟩
    | _ => simp [typeKw] at h
  · rintro (⟨s, hs, rfl⟩ | ⟨xs, ss, rfl, hss, hv⟩)
    · exact (typeKw_str_iff s).mpr hs
    · exact (typeKw_arr_iff xs).mpr ⟨ss, hss, hv⟩

/-- `strs xs = some ss` and `.str s ∈ xs` imply `s ∈ ss`. -/
theorem strs_mem_of_str_mem : ∀ (xs : List J) (ss : List String),
    strs xs = some ss → ∀ s, .str s ∈ xs → s ∈ ss := by
  intro xs
  induction xs with
  | nil => intro ss h s hi; simp [strs] at h; subst h; exact absurd hi (by simp)
  | cons j xs' ih =>
    intro ss h s hi
    cases hj : asStr j with
    | none => simp only [strs, hj] at h; cases strs xs' <;> simp at h
    | some t =>
      cases hxs' : strs xs' with
      | none => simp only [strs, hj, hxs'] at h; simp at h
      | some ss' =>
        simp only [strs, hj, hxs'] at h
        injection h with heq; subst heq
        cases hi with
        | head =>
          injection hj with ht; subst ht
          exact List.Mem.head _
        | tail _ hi' =>
          exact List.mem_cons_of_mem _ (ih ss' (by simp [strs, hj, hxs']) s hi')

/-- `"items": {"$ref": "#/$defs/simpleTypes"}` — if any string item is NOT a simple
type name, the array form of `type` is rejected. -/
theorem type_array_one_non_simple_rejects (xs : List J) (s : String)
    (hne : s ∉ simpleTypes) (hi : .str s ∈ xs) :
    typeKw (.arr xs) = false := by
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨ss, hss, hv⟩ := (typeKw_arr_iff xs).mp h
  have hmem := strs_mem_of_str_mem xs ss hss s hi
  have hall : (ss.all (fun s => simpleTypes.contains s)) = true := by
    have hb := hv
    simp only [Bool.and_eq_true] at hb
    exact hb.1.2
  have hc := List.all_eq_true.mp hall s hmem
  exact absurd (List.contains_iff_mem.mp (by simpa using hc)) hne


/-- `defaultOf` returns exactly one of five possible outcomes: none, 0, false, 1, or `[]`. -/
theorem defaultOf_cases (k : String) :
    defaultOf k = none ∨ defaultOf k = some (.int 0) ∨
    defaultOf k = some (.bool false) ∨ defaultOf k = some (.int 1) ∨
    defaultOf k = some (.arr []) := by
  by_cases h1 : k = "minLength" ∨ k = "minItems" ∨ k = "minProperties"
  · exact Or.inr (.inl (by simp [defaultOf, h1]))
  · by_cases h2 : k = "uniqueItems"
    · exact Or.inr (.inr (.inl (by simp [defaultOf, h2])))
    · by_cases h3 : k = "minContains"
      · exact Or.inr (.inr (.inr (.inl (by simp [defaultOf, h3]))))
      · by_cases h4 : k = "required"
        · exact Or.inr (.inr (.inr (.inr (by simp [defaultOf, h4]))))
        · exact Or.inl (by simp [defaultOf, h1, h2, h3, h4])

end EinsteinOS.ValidationVocabularyMetaSchema
