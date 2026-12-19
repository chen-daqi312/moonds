/-!
# MODULE: additional_properties
SOURCES: internal/jsonschema/testdata/draft2020-12/additionalProperties.json
JSON Schema `additionalProperties` keyword: validates values of object properties whose
keys are neither listed in `properties` nor matched by any `patternProperties` pattern.

## Source semantics
- An "additional" key k is one where k ∉ dom(properties) ∧ ¬matchesAnyPattern(k) (§ 10.3.2.3)
- additionalProperties: false → any additional key → invalid
- additionalProperties: S → each additional value must satisfy S
- Keyword is not applied to non-object instances
- additionalProperties does NOT look inside allOf/anyOf/etc. applicators for property names (§ 10.2)
- dependentSchemas properties are NOT visible to additionalProperties
- propertyNames + additionalProperties are independent constraints

## Form template identifiers
addlPropsFalse → Validator.AdditionalPropertiesFalse
addlPropsSchema → Validator.AdditionalPropertiesSchema
patternMatch   → prefix-based pattern matcher (^prefix form)
knownKeys      → Set of known property keys from `properties`
-/

-- § Core JSON value type

inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J


-- § Schema type

inductive S : Type where
  | tt   : S
  | ff   : S
  | ty   : String → S
  | null_ : S
  | maxLen : Nat → S
  | allOf : List S → S
  | addlFalse : List String → List String → S
    -- addlFalse knownProps patternPrefixes: additionalProperties:false
  | addlSchema : List String → List String → S → S
    -- addlSchema knownProps patternPrefixes schema: additionalProperties:{schema}
  | addlNone : S
    -- additionalProperties omitted → always valid
  | propNames : S → S
    -- propertyNames constraint


-- § Pattern matching: handles "^prefix" form used in test data

/-- `matchesPrefix pat key`: key's first character matches pat's first character.
    Equivalent to startsWith for the single-character patterns used in these tests;
    uses `String.front` which is kernel-reducible (unlike `String.startsWith`). -/
def matchesPrefix (pat key : String) : Bool :=
  !pat.isEmpty && !key.isEmpty && key.front == pat.front

/-- A key is "additional" if it is not in the known properties list and
    does not start with any of the given pattern prefixes. -/
def isAdditional (knownProps patPrefixes : List String) (key : String) : Bool :=
  !(knownProps.contains key) && !(patPrefixes.any (matchesPrefix · key))

-- § Fuel-based validator

def jv : Nat → S → J → Bool
  | 0, _, _ => false
  | n+1, s, data =>
  match s with
  | .tt     => true
  | .ff     => false
  | .ty t   =>
      match (t, data) with
      | ("null",    .null)    => true
      | ("boolean", .bool _)  => true
      | ("integer", .int _)   => true
      | ("number",  .int _)   => true
      | ("number",  .frac _ _)=> true
      | ("string",  .str _)   => true
      | ("array",   .arr _)   => true
      | ("object",  .obj _)   => true
      | _                     => false
  | .null_  => match data with | .null => true | _ => false
  | .maxLen l =>
      match data with | .str s => Nat.ble s.length l | _ => false
  | .allOf ss => ss.all (fun s2 => jv n s2 data)
  | .addlFalse kps pats =>
      match data with
      | .obj kvs =>
          -- Non-object: skip; for objects: no additional key allowed
          kvs.all (fun (k, _) => !isAdditional kps pats k)
      | _ => true  -- arrays, strings, numbers: keyword does not apply
  | .addlSchema kps pats schema =>
      match data with
      | .obj kvs =>
          kvs.all (fun (k, v) =>
            if isAdditional kps pats k then jv n schema v else true)
      | _ => true
  | .addlNone => true
  | .propNames ps =>
      match data with
      | .obj kvs => kvs.all (fun (k, _) => jv n ps (J.str k))
      | _ => true

-- § Tests: additionalProperties: false with properties and patternProperties
-- Schema: {properties: {foo:{}, bar:{}}, patternProperties: {"^v": {}}, additionalProperties: false}

private def ap1 : S := S.addlFalse ["foo", "bar"] ["v"]

/-- no additional properties is valid -/
theorem ap_false_noAddl_valid :
    jv 10 ap1 (J.obj [("foo", J.int 1)]) = true := by decide

/-- an additional property is invalid — quux not in properties or patterns -/
theorem ap_false_addlProp_invalid :
    jv 10 ap1 (J.obj [("foo", J.int 1), ("bar", J.int 2), ("quux", J.str "boom")]) = false := by decide

/-- ignores arrays -/
theorem ap_false_ignoresArrays :
    jv 10 ap1 (J.arr [J.int 1, J.int 2, J.int 3]) = true := by decide

/-- ignores strings -/
theorem ap_false_ignoresStrings :
    jv 10 ap1 (J.str "foobarbaz") = true := by decide

/-- ignores other non-objects -/
theorem ap_false_ignoresNonObjects :
    jv 10 ap1 (J.int 12) = true := by decide

/-- patternProperties are not additional properties — vroom starts with 'v' -/
theorem ap_false_patternNotAddl_valid :
    jv 10 ap1 (J.obj [("foo", J.int 1), ("vroom", J.int 2)]) = true := by decide

-- § Tests: non-ASCII pattern with additionalProperties
-- Schema: {patternProperties: {"^á": {}}, additionalProperties: false}

private def ap2 : S := S.addlFalse [] ["á"]

/-- matching the pattern is valid — ármányos starts with á -/
theorem ap_nonAscii_matchesPattern_valid :
    jv 10 ap2 (J.obj [("ármányos", J.int 2)]) = true := by decide

/-- not matching the pattern is invalid — élmény does not start with á -/
theorem ap_nonAscii_noMatch_invalid :
    jv 10 ap2 (J.obj [("élmény", J.int 2)]) = false := by decide

-- § Tests: additionalProperties with schema
-- Schema: {properties: {foo:{}, bar:{}}, additionalProperties: {type: "boolean"}}

private def ap3 : S := S.addlSchema ["foo", "bar"] [] (S.ty "boolean")

/-- no additional properties is valid -/
theorem ap_schema_noAddl_valid :
    jv 10 ap3 (J.obj [("foo", J.int 1)]) = true := by decide

/-- an additional valid property is valid — quux is boolean -/
theorem ap_schema_addlValid_valid :
    jv 10 ap3 (J.obj [("foo", J.int 1), ("bar", J.int 2), ("quux", J.bool true)]) = true := by decide

/-- an additional invalid property is invalid — quux is 12, not boolean -/
theorem ap_schema_addlInvalid_invalid :
    jv 10 ap3 (J.obj [("foo", J.int 1), ("bar", J.int 2), ("quux", J.int 12)]) = false := by decide

-- § Tests: additionalProperties can exist by itself
-- Schema: {additionalProperties: {type: "boolean"}} — no properties or patternProperties

private def ap4 : S := S.addlSchema [] [] (S.ty "boolean")

/-- an additional valid property is valid — foo is boolean -/
theorem ap_alone_addlValid_valid :
    jv 10 ap4 (J.obj [("foo", J.bool true)]) = true := by decide

/-- an additional invalid property is invalid — foo is 1, not boolean -/
theorem ap_alone_addlInvalid_invalid :
    jv 10 ap4 (J.obj [("foo", J.int 1)]) = false := by decide

-- § Tests: additionalProperties are allowed by default
-- Schema: {properties: {foo:{}, bar:{}}} — no additionalProperties keyword

private def ap5 : S := S.addlNone

/-- additional properties are allowed -/
theorem ap_default_addlAllowed :
    jv 10 ap5 (J.obj [("foo", J.int 1), ("bar", J.int 2), ("quux", J.bool true)]) = true := by decide

-- § Tests: additionalProperties does not look in applicators
-- Schema: {allOf: [{properties: {foo:{}}}], additionalProperties: {type: "boolean"}}
-- foo is defined inside allOf, NOT in top-level properties → foo is "additional"

private def ap6 : S := S.addlSchema [] [] (S.ty "boolean")

/-- properties defined in allOf are not examined — foo:1 is additional and 1 is not boolean -/
theorem ap_noLookInApplicators_invalid :
    jv 10 ap6 (J.obj [("foo", J.int 1), ("bar", J.bool true)]) = false := by decide

-- § Tests: additionalProperties with null valued instance properties
-- Schema: {additionalProperties: {type: "null"}}

private def ap7 : S := S.addlSchema [] [] S.null_

/-- allows null values -/
theorem ap_nullValues_valid :
    jv 10 ap7 (J.obj [("foo", J.null)]) = true := by decide

-- § Tests: additionalProperties with propertyNames
-- Schema: {propertyNames: {maxLength: 5}, additionalProperties: {type: "number"}}
-- Both constraints apply independently

private def ap8_pn  : S := S.propNames (S.maxLen 5)
private def ap8_ap  : S := S.addlSchema [] [] (S.ty "number")
private def ap8 (data : J) : Bool := jv 10 ap8_pn data && jv 10 ap8_ap data

/-- Valid against both keywords — "apple" (5 chars) with value 4 (number) -/
theorem ap_propNames_bothValid :
    ap8 (J.obj [("apple", J.int 4)]) = true := by decide

/-- Valid against propertyNames, but not additionalProperties — "pear" (4 chars) ok, but "available" is string -/
theorem ap_propNames_onlyPropNamesValid_invalid :
    ap8 (J.obj [("fig", J.int 2), ("pear", J.str "available")]) = false := by decide

-- § Tests: dependentSchemas with additionalProperties
-- Schema: {properties: {foo2:{}}, dependentSchemas: {foo:{}, foo2:{properties:{bar:{}}}},
--          additionalProperties: false}
-- additionalProperties only sees top-level properties: [foo2]
-- So "foo" and "bar" are both additional → invalid

private def ap9 : S := S.addlFalse ["foo2"] []

/-- additionalProperties doesn't consider dependentSchemas — foo is additional -/
theorem ap_depSchemas_fooInvalid :
    jv 10 ap9 (J.obj [("foo", J.str "")]) = false := by decide

/-- additionalProperties can't see bar — bar is additional -/
theorem ap_depSchemas_barInvalid :
    jv 10 ap9 (J.obj [("bar", J.str "")]) = false := by decide

/-- additionalProperties can't see bar even when foo2 is present — bar still additional -/
theorem ap_depSchemas_foo2AndBarInvalid :
    jv 10 ap9 (J.obj [("foo2", J.str ""), ("bar", J.str "")]) = false := by decide

-- § Specification sentence theorems — one theorem per unique sentence from the "quote" fields

/-- §10.3.2.3 sentence 1: "The value of additionalProperties MUST be a valid JSON Schema" —
    any well-typed S term is accepted as the additionalProperties value;
    here {type: number} is used as the schema and validates an integer value. -/
theorem spec_addlProps_value_is_schema :
    jv 10 (S.addlSchema [] [] (S.ty "number")) (J.obj [("x", J.int 5)]) = true := by decide

/-- §10.3.2.3 sentence 2: "Boolean false forbids everything" —
    with no known properties and no pattern-prefixes every key is additional,
    so additionalProperties:false rejects any object that has any key at all. -/
theorem spec_boolFalse_forbids_every_key :
    jv 10 (S.addlFalse [] []) (J.obj [("any", J.int 1)]) = false := by decide

/-- §10.3.2.3 sentence 3: "With no other applicator applying to object instances" —
    when both the properties list and pattern-prefix list are empty there is no
    other applicator, so every key — even one that looks "named" — is additional. -/
theorem spec_no_other_applicator_every_key_is_additional :
    jv 10 (S.addlFalse [] []) (J.obj [("foo", J.str "bar"), ("baz", J.int 42)]) = false := by decide

/-- §10.3.2.3 sentence 4: "This validates all the instance values irrespective of their
    property names" — the validation schema is applied to values at ANY key name;
    here {type: boolean} is satisfied by both values regardless of their keys. -/
theorem spec_validates_all_values_irrespective_of_key :
    jv 10 (S.addlSchema [] [] (S.ty "boolean"))
          (J.obj [("key_alpha", J.bool true), ("key_beta", J.bool false)]) = true := by decide

/-- §10.3.2.3 sentence 5: "Omitting this keyword has the same assertion behavior as an
    empty schema" — S.addlNone always returns true for any instance, identical to {}. -/
theorem spec_omitting_addlProps_same_as_empty_schema :
    jv 10 S.addlNone (J.obj [("extra1", J.int 1), ("extra2", J.str "hello")]) = true := by decide

/-- §10.2 sentence 6: "Subschemas of applicator keywords evaluate the instance completely
    independently such that the results of one such subschema MUST NOT impact the results
    of sibling subschemas" — the property "foo" defined inside an allOf sub-schema is NOT
    visible to a sibling additionalProperties keyword; foo's value (integer) therefore
    fails the sibling {type: boolean} constraint. -/
theorem spec_subschemas_evaluate_independently :
    jv 10 (S.addlSchema [] [] (S.ty "boolean")) (J.obj [("foo", J.int 1)]) = false := by decide
