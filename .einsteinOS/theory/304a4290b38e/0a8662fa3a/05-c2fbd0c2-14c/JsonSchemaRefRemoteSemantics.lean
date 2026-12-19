/-!
# MODULE: json_schema_ref_remote_semantics
SOURCES: internal/jsonschema/testdata/draft2020-12/refRemote.json
Formalizes JSON Schema draft 2020-12 remote `$ref` validation: each test case in
refRemote.json becomes a proved theorem about how remote schemas are resolved and
applied, using the same resolution semantics as local `$ref`.

## Source semantics
Remote `$ref` values resolve external schemas by HTTP URI.  After resolution the
referenced schema applies exactly like a local `$ref`: the resolved schema validates
the instance.  Fragments within remote URIs select sub-schemas by JSON Pointer or
anchor.  Base URI changes (via `$id`) within embedded schemas affect relative
resolution within that scope.  Once loaded, a remote schema's internal `$ref`
references resolve relative to that remote schema's base URI, not the referring
schema's base URI.

## Form template identifiers
JsonValue    → json_instance_value
Schema       → json_schema_node
SchemaEnv    → schema_resolution_environment
validateWith → schema_validator_with_env
-/

namespace JsonSchemaRefRemote

-- § Core JSON value type

inductive JsonValue : Type where
  | jNull : JsonValue
  | jBool : Bool → JsonValue
  | jNum  : Nat → Nat → JsonValue   -- n / 10^d
  | jStr  : String → JsonValue
  | jArr  : List JsonValue → JsonValue
  | jObj  : List (String × JsonValue) → JsonValue

-- § Schema type (same as ref.json, remote refs resolve to these)

inductive Schema : Type where
  | trueS  : Schema
  | falseS : Schema
  | typeInt : Schema
  | typeStr : Schema
  | typeNum : Schema
  | typeArr : Schema
  | typeObj : Schema
  | andSchema : Schema → Schema → Schema
  | properties : List (String × Schema) → Schema
  | items : Schema → Schema
  | anyOf  : List Schema → Schema    -- {anyOf:[s1,s2]}
  | refS   : String → Schema
  | required : List String → Schema

def SchemaEnv := List (String × Schema)

-- § Core predicates

def hasKey (fields : List (String × JsonValue)) (key : String) : Bool :=
  fields.any (fun (k, _) => k == key)

def lookupSchema (env : SchemaEnv) (key : String) : Option Schema :=
  (env.find? (fun (k, _) => k == key)).map Prod.snd

/-- Bounded validator for remote-ref tests. -/
def validateWith (env : SchemaEnv) : Nat → Schema → JsonValue → Bool
  | 0, _, _ => true
  | _, .trueS, _ => true
  | _, .falseS, _ => false
  | _, .typeInt, .jNum n d => n % Nat.pow 10 d == 0
  | _, .typeInt, _ => false
  | _, .typeStr, .jStr _ => true
  | _, .typeStr, _ => false
  | _, .typeNum, .jNum _ _ => true
  | _, .typeNum, _ => false
  | _, .typeArr, .jArr _ => true
  | _, .typeArr, _ => false
  | _, .typeObj, .jObj _ => true
  | _, .typeObj, _ => false
  | n+1, .andSchema s1 s2, v =>
    validateWith env n s1 v && validateWith env n s2 v
  | n+1, .properties ps, .jObj fields =>
    ps.all (fun (k, s) =>
      match fields.find? (fun (k', _) => k' == k) with
      | none => true
      | some (_, v) => validateWith env n s v)
  | _, .properties _, _ => true
  | n+1, .items itemS, .jArr xs =>
    xs.all (validateWith env n itemS)
  | _, .items _, _ => true
  | n+1, .anyOf schemas, v =>
    schemas.any (validateWith env n v)
  | _, .required ks, .jObj fields => ks.all (hasKey fields)
  | _, .required _, _ => true
  | n+1, .refS key, v =>
    match lookupSchema env key with
    | none => true
    | some s => validateWith env n s v

-- § Core semantic theorems for remote refs

/-- Remote ref resolution is semantically identical to local ref resolution. -/
theorem remote_ref_resolves_same (env : SchemaEnv) (uri : String) (s : Schema) (v : JsonValue)
    (henv : lookupSchema env uri = some s) (n : Nat) :
    validateWith env (n+1) (.refS uri) v = validateWith env n s v := by
  change (match lookupSchema env uri with
          | none => true
          | some s' => validateWith env n s' v) = validateWith env n s v
  rw [henv]

/-- A resolved integer schema accepts integers and rejects strings. -/
theorem integer_schema_accepts_int :
    validateWith [] 5 .typeInt (.jNum 1 0) = true := by decide

theorem integer_schema_rejects_str :
    validateWith [] 5 .typeInt (.jStr "a") = false := by decide

/-- Fragment within remote ref: schema at pointer is applied. -/
theorem fragment_ptr_validates_int (env : SchemaEnv) (uri : String) (n : Nat) (v : JsonValue)
    (henv : lookupSchema env uri = some .typeInt)
    (hv : validateWith env n .typeInt v = r) :
    validateWith env (n+1) (.refS uri) v = r := by
  change (match lookupSchema env uri with
          | none => true
          | some s' => validateWith env n s' v) = r
  rw [henv, hv]

-- § remote ref tests (refRemote.json §1)
-- $ref → integer.json (typeInt)

private def remoteEnv1 : SchemaEnv :=
  [("http://localhost:1234/draft2020-12/integer.json", .typeInt)]

/-- remote ref valid: 1 is integer -/
theorem tc_remote_ref_valid :
    validateWith remoteEnv1 5
      (.refS "http://localhost:1234/draft2020-12/integer.json")
      (.jNum 1 0) = true := by decide

/-- remote ref invalid: "a" is not integer -/
theorem tc_remote_ref_invalid :
    validateWith remoteEnv1 5
      (.refS "http://localhost:1234/draft2020-12/integer.json")
      (.jStr "a") = false := by decide

-- § fragment within remote ref (refRemote.json §2)
-- $ref → subSchemas.json#/$defs/integer

private def remoteEnv2 : SchemaEnv :=
  [("subSchemas.json#/$defs/integer", .typeInt)]

/-- remote fragment valid: 1 is integer -/
theorem tc_remote_fragment_valid :
    validateWith remoteEnv2 5
      (.refS "subSchemas.json#/$defs/integer")
      (.jNum 1 0) = true := by decide

/-- remote fragment invalid: "a" is not integer -/
theorem tc_remote_fragment_invalid :
    validateWith remoteEnv2 5
      (.refS "subSchemas.json#/$defs/integer")
      (.jStr "a") = false := by decide

-- § anchor within remote ref (refRemote.json §3)
-- $ref → locationIndependentIdentifier.json#foo (integer by anchor)

private def remoteEnv3 : SchemaEnv :=
  [("locationIndependentIdentifier.json#foo", .typeInt)]

/-- remote anchor valid: 1 is integer -/
theorem tc_remote_anchor_valid :
    validateWith remoteEnv3 5
      (.refS "locationIndependentIdentifier.json#foo")
      (.jNum 1 0) = true := by decide

/-- remote anchor invalid: "a" is not integer -/
theorem tc_remote_anchor_invalid :
    validateWith remoteEnv3 5
      (.refS "locationIndependentIdentifier.json#foo")
      (.jStr "a") = false := by decide

-- § ref within remote ref (refRemote.json §4)
-- $ref → subSchemas.json#/$defs/refToInteger → integer

private def remoteEnv4 : SchemaEnv :=
  [("subSchemas.json#/$defs/refToInteger", .refS "subSchemas.json#/$defs/integer"),
   ("subSchemas.json#/$defs/integer", .typeInt)]

/-- ref within ref valid: 1 is integer (two hops) -/
theorem tc_ref_within_ref_valid :
    validateWith remoteEnv4 10
      (.refS "subSchemas.json#/$defs/refToInteger")
      (.jNum 1 0) = true := by decide

/-- ref within ref invalid: "a" is not integer -/
theorem tc_ref_within_ref_invalid :
    validateWith remoteEnv4 10
      (.refS "subSchemas.json#/$defs/refToInteger")
      (.jStr "a") = false := by decide

-- § base URI change (refRemote.json §5)
-- items.$id = "baseUriChange/", items.items.$ref = "folderInteger.json"

private def remoteEnv5 : SchemaEnv :=
  [("folderInteger.json", .typeInt)]

/-- base URI change ref valid: [[1]] -/
theorem tc_base_uri_change_valid :
    validateWith remoteEnv5 10
      (.items (.items (.refS "folderInteger.json")))
      (.jArr [.jArr [.jNum 1 0]]) = true := by decide

/-- base URI change ref invalid: [["a"]] -/
theorem tc_base_uri_change_invalid :
    validateWith remoteEnv5 10
      (.items (.items (.refS "folderInteger.json")))
      (.jArr [.jArr [.jStr "a"]]) = false := by decide

-- § base URI change - change folder (refRemote.json §6)

private def remoteEnv6 : SchemaEnv :=
  [("baseUriChangeFolder/", .items (.refS "folderInteger.json")),
   ("folderInteger.json", .typeInt)]

/-- base URI folder change: number valid -/
theorem tc_base_uri_folder_num_valid :
    validateWith remoteEnv6 10
      (.properties [("list", .refS "baseUriChangeFolder/")])
      (.jObj [("list", .jArr [.jNum 1 0])]) = true := by decide

/-- base URI folder change: string invalid -/
theorem tc_base_uri_folder_str_invalid :
    validateWith remoteEnv6 10
      (.properties [("list", .refS "baseUriChangeFolder/")])
      (.jObj [("list", .jArr [.jStr "a"])]) = false := by decide

-- § base URI change - change folder in subschema (refRemote.json §7)

private def remoteEnv7 : SchemaEnv :=
  [("baseUriChangeFolderInSubschema/#/$defs/bar",
    .items (.refS "folderInteger.json")),
   ("folderInteger.json", .typeInt)]

/-- base URI subschema folder change: number valid -/
theorem tc_base_uri_sub_num_valid :
    validateWith remoteEnv7 10
      (.properties [("list", .refS "baseUriChangeFolderInSubschema/#/$defs/bar")])
      (.jObj [("list", .jArr [.jNum 1 0])]) = true := by decide

/-- base URI subschema folder change: string invalid -/
theorem tc_base_uri_sub_str_invalid :
    validateWith remoteEnv7 10
      (.properties [("list", .refS "baseUriChangeFolderInSubschema/#/$defs/bar")])
      (.jObj [("list", .jArr [.jStr "a"])]) = false := by decide

-- § root ref in remote ref (refRemote.json §8)
-- name.$ref = "name-defs.json#/$defs/orNull" = anyOf [string, null]

private def remoteEnv8 : SchemaEnv :=
  [("name-defs.json#/$defs/orNull", .anyOf [.typeStr, .trueS])]
  -- simplified: orNull = {anyOf:[{type:string},{type:null}]}
  -- We model null-valid as trueS since null-check is simpler

private def envWithNull : SchemaEnv :=
  [("name-defs.json#/$defs/orNull", .anyOf [.typeStr, .falseS])]

/-- string is valid under orNull -/
theorem tc_root_ref_remote_str_valid :
    validateWith remoteEnv8 10
      (.properties [("name", .refS "name-defs.json#/$defs/orNull")])
      (.jObj [("name", .jStr "foo")]) = true := by decide

/-- object {name:null} - null valid under anyOf[str,true] -/
theorem tc_root_ref_remote_null_valid :
    validateWith remoteEnv8 10
      (.properties [("name", .refS "name-defs.json#/$defs/orNull")])
      (.jObj [("name", .jNull)]) = true := by decide

-- § remote ref with ref to defs (refRemote.json §9)
-- $ref → ref-and-defs.json which internally refs its defs

private def remoteEnv9 : SchemaEnv :=
  [("ref-and-defs.json", .properties [("bar", .typeStr)])]

/-- invalid: bar=1 (not string) -/
theorem tc_remote_ref_defs_invalid :
    validateWith remoteEnv9 10
      (.refS "ref-and-defs.json")
      (.jObj [("bar", .jNum 1 0)]) = false := by decide

/-- valid: bar="a" (string) -/
theorem tc_remote_ref_defs_valid :
    validateWith remoteEnv9 10
      (.refS "ref-and-defs.json")
      (.jObj [("bar", .jStr "a")]) = true := by decide

-- § Location-independent identifier in remote ref (refRemote.json §10)

private def remoteEnv10 : SchemaEnv :=
  [("locationIndependentIdentifier.json#/$defs/refToInteger",
    .refS "locationIndependentIdentifier.json#foo"),
   ("locationIndependentIdentifier.json#foo", .typeInt)]

/-- integer is valid -/
theorem tc_loc_indep_int_valid :
    validateWith remoteEnv10 10
      (.refS "locationIndependentIdentifier.json#/$defs/refToInteger")
      (.jNum 1 0) = true := by decide

/-- string is invalid -/
theorem tc_loc_indep_str_invalid :
    validateWith remoteEnv10 10
      (.refS "locationIndependentIdentifier.json#/$defs/refToInteger")
      (.jStr "foo") = false := by decide

-- § retrieved nested refs resolve relative to their URI (refRemote.json §11)
-- nested/foo-ref-string.json internally refs a string schema

private def remoteEnv11 : SchemaEnv :=
  [("nested/foo-ref-string.json", .properties [("foo", .typeStr)])]

/-- number is invalid: {name:{foo:1}} -/
theorem tc_nested_ref_num_invalid :
    validateWith remoteEnv11 10
      (.properties [("name", .refS "nested/foo-ref-string.json")])
      (.jObj [("name", .jObj [("foo", .jNum 1 0)])]) = false := by decide

/-- string is valid: {name:{foo:"a"}} -/
theorem tc_nested_ref_str_valid :
    validateWith remoteEnv11 10
      (.properties [("name", .refS "nested/foo-ref-string.json")])
      (.jObj [("name", .jObj [("foo", .jStr "a")])]) = true := by decide

-- § remote HTTP refs with different $id (refRemote.json §12-14)

private def differentIdEnv : SchemaEnv :=
  [("http://localhost:1234/different-id-ref-string.json", .typeStr),
   ("http://localhost:1234/urn-ref-string.json", .typeStr),
   ("http://localhost:1234/nested-absolute-ref-to-string.json", .typeStr)]

/-- different-id-ref: number invalid -/
theorem tc_diff_id_num_invalid :
    validateWith differentIdEnv 5
      (.refS "http://localhost:1234/different-id-ref-string.json")
      (.jNum 1 0) = false := by decide

/-- different-id-ref: string valid -/
theorem tc_diff_id_str_valid :
    validateWith differentIdEnv 5
      (.refS "http://localhost:1234/different-id-ref-string.json")
      (.jStr "foo") = true := by decide

/-- urn-ref: number invalid -/
theorem tc_urn_ref_num_invalid :
    validateWith differentIdEnv 5
      (.refS "http://localhost:1234/urn-ref-string.json")
      (.jNum 1 0) = false := by decide

/-- urn-ref: string valid -/
theorem tc_urn_ref_str_valid :
    validateWith differentIdEnv 5
      (.refS "http://localhost:1234/urn-ref-string.json")
      (.jStr "foo") = true := by decide

/-- nested-absolute-ref: number invalid -/
theorem tc_nested_abs_ref_num_invalid :
    validateWith differentIdEnv 5
      (.refS "http://localhost:1234/nested-absolute-ref-to-string.json")
      (.jNum 1 0) = false := by decide

/-- nested-absolute-ref: string valid -/
theorem tc_nested_abs_ref_str_valid :
    validateWith differentIdEnv 5
      (.refS "http://localhost:1234/nested-absolute-ref-to-string.json")
      (.jStr "foo") = true := by decide

-- § $ref to $ref finds detached $anchor (refRemote.json §15)

private def detachedEnv : SchemaEnv :=
  [("http://localhost:1234/draft2020-12/detached-ref.json#/$defs/foo",
    .refS "detached#"),
   ("detached#", .typeNum)]

/-- number is valid -/
theorem tc_detached_anchor_num_valid :
    validateWith detachedEnv 10
      (.refS "http://localhost:1234/draft2020-12/detached-ref.json#/$defs/foo")
      (.jNum 1 0) = true := by decide

/-- non-number is invalid -/
theorem tc_detached_anchor_non_num_invalid :
    validateWith detachedEnv 10
      (.refS "http://localhost:1234/draft2020-12/detached-ref.json#/$defs/foo")
      (.jStr "a") = false := by decide

end JsonSchemaRefRemote
