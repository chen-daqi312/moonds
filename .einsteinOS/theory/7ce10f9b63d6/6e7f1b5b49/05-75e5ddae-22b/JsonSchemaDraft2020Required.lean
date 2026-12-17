/-!
# MODULE: json_schema_draft2020_required
SOURCES: internal/jsonschema/testdata/draft2020-12/required.json
Formalises every test case in required.json from the JSON Schema draft 2020-12
test suite.  Each JSON test case becomes one Lean theorem proved by kernel
reduction (`decide`).

## Source semantics
`required` is an object-only keyword: an object validates iff every string in
the `required` list names a key that is present in the object.  Non-object
instances unconditionally satisfy `required` (the keyword does not apply).
An empty `required` array imposes no constraint.  Property names with
special characters (newlines, backslashes, …) are matched byte-for-byte.

## Form template identifiers
J       → abstract JSON value
reqOk   → required-keyword predicate (List String → J → Bool)
-/

-- § Base JSON value
inductive J : Type where
  | null : J
  | bool : Bool → J
  | int  : Int  → J
  | frac : Int  → Nat → J   -- c / 10^(d+1), c % 10 ≠ 0 invariant
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § required predicate
/-- `reqOk ks j` holds iff every key in `ks` appears in `j` (non-objects: trivially true). -/
def reqOk (ks : List String) : J → Bool
  | .obj pairs => ks.all fun k => pairs.any (·.1 == k)
  | _          => true

-- § "required validation" (5 tests)

/-- present required property is valid -/
theorem req_present_valid :
    reqOk ["foo"] (.obj [("foo", .int 1)]) = true := by decide

/-- non-present required property is invalid -/
theorem req_absent_invalid :
    reqOk ["foo"] (.obj [("bar", .int 1)]) = false := by decide

/-- required ignores arrays -/
theorem req_ignores_arrays :
    reqOk ["foo"] (.arr []) = true := by decide

/-- required ignores strings -/
theorem req_ignores_strings :
    reqOk ["foo"] (.str "") = true := by decide

/-- required ignores other non-objects (integer) -/
theorem req_ignores_int :
    reqOk ["foo"] (.int 12) = true := by decide

-- § "required default validation" (1 test)

/-- not required by default: empty object is valid when no required keys -/
theorem req_default_empty_obj :
    reqOk [] (.obj []) = true := by decide

-- § "required with empty array" (1 test)

/-- property not required when required list is empty -/
theorem req_empty_array :
    reqOk [] (.obj []) = true := by decide

-- § "required with escaped characters" (2 tests)

/-- object with all escaped properties present is valid -/
theorem req_escaped_all_present :
    reqOk ["foo\nbar","foo\"bar","foo\\bar","foo\rbar","foo\tbar","foo\x0Cbar"]
      (.obj [ ("foo\nbar",  .int 1)
            , ("foo\"bar",  .int 1)
            , ("foo\\bar",  .int 1)
            , ("foo\rbar",  .int 1)
            , ("foo\tbar",  .int 1)
            , ("foo\x0Cbar",.int 1) ]) = true := by decide

/-- object with some escaped properties missing is invalid -/
theorem req_escaped_some_missing :
    reqOk ["foo\nbar","foo\"bar","foo\\bar","foo\rbar","foo\tbar","foo\x0Cbar"]
      (.obj [ ("foo\nbar", .str "1")
            , ("foo\"bar", .str "1") ]) = false := by decide

-- § "required properties whose names are Javascript object property names" (7 tests)

/-- required ignores arrays (JS names) -/
theorem req_js_ignores_arrays :
    reqOk ["__proto__","toString","constructor"] (.arr []) = true := by decide

/-- required ignores other non-objects (JS names, integer) -/
theorem req_js_ignores_int :
    reqOk ["__proto__","toString","constructor"] (.int 12) = true := by decide

/-- none of the properties mentioned → invalid -/
theorem req_js_none_present :
    reqOk ["__proto__","toString","constructor"] (.obj []) = false := by decide

/-- only __proto__ present → still invalid (missing two) -/
theorem req_js_proto_only :
    reqOk ["__proto__","toString","constructor"]
      (.obj [("__proto__", .str "foo")]) = false := by decide

/-- only toString present → still invalid -/
theorem req_js_tostring_only :
    reqOk ["__proto__","toString","constructor"]
      (.obj [("toString", .obj [("length", .int 37)])]) = false := by decide

/-- only constructor present → still invalid -/
theorem req_js_constructor_only :
    reqOk ["__proto__","toString","constructor"]
      (.obj [("constructor", .obj [("length", .int 37)])]) = false := by decide

/-- all three present → valid -/
theorem req_js_all_present :
    reqOk ["__proto__","toString","constructor"]
      (.obj [ ("__proto__",   .int 12)
            , ("toString",    .obj [("length", .str "foo")])
            , ("constructor", .int 37) ]) = true := by decide
