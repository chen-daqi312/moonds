/-!
# MODULE: dependent_required
SOURCES: internal/jsonschema/testdata/draft2020-12/dependentRequired.json
JSON Schema `dependentRequired` keyword: if a trigger property is present in an
object instance, then all listed dependent properties must also be present.

## Source semantics
- dependentRequired: {bar: [foo]} means: bar ∈ keys(obj) → foo ∈ keys(obj)
- Non-object instances always pass (keyword only applies to objects)
- Empty dependent list: bar present ⇒ nothing required (always valid)
- Multiple dependents: all listed keys must be present if the trigger is

## Form template identifiers
depReqValid  → Validator.DependentRequired
trigger      → dependency trigger key (string)
required     → list of keys that must co-occur with trigger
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


-- § Dependent-required validation

/-- `depReqValid deps data`: for each (trigger, required) pair, if the trigger key
    is present in `data`, all keys in `required` must also be present. -/
def depReqValid (deps : List (String × List String)) (data : J) : Bool :=
  match data with
  | .obj kvs =>
      let keys := kvs.map (·.1)
      deps.all fun (trigger, req) =>
        !(keys.contains trigger) || req.all (keys.contains)
  | _ => true  -- non-objects always pass

-- § Tests: single dependency  {dependentRequired: {bar: [foo]}}

private def sch1 : List (String × List String) := [("bar", ["foo"])]

/-- neither — no properties present, valid -/
theorem depReq_single_neither_valid :
    depReqValid sch1 (J.obj []) = true := by decide

/-- nondependant — only foo present, bar not triggered -/
theorem depReq_single_nondependant_valid :
    depReqValid sch1 (J.obj [("foo", J.int 1)]) = true := by decide

/-- with dependency — both foo and bar present -/
theorem depReq_single_withDep_valid :
    depReqValid sch1 (J.obj [("foo", J.int 1), ("bar", J.int 2)]) = true := by decide

/-- missing dependency — bar present but foo absent -/
theorem depReq_single_missingDep_invalid :
    depReqValid sch1 (J.obj [("bar", J.int 2)]) = false := by decide

/-- ignores arrays -/
theorem depReq_single_ignoresArrays :
    depReqValid sch1 (J.arr [J.str "bar"]) = true := by decide

/-- ignores strings -/
theorem depReq_single_ignoresStrings :
    depReqValid sch1 (J.str "foobar") = true := by decide

/-- ignores other non-objects -/
theorem depReq_single_ignoresNonObjects :
    depReqValid sch1 (J.int 12) = true := by decide

-- § Tests: empty dependents  {dependentRequired: {bar: []}}

private def sch2 : List (String × List String) := [("bar", [])]

/-- empty object -/
theorem depReq_empty_emptyObj_valid :
    depReqValid sch2 (J.obj []) = true := by decide

/-- object with one property — bar triggers nothing -/
theorem depReq_empty_barPresent_valid :
    depReqValid sch2 (J.obj [("bar", J.int 2)]) = true := by decide

/-- non-object is valid -/
theorem depReq_empty_nonObject_valid :
    depReqValid sch2 (J.int 1) = true := by decide

-- § Tests: multiple dependents required  {dependentRequired: {quux: [foo, bar]}}

private def sch3 : List (String × List String) := [("quux", ["foo", "bar"])]

/-- neither — no quux, nothing triggered -/
theorem depReq_multi_neither_valid :
    depReqValid sch3 (J.obj []) = true := by decide

/-- nondependants — foo and bar present, quux not triggered -/
theorem depReq_multi_nondependants_valid :
    depReqValid sch3 (J.obj [("foo", J.int 1), ("bar", J.int 2)]) = true := by decide

/-- with dependencies — all three present -/
theorem depReq_multi_withDeps_valid :
    depReqValid sch3 (J.obj [("foo", J.int 1), ("bar", J.int 2), ("quux", J.int 3)]) = true := by decide

/-- missing dependency — quux + foo but no bar -/
theorem depReq_multi_missingDep_invalid :
    depReqValid sch3 (J.obj [("foo", J.int 1), ("quux", J.int 2)]) = false := by decide

/-- missing other dependency — quux + bar but no foo -/
theorem depReq_multi_missingOtherDep_invalid :
    depReqValid sch3 (J.obj [("bar", J.int 1), ("quux", J.int 2)]) = false := by decide

/-- missing both dependencies — only quux present -/
theorem depReq_multi_missingBothDeps_invalid :
    depReqValid sch3 (J.obj [("quux", J.int 1)]) = false := by decide

-- § Tests: dependencies with escaped characters
-- Keys contain literal \n, \r, \", '

private def sch4 : List (String × List String) :=
  [("foo\nbar", ["foo\rbar"]), ("foo\"bar", ["foo'bar"])]

/-- CRLF — foo\nbar triggers foo\rbar, both present -/
theorem depReq_escaped_crlf_valid :
    depReqValid sch4 (J.obj [("foo\nbar", J.int 1), ("foo\rbar", J.int 2)]) = true := by decide

/-- quoted quotes — foo"bar triggers foo'bar, both present -/
theorem depReq_escaped_quotedQuotes_valid :
    depReqValid sch4 (J.obj [("foo'bar", J.int 1), ("foo\"bar", J.int 2)]) = true := by decide

/-- CRLF missing dependent — foo\nbar present but foo\rbar absent -/
theorem depReq_escaped_crlfMissingDep_invalid :
    depReqValid sch4 (J.obj [("foo\nbar", J.int 1), ("foo", J.int 2)]) = false := by decide

/-- quoted quotes missing dependent — foo"bar present but foo'bar absent -/
theorem depReq_escaped_quotedMissingDep_invalid :
    depReqValid sch4 (J.obj [("foo\"bar", J.int 2)]) = false := by decide
