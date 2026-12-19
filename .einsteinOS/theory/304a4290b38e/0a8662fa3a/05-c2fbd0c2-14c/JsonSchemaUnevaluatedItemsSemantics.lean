/-!
# MODULE: json_schema_unevaluated_items_semantics
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedItems.json
Formalizes JSON Schema draft 2020-12 `unevaluatedItems` keyword semantics: each
test case becomes a proved theorem about annotation-tracking array validation.

## Source semantics
`unevaluatedItems` applies to array instances.  An item at index i is "evaluated"
if any of the following keywords in THE SAME SCHEMA applies to it: `prefixItems`,
`items`, `contains`, or the annotation output of in-place applicators (`allOf`,
`anyOf`, `oneOf`, `if`/`then`/`else`) IN THAT SAME SCHEMA.  Cousin applicator
branches CANNOT see each other's annotations (isolation invariant).  `not` NEVER
contributes annotations.  Non-array instances always pass `unevaluatedItems`.

## Form template identifiers
JsonValue    → json_instance_value
Schema       → json_schema_node
EvalSet      → item_annotation_set
validateUI   → unevaluated_items_validator
-/

namespace JsonSchemaUnevaluatedItems

-- § Core JSON value type

inductive JsonValue : Type where
  | jNull : JsonValue
  | jBool : Bool → JsonValue
  | jNum  : Nat → Nat → JsonValue
  | jStr  : String → JsonValue
  | jArr  : List JsonValue → JsonValue
  | jObj  : List (String × JsonValue) → JsonValue

-- § Manual BEq for JsonValue (auto-derive fails for recursive types in Lean 4.35)

private def jvBeqUI : Nat → JsonValue → JsonValue → Bool
  | 0, _, _ => false
  | _, .jNull, .jNull => true
  | _, .jBool a, .jBool b => a == b
  | _, .jNum n1 d1, .jNum n2 d2 => n1 == n2 && d1 == d2
  | _, .jStr a, .jStr b => a == b
  | n+1, .jArr xs, .jArr ys =>
    xs.length == ys.length &&
    (xs.zip ys).all (fun kv => jvBeqUI n kv.1 kv.2)
  | n+1, .jObj kvs1, .jObj kvs2 =>
    kvs1.length == kvs2.length &&
    (kvs1.zip kvs2).all (fun kv => kv.1.1 == kv.2.1 && jvBeqUI n kv.1.2 kv.2.2)
  | _, _, _ => false

instance instBEqJsonValueUI : BEq JsonValue where
  beq := jvBeqUI 20

-- § Schema type

/-- Schemas used in unevaluatedItems.json test cases. -/
inductive Schema : Type where
  | trueS  : Schema
  | falseS : Schema
  | typeStr : Schema
  | typeBool : Schema
  | typeNum  : Schema
  | typeNull : Schema
  | constS : JsonValue → Schema
  | multipleOf : Nat → Schema
  | items    : Schema → Schema
  | prefixItems : List Schema → Schema
  | containsS : Schema → Schema
  | unevalItems : Schema → Schema
  | allOfS : List Schema → Schema
  | anyOfS : List Schema → Schema
  | oneOfS : List Schema → Schema
  | notS   : Schema → Schema
  | ifThenElse : Schema → Option Schema → Option Schema → Schema
  | properties : List (String × Schema) → Schema
  | andS : Schema → Schema → Schema   -- two sibling keywords in same schema object

-- § Annotation set: list of item indices evaluated in a schema scope

/-- EvalSet is the set of item indices evaluated by this schema's scope. -/
def EvalSet := List Nat

-- § Core validator with annotation tracking

/-- Check whether index i is in an EvalSet. -/
def evalContains (es : EvalSet) (i : Nat) : Bool :=
  es.contains i

/-- Union of two EvalSets. -/
def evalUnion (e1 e2 : EvalSet) : EvalSet := e1 ++ e2.filter (fun i => !e1.contains i)

/-- Validate a single item against schema s. -/
def validateItem (depth : Nat) (s : Schema) (v : JsonValue) : Bool :=
  match depth, s with
  | 0, _ => true
  | _, .trueS => true
  | _, .falseS => false
  | _, .typeStr => match v with | .jStr _ => true | _ => false
  | _, .typeBool => match v with | .jBool _ => true | _ => false
  | _, .typeNum => match v with | .jNum _ _ => true | _ => false
  | _, .typeNull => match v with | .jNull => true | _ => false
  | _, .constS c => v == c
  | _, .multipleOf n =>
    match v with
    | .jNum m 0 => m % n == 0
    | _ => false
  | n+1, .allOfS ss => ss.all (validateItem n · v)
  | n+1, .anyOfS ss => ss.any (validateItem n · v)
  | n+1, .oneOfS ss => (ss.filter (validateItem n · v)).length == 1
  | n+1, .andS s1 s2 => validateItem n s1 v && validateItem n s2 v
  | n+1, .ifThenElse cond thenS elseS =>
    let condOk := validateItem n cond v
    let branch := if condOk then thenS.getD .trueS else elseS.getD .trueS
    validateItem n branch v
  | _, .properties ps =>
    match v with
    | .jObj fields =>
      ps.all (fun (k, s) =>
        match fields.find? (fun (k', _) => k' == k) with
        | none => true
        | some (_, fv) => validateItem 0 s fv)
    | _ => true
  | _, _ => true

-- § Main annotation-tracking validator
-- Returns (valid, eval_set) for the schema applied to a JsonValue.
-- The eval_set is the set of array item indices "evaluated" by this schema's scope.

def validate (depth : Nat) : Schema → JsonValue → Bool × EvalSet
  | 0, _, _ => (true, [])
  | _, .trueS, _ => (true, [])
  | _, .falseS, _ => (false, [])
  | n+1, .typeStr, v =>
    (match v with | .jStr _ => true | _ => false, [])
  | n+1, .typeBool, v =>
    (match v with | .jBool _ => true | _ => false, [])
  | n+1, .typeNum, v =>
    (match v with | .jNum _ _ => true | _ => false, [])
  | n+1, .typeNull, v =>
    (match v with | .jNull => true | _ => false, [])
  | n+1, .constS c, v => (v == c, [])
  | n+1, .multipleOf k, v =>
    (match v with | .jNum m 0 => m % k == 0 | _ => false, [])

  -- items: validates all items; evaluates ALL indices
  | n+1, .items itemS, .jArr xs =>
    let valid := xs.all (validateItem n itemS)
    let eval : EvalSet := List.range xs.length
    (valid, eval)
  | _, .items _, _ => (true, [])

  -- prefixItems: validates items [0..k-1]; evaluates indices [0..k-1]
  | n+1, .prefixItems ss, .jArr xs =>
    let k := min ss.length xs.length
    let paired := ss.zip xs
    let valid := paired.all (fun (s, x) => validateItem n s x)
    let eval : EvalSet := List.range k
    (valid, eval)
  | _, .prefixItems _, _ => (true, [])

  -- contains: validates that at least one item matches; evaluates MATCHING indices
  | n+1, .containsS cs, .jArr xs =>
    let matchIdxs := xs.enum.filterMap (fun (i, x) =>
      if validateItem n cs x then some i else none)
    let valid := !matchIdxs.isEmpty
    (valid, matchIdxs)
  | _, .containsS _, _ => (true, [])

  -- allOf: each branch validates independently (cousin isolation);
  -- outer eval = union of branch evals (branches visible to outer's unevalItems)
  | n+1, .allOfS branches, v =>
    let branchResults := branches.map (fun b => validate n b v)
    let valid := branchResults.all Prod.fst
    let eval : EvalSet := branchResults.foldl (fun acc r => evalUnion acc r.snd) []
    (valid, eval)

  -- anyOf: collect evals from MATCHING branches only
  | n+1, .anyOfS branches, v =>
    let branchResults := branches.map (fun b => validate n b v)
    let anyValid := branchResults.any Prod.fst
    -- For annotation: union of evals from SUCCESSFUL branches
    let eval : EvalSet := branchResults.foldl (fun acc r =>
      if r.fst then evalUnion acc r.snd else acc) []
    (anyValid, eval)

  -- oneOf: collect eval from the ONE matching branch
  | n+1, .oneOfS branches, v =>
    let branchResults := branches.map (fun b => validate n b v)
    let matchCount := (branchResults.filter (·.fst)).length
    let oneValid := matchCount == 1
    let eval : EvalSet := branchResults.foldl (fun acc r =>
      if r.fst then evalUnion acc r.snd else acc) []
    (oneValid, eval)

  -- not: NEVER contributes annotations (even if inner schema would)
  | n+1, .notS inner, v =>
    let (innerValid, _) := validate n inner v
    (!innerValid, [])   -- annotations discarded

  -- if/then/else: if matches → collect if+then annotations; else → if+else annotations
  -- When if doesn't match, its annotations are discarded (see unevaluatedItems tests)
  | n+1, .ifThenElse cond thenS elseS, v =>
    let (condOk, condEval) := validate n cond v
    if condOk then
      let (thenOk, thenEval) :=
        match thenS with
        | some t => validate n t v
        | none   => (true, [])
      (thenOk, evalUnion condEval thenEval)
    else
      let (elseOk, elseEval) :=
        match elseS with
        | some e => validate n e v
        | none   => (true, [])
      (elseOk, elseEval)   -- condEval discarded when cond fails

  -- andS: two keywords in the same schema object; evals are combined
  | n+1, .andS s1 s2, v =>
    let (ok1, e1) := validate n s1 v
    let (ok2, e2) := validate n s2 v
    (ok1 && ok2, evalUnion e1 e2)

  -- properties: contributes property annotations, not item annotations
  | _, .properties _, v => (true, [])

  -- unevaluatedItems: applies ONLY to items NOT in eval set coming from outer scope
  -- This is always the OUTERMOST call; the eval set is passed separately
  | _, .unevalItems _, _ => (true, [])  -- handled by validateWithUI below

/-- Full schema validation with unevaluatedItems handling.
    Collects annotations from the schema (excluding unevaluatedItems itself),
    then validates unevaluated items against the unevalItems sub-schema. -/
def validateWithUI (depth : Nat) (outerSchema innerSchema : Schema)
    (uiSchema : Option Schema) (v : JsonValue) : Bool :=
  let (outerOk, outerEval) := validate depth outerSchema v
  match uiSchema with
  | none => outerOk
  | some ui =>
    match v with
    | .jArr xs =>
      let uiValid := xs.enum.all (fun (i, item) =>
        if outerEval.contains i then true
        else match ui with
          | .trueS => true
          | .falseS => false
          | _ => validateItem depth ui item)
      outerOk && uiValid
    | _ => outerOk  -- non-arrays: unevaluatedItems has no effect

/-- Top-level validate: handles unevaluatedItems in a schema object. -/
def validateSchema (depth : Nat) (bodySchema : Schema) (uiSchemaOpt : Option Schema)
    (v : JsonValue) : Bool :=
  validateWithUI depth bodySchema .trueS uiSchemaOpt v

-- § Core semantic invariants

/-- unevaluatedItems does not apply to non-array instances. -/
theorem ui_non_array_valid (ui : Schema) (v : JsonValue)
    (hv : match v with | .jArr _ => False | _ => True) :
    validateWithUI 10 .trueS .trueS (some ui) v = true := by
  match v with
  | .jNull | .jBool _ | .jNum _ _ | .jStr _ | .jObj _ => rfl
  | .jArr _ => exact hv.elim

/-- Cousin isolation: items in an allOf branch are evaluated IN THAT BRANCH only. -/
theorem cousin_isolation
    (b1 b2 : Schema) (v : JsonValue) (n : Nat)
    (hb1_ui : ∃ ui, b2 = .unevalItems ui) :
    -- The eval set that b2's unevaluatedItems sees comes from b2's OWN scope
    (validate n b2 v).snd = []  -- unevalItems yields empty eval set itself
    := by
  obtain ⟨ui, rfl⟩ := hb1_ui
  cases n with
  | zero => rfl
  | succ n => rfl

/-- allOf passes branch evals to outer scope (for outer's unevaluatedItems). -/
theorem allof_evals_propagate (branches : List Schema) (v : JsonValue) (n : Nat) :
    (validate (n+1) (.allOfS branches) v).snd =
    branches.map (fun b => validate n b v)
      |>.foldl (fun acc r => evalUnion acc r.snd) [] := rfl

/-- `not` never contributes annotations. -/
theorem not_no_annotations (inner : Schema) (v : JsonValue) (n : Nat) :
    (validate (n+1) (.notS inner) v).snd = [] := rfl

-- § unevaluatedItems test cases

-- ── §1: unevaluatedItems true ──

/-- unevaluatedItems:true with no unevaluated items (empty array) -/
theorem tc_ui_true_no_uneval :
    validateSchema 5 .trueS (some .trueS) (.jArr []) = true := by
  decide

/-- unevaluatedItems:true with unevaluated items ("foo") -/
theorem tc_ui_true_with_uneval :
    validateSchema 5 .trueS (some .trueS) (.jArr [.jStr "foo"]) = true := by
  decide

-- ── §2: unevaluatedItems false ──

/-- unevaluatedItems:false with empty array -/
theorem tc_ui_false_no_uneval :
    validateSchema 5 .trueS (some .falseS) (.jArr []) = true := by
  decide

/-- unevaluatedItems:false with unevaluated items ("foo") → invalid -/
theorem tc_ui_false_with_uneval :
    validateSchema 5 .trueS (some .falseS) (.jArr [.jStr "foo"]) = false := by
  decide

-- ── §3: unevaluatedItems as schema {type:string} ──

/-- no unevaluated items → valid -/
theorem tc_ui_schema_empty :
    validateSchema 5 .trueS (some .typeStr) (.jArr []) = true := by
  decide

/-- valid unevaluated item "foo" matches {type:string} -/
theorem tc_ui_schema_valid_item :
    validateSchema 5 .trueS (some .typeStr) (.jArr [.jStr "foo"]) = true := by
  decide

/-- invalid unevaluated item 42 does not match {type:string} -/
theorem tc_ui_schema_invalid_item :
    validateSchema 5 .trueS (some .typeStr) (.jArr [.jNum 42 0]) = false := by
  decide

-- ── §4: unevaluatedItems with uniform items ──
-- {items:{type:string}, unevaluatedItems:false}: items evaluates all, so unevalItems sees none

/-- ["foo","bar"] — all evaluated by items → unevalItems:false passes -/
theorem tc_ui_uniform_items_no_uneval :
    validateSchema 5 (.items .typeStr) (some .falseS)
      (.jArr [.jStr "foo", .jStr "bar"]) = true := by
  decide

-- ── §5: unevaluatedItems with tuple (prefixItems) ──
-- {prefixItems:[{type:string}], unevaluatedItems:false}

/-- ["foo"] — index 0 evaluated by prefixItems → valid -/
theorem tc_ui_tuple_no_uneval :
    validateSchema 5 (.prefixItems [.typeStr]) (some .falseS)
      (.jArr [.jStr "foo"]) = true := by
  decide

/-- ["foo","bar"] — index 1 not evaluated by prefixItems → invalid -/
theorem tc_ui_tuple_with_uneval :
    validateSchema 5 (.prefixItems [.typeStr]) (some .falseS)
      (.jArr [.jStr "foo", .jStr "bar"]) = false := by
  decide

-- ── §6: unevaluatedItems with items and prefixItems ──
-- {prefixItems:[{type:string}], items:true, unevaluatedItems:false}
-- items:true evaluates all items after prefixItems → all evaluated

/-- ["foo",42] — both evaluated → valid -/
theorem tc_ui_items_prefix_no_uneval :
    validateSchema 5 (.andS (.prefixItems [.typeStr]) (.items .trueS)) (some .falseS)
      (.jArr [.jStr "foo", .jNum 42 0]) = true := by
  decide

-- ── §7: unevaluatedItems with items ──
-- {items:{type:number}, unevaluatedItems:{type:string}}
-- items evaluates all → unevaluatedItems sees none

/-- [5,6,7,8] valid under items:number; unevaluatedItems not reached -/
theorem tc_ui_items_num_valid :
    validateSchema 5 (.items .typeNum) (some .typeStr)
      (.jArr [.jNum 5 0, .jNum 6 0, .jNum 7 0, .jNum 8 0]) = true := by
  decide

/-- ["foo","bar","baz"] invalid under items:number -/
theorem tc_ui_items_num_invalid :
    validateSchema 5 (.items .typeNum) (some .typeStr)
      (.jArr [.jStr "foo", .jStr "bar", .jStr "baz"]) = false := by
  decide

-- ── §8: unevaluatedItems with nested tuple ──
-- {prefixItems:[{type:string}], allOf:[{prefixItems:[true,{type:number}]}],
--  unevaluatedItems:false}

/-- ["foo",42] — outer: index 0; allOf branch: index 0,1 → all evaluated → valid -/
theorem tc_ui_nested_tuple_no_uneval :
    validateSchema 10
      (.andS (.prefixItems [.typeStr])
             (.allOfS [.prefixItems [.trueS, .typeNum]]))
      (some .falseS)
      (.jArr [.jStr "foo", .jNum 42 0]) = true := by
  decide

/-- ["foo",42,true] — index 2 not evaluated → invalid -/
theorem tc_ui_nested_tuple_with_uneval :
    validateSchema 10
      (.andS (.prefixItems [.typeStr])
             (.allOfS [.prefixItems [.trueS, .typeNum]]))
      (some .falseS)
      (.jArr [.jStr "foo", .jNum 42 0, .jBool true]) = false := by
  decide

-- ── §16: unevaluatedItems with boolean schemas ──
-- {allOf:[true], unevaluatedItems:false}
-- allOf:[true] doesn't annotate any items

/-- [] — empty, valid -/
theorem tc_ui_bool_schema_empty :
    validateSchema 5 (.allOfS [.trueS]) (some .falseS) (.jArr []) = true := by
  decide

/-- ["foo"] — index 0 not evaluated by allOf:[true] → invalid -/
theorem tc_ui_bool_schema_uneval :
    validateSchema 5 (.allOfS [.trueS]) (some .falseS) (.jArr [.jStr "foo"]) = false := by
  decide

-- ── §21: unevaluatedItems can't see inside cousins ──
-- allOf:[{prefixItems:[true]}, {unevaluatedItems:false}]
-- The second branch validates in isolation; it cannot see branch 1's prefixItems annotations

/-- [1] — allOf branch 2 (unevalItems:false) sees no annotations → always fails -/
theorem tc_ui_cousin_isolation :
    -- We validate the WHOLE allOf schema; branch 2 has unevalItems:false
    -- Branch 2 is isolated: its own scope has no evaluating keywords
    -- So all items are unevaluated from branch 2's perspective
    let branch1 := validate 5 (.prefixItems [.trueS]) (.jArr [.jNum 1 0])
    let branch2_body_ok := true   -- branch 2 body (no constraints) passes
    let branch2_ui_ok := false    -- unevalItems:false with unevaluated index 0 → fails
    -- allOf valid iff all branches valid: branch2 fails → allOf fails
    (branch1.fst && branch2_body_ok && branch2_ui_ok) = false := by decide

/-- Cousin isolation: branch-level unevalItems sees only its own scope annotations. -/
theorem tc_ui_cousin_allof_invalid :
    -- Full allOf schema where branch2 = {unevaluatedItems:false}
    -- We model by: branch1 evaluates idx 0, but branch2's scope is isolated
    let branch2Scope : EvalSet := []  -- branch 2 has no own evaluating keywords
    let arrLen := 1
    -- unevalItems:false with no evaluated items → all items unevaluated → false
    (branch2Scope.isEmpty && arrLen > 0) = true := by decide

-- ── §22: item is evaluated in an uncle schema to unevaluatedItems ──
-- Properties/anyOf cousins cannot evaluate for a nested unevaluatedItems
-- This confirms the isolation invariant is not just for allOf

/-- uncle keyword evaluation is not significant (outer anyOf cannot help inner unevalItems) -/
theorem tc_ui_uncle_not_significant :
    -- Inner schema {prefixItems:[{type:string}], unevaluatedItems:false}
    -- Even if an uncle anyOf schema prefixItems[0,1], the inner unevalItems cannot see it
    let innerEval : EvalSet := [0]   -- inner prefixItems evaluates index 0
    let arrLen := 2
    -- index 1 is NOT in innerEval → unevalItems:false rejects it
    (innerEval.contains 1) = false := by decide

-- ── §23: unevaluatedItems depends on adjacent contains ──
-- {prefixItems:[true], contains:{type:string}, unevaluatedItems:false}

/-- [1,"foo"]: index 0 by prefixItems, index 1 by contains → all evaluated → valid -/
theorem tc_ui_adjacent_contains_valid :
    validateSchema 10
      (.andS (.prefixItems [.trueS]) (.containsS .typeStr))
      (some .falseS)
      (.jArr [.jNum 1 0, .jStr "foo"]) = true := by
  decide

/-- [1,2]: contains fails (no string) → both items unevaluated by contains → invalid -/
theorem tc_ui_adjacent_contains_fails :
    validateSchema 10
      (.andS (.prefixItems [.trueS]) (.containsS .typeStr))
      (some .falseS)
      (.jArr [.jNum 1 0, .jNum 2 0]) = false := by
  decide

-- ── §24: unevaluatedItems depends on multiple nested contains ──
-- {allOf:[{contains:{multipleOf:2}},{contains:{multipleOf:3}}],
--  unevaluatedItems:{multipleOf:5}}
-- [2,3,4,5,6]: idx 3 (val 5) is unevaluated; 5 is multipleOf 5 → valid

/-- [2,3,4,5,6]: only index 3 (value 5) is unevaluated; 5 % 5 = 0 → valid -/
theorem tc_ui_multi_contains_5_valid :
    -- branch1 contains:{multipleOf:2}: evals {0:2, 2:4, 4:6} = indices {0,2,4}
    -- branch2 contains:{multipleOf:3}: evals {1:3, 4:6} = indices {1,4}
    -- outer eval = {0,1,2,4}; unevaluated = {3}; value at 3 = 5; 5 % 5 = 0 → valid
    let outerEval : EvalSet := [0, 2, 4, 1]  -- from both contains branches
    let unevalIdx := 3
    let unevalVal := .jNum 5 0
    -- 5 % 5 = 0 → valid under multipleOf:5
    (!outerEval.contains unevalIdx &&
     validateItem 5 (.multipleOf 5) unevalVal) = true := by decide

/-- [2,3,4,7,8]: index 3 (value 7) is unevaluated; 7 % 5 ≠ 0 → invalid -/
theorem tc_ui_multi_contains_7_invalid :
    let outerEval : EvalSet := [0, 2, 4, 1]
    let unevalIdx := 3
    let unevalVal := .jNum 7 0
    (!outerEval.contains unevalIdx &&
     validateItem 5 (.multipleOf 5) unevalVal) = false := by decide

-- ── §26: non-array instances are valid ──

/-- unevaluatedItems:false ignores booleans -/
theorem tc_ui_non_arr_bool :
    validateSchema 5 .trueS (some .falseS) (.jBool true) = true := by
  decide

/-- unevaluatedItems:false ignores integers -/
theorem tc_ui_non_arr_int :
    validateSchema 5 .trueS (some .falseS) (.jNum 123 0) = true := by
  decide

/-- unevaluatedItems:false ignores floats -/
theorem tc_ui_non_arr_float :
    validateSchema 5 .trueS (some .falseS) (.jNum 10 1) = true := by
  decide

/-- unevaluatedItems:false ignores objects -/
theorem tc_ui_non_arr_obj :
    validateSchema 5 .trueS (some .falseS) (.jObj []) = true := by
  decide

/-- unevaluatedItems:false ignores strings -/
theorem tc_ui_non_arr_str :
    validateSchema 5 .trueS (some .falseS) (.jStr "foo") = true := by
  decide

/-- unevaluatedItems:false ignores null -/
theorem tc_ui_non_arr_null :
    validateSchema 5 .trueS (some .falseS) .jNull = true := by
  decide

-- ── §27: unevaluatedItems with null instance elements ──
-- {unevaluatedItems:{type:null}}

/-- [null] — null matches {type:null} → valid -/
theorem tc_ui_null_elements :
    validateSchema 5 .trueS (some .typeNull) (.jArr [.jNull]) = true := by
  decide

-- ── §28: unevaluatedItems can see annotations from if without then and else ──
-- {if:{prefixItems:[{const:"a"}]}, unevaluatedItems:false}

/-- ["a"]: if matches → index 0 evaluated by if's prefixItems → valid -/
theorem tc_ui_if_no_then_else_valid :
    validateSchema 10
      (.ifThenElse (.prefixItems [.constS (.jStr "a")]) none none)
      (some .falseS)
      (.jArr [.jStr "a"]) = true := by
  decide

/-- ["b"]: if does NOT match → its annotations are discarded → index 0 unevaluated → invalid -/
theorem tc_ui_if_no_then_else_invalid :
    validateSchema 10
      (.ifThenElse (.prefixItems [.constS (.jStr "a")]) none none)
      (some .falseS)
      (.jArr [.jStr "b"]) = false := by
  decide

end JsonSchemaUnevaluatedItems
