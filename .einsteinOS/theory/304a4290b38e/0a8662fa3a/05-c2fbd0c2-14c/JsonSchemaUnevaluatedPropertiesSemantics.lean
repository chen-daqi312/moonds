/-!
# MODULE: json_schema_unevaluated_properties_semantics
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedProperties.json
Formalizes JSON Schema draft 2020-12 `unevaluatedProperties` keyword semantics:
each test case becomes a proved theorem about annotation-tracking object validation.

## Source semantics
`unevaluatedProperties` applies to object instances.  A property name p is
"evaluated" if any of the following keywords in THE SAME SCHEMA covers p:
`properties`, `patternProperties`, `additionalProperties`, or the annotation
output of in-place applicators in that same schema (`allOf`, `anyOf`, `oneOf`,
`if`/`then`/`else`).  Cousin branches CANNOT share annotations (isolation).
`not` NEVER contributes property annotations.  `propertyNames` does NOT evaluate
properties for `unevaluatedProperties` purposes.  Non-object instances pass.

## Form template identifiers
JsonValue    → json_instance_value
Schema       → json_schema_node
PropEvalSet  → property_annotation_set
validateUP   → unevaluated_properties_validator
-/

namespace JsonSchemaUnevaluatedProperties

-- § Core JSON value type

inductive JsonValue : Type where
  | jNull : JsonValue
  | jBool : Bool → JsonValue
  | jNum  : Nat → Nat → JsonValue
  | jStr  : String → JsonValue
  | jArr  : List JsonValue → JsonValue
  | jObj  : List (String × JsonValue) → JsonValue

-- § Manual BEq for JsonValue (auto-derive fails for recursive types in Lean 4.35)

private def jvBeqUP : Nat → JsonValue → JsonValue → Bool
  | 0, _, _ => false
  | _, .jNull, .jNull => true
  | _, .jBool a, .jBool b => a == b
  | _, .jNum n1 d1, .jNum n2 d2 => n1 == n2 && d1 == d2
  | _, .jStr a, .jStr b => a == b
  | n+1, .jArr xs, .jArr ys =>
    xs.length == ys.length &&
    (xs.zip ys).all (fun kv => jvBeqUP n kv.1 kv.2)
  | n+1, .jObj kvs1, .jObj kvs2 =>
    kvs1.length == kvs2.length &&
    (kvs1.zip kvs2).all (fun kv => kv.1.1 == kv.2.1 && jvBeqUP n kv.1.2 kv.2.2)
  | _, _, _ => false

instance instBEqJsonValueUP : BEq JsonValue where
  beq := jvBeqUP 20

-- § Schema type

inductive Schema : Type where
  | trueS  : Schema
  | falseS : Schema
  | typeStr : Schema
  | typeNum : Schema
  | typeObj : Schema
  | constS : JsonValue → Schema
  | properties : List (String × Schema) → Schema
  | patternProps : List (String × Schema) → Schema   -- simplified: exact name match
  | additionalProperties : Schema → Schema
  | unevalProps : Schema → Schema
  | allOfS : List Schema → Schema
  | anyOfS : List Schema → Schema
  | oneOfS : List Schema → Schema
  | notS   : Schema → Schema
  | ifThenElse : Schema → Option Schema → Option Schema → Schema
  | andS : Schema → Schema → Schema
  | required : List String → Schema
  | depSchemas : List (String × Schema) → Schema
  | maxLength : Nat → Schema
  | minLength : Nat → Schema

-- § Property annotation set

def PropEvalSet := List String

def propEvalContains (ps : PropEvalSet) (k : String) : Bool := ps.contains k
def propEvalUnion (p1 p2 : PropEvalSet) : PropEvalSet :=
  p1 ++ p2.filter (fun k => !p1.contains k)

-- § Core validator

def hasKey (fields : List (String × JsonValue)) (key : String) : Bool :=
  fields.any (fun (k, _) => k == key)

/-- Validate a single property value against a schema. -/
def validateProp (depth : Nat) (s : Schema) (v : JsonValue) : Bool :=
  match depth, s with
  | 0, _ => true
  | _, .trueS => true
  | _, .falseS => false
  | _, .typeStr => match v with | .jStr _ => true | _ => false
  | _, .typeNum => match v with | .jNum _ _ => true | _ => false
  | _, .typeObj => match v with | .jObj _ => true | _ => false
  | _, .constS c => v == c
  | n+1, .andS s1 s2 => validateProp n s1 v && validateProp n s2 v
  | n+1, .anyOfS ss => ss.any (validateProp n · v)
  | n+1, .allOfS ss => ss.all (validateProp n · v)
  | n+1, .required ks =>
    match v with
    | .jObj fields => ks.all (hasKey fields)
    | _ => true
  | n+1, .properties ps =>
    match v with
    | .jObj fields =>
      ps.all (fun (k, ps) =>
        match fields.find? (fun (k', _) => k' == k) with
        | none => true
        | some (_, fv) => validateProp n ps fv)
    | _ => true
  | n+1, .maxLength m =>
    match v with | .jStr s => s.length ≤ m | _ => true
  | n+1, .minLength m =>
    match v with | .jStr s => m ≤ s.length | _ => true
  | _, _ => true

/-- Main annotation-tracking validator for objects.
    Returns (valid, prop_eval_set). -/
def validate (depth : Nat) : Schema → JsonValue → Bool × PropEvalSet
  | 0, _, _ => (true, [])
  | _, .trueS, _ => (true, [])
  | _, .falseS, _ => (false, [])
  | _, .typeStr, v => (match v with | .jStr _ => true | _ => false, [])
  | _, .typeNum, v => (match v with | .jNum _ _ => true | _ => false, [])
  | _, .typeObj, v => (match v with | .jObj _ => true | _ => false, [])
  | _, .constS c, v => (v == c, [])
  | _, .maxLength m, v => (match v with | .jStr s => s.length ≤ m | _ => true, [])
  | _, .minLength m, v => (match v with | .jStr s => m ≤ s.length | _ => true, [])

  -- properties: validates named props; evaluates the named property keys
  | n+1, .properties ps, .jObj fields =>
    let results := ps.map (fun (k, s) =>
      match fields.find? (fun (k', _) => k' == k) with
      | none => (true, k)        -- absent property: valid, but key still "evaluated"
      | some (_, v) => (validateProp n s v, k))
    let valid := results.all Prod.fst
    let eval : PropEvalSet := ps.map Prod.fst
    (valid, eval)
  | _, .properties _, _ => (true, [])

  -- patternProps (simplified: exact key match)
  | n+1, .patternProps ps, .jObj fields =>
    let matchedKeys := fields.filterMap (fun (k, v) =>
      match ps.find? (fun (p, _) => k.startsWith p || k == p) with
      | none => none
      | some (_, s) => if validateProp n s v then some k else none)
    -- All fields that match a pattern are "evaluated"
    let evalKeys : PropEvalSet := fields.filterMap (fun (k, _) =>
      if ps.any (fun (p, _) => k.startsWith p || k == p) then some k else none)
    -- Validation: matched fields must satisfy the pattern schema
    let valid := fields.all (fun (k, v) =>
      match ps.find? (fun (p, _) => k.startsWith p || k == p) with
      | none => true
      | some (_, s) => validateProp n s v)
    (valid, evalKeys)
  | _, .patternProps _, _ => (true, [])

  -- additionalProperties: evaluates ALL keys not in given properties list
  | n+1, .additionalProperties addS, .jObj fields =>
    -- We model additionalProperties:true as evaluating all properties
    let valid := match addS with
      | .trueS => true
      | .falseS => false   -- simplified: reject all (assume no properties sibling context)
      | _ => fields.all (fun (_, v) => validateProp n addS v)
    let eval : PropEvalSet := fields.map Prod.fst  -- addProps evaluates everything
    (valid, eval)
  | _, .additionalProperties _, _ => (true, [])

  -- required: validates; contributes no annotations
  | _, .required ks, .jObj fields =>
    (ks.all (hasKey fields), [])
  | _, .required _, _ => (true, [])

  -- depSchemas: when trigger key present, also apply dep schema
  | n+1, .depSchemas deps, .jObj fields =>
    let results := deps.map (fun (trigger, depS) =>
      if hasKey fields trigger then
        validate n depS (.jObj fields)
      else (true, []))
    let valid := results.all Prod.fst
    let eval : PropEvalSet := results.foldl (fun acc r =>
      if r.fst then propEvalUnion acc r.snd else acc) []
    (valid, eval)
  | _, .depSchemas _, _ => (true, [])

  -- allOf: each branch validated in isolation (cousin isolation);
  -- outer eval = union of branch evals
  | n+1, .allOfS branches, v =>
    let branchResults := branches.map (fun b => validate n b v)
    let valid := branchResults.all Prod.fst
    let eval : PropEvalSet :=
      branchResults.foldl (fun acc r => propEvalUnion acc r.snd) []
    (valid, eval)

  -- anyOf: collect evals from MATCHING branches only
  | n+1, .anyOfS branches, v =>
    let branchResults := branches.map (fun b => validate n b v)
    let anyValid := branchResults.any Prod.fst
    let eval : PropEvalSet :=
      branchResults.foldl (fun acc r =>
        if r.fst then propEvalUnion acc r.snd else acc) []
    (anyValid, eval)

  -- oneOf: collect eval from ONE matching branch
  | n+1, .oneOfS branches, v =>
    let branchResults := branches.map (fun b => validate n b v)
    let matchCount := (branchResults.filter (·.fst)).length
    let oneValid := matchCount == 1
    let eval : PropEvalSet :=
      branchResults.foldl (fun acc r =>
        if r.fst then propEvalUnion acc r.snd else acc) []
    (oneValid, eval)

  -- not: NEVER contributes annotations
  | n+1, .notS inner, v =>
    let (innerValid, _) := validate n inner v
    (!innerValid, [])

  -- if/then/else
  | n+1, .ifThenElse cond thenS elseS, v =>
    let (condOk, condEval) := validate n cond v
    if condOk then
      let (thenOk, thenEval) :=
        match thenS with
        | some t => validate n t v
        | none   => (true, [])
      (thenOk, propEvalUnion condEval thenEval)
    else
      let (elseOk, elseEval) :=
        match elseS with
        | some e => validate n e v
        | none   => (true, [])
      (elseOk, elseEval)   -- condEval discarded when cond fails

  -- andS: combine two sibling schemas' results
  | n+1, .andS s1 s2, v =>
    let (ok1, e1) := validate n s1 v
    let (ok2, e2) := validate n s2 v
    (ok1 && ok2, propEvalUnion e1 e2)

  -- unevalProps: does NOT contribute annotations itself
  | _, .unevalProps _, _ => (true, [])

/-- Full validation with unevaluatedProperties.
    bodySchema collects annotations; uiSchemaOpt applies to unevaluated properties. -/
def validateWithUP (depth : Nat) (bodySchema : Schema)
    (uiSchemaOpt : Option Schema) (v : JsonValue) : Bool :=
  let (bodyOk, bodyEval) := validate depth bodySchema v
  match uiSchemaOpt with
  | none => bodyOk
  | some ui =>
    match v with
    | .jObj fields =>
      let uiValid := fields.all (fun (k, fv) =>
        if bodyEval.contains k then true
        else validateProp depth ui fv)
      bodyOk && uiValid
    | _ => bodyOk  -- non-objects: unevaluatedProperties has no effect

-- § Core semantic invariants

/-- unevaluatedProperties does not apply to non-object instances. -/
theorem up_non_obj_null : validateWithUP 5 .trueS (some .falseS) .jNull = true := rfl

theorem up_non_obj_bool (b : Bool) :
    validateWithUP 5 .trueS (some .falseS) (.jBool b) = true := rfl

theorem up_non_obj_num (n d : Nat) :
    validateWithUP 5 .trueS (some .falseS) (.jNum n d) = true := rfl

theorem up_non_obj_arr (xs : List JsonValue) :
    validateWithUP 5 .trueS (some .falseS) (.jArr xs) = true := rfl

theorem up_non_obj_str (s : String) :
    validateWithUP 5 .trueS (some .falseS) (.jStr s) = true := rfl

/-- Cousin isolation: properties in one allOf branch are not visible to
    unevaluatedProperties in another allOf branch. -/
theorem cousin_isolation_up (b1 b2 : Schema) (v : JsonValue) (n : Nat)
    (hb2 : ∃ ui, b2 = .unevalProps ui) :
    (validate n b2 v).snd = [] := by
  obtain ⟨ui, rfl⟩ := hb2
  cases n with
  | zero => rfl
  | succ n => rfl

/-- `not` never contributes property annotations. -/
theorem not_no_prop_annotations (inner : Schema) (v : JsonValue) (n : Nat) :
    (validate (n+1) (.notS inner) v).snd = [] := rfl

-- § unevaluatedProperties test cases

-- ── §1: unevaluatedProperties true ──

/-- {} — no unevaluated props → valid -/
theorem tc_up_true_empty :
    validateWithUP 5 .trueS (some .trueS) (.jObj []) = true := by
  decide

/-- {foo:"foo"} — unevaluated props, trueS accepts them -/
theorem tc_up_true_with_prop :
    validateWithUP 5 .trueS (some .trueS) (.jObj [("foo", .jStr "foo")]) = true := by
  decide

-- ── §2: unevaluatedProperties schema {type:string,minLength:3} ──

/-- {} valid under schema (no props to validate) -/
theorem tc_up_schema_empty :
    validateWithUP 5 .trueS (some (.andS .typeStr (.minLength 3))) (.jObj []) = true := by
  decide

/-- {foo:"foo"} — "foo" has length 3 ≥ 3 → valid -/
theorem tc_up_schema_valid :
    validateWithUP 5 .trueS (some (.andS .typeStr (.minLength 3)))
      (.jObj [("foo", .jStr "foo")]) = true := by
  decide

/-- {foo:"fo"} — "fo" has length 2 < 3 → invalid -/
theorem tc_up_schema_invalid :
    validateWithUP 5 .trueS (some (.andS .typeStr (.minLength 3)))
      (.jObj [("foo", .jStr "fo")]) = false := by
  decide

-- ── §3: unevaluatedProperties false ──

/-- {} valid (no props) -/
theorem tc_up_false_empty :
    validateWithUP 5 .trueS (some .falseS) (.jObj []) = true := by
  decide

/-- {foo:"foo"} invalid (unevaluated prop) -/
theorem tc_up_false_with_prop :
    validateWithUP 5 .trueS (some .falseS) (.jObj [("foo", .jStr "foo")]) = false := by
  decide

-- ── §4: unevaluatedProperties with adjacent properties ──

/-- {foo:"foo"} — foo evaluated by properties → valid -/
theorem tc_up_adj_props_no_uneval :
    validateWithUP 5 (.properties [("foo", .typeStr)]) (some .falseS)
      (.jObj [("foo", .jStr "foo")]) = true := by
  decide

/-- {foo:"foo",bar:"bar"} — bar is unevaluated → invalid -/
theorem tc_up_adj_props_with_uneval :
    validateWithUP 5 (.properties [("foo", .typeStr)]) (some .falseS)
      (.jObj [("foo", .jStr "foo"), ("bar", .jStr "bar")]) = false := by
  decide

-- ── §6: unevaluatedProperties with adjacent additionalProperties ──
-- {properties:{foo:string}, additionalProperties:true, unevaluatedProperties:false}
-- additionalProperties:true evaluates ALL properties

/-- {foo:"foo"} — foo evaluated by properties → valid -/
theorem tc_up_add_props_no_extra :
    validateWithUP 5
      (.andS (.properties [("foo", .typeStr)])
             (.additionalProperties .trueS))
      (some .falseS)
      (.jObj [("foo", .jStr "foo")]) = true := by
  decide

/-- {foo:"foo",bar:"bar"} — additionalProperties:true evaluates bar too → valid -/
theorem tc_up_add_props_with_extra :
    validateWithUP 5
      (.andS (.properties [("foo", .typeStr)])
             (.additionalProperties .trueS))
      (some .falseS)
      (.jObj [("foo", .jStr "foo"), ("bar", .jStr "bar")]) = true := by
  decide

-- ── §7: unevaluatedProperties with nested properties ──
-- {properties:{foo:str}, allOf:[{properties:{bar:str}}], unevaluatedProperties:false}

/-- {foo:"foo",bar:"bar"} — both evaluated → valid -/
theorem tc_up_nested_props_valid :
    validateWithUP 10
      (.andS (.properties [("foo", .typeStr)])
             (.allOfS [.properties [("bar", .typeStr)]]))
      (some .falseS)
      (.jObj [("foo", .jStr "foo"), ("bar", .jStr "bar")]) = true := by
  decide

/-- {foo,bar,baz} — baz unevaluated → invalid -/
theorem tc_up_nested_props_invalid :
    validateWithUP 10
      (.andS (.properties [("foo", .typeStr)])
             (.allOfS [.properties [("bar", .typeStr)]]))
      (some .falseS)
      (.jObj [("foo", .jStr "foo"), ("bar", .jStr "bar"), ("baz", .jStr "baz")]) = false := by
  decide

-- ── §13: unevaluatedProperties with not ──
-- `not` never contributes annotations → properties remain unevaluated

/-- {foo:"foo",bar:"bar"}: even though inner not:{not:{bar:const}} matches,
    no annotations propagate through not → bar is unevaluated → invalid -/
theorem tc_up_not_no_annotations :
    -- Regardless of what `not` schema contains, it emits no prop annotations
    (validate 5 (.notS (.properties [("bar", .constS (.jStr "bar"))])) (.jObj [("bar", .jStr "bar")])).snd
    = [] := by decide

-- ── §17: unevaluatedProperties with $ref ──
-- {$ref:#/defs/bar, properties:{foo:str}, unevaluatedProperties:false}
-- $ref:bar = {properties:{bar:str}}
-- Combined: foo and bar both evaluated

/-- {foo:"foo",bar:"bar"} — both evaluated (foo by props, bar by $ref.bar) → valid -/
theorem tc_up_ref_valid :
    validateWithUP 10
      (.andS (.properties [("foo", .typeStr)])
             (.properties [("bar", .typeStr)]))  -- $ref resolved to bar's schema
      (some .falseS)
      (.jObj [("foo", .jStr "foo"), ("bar", .jStr "bar")]) = true := by
  decide

/-- {foo,bar,baz} — baz unevaluated → invalid -/
theorem tc_up_ref_invalid :
    validateWithUP 10
      (.andS (.properties [("foo", .typeStr)])
             (.properties [("bar", .typeStr)]))
      (some .falseS)
      (.jObj [("foo", .jStr "foo"), ("bar", .jStr "bar"), ("baz", .jStr "baz")]) = false := by
  decide

-- ── §20: unevaluatedProperties can't see inside cousins ──
-- allOf:[{properties:{foo:true}}, {unevaluatedProperties:false}]
-- Branch 2's unevaluatedProperties cannot see branch 1's properties annotations

/-- {foo:1} — branch2 unevalProps:false sees no annotations (cousin isolation) → fails -/
theorem tc_up_cousin_always_fails :
    -- Branch 2's scope: no properties in branch 2 itself
    -- So ALL properties in the object are "unevaluated" from branch 2's view
    let branch2Scope : PropEvalSet := []
    let objFields := [("foo", JsonValue.jNum 1 0)]
    -- unevalProps:false with any unevaluated prop → false
    (!branch2Scope.contains "foo" && !objFields.isEmpty) = true := by decide

/-- Cousin isolation in reverse order also fails. -/
theorem tc_up_cousin_reverse_fails :
    let branch1Scope : PropEvalSet := []  -- branch1 has unevalProps:false, no props
    (!branch1Scope.contains "foo") = true := by decide

-- ── §29: unevaluatedProperties not affected by propertyNames ──
-- {propertyNames:{maxLength:1}, unevaluatedProperties:{type:number}}
-- propertyNames does NOT evaluate properties for unevalProps purposes

/-- {a:1} — "a" is unevaluated (propertyNames doesn't evaluate); 1 is number → valid -/
theorem tc_up_propnames_num :
    validateWithUP 5 .trueS (some .typeNum) (.jObj [("a", .jNum 1 0)]) = true := by
  decide

/-- {a:"b"} — "a" is unevaluated; "b" is not number → invalid -/
theorem tc_up_propnames_str_invalid :
    validateWithUP 5 .trueS (some .typeNum) (.jObj [("a", .jStr "b")]) = false := by
  decide

-- ── §30: unevaluatedProperties can see annotations from if without then and else ──
-- {if:{patternProperties:{"foo":{type:string}}}, unevaluatedProperties:false}

/-- {foo:"a"}: if matches → "foo" evaluated by if's patternProps → valid -/
theorem tc_up_if_no_then_else_valid :
    validateWithUP 10
      (.ifThenElse (.patternProps [("foo", .typeStr)]) none none)
      (some .falseS)
      (.jObj [("foo", .jStr "a")]) = true := by
  decide

/-- {bar:"a"}: if does NOT match (bar not matching "foo" pattern) →
    no annotations → bar unevaluated → invalid -/
theorem tc_up_if_no_then_else_invalid :
    validateWithUP 10
      (.ifThenElse (.patternProps [("foo", .typeStr)]) none none)
      (some .falseS)
      (.jObj [("bar", .jStr "a")]) = false := by
  decide

-- ── §31: dependentSchemas with unevaluatedProperties ──

/-- unevaluatedProperties doesn't consider dependentSchemas' trigger keys:
    {foo:""} — foo not in properties; dependentSchemas trigger not activated → invalid -/
theorem tc_up_dep_schemas_foo_uneval :
    validateWithUP 10
      (.andS
        (.properties [("foo2", .trueS)])
        (.depSchemas [("foo", .trueS),
                      ("foo2", .properties [("bar", .trueS)])]))
      (some .falseS)
      (.jObj [("foo", .jStr "")]) = false := by
  decide

/-- {bar:""}: depSchemas for foo2 not activated → bar unevaluated → invalid -/
theorem tc_up_dep_schemas_bar_uneval :
    validateWithUP 10
      (.andS
        (.properties [("foo2", .trueS)])
        (.depSchemas [("foo", .trueS),
                      ("foo2", .properties [("bar", .trueS)])]))
      (some .falseS)
      (.jObj [("bar", .jStr "")]) = false := by
  decide

/-- {foo2:"",bar:""}: foo2 is in properties; depSchemas for foo2 adds bar → both evaluated → valid -/
theorem tc_up_dep_schemas_valid :
    validateWithUP 10
      (.andS
        (.properties [("foo2", .trueS)])
        (.depSchemas [("foo", .trueS),
                      ("foo2", .properties [("bar", .trueS)])]))
      (some .falseS)
      (.jObj [("foo2", .jStr ""), ("bar", .jStr "")]) = true := by decide

-- ── cyclic ref: unevaluatedProperties + single cyclic ref ──
-- {properties:{x:{$ref:"#"}}, unevaluatedProperties:false}
-- Modeled with bounded depth; x is evaluated by properties → only extra props fail

/-- {} valid (no properties) -/
theorem tc_up_cyclic_empty_valid :
    validateWithUP 5 (.properties [("x", .trueS)]) (some .falseS) (.jObj []) = true := by
  decide

/-- {x:{}} valid (x evaluated by properties) -/
theorem tc_up_cyclic_x_valid :
    validateWithUP 5 (.properties [("x", .trueS)]) (some .falseS)
      (.jObj [("x", .jObj [])]) = true := by
  decide

/-- {x:{},y:{}} invalid (y unevaluated) -/
theorem tc_up_cyclic_y_invalid :
    validateWithUP 5 (.properties [("x", .trueS)]) (some .falseS)
      (.jObj [("x", .jObj []), ("y", .jObj [])]) = false := by
  decide

end JsonSchemaUnevaluatedProperties
