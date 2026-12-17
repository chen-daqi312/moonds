/-!
# MODULE: json_schema_draft2020_unevaluated_properties
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedProperties.json
Formalises every test case in unevaluatedProperties.json (1602 lines, 40 groups).

## Source semantics
`unevaluatedProperties` applies a sub-schema to any object property not already
"evaluated" by sibling keywords (properties, patternProperties, additionalProperties)
or by applicator sub-schemas (allOf, anyOf, oneOf, if/then/else, dependentSchemas)
at the SAME schema level.  Cousin schemas (sibling allOf/anyOf sub-schemas) cannot
see each other's annotations: each sub-schema's unevaluatedProperties evaluates with
its own fresh annotation set.  `$ref` creates a new evaluation scope: the referenced
schema's unevaluatedProperties cannot see annotations from the referencing schema's
sibling keywords.  `unevaluatedProperties: true` marks all it touches as "evaluated"
and propagates those keys upward so an outer `unevaluatedProperties: false` sees them.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema
jv2up   → boolean validity predicate (fuel = 20)
-/

-- § JSON value (self-contained)
inductive J : Type where
  | null : J | bool : Bool → J | int : Int → J
  | frac : Int → Nat → J | str : String → J
  | arr : List J → J | obj : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema
inductive S : Type where
  | T : S | F : S | A : List S → S | R : String → S
  | Tp : List String → S | Pr : List (String × S) → S
  | Ap : S → S | Pp : List (String × S) → S | Rq : List String → S
  | Al : List S → S | Ay : List S → S | Oe : List S → S
  | No : S → S | If : S → Option S → Option S → S
  | Pi : List S → S | It : S → S | Co : S → S
  | UI : S → S | UP : S → S
  | Mx : Int → S | Mn : Int → S | Xi : Nat → S | Nl : Nat → S
  | Cn : J → S | En : List J → S | Uq : Bool → S
  | Ds : List (String × S) → S | Pn : S → S
  | Da : String → S → S | Dr : String → S
  | Mo : Int → S
  deriving DecidableEq, Repr

-- § Pattern match helper
def matchP (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

-- § Type helper
def hasType (t : String) : J → Bool
  | .null   => t == "null"   | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string" | .arr  _ => t == "array"  | .obj  _ => t == "object"

-- § JSON equality
mutual
  def jEqU : J → J → Bool
    | .null, .null => true | .bool a, .bool b => a == b
    | .int a, .int b => a == b | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str a, .str b => a == b
    | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => jEqU p.1 p.2
    | .obj xs, .obj ys => jObjEqU xs ys | _, _ => false
  def jObjEqU (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEqU v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEqU v v2)
end

def jUniqU : List J → Bool
  | [] => true | x :: rest => !rest.any (jEqU x) && jUniqU rest

-- § Evaluator (fuel-based, annotation-tracking)
-- Returns (valid, evaluatedItemIndices, evaluatedPropKeys)
def jvalU (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true,[],[]) | .F => (false,[],[])
  | .R n => match env.find? (·.1 == n) with
    | some (_,s) => jvalU env dyn k s dat | none => (false,[],[])
  | .Tp ts => (ts.any (hasType · dat),[],[])
  | .Pr kvs => match dat with
    | .obj pairs =>
      let ok := kvs.all fun (key,sub) => match pairs.find? (·.1==key) with
        | some (_,v) => (jvalU env dyn k sub v).1 | none => true
      let evP := kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none
      (ok,[],evP)
    | _ => (true,[],[])
  | .Ap sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jvalU env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Pp kvs => match dat with
    | .obj pairs =>
      let ms := pairs.filter fun (key,_) => kvs.any fun (pat,_) => matchP pat key
      let ok := ms.all fun (key,v) =>
        kvs.filter (fun (pat,_) => matchP pat key) |>.all fun (_,sub) => (jvalU env dyn k sub v).1
      (ok,[],ms.map (·.1))
    | _ => (true,[],[])
  | .Rq ks => match dat with
    | .obj pairs => (ks.all fun key => pairs.any (·.1==key),[],[])
    | _ => (true,[],[])
  | .Al ss =>
    let rs := ss.map (jvalU env dyn k · dat)
    (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
    let rs := ss.map (jvalU env dyn k · dat)
    let vrs := rs.filter (·.1)
    (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
    let rs := ss.map (jvalU env dyn k · dat)
    let vrs := rs.filter (·.1)
    match vrs with | [r] => (true,r.2.1,r.2.2) | _ => (vrs.length==1,[],[])
  | .No sub => (!(jvalU env dyn k sub dat).1,[],[])
  | .If cond t_ e_ =>
    let (cv,ci,cp) := jvalU env dyn k cond dat
    if cv then
      let (tv,ti,tp) := match t_ with | some ts => jvalU env dyn k ts dat | none => (true,[],[])
      (tv, ci++ti, cp++tp)
    else match e_ with | some es => jvalU env dyn k es dat | none => (true,[],[])
  | .Pi ss => match dat with
    | .arr items =>
      let n := min ss.length items.length
      let ok := (List.range n).all fun i => (jvalU env dyn k (ss.get! i) (items.get! i)).1
      (ok, List.range n, [])
    | _ => (true,[],[])
  | .It sub => match dat with
    | .arr items => (items.all fun v => (jvalU env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .Co sub => match dat with
    | .arr items =>
      let ms := items.enum.filter fun (_,v) => (jvalU env dyn k sub v).1
      (!ms.isEmpty, ms.map (·.1), [])
    | _ => (true,[],[])
  | .UI sub => match dat with
    | .arr items => (items.all fun v => (jvalU env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .UP sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jvalU env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Mx n => match dat with | .int v => (v≤n,[],[]) | _ => (true,[],[])
  | .Mn n => match dat with | .int v => (n≤v,[],[]) | _ => (true,[],[])
  | .Xi n => match dat with | .arr items => (items.length≤n,[],[]) | _ => (true,[],[])
  | .Nl n => match dat with | .str s => (n≤s.length,[],[]) | _ => (true,[],[])
  | .Cn v => (jEqU v dat,[],[])
  | .En vs => (vs.any (jEqU dat),[],[])
  | .Uq b => if b then match dat with | .arr items => (jUniqU items,[],[]) | _ => (true,[],[])
             else (true,[],[])
  | .Ds kvs => match dat with
    | .obj pairs =>
      let rel := kvs.filter fun (key,_) => pairs.any (·.1==key)
      let rs := rel.map fun (_,sub) => jvalU env dyn k sub dat
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
    | _ => (true,[],[])
  | .Pn sub => match dat with
    | .obj pairs => (pairs.all fun (key,_) => (jvalU env dyn k sub (.str key)).1,[],[])
    | _ => (true,[],[])
  | .Da anchor sub => jvalU env ((anchor,sub)::dyn) k sub dat
  | .Dr anchor =>
    match dyn.find? (·.1==anchor) with
    | some (_,s) => jvalU env dyn k s dat
    | none => match env.find? (·.1==anchor) with
      | some (_,s) => jvalU env dyn k s dat | none => (false,[],[])
  | .Mo n => match dat with | .int v => (v % n == 0,[],[]) | _ => (true,[],[])
  | .A ss =>
    -- Collect properties covered by explicit Pr/Pp/Ap in first pass
    let covP : List String := match dat with
      | .obj pairs =>
        (ss.filterMap fun s => match s with
          | .Pr kvs => some (kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Pp kvs => some (pairs.filterMap fun (key,_) =>
              if kvs.any fun (pat,_) => matchP pat key then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Ap _ => some (pairs.map (·.1))
          | _ => none).join
      | _ => []
    -- First pass: skip UI/UP, handle everything else
    let pre := ss.map fun s => match s with
      | .UI _ | .UP _ => (true,[],[])
      | _ => jvalU env dyn k s dat
    let collI := pre.bind (·.2.1)
    let collP := pre.bind (·.2.2)
    -- Second pass: UI (unevaluatedItems)
    let uiPrs := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
    let uiResults := uiPrs.map fun sub => match dat with
      | .arr items =>
        let uei := items.enum.filterMap fun (i,_) => if !collI.contains i then some i else none
        let ok := items.enum.all fun (i,v) => collI.contains i || (jvalU env dyn k sub v).1
        (ok, uei)
      | _ => (true, [])
    let uiOk := uiResults.all (·.1)
    let collI' := collI ++ uiResults.bind (·.2)
    -- Second pass: UP (unevaluatedProperties)
    let upPrs := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
    let upResults := upPrs.map fun sub => match dat with
      | .obj pairs =>
        let uek := pairs.filterMap fun (key,_) => if !collP.contains key then some key else none
        let ok := pairs.all fun (key,v) => collP.contains key || (jvalU env dyn k sub v).1
        (ok, uek)
      | _ => (true, [])
    let upOk := upResults.all (·.1)
    let collP' := collP ++ upResults.bind (·.2)
    (pre.all (·.1) && uiOk && upOk, collI', collP')

def jv2up (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jvalU env dyn fuel sch dat).1

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties true" (2 tests)
-- ════════════════════════════════════════════════════════════

/-- with no unevaluated properties -/
theorem up_true_empty :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .T]) (.obj []) = true := by decide

/-- with unevaluated properties -/
theorem up_true_foo :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .T]) (.obj [("foo",.str "foo")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties schema" (3 tests)
-- Schema: type:object, unevaluatedProperties:{type:string, minLength:3}
-- ════════════════════════════════════════════════════════════

private def schUPSchema : S :=
  .A [.Tp ["object"], .UP (.A [.Tp ["string"], .Nl 3])]

/-- with no unevaluated properties -/
theorem up_schema_empty : jv2up [] [] 10 schUPSchema (.obj []) = true := by decide

/-- with valid unevaluated properties -/
theorem up_schema_valid : jv2up [] [] 10 schUPSchema (.obj [("foo",.str "foo")]) = true := by decide

/-- with invalid unevaluated properties (too short) -/
theorem up_schema_invalid : jv2up [] [] 10 schUPSchema (.obj [("foo",.str "fo")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties false" (2 tests)
-- ════════════════════════════════════════════════════════════

/-- with no unevaluated properties -/
theorem up_false_empty :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .F]) (.obj []) = true := by decide

/-- with unevaluated properties -/
theorem up_false_foo :
    jv2up [] [] 10 (.A [.Tp ["object"], .UP .F]) (.obj [("foo",.str "foo")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with adjacent properties" (2 tests)
-- Schema: type:object, properties:{foo:{type:string}}, unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schAdjProp : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .UP .F]

/-- with no unevaluated properties -/
theorem up_adj_prop_no : jv2up [] [] 10 schAdjProp (.obj [("foo",.str "foo")]) = true := by decide

/-- with unevaluated properties -/
theorem up_adj_prop_yes :
    jv2up [] [] 10 schAdjProp (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with adjacent patternProperties" (2 tests)
-- Schema: type:object, patternProperties:{^foo:{type:string}}, unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schAdjPat : S :=
  .A [.Tp ["object"], .Pp [("^foo",.Tp ["string"])], .UP .F]

/-- with no unevaluated properties -/
theorem up_adj_pat_no : jv2up [] [] 10 schAdjPat (.obj [("foo",.str "foo")]) = true := by decide

/-- with unevaluated properties -/
theorem up_adj_pat_yes :
    jv2up [] [] 10 schAdjPat (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with adjacent additionalProperties" (2 tests)
-- Schema: type:object, properties:{foo:{type:string}}, additionalProperties:true,
--         unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schAdjAp : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .Ap .T, .UP .F]

/-- with no additional properties -/
theorem up_adj_ap_no : jv2up [] [] 10 schAdjAp (.obj [("foo",.str "foo")]) = true := by decide

/-- with additional properties (additionalProperties:true evaluates them) -/
theorem up_adj_ap_yes :
    jv2up [] [] 10 schAdjAp (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested properties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schNestedProp : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.Pr [("bar",.Tp ["string"])]]],
      .UP .F]

/-- with no additional properties -/
theorem up_nested_prop_no :
    jv2up [] [] 10 schNestedProp
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with additional properties -/
theorem up_nested_prop_yes :
    jv2up [] [] 10 schNestedProp
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested patternProperties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schNestedPat : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.Pp [("^bar",.Tp ["string"])]]],
      .UP .F]

/-- with no additional properties -/
theorem up_nested_pat_no :
    jv2up [] [] 10 schNestedPat
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with additional properties -/
theorem up_nested_pat_yes :
    jv2up [] [] 10 schNestedPat
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested additionalProperties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schNestedAp : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.Ap .T]],
      .UP .F]

/-- with no additional properties -/
theorem up_nested_ap_no :
    jv2up [] [] 10 schNestedAp (.obj [("foo",.str "foo")]) = true := by decide

/-- with additional properties (nested Ap:true evaluates everything) -/
theorem up_nested_ap_yes :
    jv2up [] [] 10 schNestedAp
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with nested unevaluatedProperties" (2 tests)
-- outer UP:{type:string,maxLength:2}, inner allOf:[{UP:true}]
-- inner UP:true marks everything as evaluated → outer UP sees nothing left to check
-- ════════════════════════════════════════════════════════════

private def schNestedUP : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.A [.UP .T]],
      .UP (.A [.Tp ["string"], .Xi 2])]

/-- with no nested unevaluated properties -/
theorem up_nested_up_no :
    jv2up [] [] 10 schNestedUP (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties (inner UP:true makes bar evaluated) -/
theorem up_nested_up_yes :
    jv2up [] [] 10 schNestedUP (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with anyOf" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPAnyOf : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Ay [.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]],
           .A [.Pr [("baz",.Cn (.str "baz"))], .Rq ["baz"]],
           .A [.Pr [("quux",.Cn (.str "quux"))], .Rq ["quux"]]],
      .UP .F]

/-- when one matches and has no unevaluated properties -/
theorem up_anyof_one_no :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- when one matches and has unevaluated properties -/
theorem up_anyof_one_yes :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "not-baz")]) = false := by decide

/-- when two match and has no unevaluated properties -/
theorem up_anyof_two_no :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = true := by decide

/-- when two match and has unevaluated properties -/
theorem up_anyof_two_yes :
    jv2up [] [] 10 schUPAnyOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz"),("quux",.str "not-quux")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with oneOf" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPOneOf : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Oe [.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]],
           .A [.Pr [("baz",.Cn (.str "baz"))], .Rq ["baz"]]],
      .UP .F]

/-- with no unevaluated properties -/
theorem up_oneof_no :
    jv2up [] [] 10 schUPOneOf
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_oneof_yes :
    jv2up [] [] 10 schUPOneOf
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("quux",.str "quux")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with not" (1 test)
-- not:{not:{properties:{bar:{const:"bar"}},required:["bar"]}}
-- double negation → no annotations propagate
-- ════════════════════════════════════════════════════════════

private def schUPNot : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .No (.No (.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]])),
      .UP .F]

/-- with unevaluated properties (not doesn't propagate annotations) -/
theorem up_not_yes :
    jv2up [] [] 10 schUPNot
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with if/then/else" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPIfThenElse : S :=
  .A [.Tp ["object"],
      .If (.A [.Pr [("foo",.Cn (.str "then"))], .Rq ["foo"]])
          (some (.A [.Pr [("bar",.Tp ["string"])], .Rq ["bar"]]))
          (some (.A [.Pr [("baz",.Tp ["string"])], .Rq ["baz"]])),
      .UP .F]

/-- when if is true and has no unevaluated properties -/
theorem up_ite_if_true_no :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("foo",.str "then"),("bar",.str "bar")]) = true := by decide

/-- when if is true and has unevaluated properties -/
theorem up_ite_if_true_yes :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("foo",.str "then"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

/-- when if is false and has no unevaluated properties -/
theorem up_ite_if_false_no :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("baz",.str "baz")]) = true := by decide

/-- when if is false and has unevaluated properties -/
theorem up_ite_if_false_yes :
    jv2up [] [] 10 schUPIfThenElse
      (.obj [("foo",.str "else"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with if/then/else, then not defined" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPIfElse : S :=
  .A [.Tp ["object"],
      .If (.A [.Pr [("foo",.Cn (.str "then"))], .Rq ["foo"]])
          none
          (some (.A [.Pr [("baz",.Tp ["string"])], .Rq ["baz"]])),
      .UP .F]

/-- when if is true and has no unevaluated properties — still invalid (then not defined) -/
theorem up_ie_if_true_no :
    jv2up [] [] 10 schUPIfElse
      (.obj [("foo",.str "then"),("bar",.str "bar")]) = false := by decide

/-- when if is true and has unevaluated properties -/
theorem up_ie_if_true_yes :
    jv2up [] [] 10 schUPIfElse
      (.obj [("foo",.str "then"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

/-- when if is false and has no unevaluated properties -/
theorem up_ie_if_false_no :
    jv2up [] [] 10 schUPIfElse
      (.obj [("baz",.str "baz")]) = true := by decide

/-- when if is false and has unevaluated properties -/
theorem up_ie_if_false_yes :
    jv2up [] [] 10 schUPIfElse
      (.obj [("foo",.str "else"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with if/then/else, else not defined" (4 tests)
-- ════════════════════════════════════════════════════════════

private def schUPIfThen : S :=
  .A [.Tp ["object"],
      .If (.A [.Pr [("foo",.Cn (.str "then"))], .Rq ["foo"]])
          (some (.A [.Pr [("bar",.Tp ["string"])], .Rq ["bar"]]))
          none,
      .UP .F]

/-- when if is true and has no unevaluated properties -/
theorem up_it_if_true_no :
    jv2up [] [] 10 schUPIfThen
      (.obj [("foo",.str "then"),("bar",.str "bar")]) = true := by decide

/-- when if is true and has unevaluated properties -/
theorem up_it_if_true_yes :
    jv2up [] [] 10 schUPIfThen
      (.obj [("foo",.str "then"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

/-- when if is false and has no unevaluated properties — invalid (no else, no annotations) -/
theorem up_it_if_false_no :
    jv2up [] [] 10 schUPIfThen
      (.obj [("baz",.str "baz")]) = false := by decide

/-- when if is false and has unevaluated properties -/
theorem up_it_if_false_yes :
    jv2up [] [] 10 schUPIfThen
      (.obj [("foo",.str "else"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with dependentSchemas" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPDepSch : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Ds [("foo",.A [.Pr [("bar",.Cn (.str "bar"))], .Rq ["bar"]])],
      .UP .F]

/-- with no unevaluated properties -/
theorem up_depsch_no :
    jv2up [] [] 10 schUPDepSch
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties ("foo" is absent → dependentSchema for "foo" doesn't fire) -/
theorem up_depsch_yes :
    jv2up [] [] 10 schUPDepSch
      (.obj [("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with boolean schemas" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPBool : S :=
  .A [.Tp ["object"],
      .Pr [("foo",.Tp ["string"])],
      .Al [.T],
      .UP .F]

/-- with no unevaluated properties -/
theorem up_bool_no :
    jv2up [] [] 10 schUPBool (.obj [("foo",.str "foo")]) = true := by decide

/-- with unevaluated properties -/
theorem up_bool_yes :
    jv2up [] [] 10 schUPBool (.obj [("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with $ref" (2 tests)
-- ════════════════════════════════════════════════════════════

private def envUPRef : List (String × S) :=
  [("bar", .A [.Pr [("bar",.Tp ["string"])]])]

private def schUPRef : S :=
  .A [.Tp ["object"], .R "bar", .Pr [("foo",.Tp ["string"])], .UP .F]

/-- with no unevaluated properties -/
theorem up_ref_no :
    jv2up envUPRef [] 10 schUPRef
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_ref_yes :
    jv2up envUPRef [] 10 schUPRef
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties before $ref" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUPRefBefore : S :=
  .A [.Tp ["object"], .UP .F, .Pr [("foo",.Tp ["string"])], .R "bar"]

/-- with no unevaluated properties -/
theorem up_ref_before_no :
    jv2up envUPRef [] 10 schUPRefBefore
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_ref_before_yes :
    jv2up envUPRef [] 10 schUPRefBefore
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with $dynamicRef" (2 tests)
-- baseSchema: type:object, UP:false, properties:{foo:str}, $dynamicRef:"addons"
-- derived adds: properties:{bar:str}
-- ════════════════════════════════════════════════════════════

private def envUPBase : List (String × S) :=
  [("baseSchema", .A [.Tp ["object"], .UP .F, .Pr [("foo",.Tp ["string"])], .Dr "addons"])]

private def dynUPDerived : List (String × S) :=
  [("addons", .A [.Pr [("bar",.Tp ["string"])]])]

/-- with no unevaluated properties -/
theorem up_dynref_no :
    jv2up envUPBase dynUPDerived 20 (.R "baseSchema")
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

/-- with unevaluated properties -/
theorem up_dynref_yes :
    jv2up envUPBase dynUPDerived 20 (.R "baseSchema")
      (.obj [("foo",.str "foo"),("bar",.str "bar"),("baz",.str "baz")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties can't see inside cousins" (1 test)
-- allOf:[{properties:{foo:true}},{unevaluatedProperties:false}]
-- ════════════════════════════════════════════════════════════

/-- always fails (cousin subschemas share no annotations) -/
theorem up_cousins :
    jv2up [] [] 10
      (.Al [.A [.Pr [("foo",.T)]], .A [.UP .F]])
      (.obj [("foo",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties can't see inside cousins (reverse order)" (1 test)
-- ════════════════════════════════════════════════════════════

/-- always fails (reverse order, same result) -/
theorem up_cousins_rev :
    jv2up [] [] 10
      (.Al [.A [.UP .F], .A [.Pr [("foo",.T)]]])
      (.obj [("foo",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer false, inner true, properties outside" (2 tests)
-- type:object, properties:{foo:str}, allOf:[{UP:true}], UP:false
-- inner UP:true marks all as evaluated → outer UP:false sees nothing
-- ════════════════════════════════════════════════════════════

private def schOuterFalseInnerTrue1 : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .Al [.A [.UP .T]], .UP .F]

/-- with no nested unevaluated properties -/
theorem up_outer_false_inner_true_propsout_no :
    jv2up [] [] 10 schOuterFalseInnerTrue1
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties (inner UP:true evaluates bar) -/
theorem up_outer_false_inner_true_propsout_yes :
    jv2up [] [] 10 schOuterFalseInnerTrue1
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer false, inner true, properties inside" (2 tests)
-- type:object, allOf:[{properties:{foo:str},UP:true}], UP:false
-- ════════════════════════════════════════════════════════════

private def schOuterFalseInnerTrue2 : S :=
  .A [.Tp ["object"], .Al [.A [.Pr [("foo",.Tp ["string"])], .UP .T]], .UP .F]

/-- with no nested unevaluated properties -/
theorem up_outer_false_inner_true_propsin_no :
    jv2up [] [] 10 schOuterFalseInnerTrue2
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties -/
theorem up_outer_false_inner_true_propsin_yes :
    jv2up [] [] 10 schOuterFalseInnerTrue2
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer true, inner false, properties outside" (2 tests)
-- type:object, properties:{foo:str}, allOf:[{UP:false}], UP:true
-- inner UP:false fails even on "foo" (not in its own scope)
-- ════════════════════════════════════════════════════════════

private def schOuterTrueInnerFalse1 : S :=
  .A [.Tp ["object"], .Pr [("foo",.Tp ["string"])], .Al [.A [.UP .F]], .UP .T]

/-- with no nested unevaluated properties — fails (inner UP:false rejects foo) -/
theorem up_outer_true_inner_false_propsout_no :
    jv2up [] [] 10 schOuterTrueInnerFalse1
      (.obj [("foo",.str "foo")]) = false := by decide

/-- with nested unevaluated properties -/
theorem up_outer_true_inner_false_propsout_yes :
    jv2up [] [] 10 schOuterTrueInnerFalse1
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "nested unevaluatedProperties, outer true, inner false, properties inside" (2 tests)
-- type:object, allOf:[{properties:{foo:str},UP:false}], UP:true
-- ════════════════════════════════════════════════════════════

private def schOuterTrueInnerFalse2 : S :=
  .A [.Tp ["object"], .Al [.A [.Pr [("foo",.Tp ["string"])], .UP .F]], .UP .T]

/-- with no nested unevaluated properties — valid (inner scope: foo evaluated by its Pr) -/
theorem up_outer_true_inner_false_propsin_no :
    jv2up [] [] 10 schOuterTrueInnerFalse2
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties — invalid (inner UP:false rejects bar) -/
theorem up_outer_true_inner_false_propsin_yes :
    jv2up [] [] 10 schOuterTrueInnerFalse2
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "cousin unevaluatedProperties, true and false, true with properties" (2 tests)
-- allOf:[{properties:{foo:str},UP:true},{UP:false}]
-- ════════════════════════════════════════════════════════════

private def schCousinTF1 : S :=
  .Al [.A [.Pr [("foo",.Tp ["string"])], .UP .T], .A [.UP .F]]

/-- with no nested unevaluated properties — fails (cousin UP:false sees empty scope) -/
theorem up_cousin_tf1_no :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF1])
      (.obj [("foo",.str "foo")]) = false := by decide

/-- with nested unevaluated properties -/
theorem up_cousin_tf1_yes :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF1])
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "cousin unevaluatedProperties, true and false, false with properties" (2 tests)
-- allOf:[{UP:true},{properties:{foo:str},UP:false}]
-- ════════════════════════════════════════════════════════════

private def schCousinTF2 : S :=
  .Al [.A [.UP .T], .A [.Pr [("foo",.Tp ["string"])], .UP .F]]

/-- with no nested unevaluated properties — valid (second subschema's UP:false sees foo via Pr) -/
theorem up_cousin_tf2_no :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF2])
      (.obj [("foo",.str "foo")]) = true := by decide

/-- with nested unevaluated properties — invalid (bar not in second subschema's scope) -/
theorem up_cousin_tf2_yes :
    jv2up [] [] 10 (.A [.Tp ["object"], schCousinTF2])
      (.obj [("foo",.str "foo"),("bar",.str "bar")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "property is evaluated in an uncle schema to unevaluatedProperties" (2 tests)
-- ════════════════════════════════════════════════════════════

private def schUncleUP : S :=
  .A [.Tp ["object"],
      .Pr [("foo", .A [.Tp ["object"], .Pr [("bar",.Tp ["string"])], .UP .F])],
      .Ay [.A [.Pr [("foo", .A [.Pr [("faz",.Tp ["string"])]])]]]]

/-- no extra properties (bar is in UP's scope's Pr) -/
theorem up_uncle_no :
    jv2up [] [] 10 schUncleUP
      (.obj [("foo",.obj [("bar",.str "test")])]) = true := by decide

/-- uncle keyword evaluation is not significant (faz is unevaluated by inner UP:false) -/
theorem up_uncle_yes :
    jv2up [] [] 10 schUncleUP
      (.obj [("foo",.obj [("bar",.str "test"),("faz",.str "test")])]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "in-place applicator siblings, allOf has unevaluated" (3 tests)
-- type:object, allOf:[{properties:{foo:true},UP:false}], anyOf:[{properties:{bar:true}}]
-- ════════════════════════════════════════════════════════════

private def schApplSibAllOf : S :=
  .A [.Tp ["object"],
      .Al [.A [.Pr [("foo",.T)], .UP .F]],
      .Ay [.A [.Pr [("bar",.T)]]]]

/-- base case: both properties present → allOf's UP:false rejects bar -/
theorem up_sib_allof_both :
    jv2up [] [] 10 schApplSibAllOf
      (.obj [("foo",.int 1),("bar",.int 1)]) = false := by decide

/-- bar is missing → allOf's UP:false only sees foo, which is covered by Pr -/
theorem up_sib_allof_foo_only :
    jv2up [] [] 10 schApplSibAllOf
      (.obj [("foo",.int 1)]) = true := by decide

/-- foo is missing → allOf's UP:false sees bar unevaluated -/
theorem up_sib_allof_bar_only :
    jv2up [] [] 10 schApplSibAllOf
      (.obj [("bar",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "in-place applicator siblings, anyOf has unevaluated" (3 tests)
-- type:object, allOf:[{properties:{foo:true}}], anyOf:[{properties:{bar:true},UP:false}]
-- ════════════════════════════════════════════════════════════

private def schApplSibAnyOf : S :=
  .A [.Tp ["object"],
      .Al [.A [.Pr [("foo",.T)]]],
      .Ay [.A [.Pr [("bar",.T)], .UP .F]]]

/-- base case: both present → anyOf's UP:false rejects foo (not in anyOf's scope) -/
theorem up_sib_anyof_both :
    jv2up [] [] 10 schApplSibAnyOf
      (.obj [("foo",.int 1),("bar",.int 1)]) = false := by decide

/-- bar is missing → anyOf's branch: Pr covers bar (absent, ok=true), UP:false rejects foo -/
theorem up_sib_anyof_foo_only :
    jv2up [] [] 10 schApplSibAnyOf
      (.obj [("foo",.int 1)]) = false := by decide

/-- foo is missing → anyOf's UP:false sees only bar in Pr → valid -/
theorem up_sib_anyof_bar_only :
    jv2up [] [] 10 schApplSibAnyOf
      (.obj [("bar",.int 1)]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties + single cyclic ref" (7 tests)
-- Schema: type:object, properties:{x:{$ref:"#"}}, UP:false
-- ════════════════════════════════════════════════════════════

private def envCyclic : List (String × S) :=
  [("root", .A [.Tp ["object"], .Pr [("x",.R "root")], .UP .F])]

/-- Empty is valid -/
theorem up_cyclic_empty :
    jv2up envCyclic [] 20 (.R "root") (.obj []) = true := by decide

/-- Single is valid: {x:{}} -/
theorem up_cyclic_single :
    jv2up envCyclic [] 20 (.R "root") (.obj [("x",.obj [])]) = true := by decide

/-- Unevaluated on 1st level is invalid: {x:{}, y:{}} -/
theorem up_cyclic_1st_uneval :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj []),("y",.obj [])]) = false := by decide

/-- Nested is valid: {x:{x:{}}} -/
theorem up_cyclic_nested :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj [])])]) = true := by decide

/-- Unevaluated on 2nd level is invalid: {x:{x:{},y:{}}} -/
theorem up_cyclic_2nd_uneval :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj []),("y",.obj [])])]) = false := by decide

/-- Deep nested is valid: {x:{x:{x:{}}}} -/
theorem up_cyclic_deep :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj [("x",.obj [])])])]) = true := by decide

/-- Unevaluated on 3rd level is invalid: {x:{x:{x:{},y:{}}}} -/
theorem up_cyclic_3rd_uneval :
    jv2up envCyclic [] 20 (.R "root")
      (.obj [("x",.obj [("x",.obj [("x",.obj []),("y",.obj [])])])]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties + ref inside allOf / oneOf" (8 tests)
-- $defs.one={properties:{a:true}}, $defs.two={required:[x],properties:{x:true}}
-- allOf:[$ref(one), {properties:{b:true}},
--        oneOf:[$ref(two), {required:[y],properties:{y:true}}]]
-- unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def envRefAllOne : List (String × S) :=
  [ ("one", .A [.Pr [("a",.T)]])
  , ("two", .A [.Rq ["x"], .Pr [("x",.T)]]) ]

private def schRefAllOne : S :=
  .A [.Al [.R "one",
           .A [.Pr [("b",.T)]],
           .A [.Oe [.R "two", .A [.Rq ["y"], .Pr [("y",.T)]]]]], .UP .F]

/-- Empty is invalid (no x or y) -/
theorem up_rao_empty :
    jv2up envRefAllOne [] 10 schRefAllOne (.obj []) = false := by decide

/-- a and b are invalid (no x or y) -/
theorem up_rao_ab :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1)]) = false := by decide

/-- x and y are invalid (oneOf: both branches match) -/
theorem up_rao_xy :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("x",.int 1),("y",.int 1)]) = false := by decide

/-- a and x are valid -/
theorem up_rao_ax :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("x",.int 1)]) = true := by decide

/-- a and y are valid -/
theorem up_rao_ay :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("y",.int 1)]) = true := by decide

/-- a, b and x are valid -/
theorem up_rao_abx :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1),("x",.int 1)]) = true := by decide

/-- a, b and y are valid -/
theorem up_rao_aby :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1),("y",.int 1)]) = true := by decide

/-- a, b, x and y are invalid (oneOf fails) -/
theorem up_rao_abxy :
    jv2up envRefAllOne [] 10 schRefAllOne
      (.obj [("a",.int 1),("b",.int 1),("x",.int 1),("y",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "dynamic evaluation inside nested refs" (21 tests)
-- ════════════════════════════════════════════════════════════

private def envDynEval : List (String × S) :=
  [ ("two", .Oe [.A [.Rq ["c"], .Pr [("c",.T)]]
                ,.A [.Rq ["d"], .Pr [("d",.T)]]])
  , ("one", .Oe [.R "two"
                ,.A [.Rq ["b"], .Pr [("b",.T)]]
                ,.A [.Rq ["xx"], .Pp [("x",.T)]]
                ,.A [.Rq ["all"], .UP .T]])
  , ("root", .A [.Oe [.R "one", .A [.Rq ["a"], .Pr [("a",.T)]]], .UP .F]) ]

/-- Empty is invalid -/
theorem up_dyn_empty :
    jv2up envDynEval [] 20 (.R "root") (.obj []) = false := by decide

/-- a is valid -/
theorem up_dyn_a :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1)]) = true := by decide

/-- b is valid -/
theorem up_dyn_b :
    jv2up envDynEval [] 20 (.R "root") (.obj [("b",.int 1)]) = true := by decide

/-- c is valid -/
theorem up_dyn_c :
    jv2up envDynEval [] 20 (.R "root") (.obj [("c",.int 1)]) = true := by decide

/-- d is valid -/
theorem up_dyn_d :
    jv2up envDynEval [] 20 (.R "root") (.obj [("d",.int 1)]) = true := by decide

/-- a + b is invalid (oneOf: both branches match) -/
theorem up_dyn_ab :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1),("b",.int 1)]) = false := by decide

/-- a + c is invalid -/
theorem up_dyn_ac :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1),("c",.int 1)]) = false := by decide

/-- a + d is invalid -/
theorem up_dyn_ad :
    jv2up envDynEval [] 20 (.R "root") (.obj [("a",.int 1),("d",.int 1)]) = false := by decide

/-- b + c is invalid -/
theorem up_dyn_bc :
    jv2up envDynEval [] 20 (.R "root") (.obj [("b",.int 1),("c",.int 1)]) = false := by decide

/-- b + d is invalid -/
theorem up_dyn_bd :
    jv2up envDynEval [] 20 (.R "root") (.obj [("b",.int 1),("d",.int 1)]) = false := by decide

/-- c + d is invalid -/
theorem up_dyn_cd :
    jv2up envDynEval [] 20 (.R "root") (.obj [("c",.int 1),("d",.int 1)]) = false := by decide

/-- xx is valid -/
theorem up_dyn_xx :
    jv2up envDynEval [] 20 (.R "root") (.obj [("xx",.int 1)]) = true := by decide

/-- xx + foox is valid (foox contains 'x') -/
theorem up_dyn_xx_foox :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("foox",.int 1)]) = true := by decide

/-- xx + foo is invalid (foo does not contain 'x') -/
theorem up_dyn_xx_foo :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("foo",.int 1)]) = false := by decide

/-- xx + a is invalid (outer oneOf: both "one/xx" and "a" branches match) -/
theorem up_dyn_xx_a :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("a",.int 1)]) = false := by decide

/-- xx + b is invalid -/
theorem up_dyn_xx_b :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("b",.int 1)]) = false := by decide

/-- xx + c is invalid -/
theorem up_dyn_xx_c :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("c",.int 1)]) = false := by decide

/-- xx + d is invalid -/
theorem up_dyn_xx_d :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("xx",.int 1),("d",.int 1)]) = false := by decide

/-- all is valid (UP:true in "all" branch marks "all" as evaluated) -/
theorem up_dyn_all :
    jv2up envDynEval [] 20 (.R "root") (.obj [("all",.int 1)]) = true := by decide

/-- all + foo is valid (UP:true marks everything as evaluated) -/
theorem up_dyn_all_foo :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("all",.int 1),("foo",.int 1)]) = true := by decide

/-- all + a is invalid (outer oneOf: "all" branch of "one" AND "a" branch both match) -/
theorem up_dyn_all_a :
    jv2up envDynEval [] 20 (.R "root")
      (.obj [("all",.int 1),("a",.int 1)]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "non-object instances are valid" (6 tests)
-- ════════════════════════════════════════════════════════════

/-- ignores booleans -/
theorem up_nonobj_bool :
    jv2up [] [] 10 (.A [.UP .F]) (.bool true) = true := by decide

/-- ignores integers -/
theorem up_nonobj_int :
    jv2up [] [] 10 (.A [.UP .F]) (.int 123) = true := by decide

/-- ignores floats -/
theorem up_nonobj_float :
    jv2up [] [] 10 (.A [.UP .F]) (.int 1) = true := by decide

/-- ignores arrays -/
theorem up_nonobj_arr :
    jv2up [] [] 10 (.A [.UP .F]) (.arr []) = true := by decide

/-- ignores strings -/
theorem up_nonobj_str :
    jv2up [] [] 10 (.A [.UP .F]) (.str "foo") = true := by decide

/-- ignores null -/
theorem up_nonobj_null :
    jv2up [] [] 10 (.A [.UP .F]) .null = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties with null valued instance properties" (1 test)
-- ════════════════════════════════════════════════════════════

/-- allows null valued properties -/
theorem up_null_prop :
    jv2up [] [] 10 (.A [.UP (.Tp ["null"])]) (.obj [("foo",.null)]) = true := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties not affected by propertyNames" (2 tests)
-- propertyNames:{maxLength:1}, unevaluatedProperties:{type:number}
-- propertyNames does NOT evaluate properties for unevaluatedProperties purposes
-- ════════════════════════════════════════════════════════════

private def schPropNames : S :=
  .A [.Pn (.Xi 1), .UP (.Tp ["number"])]

/-- allows only number properties -/
theorem up_propnames_num :
    jv2up [] [] 10 schPropNames (.obj [("a",.int 1)]) = true := by decide

/-- string property is invalid -/
theorem up_propnames_str :
    jv2up [] [] 10 schPropNames (.obj [("a",.str "b")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "unevaluatedProperties can see annotations from if without then and else" (2 tests)
-- if:{patternProperties:{foo:{type:string}}}, unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schIfNoBranches : S :=
  .A [.If (.A [.Pp [("foo",.Tp ["string"])]]) none none, .UP .F]

/-- valid in case if is evaluated (foo matches pattern) -/
theorem up_if_nothen_valid :
    jv2up [] [] 10 schIfNoBranches (.obj [("foo",.str "a")]) = true := by decide

/-- invalid in case if is evaluated (bar doesn't match pattern → no annotations) -/
theorem up_if_nothen_invalid :
    jv2up [] [] 10 schIfNoBranches (.obj [("bar",.str "a")]) = false := by decide

-- ════════════════════════════════════════════════════════════
-- § "dependentSchemas with unevaluatedProperties" (3 tests)
-- properties:{foo2:{}}, dependentSchemas:{foo:{},foo2:{properties:{bar:{}}}}
-- unevaluatedProperties:false
-- ════════════════════════════════════════════════════════════

private def schDepSchUP : S :=
  .A [.Pr [("foo2",.T)],
      .Ds [("foo", .T), ("foo2", .A [.Pr [("bar",.T)]])],
      .UP .F]

/-- unevaluatedProperties doesn't consider dependentSchemas for "foo" -/
theorem up_depsch_foo_only :
    jv2up [] [] 10 schDepSchUP (.obj [("foo",.str "")]) = false := by decide

/-- unevaluatedProperties doesn't see bar when foo2 is absent -/
theorem up_depsch_bar_only :
    jv2up [] [] 10 schDepSchUP (.obj [("bar",.str "")]) = false := by decide

/-- unevaluatedProperties sees bar when foo2 is present -/
theorem up_depsch_foo2_bar :
    jv2up [] [] 10 schDepSchUP
      (.obj [("foo2",.str ""),("bar",.str "")]) = true := by decide
