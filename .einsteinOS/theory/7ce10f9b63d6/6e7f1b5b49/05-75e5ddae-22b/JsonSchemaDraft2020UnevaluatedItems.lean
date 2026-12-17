/-!
# MODULE: json_schema_draft2020_unevaluated_items
SOURCES: internal/jsonschema/testdata/draft2020-12/unevaluatedItems.json
Formalises every test case in unevaluatedItems.json.

## Source semantics
`unevaluatedItems` applies a schema to any array items not already "evaluated"
by sibling keywords (prefixItems, items, contains) or by applicator subschemas
(allOf, anyOf, oneOf, if/then/else) at the SAME schema level.  Annotations
propagate upward from applicators to the containing schema.  Cousin schemas
(sibling subschemas of allOf/anyOf/etc.) cannot see each other's annotations.
`unevaluatedItems: true` itself marks all items it touches as "evaluated" and
propagates those indices upward, allowing an outer `unevaluatedItems: false`
to see them.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema (includes Mo for multipleOf)
jv      → boolean validity predicate (fuel = 20)
-/

-- § JSON value
inductive J : Type where
  | null : J | bool : Bool → J | int : Int → J
  | frac : Int → Nat → J | str : String → J
  | arr : List J → J | obj : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema (includes Mo for multipleOf)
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
  | Mo : Int → S    -- multipleOf
  deriving DecidableEq, Repr

-- § Helpers
def matchPat2 (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

def hasT2 (t : String) : J → Bool
  | .null   => t == "null"   | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string" | .arr  _ => t == "array"  | .obj  _ => t == "object"

mutual
  def jEq2 : J → J → Bool
    | .null, .null => true | .bool a, .bool b => a == b
    | .int a, .int b => a == b | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str a, .str b => a == b
    | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => jEq2 p.1 p.2
    | .obj xs, .obj ys => jObjEq2 xs ys | _, _ => false
  def jObjEq2 (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq2 v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq2 v v2)
end

def jUniq2 : List J → Bool
  | [] => true | x :: rest => !rest.any (jEq2 x) && jUniq2 rest

-- § Full evaluator with annotation tracking and UI/UP propagation
def jval2 (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true,[],[]) | .F => (false,[],[])
  | .R n => match env.find? (·.1 == n) with
    | some (_,s) => jval2 env dyn k s dat | none => (false,[],[])
  | .Tp ts => (ts.any (hasT2 · dat),[],[])
  | .Pr kvs => match dat with
    | .obj pairs =>
      let ok := kvs.all fun (key,sub) => match pairs.find? (·.1==key) with
        | some (_,v) => (jval2 env dyn k sub v).1 | none => true
      let evP := kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none
      (ok,[],evP)
    | _ => (true,[],[])
  | .Ap sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval2 env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Pp kvs => match dat with
    | .obj pairs =>
      let ms := pairs.filter fun (key,_) => kvs.any fun (pat,_) => matchPat2 pat key
      let ok := ms.all fun (key,v) =>
        kvs.filter (fun (pat,_) => matchPat2 pat key) |>.all fun (_,sub) => (jval2 env dyn k sub v).1
      (ok,[],ms.map (·.1))
    | _ => (true,[],[])
  | .Rq ks => match dat with
    | .obj pairs => (ks.all fun key => pairs.any (·.1==key),[],[])
    | _ => (true,[],[])
  | .Al ss =>
    let rs := ss.map (jval2 env dyn k · dat)
    (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
    let rs := ss.map (jval2 env dyn k · dat)
    let vrs := rs.filter (·.1)
    (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
    let rs := ss.map (jval2 env dyn k · dat)
    let vrs := rs.filter (·.1)
    match vrs with | [r] => (true,r.2.1,r.2.2) | _ => (vrs.length==1,[],[])
  | .No sub => (!(jval2 env dyn k sub dat).1,[],[])
  | .If cond t_ e_ =>
    let (cv,ci,cp) := jval2 env dyn k cond dat
    if cv then
      let (tv,ti,tp) := match t_ with | some ts => jval2 env dyn k ts dat | none => (true,[],[])
      (tv, ci++ti, cp++tp)
    else match e_ with | some es => jval2 env dyn k es dat | none => (true,[],[])
  | .Pi ss => match dat with
    | .arr items =>
      let n := min ss.length items.length
      let ok := (List.range n).all fun i => (jval2 env dyn k (ss.get! i) (items.get! i)).1
      (ok, List.range n, [])
    | _ => (true,[],[])
  | .It sub => match dat with
    | .arr items => (items.all fun v => (jval2 env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .Co sub => match dat with
    | .arr items =>
      let ms := items.enum.filter fun (_,v) => (jval2 env dyn k sub v).1
      (!ms.isEmpty, ms.map (·.1), [])
    | _ => (true,[],[])
  | .UI sub => match dat with
    | .arr items => (items.all fun v => (jval2 env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .UP sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval2 env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Mx n => match dat with | .int v => (v≤n,[],[]) | _ => (true,[],[])
  | .Mn n => match dat with | .int v => (n≤v,[],[]) | _ => (true,[],[])
  | .Xi n => match dat with | .arr items => (items.length≤n,[],[]) | _ => (true,[],[])
  | .Nl n => match dat with | .str s => (n≤s.length,[],[]) | _ => (true,[],[])
  | .Cn v => (jEq2 v dat,[],[])
  | .En vs => (vs.any (jEq2 dat),[],[])
  | .Uq b => if b then match dat with | .arr items => (jUniq2 items,[],[]) | _ => (true,[],[])
             else (true,[],[])
  | .Ds kvs => match dat with
    | .obj pairs =>
      let rel := kvs.filter fun (key,_) => pairs.any (·.1==key)
      let rs := rel.map fun (_,sub) => jval2 env dyn k sub dat
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
    | _ => (true,[],[])
  | .Pn sub => match dat with
    | .obj pairs => (pairs.all fun (key,_) => (jval2 env dyn k sub (.str key)).1,[],[])
    | _ => (true,[],[])
  | .Da anchor sub => jval2 env ((anchor,sub)::dyn) k sub dat
  | .Dr anchor =>
    match dyn.find? (·.1==anchor) with
    | some (_,s) => jval2 env dyn k s dat
    | none => match env.find? (·.1==anchor) with
      | some (_,s) => jval2 env dyn k s dat | none => (false,[],[])
  | .Mo n => match dat with
    | .int v => (v % n == 0, [], [])
    | _ => (true, [], [])
  | .A ss =>
    -- Covered props (for Ap)
    let covP : List String := match dat with
      | .obj pairs =>
        (ss.filterMap fun s => match s with
          | .Pr kvs => some (kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Pp kvs => some (pairs.filterMap fun (key,_) =>
              if kvs.any fun (pat,_) => matchPat2 pat key then some key else none)
          | _ => none).join
      | _ => []
    -- First pass (skip UI/UP)
    let pre := ss.map fun s => match s with
      | .UI _ | .UP _ => (true,[],[])
      | .Ap sub => match dat with
          | .obj pairs =>
            let uc := pairs.filter fun (key,_) => !covP.contains key
            (uc.all fun (_,v) => (jval2 env dyn k sub v).1,[],uc.map (·.1))
          | _ => (true,[],[])
      | _ => jval2 env dyn k s dat
    let collI := pre.bind (·.2.1)
    let collP := pre.bind (·.2.2)
    -- Second pass: UI
    let uiPrs := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
      |>.map fun sub => match dat with
        | .arr items =>
          let uei := items.enum.filterMap fun (i,_) => if !collI.contains i then some i else none
          let ok := items.enum.all fun (i,v) => collI.contains i || (jval2 env dyn k sub v).1
          (ok, uei)
        | _ => (true, [])
    let uiOk := uiPrs.all (·.1)
    let collI' := collI ++ uiPrs.bind (·.2)
    -- Second pass: UP
    let upPrs := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
      |>.map fun sub => match dat with
        | .obj pairs =>
          let uek := pairs.filterMap fun (key,_) => if !collP.contains key then some key else none
          let ok := pairs.all fun (key,v) => collP.contains key || (jval2 env dyn k sub v).1
          (ok, uek)
        | _ => (true, [])
    let upOk := upPrs.all (·.1)
    let collP' := collP ++ upPrs.bind (·.2)
    (pre.all (·.1) && uiOk && upOk, collI', collP')

def jv2 (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jval2 env dyn fuel sch dat).1

-- § "unevaluatedItems true" (2 tests)

/-- with no unevaluated items -/
theorem ui_true_empty : jv2 [] [] 10 (.A [.UI .T]) (.arr []) = true := by decide

/-- with unevaluated items -/
theorem ui_true_foo : jv2 [] [] 10 (.A [.UI .T]) (.arr [.str "foo"]) = true := by decide

-- § "unevaluatedItems false" (2 tests)

/-- with no unevaluated items -/
theorem ui_false_empty : jv2 [] [] 10 (.A [.UI .F]) (.arr []) = true := by decide

/-- with unevaluated items -/
theorem ui_false_foo : jv2 [] [] 10 (.A [.UI .F]) (.arr [.str "foo"]) = false := by decide

-- § "unevaluatedItems as schema" (3 tests)

/-- with no unevaluated items -/
theorem ui_schema_empty :
    jv2 [] [] 10 (.A [.UI (.Tp ["string"])]) (.arr []) = true := by decide

/-- with valid unevaluated items -/
theorem ui_schema_foo :
    jv2 [] [] 10 (.A [.UI (.Tp ["string"])]) (.arr [.str "foo"]) = true := by decide

/-- with invalid unevaluated items -/
theorem ui_schema_42 :
    jv2 [] [] 10 (.A [.UI (.Tp ["string"])]) (.arr [.int 42]) = false := by decide

-- § "unevaluatedItems with uniform items" (1 test)
-- items:{type:string}, unevaluatedItems:false

/-- unevaluatedItems doesn't apply when items evaluates all -/
theorem ui_uniform_items :
    jv2 [] [] 10 (.A [.It (.Tp ["string"]), .UI .F]) (.arr [.str "foo", .str "bar"]) = true := by decide

-- § "unevaluatedItems with tuple" (2 tests)

/-- with no unevaluated items -/
theorem ui_tuple_no_uneval :
    jv2 [] [] 10 (.A [.Pi [.Tp ["string"]], .UI .F]) (.arr [.str "foo"]) = true := by decide

/-- with unevaluated items -/
theorem ui_tuple_with_uneval :
    jv2 [] [] 10 (.A [.Pi [.Tp ["string"]], .UI .F]) (.arr [.str "foo", .str "bar"]) = false := by decide

-- § "unevaluatedItems with items and prefixItems" (1 test)

/-- unevaluatedItems doesn't apply -/
theorem ui_items_prefix :
    jv2 [] [] 10 (.A [.Pi [.Tp ["string"]], .It .T, .UI .F])
      (.arr [.str "foo", .int 42]) = true := by decide

-- § "unevaluatedItems with items" (2 tests)

/-- valid under items (no unevaluated) -/
theorem ui_with_items_valid :
    jv2 [] [] 10 (.A [.It (.Tp ["number"]), .UI (.Tp ["string"])])
      (.arr [.int 5, .int 6, .int 7, .int 8]) = true := by decide

/-- invalid under items -/
theorem ui_with_items_invalid :
    jv2 [] [] 10 (.A [.It (.Tp ["number"]), .UI (.Tp ["string"])])
      (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems with nested tuple" (2 tests)

private def schNestedTuple : S :=
  .A [.Pi [.Tp ["string"]],
      .Al [.A [.Pi [.T, .Tp ["number"]]]],
      .UI .F]

/-- with no unevaluated items -/
theorem ui_nested_tuple_no :
    jv2 [] [] 10 schNestedTuple (.arr [.str "foo", .int 42]) = true := by decide

/-- with unevaluated items -/
theorem ui_nested_tuple_yes :
    jv2 [] [] 10 schNestedTuple (.arr [.str "foo", .int 42, .bool true]) = false := by decide

-- § "unevaluatedItems with nested items" (3 tests)

private def schNestedItems : S :=
  .A [.UI (.Tp ["boolean"]),
      .Ay [.It (.Tp ["string"]), .T]]

/-- with only (valid) additional items -/
theorem ui_nested_items_bools :
    jv2 [] [] 10 schNestedItems (.arr [.bool true, .bool false]) = true := by decide

/-- with no additional items -/
theorem ui_nested_items_strs :
    jv2 [] [] 10 schNestedItems (.arr [.str "yes", .str "no"]) = true := by decide

/-- with invalid additional item -/
theorem ui_nested_items_mixed :
    jv2 [] [] 10 schNestedItems (.arr [.str "yes", .bool false]) = false := by decide

-- § "unevaluatedItems with nested prefixItems and items" (2 tests)

private def schNestedPfxItems : S :=
  .A [.Al [.A [.Pi [.Tp ["string"]], .It .T]], .UI .F]

/-- with no additional items -/
theorem ui_nested_pfx_no :
    jv2 [] [] 10 schNestedPfxItems (.arr [.str "foo"]) = true := by decide

/-- with additional items -/
theorem ui_nested_pfx_yes :
    jv2 [] [] 10 schNestedPfxItems (.arr [.str "foo", .int 42, .bool true]) = true := by decide

-- § "unevaluatedItems with nested unevaluatedItems" (2 tests)

private def schNestedUI : S :=
  .A [.Al [.A [.Pi [.Tp ["string"]]], .A [.UI .T]], .UI .F]

/-- with no additional items -/
theorem ui_nested_ui_no :
    jv2 [] [] 10 schNestedUI (.arr [.str "foo"]) = true := by decide

/-- with additional items (inner UI:true marks all as evaluated) -/
theorem ui_nested_ui_yes :
    jv2 [] [] 10 schNestedUI (.arr [.str "foo", .int 42, .bool true]) = true := by decide

-- § "unevaluatedItems with anyOf" (4 tests)

private def schAnyOf : S :=
  .A [.Pi [.Cn (.str "foo")],
      .Ay [.A [.Pi [.T, .Cn (.str "bar")]], .A [.Pi [.T, .T, .Cn (.str "baz")]]],
      .UI .F]

/-- when one schema matches and has no unevaluated items -/
theorem ui_anyof_one_no_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar"]) = true := by decide

/-- when one schema matches and has unevaluated items -/
theorem ui_anyof_one_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar", .int 42]) = false := by decide

/-- when two schemas match and has no unevaluated items -/
theorem ui_anyof_two_no_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar", .str "baz"]) = true := by decide

/-- when two schemas match and has unevaluated items -/
theorem ui_anyof_two_uneval :
    jv2 [] [] 10 schAnyOf (.arr [.str "foo", .str "bar", .str "baz", .int 42]) = false := by decide

-- § "unevaluatedItems with oneOf" (2 tests)

private def schOneOf : S :=
  .A [.Pi [.Cn (.str "foo")],
      .Oe [.A [.Pi [.T, .Cn (.str "bar")]], .A [.Pi [.T, .Cn (.str "baz")]]],
      .UI .F]

/-- with no unevaluated items -/
theorem ui_oneof_no :
    jv2 [] [] 10 schOneOf (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_oneof_yes :
    jv2 [] [] 10 schOneOf (.arr [.str "foo", .str "bar", .int 42]) = false := by decide

-- § "unevaluatedItems with not" (1 test)
-- not:{not:{prefixItems:[true,{const:"bar"}]}} — double negation, no annotations

private def schNotNot : S :=
  .A [.Pi [.Cn (.str "foo")],
      .No (.No (.A [.Pi [.T, .Cn (.str "bar")]])),
      .UI .F]

/-- with unevaluated items (not doesn't propagate annotations) -/
theorem ui_not_uneval :
    jv2 [] [] 10 schNotNot (.arr [.str "foo", .str "bar"]) = false := by decide

-- § "unevaluatedItems with if/then/else" (4 tests)

private def schIfThenElse : S :=
  .A [.Pi [.Cn (.str "foo")],
      .If (.A [.Pi [.T, .Cn (.str "bar")]])
          (some (.A [.Pi [.T, .T, .Cn (.str "then")]]))
          (some (.A [.Pi [.T, .T, .T, .Cn (.str "else")]])),
      .UI .F]

/-- when if matches and has no unevaluated items -/
theorem ui_ifthen_no :
    jv2 [] [] 10 schIfThenElse (.arr [.str "foo", .str "bar", .str "then"]) = true := by decide

/-- when if matches and has unevaluated items -/
theorem ui_ifthen_yes :
    jv2 [] [] 10 schIfThenElse (.arr [.str "foo", .str "bar", .str "then", .str "else"]) = false := by decide

/-- when if doesn't match and has no unevaluated items -/
theorem ui_ifelse_no :
    jv2 [] [] 10 schIfThenElse (.arr [.str "foo", .int 42, .int 42, .str "else"]) = true := by decide

/-- when if doesn't match and has unevaluated items -/
theorem ui_ifelse_yes :
    jv2 [] [] 10 schIfThenElse
      (.arr [.str "foo", .int 42, .int 42, .str "else", .int 42]) = false := by decide

-- § "unevaluatedItems with boolean schemas" (2 tests)

/-- with no unevaluated items -/
theorem ui_bool_no :
    jv2 [] [] 10 (.A [.Al [.T], .UI .F]) (.arr []) = true := by decide

/-- with unevaluated items -/
theorem ui_bool_yes :
    jv2 [] [] 10 (.A [.Al [.T], .UI .F]) (.arr [.str "foo"]) = false := by decide

-- § "unevaluatedItems with $ref" (2 tests)

private def envUIRef : List (String × S) :=
  [("bar", .A [.Pi [.T, .Tp ["string"]]])]

private def schUIRef : S :=
  .A [.R "bar", .Pi [.Tp ["string"]], .UI .F]

/-- with no unevaluated items -/
theorem ui_ref_no :
    jv2 envUIRef [] 10 schUIRef (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_ref_yes :
    jv2 envUIRef [] 10 schUIRef (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems before $ref" (2 tests) — same schema, different keyword order

/-- with no unevaluated items -/
theorem ui_ref_before_no :
    jv2 envUIRef [] 10 (.A [.UI .F, .Pi [.Tp ["string"]], .R "bar"])
      (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_ref_before_yes :
    jv2 envUIRef [] 10 (.A [.UI .F, .Pi [.Tp ["string"]], .R "bar"])
      (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems with $dynamicRef" (2 tests)
-- baseSchema: type:array, prefixItems:[{type:string}], $dynamicRef:"addons", unevaluatedItems:false
-- dynEnv contains "addons" → prefixItems:[true,{type:string}]

private def envUIBase : List (String × S) :=
  [("baseSchema", .A [.Tp ["array"], .Pi [.Tp ["string"]], .Dr "addons", .UI .F])]

private def dynUIBase : List (String × S) :=
  [("addons", .A [.Pi [.T, .Tp ["string"]]])]

/-- with no unevaluated items -/
theorem ui_dynref_no :
    jv2 envUIBase dynUIBase 20 (.R "baseSchema") (.arr [.str "foo", .str "bar"]) = true := by decide

/-- with unevaluated items -/
theorem ui_dynref_yes :
    jv2 envUIBase dynUIBase 20 (.R "baseSchema") (.arr [.str "foo", .str "bar", .str "baz"]) = false := by decide

-- § "unevaluatedItems can't see inside cousins" (1 test)
-- allOf:[{prefixItems:[true]},{unevaluatedItems:false}] — cousin subschemas

/-- always fails (cousin can't share annotations) -/
theorem ui_cousins :
    jv2 [] [] 10 (.Al [.A [.Pi [.T]], .A [.UI .F]]) (.arr [.int 1]) = false := by decide

-- § "item is evaluated in an uncle schema to unevaluatedItems" (2 tests)

private def schUncle : S :=
  .A [.Pr [("foo", .A [.Pi [.Tp ["string"]], .UI .F])],
      .Ay [.A [.Pr [("foo", .A [.Pi [.T, .Tp ["string"]]])]]]]

/-- no extra items -/
theorem ui_uncle_no :
    jv2 [] [] 10 schUncle (.obj [("foo", .arr [.str "test"])]) = true := by decide

/-- uncle keyword evaluation is not significant -/
theorem ui_uncle_yes :
    jv2 [] [] 10 schUncle (.obj [("foo", .arr [.str "test", .str "test"])]) = false := by decide

-- § "unevaluatedItems depends on adjacent contains" (3 tests)

private def schContains : S :=
  .A [.Pi [.T], .Co (.Tp ["string"]), .UI .F]

/-- second item is evaluated by contains -/
theorem ui_contains_eval :
    jv2 [] [] 10 schContains (.arr [.int 1, .str "foo"]) = true := by decide

/-- contains fails, second item is not evaluated -/
theorem ui_contains_fail :
    jv2 [] [] 10 schContains (.arr [.int 1, .int 2]) = false := by decide

/-- contains passes but second item not in prefix -/
theorem ui_contains_pass_notprefix :
    jv2 [] [] 10 schContains (.arr [.int 1, .int 2, .str "foo"]) = false := by decide

-- § "unevaluatedItems depends on multiple nested contains" (2 tests)

private def schMultiContains : S :=
  .A [.Al [.A [.Co (.Mo 2)], .A [.Co (.Mo 3)]], .UI (.Mo 5)]

/-- 5 not evaluated, passes unevaluatedItems (multipleOf 5) -/
theorem ui_multi_contains_valid :
    jv2 [] [] 10 schMultiContains
      (.arr [.int 2, .int 3, .int 4, .int 5, .int 6]) = true := by decide

/-- 7 not evaluated, fails unevaluatedItems -/
theorem ui_multi_contains_invalid :
    jv2 [] [] 10 schMultiContains
      (.arr [.int 2, .int 3, .int 4, .int 7, .int 8]) = false := by decide

-- § "unevaluatedItems and contains interact" (8 tests)

private def schContainsInteract : S :=
  .A [.If (.Co (.Cn (.str "a")))
        (some (.If (.Co (.Cn (.str "b")))
                 (some (.If (.Co (.Cn (.str "c"))) none none))
                 none))
        none,
      .UI .F]

/-- empty array is valid -/
theorem ui_ci_empty : jv2 [] [] 10 schContainsInteract (.arr []) = true := by decide

/-- only a's are valid -/
theorem ui_ci_as : jv2 [] [] 10 schContainsInteract (.arr [.str "a", .str "a"]) = true := by decide

/-- a's and b's are valid -/
theorem ui_ci_abs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "a", .str "b", .str "a", .str "b", .str "a"]) = true := by decide

/-- a's b's and c's are valid -/
theorem ui_ci_abcs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "c", .str "a", .str "c", .str "c", .str "b", .str "a"]) = true := by decide

/-- only b's are invalid -/
theorem ui_ci_bs : jv2 [] [] 10 schContainsInteract (.arr [.str "b", .str "b"]) = false := by decide

/-- only c's are invalid -/
theorem ui_ci_cs : jv2 [] [] 10 schContainsInteract (.arr [.str "c", .str "c"]) = false := by decide

/-- only b's and c's are invalid -/
theorem ui_ci_bcs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "c", .str "b", .str "c", .str "b", .str "c"]) = false := by decide

/-- only a's and c's are invalid -/
theorem ui_ci_acs :
    jv2 [] [] 10 schContainsInteract
      (.arr [.str "c", .str "a", .str "c", .str "a", .str "c"]) = false := by decide

-- § "non-array instances are valid" (6 tests)

/-- ignores booleans -/
theorem ui_nonarray_bool : jv2 [] [] 10 (.A [.UI .F]) (.bool true) = true := by decide

/-- ignores integers -/
theorem ui_nonarray_int : jv2 [] [] 10 (.A [.UI .F]) (.int 123) = true := by decide

/-- ignores floats -/
theorem ui_nonarray_float : jv2 [] [] 10 (.A [.UI .F]) (.int 1) = true := by decide

/-- ignores objects -/
theorem ui_nonarray_obj : jv2 [] [] 10 (.A [.UI .F]) (.obj []) = true := by decide

/-- ignores strings -/
theorem ui_nonarray_str : jv2 [] [] 10 (.A [.UI .F]) (.str "foo") = true := by decide

/-- ignores null -/
theorem ui_nonarray_null : jv2 [] [] 10 (.A [.UI .F]) .null = true := by decide

-- § "unevaluatedItems with null instance elements" (1 test)

/-- allows null elements -/
theorem ui_null_elem :
    jv2 [] [] 10 (.A [.UI (.Tp ["null"])]) (.arr [.null]) = true := by decide

-- § "unevaluatedItems can see annotations from if without then and else" (2 tests)

private def schIfNoThen : S :=
  .A [.If (.A [.Pi [.Cn (.str "a")]]) none none, .UI .F]

/-- valid in case if is evaluated -/
theorem ui_if_nothen_valid :
    jv2 [] [] 10 schIfNoThen (.arr [.str "a"]) = true := by decide

/-- invalid in case if is evaluated (if fails, no annotations) -/
theorem ui_if_nothen_invalid :
    jv2 [] [] 10 schIfNoThen (.arr [.str "b"]) = false := by decide
