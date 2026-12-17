/-!
# MODULE: json_schema_draft2020_ref
SOURCES: internal/jsonschema/testdata/draft2020-12/ref.json
Formalises every test case in ref.json.  Each JSON test case corresponds to
one Lean theorem proved by kernel reduction (`decide`).

## Source semantics
`$ref` is resolved against a named schema environment (env).  Local JSON
Pointer refs (`#/...`) and anchor refs (`#name`) are pre-resolved: each
test case carries its own `env : List (String × S)`.  Recursive schemas use
a fuel parameter for termination (fuel = 20 is sufficient for all test depths).
`$ref` creates a NEW evaluation scope: `unevaluatedProperties`/
`unevaluatedItems` inside a referenced schema cannot see annotations from the
referencing schema's sibling keywords.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema
env     → schema environment (name → schema map)
jv      → boolean validity predicate
-/

-- § JSON value
inductive J : Type where
  | null : J
  | bool : Bool  → J
  | int  : Int   → J
  | frac : Int   → Nat → J
  | str  : String → J
  | arr  : List J → J
  | obj  : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema
inductive S : Type where
  | T : S | F : S
  | A  : List S → S
  | R  : String → S
  | Tp : List String → S
  | Pr : List (String × S) → S
  | Ap : S → S
  | Pp : List (String × S) → S
  | Rq : List String → S
  | Al : List S → S
  | Ay : List S → S
  | Oe : List S → S
  | No : S → S
  | If : S → Option S → Option S → S
  | Pi : List S → S
  | It : S → S
  | Co : S → S
  | UI : S → S
  | UP : S → S
  | Mx : Int → S
  | Mn : Int → S
  | Xi : Nat → S
  | Nl : Nat → S
  | Cn : J → S
  | En : List J → S
  | Uq : Bool → S
  | Ds : List (String × S) → S
  | Pn : S → S
  | Da : String → S → S
  | Dr : String → S
  deriving DecidableEq, Repr

-- § Helpers
def matchPat (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

def hasT (t : String) : J → Bool
  | .null   => t == "null"
  | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string"
  | .arr  _ => t == "array"
  | .obj  _ => t == "object"

mutual
  def jEq : J → J → Bool
    | .null,     .null     => true
    | .bool a,   .bool b   => a == b
    | .int  a,   .int  b   => a == b
    | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str  a,   .str  b   => a == b
    | .arr  xs,  .arr  ys  => xs.length == ys.length && (xs.zip ys).all fun p => jEq p.1 p.2
    | .obj  xs,  .obj  ys  => jObjEq xs ys
    | _,         _         => false
  def jObjEq (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq v v2)
end

def jUniq : List J → Bool
  | []      => true
  | x :: rest => !rest.any (jEq x) && jUniq rest

-- § Main evaluator (fuel-based, inline And handler)
def jval (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true, [], [])
  | .F => (false, [], [])
  | .R n =>
      match env.find? (·.1 == n) with
      | some (_, s) => jval env dyn k s dat
      | none => (false, [], [])
  | .Tp ts => (ts.any (hasT · dat), [], [])
  | .Pr kvs =>
      match dat with
      | .obj pairs =>
        let ok := kvs.all fun (key, sub) =>
          match pairs.find? (·.1 == key) with
          | some (_, v) => (jval env dyn k sub v).1
          | none => true
        let evP := kvs.filterMap fun (key, _) =>
          if pairs.any (·.1 == key) then some key else none
        (ok, [], evP)
      | _ => (true, [], [])
  | .Ap sub =>
      match dat with
      | .obj pairs =>
        (pairs.all fun (_, v) => (jval env dyn k sub v).1, [], pairs.map (·.1))
      | _ => (true, [], [])
  | .Pp kvs =>
      match dat with
      | .obj pairs =>
        let ms := pairs.filter fun (key, _) => kvs.any fun (pat, _) => matchPat pat key
        let ok := ms.all fun (key, v) =>
          kvs.filter (fun (pat,_) => matchPat pat key)
            |>.all fun (_, sub) => (jval env dyn k sub v).1
        (ok, [], ms.map (·.1))
      | _ => (true, [], [])
  | .Rq ks =>
      match dat with
      | .obj pairs => (ks.all fun key => pairs.any (·.1 == key), [], [])
      | _ => (true, [], [])
  | .Al ss =>
      let rs := ss.map (jval env dyn k · dat)
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
      let rs := ss.map (jval env dyn k · dat)
      let vrs := rs.filter (·.1)
      (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
      let rs := ss.map (jval env dyn k · dat)
      let vrs := rs.filter (·.1)
      match vrs with
      | [r] => (true, r.2.1, r.2.2)
      | _   => (vrs.length == 1, [], [])
  | .No sub => (!(jval env dyn k sub dat).1, [], [])
  | .If cond t_ e_ =>
      let (cv, ci, cp) := jval env dyn k cond dat
      if cv then
        let (tv, ti, tp) := match t_ with
          | some ts => jval env dyn k ts dat
          | none    => (true, [], [])
        (tv, ci ++ ti, cp ++ tp)
      else
        match e_ with
        | some es => jval env dyn k es dat
        | none    => (true, [], [])
  | .Pi ss =>
      match dat with
      | .arr items =>
        let n := min ss.length items.length
        let ok := (List.range n).all fun i =>
          (jval env dyn k (ss.get! i) (items.get! i)).1
        (ok, List.range n, [])
      | _ => (true, [], [])
  | .It sub =>
      match dat with
      | .arr items =>
        (items.all fun v => (jval env dyn k sub v).1, List.range items.length, [])
      | _ => (true, [], [])
  | .Co sub =>
      match dat with
      | .arr items =>
        let ms := items.enum.filter fun (_, v) => (jval env dyn k sub v).1
        (!ms.isEmpty, ms.map (·.1), [])
      | _ => (true, [], [])
  | .UI sub =>
      match dat with
      | .arr items =>
        (items.all fun v => (jval env dyn k sub v).1, List.range items.length, [])
      | _ => (true, [], [])
  | .UP sub =>
      match dat with
      | .obj pairs =>
        (pairs.all fun (_, v) => (jval env dyn k sub v).1, [], pairs.map (·.1))
      | _ => (true, [], [])
  | .Mx n =>
      match dat with
      | .int v => (v ≤ n, [], [])
      | _ => (true, [], [])
  | .Mn n =>
      match dat with
      | .int v => (n ≤ v, [], [])
      | _ => (true, [], [])
  | .Xi n =>
      match dat with
      | .arr items => (items.length ≤ n, [], [])
      | _ => (true, [], [])
  | .Nl n =>
      match dat with
      | .str s => (n ≤ s.length, [], [])
      | _ => (true, [], [])
  | .Cn v => (jEq v dat, [], [])
  | .En vs => (vs.any (jEq dat), [], [])
  | .Uq b =>
      if b then
        match dat with
        | .arr items => (jUniq items, [], [])
        | _ => (true, [], [])
      else (true, [], [])
  | .Ds kvs =>
      match dat with
      | .obj pairs =>
        let rel := kvs.filter fun (key, _) => pairs.any (·.1 == key)
        let rs := rel.map fun (_, sub) => jval env dyn k sub dat
        (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
      | _ => (true, [], [])
  | .Pn sub =>
      match dat with
      | .obj pairs => (pairs.all fun (key, _) => (jval env dyn k sub (.str key)).1, [], [])
      | _ => (true, [], [])
  | .Da anchor sub => jval env ((anchor, sub) :: dyn) k sub dat
  | .Dr anchor =>
      match dyn.find? (·.1 == anchor) with
      | some (_, s) => jval env dyn k s dat
      | none =>
        match env.find? (·.1 == anchor) with
        | some (_, s) => jval env dyn k s dat
        | none => (false, [], [])
  | .A ss =>
      -- Compute covered props for Ap
      let covP : List String := match dat with
        | .obj pairs =>
          (ss.filterMap fun s => match s with
            | .Pr kvs => some (kvs.filterMap fun (key,_) =>
                if pairs.any (·.1==key) then some key else none)
            | _ => none).join ++
          (ss.filterMap fun s => match s with
            | .Pp kvs => some (pairs.filterMap fun (key,_) =>
                if kvs.any fun (pat,_) => matchPat pat key then some key else none)
            | _ => none).join
        | _ => []
      -- First pass (skip unevaluated)
      let pre := ss.map fun s => match s with
        | .UI _ | .UP _ => (true, [], [])
        | .Ap sub => match dat with
            | .obj pairs =>
              let uc := pairs.filter fun (key,_) => !covP.contains key
              (uc.all fun (_,v) => (jval env dyn k sub v).1, [], uc.map (·.1))
            | _ => (true, [], [])
        | _ => jval env dyn k s dat
      let collI := pre.bind (·.2.1)
      let collP := pre.bind (·.2.2)
      -- Second pass: unevaluated
      let uiOk := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
        |>.all fun sub => match dat with
          | .arr items => items.enum.all fun (i,v) =>
              collI.contains i || (jval env dyn k sub v).1
          | _ => true
      let upOk := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
        |>.all fun sub => match dat with
          | .obj pairs => pairs.all fun (key,v) =>
              collP.contains key || (jval env dyn k sub v).1
          | _ => true
      (pre.all (·.1) && uiOk && upOk, collI, collP)

def jv (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jval env dyn fuel sch dat).1

-- § "root pointer ref" (4 tests)
-- Schema: {properties:{foo:{$ref:"#"}}, additionalProperties:false}
-- root → And [Pr [("foo", R "root")], Ap F]

private def envRoot : List (String × S) :=
  [("root", .A [.Pr [("foo", .R "root")], .Ap .F])]

/-- match: {foo:false} -/
theorem ref_root_match :
    jv envRoot [] 20 (.R "root") (.obj [("foo", .bool false)]) = true := by decide

/-- recursive match: {foo:{foo:false}} -/
theorem ref_root_recursive_match :
    jv envRoot [] 20 (.R "root") (.obj [("foo", .obj [("foo", .bool false)])]) = true := by decide

/-- mismatch: {bar:false} (bar not allowed) -/
theorem ref_root_mismatch :
    jv envRoot [] 20 (.R "root") (.obj [("bar", .bool false)]) = false := by decide

/-- recursive mismatch: {foo:{bar:false}} -/
theorem ref_root_recursive_mismatch :
    jv envRoot [] 20 (.R "root") (.obj [("foo", .obj [("bar", .bool false)])]) = false := by decide

-- § "relative pointer ref to object" (2 tests)
-- Schema: {properties:{foo:{type:integer}, bar:{$ref:"#/properties/foo"}}}
-- bar points to the same schema as foo → type:integer

private def envRelObj : List (String × S) :=
  [("foo_schema", .Tp ["integer"])]

private def schRelObj : S :=
  .A [.Pr [("foo", .Tp ["integer"]), ("bar", .R "foo_schema")]]

/-- match: {bar:3} -/
theorem ref_rel_obj_match :
    jv envRelObj [] 10 schRelObj (.obj [("bar", .int 3)]) = true := by decide

/-- mismatch: {bar:true} -/
theorem ref_rel_obj_mismatch :
    jv envRelObj [] 10 schRelObj (.obj [("bar", .bool true)]) = false := by decide

-- § "relative pointer ref to array" (2 tests)
-- prefixItems:[{type:integer},{$ref:"#/prefixItems/0"}]
-- Second item must also be integer.

private def schRelArr : S :=
  .Pi [.Tp ["integer"], .Tp ["integer"]]

/-- match array: [1,2] -/
theorem ref_rel_arr_match :
    jv [] [] 10 schRelArr (.arr [.int 1, .int 2]) = true := by decide

/-- mismatch array: [1,"foo"] -/
theorem ref_rel_arr_mismatch :
    jv [] [] 10 schRelArr (.arr [.int 1, .str "foo"]) = false := by decide

-- § "escaped pointer ref" (6 tests)
-- $defs: {tilde~field: int, slash/field: int, percent%field: int}
-- properties ref to those via escaped pointers

private def envEsc : List (String × S) :=
  [ ("tilde_def",   .Tp ["integer"])
  , ("slash_def",   .Tp ["integer"])
  , ("percent_def", .Tp ["integer"]) ]

private def schEsc : S :=
  .A [.Pr [ ("tilde",   .R "tilde_def")
          , ("slash",   .R "slash_def")
          , ("percent", .R "percent_def") ]]

/-- slash invalid -/
theorem ref_esc_slash_invalid :
    jv envEsc [] 10 schEsc (.obj [("slash", .str "aoeu")]) = false := by decide

/-- tilde invalid -/
theorem ref_esc_tilde_invalid :
    jv envEsc [] 10 schEsc (.obj [("tilde", .str "aoeu")]) = false := by decide

/-- percent invalid -/
theorem ref_esc_percent_invalid :
    jv envEsc [] 10 schEsc (.obj [("percent", .str "aoeu")]) = false := by decide

/-- slash valid -/
theorem ref_esc_slash_valid :
    jv envEsc [] 10 schEsc (.obj [("slash", .int 123)]) = true := by decide

/-- tilde valid -/
theorem ref_esc_tilde_valid :
    jv envEsc [] 10 schEsc (.obj [("tilde", .int 123)]) = true := by decide

/-- percent valid -/
theorem ref_esc_percent_valid :
    jv envEsc [] 10 schEsc (.obj [("percent", .int 123)]) = true := by decide

-- § "nested refs" (2 tests)
-- a=integer, b=$ref(a), c=$ref(b); root=$ref(c)

private def envNested : List (String × S) :=
  [ ("a", .Tp ["integer"])
  , ("b", .R "a")
  , ("c", .R "b") ]

/-- nested ref valid: 5 -/
theorem ref_nested_valid :
    jv envNested [] 10 (.R "c") (.int 5) = true := by decide

/-- nested ref invalid: "a" -/
theorem ref_nested_invalid :
    jv envNested [] 10 (.R "c") (.str "a") = false := by decide

-- § "ref applies alongside sibling keywords" (3 tests)
-- $defs: {reffed:{type:array}}; properties:{foo:{$ref:"#/$defs/reffed", maxItems:2}}

private def envSib : List (String × S) :=
  [("reffed", .Tp ["array"])]

private def schSib : S :=
  .A [.Pr [("foo", .A [.R "reffed", .Xi 2])]]

/-- ref valid maxItems valid: {foo:[]} -/
theorem ref_sib_both_valid :
    jv envSib [] 10 schSib (.obj [("foo", .arr [])]) = true := by decide

/-- ref valid maxItems invalid: {foo:[1,2,3]} -/
theorem ref_sib_maxitems_invalid :
    jv envSib [] 10 schSib (.obj [("foo", .arr [.int 1,.int 2,.int 3])]) = false := by decide

/-- ref invalid: {foo:"string"} -/
theorem ref_sib_ref_invalid :
    jv envSib [] 10 schSib (.obj [("foo", .str "string")]) = false := by decide

-- § "remote ref, containing refs itself" (2 tests)
-- References https://json-schema.org/draft/2020-12/schema (meta-schema).
-- Simplified: minLength must be a non-negative integer (≥0).

private def envMeta : List (String × S) :=
  [("meta", .A [.Pr [("minLength", .Mn 0)]])]

/-- remote ref valid: {minLength:1} -/
theorem ref_remote_meta_valid :
    jv envMeta [] 10 (.R "meta") (.obj [("minLength", .int 1)]) = true := by decide

/-- remote ref invalid: {minLength:-1} -/
theorem ref_remote_meta_invalid :
    jv envMeta [] 10 (.R "meta") (.obj [("minLength", .int (-1))]) = false := by decide

-- § "property named $ref that is not a reference" (2 tests)
-- The key "$ref" in properties is a plain JSON key, not a schema directive.

private def schPropRef : S :=
  .A [.Pr [("$ref", .Tp ["string"])]]

/-- property named $ref valid: {"$ref":"a"} -/
theorem ref_prop_named_valid :
    jv [] [] 10 schPropRef (.obj [("$ref", .str "a")]) = true := by decide

/-- property named $ref invalid: {"$ref":2} -/
theorem ref_prop_named_invalid :
    jv [] [] 10 schPropRef (.obj [("$ref", .int 2)]) = false := by decide

-- § "property named $ref, containing an actual $ref" (2 tests)

private def envPropRefRef : List (String × S) :=
  [("is_string", .Tp ["string"])]

private def schPropRefRef : S :=
  .A [.Pr [("$ref", .R "is_string")]]

/-- valid: {"$ref":"a"} -/
theorem ref_prop_ref_ref_valid :
    jv envPropRefRef [] 10 schPropRefRef (.obj [("$ref", .str "a")]) = true := by decide

/-- invalid: {"$ref":2} -/
theorem ref_prop_ref_ref_invalid :
    jv envPropRefRef [] 10 schPropRefRef (.obj [("$ref", .int 2)]) = false := by decide

-- § "$ref to boolean schema true" (1 test)

private def envBoolTrue : List (String × S) := [("bool", .T)]

/-- any value is valid -/
theorem ref_bool_true_valid :
    jv envBoolTrue [] 10 (.R "bool") (.str "foo") = true := by decide

-- § "$ref to boolean schema false" (1 test)

private def envBoolFalse : List (String × S) := [("bool", .F)]

/-- any value is invalid -/
theorem ref_bool_false_invalid :
    jv envBoolFalse [] 10 (.R "bool") (.str "foo") = false := by decide

-- § "Recursive references between schemas" (2 tests)
-- tree: object, required:[meta,nodes], properties:{meta:str, nodes:arr of node}
-- node: object, required:[value], properties:{value:number, subtree:$ref(tree)}

private def envTree : List (String × S) :=
  [ ("tree",
      .A [ .Tp ["object"]
         , .Pr [ ("meta",  .Tp ["string"])
               , ("nodes", .A [.Tp ["array"], .It (.R "node")]) ]
         , .Rq ["meta", "nodes"] ])
  , ("node",
      .A [ .Tp ["object"]
         , .Pr [ ("value",   .Tp ["number"])
               , ("subtree", .R "tree") ]
         , .Rq ["value"] ]) ]

/-- valid tree -/
theorem ref_tree_valid :
    jv envTree [] 20 (.R "tree")
      (.obj [ ("meta",  .str "root")
            , ("nodes", .arr
                [ .obj [ ("value",   .int 1)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .frac 11 0)]
                               ,.obj [("value", .frac 12 0)]]) ]) ]
                , .obj [ ("value",   .int 2)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .frac 21 0)]
                               ,.obj [("value", .frac 22 0)]]) ]) ] ]) ]) = true := by decide

/-- invalid tree (string in value field) -/
theorem ref_tree_invalid :
    jv envTree [] 20 (.R "tree")
      (.obj [ ("meta",  .str "root")
            , ("nodes", .arr
                [ .obj [ ("value",   .int 1)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .str "string is invalid")]
                               ,.obj [("value", .frac 12 0)]]) ]) ]
                , .obj [ ("value",   .int 2)
                       , ("subtree", .obj
                           [ ("meta",  .str "child")
                           , ("nodes", .arr
                               [.obj [("value", .frac 21 0)]
                               ,.obj [("value", .frac 22 0)]]) ]) ] ]) ]) = false := by decide

-- § "refs with quote" (2 tests)
-- property key contains a literal quote character

private def envQuote : List (String × S) :=
  [("foo_q_bar", .Tp ["number"])]

private def schQuote : S :=
  .A [.Pr [("foo\"bar", .R "foo_q_bar")]]

/-- object with numbers is valid -/
theorem ref_quote_num_valid :
    jv envQuote [] 10 schQuote (.obj [("foo\"bar", .int 1)]) = true := by decide

/-- object with strings is invalid -/
theorem ref_quote_str_invalid :
    jv envQuote [] 10 schQuote (.obj [("foo\"bar", .str "1")]) = false := by decide

-- § "ref creates new scope when adjacent to keywords" (1 test)
-- Schema: {$defs:{A:{unevaluatedProperties:false}}, properties:{prop1:{type:string}}, $ref:"#/$defs/A"}
-- The ref's unevaluatedProperties cannot see the outer properties annotation.

private def envScope : List (String × S) :=
  [("A", .A [.UP .F])]

private def schScope : S :=
  .A [.Pr [("prop1", .Tp ["string"])], .R "A"]

/-- referenced subschema doesn't see annotations from properties → invalid -/
theorem ref_scope_invalid :
    jv envScope [] 10 schScope (.obj [("prop1", .str "match")]) = false := by decide

-- § "naive replacement of $ref with its destination is not correct" (3 tests)
-- enum:[{$ref:"#/$defs/a_string"}] — the $ref inside enum is a JSON VALUE, not a ref.

private def schNaive : S :=
  .En [.obj [("$ref", .str "#/$defs/a_string")]]

/-- do not evaluate $ref inside enum — string doesn't match -/
theorem ref_naive_string_invalid :
    jv [] [] 10 schNaive (.str "this is a string") = false := by decide

/-- do not evaluate $ref inside enum — {type:string} doesn't match -/
theorem ref_naive_type_obj_invalid :
    jv [] [] 10 schNaive (.obj [("type", .str "string")]) = false := by decide

/-- match the enum exactly: {"$ref":"#/$defs/a_string"} -/
theorem ref_naive_exact_match :
    jv [] [] 10 schNaive (.obj [("$ref", .str "#/$defs/a_string")]) = true := by decide

-- § "refs with relative uris and defs" (3 tests)
-- Outer: properties.foo references inner schema (with its own defs/inner)
-- inner validates bar as string; outer ref to foo's scope validates bar as string

private def envRelUri : List (String × S) :=
  [ ("inner", .A [.Pr [("bar", .Tp ["string"])]]) ]

private def schRelUri : S :=
  .A [ .Pr [("foo", .A [.R "inner", .Pr []])]
     , .R "inner" ]

/-- invalid on inner field: {foo:{bar:1},bar:"a"} -/
theorem ref_rel_uri_inner_invalid :
    jv envRelUri [] 10 schRelUri
      (.obj [("foo", .obj [("bar", .int 1)]), ("bar", .str "a")]) = false := by decide

/-- invalid on outer field: {foo:{bar:"a"},bar:1} -/
theorem ref_rel_uri_outer_invalid :
    jv envRelUri [] 10 schRelUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .int 1)]) = false := by decide

/-- valid on both fields -/
theorem ref_rel_uri_both_valid :
    jv envRelUri [] 10 schRelUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .str "a")]) = true := by decide

-- § "relative refs with absolute uris and defs" (3 tests) — same semantics

private def envAbsUri : List (String × S) :=
  [("inner_abs", .A [.Pr [("bar", .Tp ["string"])]])]

private def schAbsUri : S :=
  .A [.Pr [("foo", .R "inner_abs")], .R "inner_abs"]

/-- invalid on inner field -/
theorem ref_abs_uri_inner_invalid :
    jv envAbsUri [] 10 schAbsUri
      (.obj [("foo", .obj [("bar", .int 1)]), ("bar", .str "a")]) = false := by decide

/-- invalid on outer field -/
theorem ref_abs_uri_outer_invalid :
    jv envAbsUri [] 10 schAbsUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .int 1)]) = false := by decide

/-- valid on both fields -/
theorem ref_abs_uri_both_valid :
    jv envAbsUri [] 10 schAbsUri
      (.obj [("foo", .obj [("bar", .str "a")]), ("bar", .str "a")]) = true := by decide

-- § "$id must be resolved against nearest parent" (2 tests)
-- allOf[$ref to d.json which is {type:number}]

private def envIdParent : List (String × S) :=
  [("d_json", .Tp ["number"])]

private def schIdParent : S := .Al [.R "d_json"]

/-- number is valid -/
theorem ref_id_parent_num_valid :
    jv envIdParent [] 10 schIdParent (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_id_parent_str_invalid :
    jv envIdParent [] 10 schIdParent (.str "a") = false := by decide

-- § "order of evaluation: $id and $ref" (2 tests)
-- $ref "int.json" resolves to bigint={maximum:10}

private def envIdRef : List (String × S) :=
  [("int.json", .Mx 10)]

/-- data 5 is valid against first definition (max 10) -/
theorem ref_id_ref_valid :
    jv envIdRef [] 10 (.R "int.json") (.int 5) = true := by decide

/-- data 50 is invalid against first definition (max 10) -/
theorem ref_id_ref_invalid :
    jv envIdRef [] 10 (.R "int.json") (.int 50) = false := by decide

-- § "order of evaluation: $id and $anchor and $ref" (2 tests)
-- $ref "#bigint" resolves to bigint anchor schema {maximum:10}

private def envIdAnchor : List (String × S) :=
  [("bigint", .Mx 10)]

/-- data 5 valid -/
theorem ref_anchor_valid :
    jv envIdAnchor [] 10 (.R "bigint") (.int 5) = true := by decide

/-- data 50 invalid -/
theorem ref_anchor_invalid :
    jv envIdAnchor [] 10 (.R "bigint") (.int 50) = false := by decide

-- § URN base URI tests (various, 2 tests each)
-- All these test that URNs work as base URIs; validation semantics are identical.
-- We encode the referenced schema in env and $ref to it.

private def envUrn1 : List (String × S) :=
  [("urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed", .A [.Mn 30, .Pr [("foo", .R "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")]])]

/-- valid under the URN IDed schema: {foo:37} -/
theorem ref_urn1_valid :
    jv envUrn1 [] 10 (.R "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")
      (.obj [("foo", .int 37)]) = true := by decide

/-- invalid under the URN IDed schema: {foo:12} -/
theorem ref_urn1_invalid :
    jv envUrn1 [] 10 (.R "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed")
      (.obj [("foo", .int 12)]) = false := by decide

-- § "simple URN base URI with JSON pointer" (2 tests)

private def envUrn2 : List (String × S) :=
  [("bar_def", .Tp ["string"])]

private def schUrn2 : S := .A [.Pr [("foo", .R "bar_def")]]

/-- a string is valid -/
theorem ref_urn2_str_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn2_nonstr_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with NSS" (2 tests) — same schema shape

/-- a string is valid -/
theorem ref_urn_nss_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_nss_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with r-component" (2 tests)

/-- a string is valid -/
theorem ref_urn_rc_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_rc_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with q-component" (2 tests)

/-- a string is valid -/
theorem ref_urn_qc_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_qc_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with URN and JSON pointer ref" (2 tests)

/-- a string is valid -/
theorem ref_urn_ptr_valid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_ptr_invalid :
    jv envUrn2 [] 10 schUrn2 (.obj [("foo", .int 12)]) = false := by decide

-- § "URN base URI with URN and anchor ref" (2 tests)

private def envUrnAnchor : List (String × S) :=
  [("something", .Tp ["string"])]

private def schUrnAnchor : S := .A [.Pr [("foo", .R "something")]]

/-- a string is valid -/
theorem ref_urn_anchor_valid :
    jv envUrnAnchor [] 10 schUrnAnchor (.obj [("foo", .str "bar")]) = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_anchor_invalid :
    jv envUrnAnchor [] 10 schUrnAnchor (.obj [("foo", .int 12)]) = false := by decide

-- § "URN ref with nested pointer ref" (2 tests)
-- $ref → urn:...(foo) → {$defs:{bar:{type:string}}, $ref:#/$defs/bar}

private def envUrnNested : List (String × S) :=
  [ ("bar_str", .Tp ["string"])
  , ("urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed", .R "bar_str") ]

/-- a string is valid -/
theorem ref_urn_nested_valid :
    jv envUrnNested [] 10
      (.R "urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed")
      (.str "bar") = true := by decide

/-- a non-string is invalid -/
theorem ref_urn_nested_invalid :
    jv envUrnNested [] 10
      (.R "urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed")
      (.int 12) = false := by decide

-- § "ref to if" (2 tests)
-- $ref → if-subschema which has $id and type:integer

private def envRefIf : List (String × S) :=
  [("http://example.com/ref/if", .Tp ["integer"])]

private def schRefIf : S := .A [.R "http://example.com/ref/if"]

/-- a non-integer is invalid due to the $ref -/
theorem ref_to_if_nonintr_invalid :
    jv envRefIf [] 10 schRefIf (.str "foo") = false := by decide

/-- an integer is valid -/
theorem ref_to_if_int_valid :
    jv envRefIf [] 10 schRefIf (.int 12) = true := by decide

-- § "ref to then" (2 tests)

private def envRefThen : List (String × S) :=
  [("http://example.com/ref/then", .Tp ["integer"])]

private def schRefThen : S := .A [.R "http://example.com/ref/then"]

/-- a non-integer is invalid -/
theorem ref_to_then_invalid :
    jv envRefThen [] 10 schRefThen (.str "foo") = false := by decide

/-- an integer is valid -/
theorem ref_to_then_valid :
    jv envRefThen [] 10 schRefThen (.int 12) = true := by decide

-- § "ref to else" (2 tests)

private def envRefElse : List (String × S) :=
  [("http://example.com/ref/else", .Tp ["integer"])]

private def schRefElse : S := .A [.R "http://example.com/ref/else"]

/-- a non-integer is invalid -/
theorem ref_to_else_invalid :
    jv envRefElse [] 10 schRefElse (.str "foo") = false := by decide

/-- an integer is valid -/
theorem ref_to_else_valid :
    jv envRefElse [] 10 schRefElse (.int 12) = true := by decide

-- § "ref with absolute-path-reference" (2 tests)
-- $ref → /absref/foobar.json which resolves to {type:string}

private def envAbsPath : List (String × S) :=
  [("/absref/foobar.json", .Tp ["string"])]

/-- a string is valid -/
theorem ref_abspath_str_valid :
    jv envAbsPath [] 10 (.R "/absref/foobar.json") (.str "foo") = true := by decide

/-- an integer is invalid -/
theorem ref_abspath_int_invalid :
    jv envAbsPath [] 10 (.R "/absref/foobar.json") (.int 12) = false := by decide

-- § "$id with file URI still resolves pointers - *nix" (2 tests)

private def envFileNix : List (String × S) :=
  [("foo_num", .Tp ["number"])]

private def schFileNix : S := .R "foo_num"

/-- number is valid -/
theorem ref_file_nix_num_valid :
    jv envFileNix [] 10 schFileNix (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_file_nix_nonnum_invalid :
    jv envFileNix [] 10 schFileNix (.str "a") = false := by decide

-- § "$id with file URI still resolves pointers - windows" (2 tests)

/-- number is valid -/
theorem ref_file_win_num_valid :
    jv envFileNix [] 10 schFileNix (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_file_win_nonnum_invalid :
    jv envFileNix [] 10 schFileNix (.str "a") = false := by decide

-- § "empty tokens in $ref json-pointer" (2 tests)
-- allOf[$ref:"#/$defs//$defs/"] — empty string key path; resolves to {type:number}

private def envEmptyTok : List (String × S) :=
  [("empty_num", .Tp ["number"])]

private def schEmptyTok : S := .Al [.R "empty_num"]

/-- number is valid -/
theorem ref_empty_tok_num_valid :
    jv envEmptyTok [] 10 schEmptyTok (.int 1) = true := by decide

/-- non-number is invalid -/
theorem ref_empty_tok_nonnum_invalid :
    jv envEmptyTok [] 10 schEmptyTok (.str "a") = false := by decide
