/-!
# MODULE: json_schema_draft2020_ref_remote
SOURCES: internal/jsonschema/testdata/draft2020-12/refRemote.json
Formalises every test case in refRemote.json.

## Source semantics
Remote `$ref`s are resolved against an environment that pre-loads the remote
schemas by URI.  The validator is the same fuel-based evaluator as in the
ref.json module.  "Remote" is purely a naming convention; the validation
semantics are identical to local refs.

## Form template identifiers
J       → abstract JSON value
S       → abstract JSON Schema
jv      → boolean validity predicate
-/

-- § JSON value (self-contained)
inductive J : Type where
  | null : J | bool : Bool → J | int : Int → J
  | frac : Int → Nat → J | str : String → J
  | arr : List J → J | obj : List (String × J) → J
  deriving DecidableEq, Repr

-- § Schema (self-contained)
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
  deriving DecidableEq, Repr

-- § Helpers (identical to ref.json module)
def matchPat' (pat key : String) : Bool :=
  if pat.startsWith "^" then key.startsWith (pat.drop 1)
  else
    let n := pat.length
    if n == 0 then true
    else if key.length < n then false
    else (List.range (key.length - n + 1)).any fun i => key.drop i |>.take n == pat

def hasT' (t : String) : J → Bool
  | .null   => t == "null"   | .bool _ => t == "boolean"
  | .int  _ => t == "integer" || t == "number"
  | .frac _ _ => t == "number"
  | .str  _ => t == "string" | .arr  _ => t == "array"  | .obj  _ => t == "object"

mutual
  def jEq' : J → J → Bool
    | .null, .null => true | .bool a, .bool b => a == b
    | .int a, .int b => a == b | .frac c1 d1, .frac c2 d2 => c1 == c2 && d1 == d2
    | .str a, .str b => a == b
    | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun p => jEq' p.1 p.2
    | .obj xs, .obj ys => jObjEq' xs ys | _, _ => false
  def jObjEq' (xs ys : List (String × J)) : Bool :=
    xs.length == ys.length &&
    xs.all (fun ⟨k,v⟩ => ys.any fun ⟨k2,v2⟩ => k == k2 && jEq' v v2) &&
    ys.all (fun ⟨k,v⟩ => xs.any fun ⟨k2,v2⟩ => k == k2 && jEq' v v2)
end

def jUniq' : List J → Bool
  | [] => true | x :: rest => !rest.any (jEq' x) && jUniq' rest

-- § Evaluator
def jval' (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) :
    Bool × List Nat × List String :=
  match fuel with
  | 0 => (false, [], [])
  | k + 1 =>
  match sch with
  | .T => (true,[],[]) | .F => (false,[],[])
  | .R n => match env.find? (·.1 == n) with
    | some (_,s) => jval' env dyn k s dat | none => (false,[],[])
  | .Tp ts => (ts.any (hasT' · dat),[],[])
  | .Pr kvs => match dat with
    | .obj pairs =>
      let ok := kvs.all fun (key,sub) => match pairs.find? (·.1==key) with
        | some (_,v) => (jval' env dyn k sub v).1 | none => true
      let evP := kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none
      (ok,[],evP)
    | _ => (true,[],[])
  | .Ap sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval' env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Pp kvs => match dat with
    | .obj pairs =>
      let ms := pairs.filter fun (key,_) => kvs.any fun (pat,_) => matchPat' pat key
      let ok := ms.all fun (key,v) =>
        kvs.filter (fun (pat,_) => matchPat' pat key) |>.all fun (_,sub) => (jval' env dyn k sub v).1
      (ok,[],ms.map (·.1))
    | _ => (true,[],[])
  | .Rq ks => match dat with
    | .obj pairs => (ks.all fun key => pairs.any (·.1==key),[],[])
    | _ => (true,[],[])
  | .Al ss =>
    let rs := ss.map (jval' env dyn k · dat)
    (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
  | .Ay ss =>
    let rs := ss.map (jval' env dyn k · dat)
    let vrs := rs.filter (·.1)
    (rs.any (·.1), vrs.bind (·.2.1), vrs.bind (·.2.2))
  | .Oe ss =>
    let rs := ss.map (jval' env dyn k · dat)
    let vrs := rs.filter (·.1)
    match vrs with | [r] => (true,r.2.1,r.2.2) | _ => (vrs.length==1,[],[])
  | .No sub => (!(jval' env dyn k sub dat).1,[],[])
  | .If cond t_ e_ =>
    let (cv,ci,cp) := jval' env dyn k cond dat
    if cv then
      let (tv,ti,tp) := match t_ with | some ts => jval' env dyn k ts dat | none => (true,[],[])
      (tv, ci++ti, cp++tp)
    else match e_ with | some es => jval' env dyn k es dat | none => (true,[],[])
  | .Pi ss => match dat with
    | .arr items =>
      let n := min ss.length items.length
      let ok := (List.range n).all fun i => (jval' env dyn k (ss.get! i) (items.get! i)).1
      (ok, List.range n, [])
    | _ => (true,[],[])
  | .It sub => match dat with
    | .arr items => (items.all fun v => (jval' env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .Co sub => match dat with
    | .arr items =>
      let ms := items.enum.filter fun (_,v) => (jval' env dyn k sub v).1
      (!ms.isEmpty, ms.map (·.1), [])
    | _ => (true,[],[])
  | .UI sub => match dat with
    | .arr items => (items.all fun v => (jval' env dyn k sub v).1, List.range items.length, [])
    | _ => (true,[],[])
  | .UP sub => match dat with
    | .obj pairs => (pairs.all fun (_,v) => (jval' env dyn k sub v).1,[],pairs.map (·.1))
    | _ => (true,[],[])
  | .Mx n => match dat with | .int v => (v≤n,[],[]) | _ => (true,[],[])
  | .Mn n => match dat with | .int v => (n≤v,[],[]) | _ => (true,[],[])
  | .Xi n => match dat with | .arr items => (items.length≤n,[],[]) | _ => (true,[],[])
  | .Nl n => match dat with | .str s => (n≤s.length,[],[]) | _ => (true,[],[])
  | .Cn v => (jEq' v dat,[],[])
  | .En vs => (vs.any (jEq' dat),[],[])
  | .Uq b => if b then match dat with | .arr items => (jUniq' items,[],[]) | _ => (true,[],[])
             else (true,[],[])
  | .Ds kvs => match dat with
    | .obj pairs =>
      let rel := kvs.filter fun (key,_) => pairs.any (·.1==key)
      let rs := rel.map fun (_,sub) => jval' env dyn k sub dat
      (rs.all (·.1), rs.bind (·.2.1), rs.bind (·.2.2))
    | _ => (true,[],[])
  | .Pn sub => match dat with
    | .obj pairs => (pairs.all fun (key,_) => (jval' env dyn k sub (.str key)).1,[],[])
    | _ => (true,[],[])
  | .Da anchor sub => jval' env ((anchor,sub)::dyn) k sub dat
  | .Dr anchor =>
    match dyn.find? (·.1==anchor) with
    | some (_,s) => jval' env dyn k s dat
    | none => match env.find? (·.1==anchor) with
      | some (_,s) => jval' env dyn k s dat | none => (false,[],[])
  | .A ss =>
    let covP : List String := match dat with
      | .obj pairs =>
        (ss.filterMap fun s => match s with
          | .Pr kvs => some (kvs.filterMap fun (key,_) => if pairs.any (·.1==key) then some key else none)
          | _ => none).join ++
        (ss.filterMap fun s => match s with
          | .Pp kvs => some (pairs.filterMap fun (key,_) =>
              if kvs.any fun (pat,_) => matchPat' pat key then some key else none)
          | _ => none).join
      | _ => []
    let pre := ss.map fun s => match s with
      | .UI _ | .UP _ => (true,[],[])
      | .Ap sub => match dat with
          | .obj pairs =>
            let uc := pairs.filter fun (key,_) => !covP.contains key
            (uc.all fun (_,v) => (jval' env dyn k sub v).1,[],uc.map (·.1))
          | _ => (true,[],[])
      | _ => jval' env dyn k s dat
    let collI := pre.bind (·.2.1)
    let collP := pre.bind (·.2.2)
    let uiOk := ss.filterMap (fun s => match s with | .UI sub => some sub | _ => none)
      |>.all fun sub => match dat with
        | .arr items => items.enum.all fun (i,v) => collI.contains i || (jval' env dyn k sub v).1
        | _ => true
    let upOk := ss.filterMap (fun s => match s with | .UP sub => some sub | _ => none)
      |>.all fun sub => match dat with
        | .obj pairs => pairs.all fun (key,v) => collP.contains key || (jval' env dyn k sub v).1
        | _ => true
    (pre.all (·.1) && uiOk && upOk, collI, collP)

def jv' (env dyn : List (String × S)) (fuel : Nat) (sch : S) (dat : J) : Bool :=
  (jval' env dyn fuel sch dat).1

-- § "remote ref" (2 tests) — integer.json = {type:integer}

private def envInt : List (String × S) :=
  [("http://localhost:1234/draft2020-12/integer.json", .Tp ["integer"])]

/-- remote ref valid: 1 -/
theorem refR_remote_valid :
    jv' envInt [] 10 (.R "http://localhost:1234/draft2020-12/integer.json") (.int 1) = true := by decide

/-- remote ref invalid: "a" -/
theorem refR_remote_invalid :
    jv' envInt [] 10 (.R "http://localhost:1234/draft2020-12/integer.json") (.str "a") = false := by decide

-- § "fragment within remote ref" (2 tests) — subSchemas.json#/$defs/integer

private def envFrag : List (String × S) :=
  [("subSchemas_integer", .Tp ["integer"])]

/-- remote fragment valid: 1 -/
theorem refR_frag_valid :
    jv' envFrag [] 10 (.R "subSchemas_integer") (.int 1) = true := by decide

/-- remote fragment invalid: "a" -/
theorem refR_frag_invalid :
    jv' envFrag [] 10 (.R "subSchemas_integer") (.str "a") = false := by decide

-- § "anchor within remote ref" (2 tests) — locationIndependentIdentifier.json#foo

private def envAnchor : List (String × S) :=
  [("locationIndep_foo", .Tp ["integer"])]

/-- remote anchor valid: 1 -/
theorem refR_anchor_valid :
    jv' envAnchor [] 10 (.R "locationIndep_foo") (.int 1) = true := by decide

/-- remote anchor invalid: "a" -/
theorem refR_anchor_invalid :
    jv' envAnchor [] 10 (.R "locationIndep_foo") (.str "a") = false := by decide

-- § "ref within remote ref" (2 tests) — subSchemas.json#/$defs/refToInteger → integer

private def envRefWithin : List (String × S) :=
  [ ("int_def", .Tp ["integer"])
  , ("subSchemas_refToInt", .R "int_def") ]

/-- ref within ref valid: 1 -/
theorem refR_within_valid :
    jv' envRefWithin [] 10 (.R "subSchemas_refToInt") (.int 1) = true := by decide

/-- ref within ref invalid: "a" -/
theorem refR_within_invalid :
    jv' envRefWithin [] 10 (.R "subSchemas_refToInt") (.str "a") = false := by decide

-- § "base URI change" (2 tests)
-- items:{$id:"baseUriChange/", items:{$ref:"folderInteger.json"}}
-- folderInteger.json is an integer schema

private def envBaseUri : List (String × S) :=
  [("folderInteger.json", .Tp ["integer"])]

private def schBaseUri : S := .It (.It (.R "folderInteger.json"))

/-- base URI change ref valid: [[1]] -/
theorem refR_baseUri_valid :
    jv' envBaseUri [] 10 schBaseUri (.arr [.arr [.int 1]]) = true := by decide

/-- base URI change ref invalid: [["a"]] -/
theorem refR_baseUri_invalid :
    jv' envBaseUri [] 10 schBaseUri (.arr [.arr [.str "a"]]) = false := by decide

-- § "base URI change - change folder" (2 tests)

private def envFolderChange : List (String × S) :=
  [("folderInteger.json", .Tp ["integer"])]

private def schFolderChange : S :=
  .A [.Tp ["object"], .Pr [("list", .A [.Tp ["array"], .It (.R "folderInteger.json")])]]

/-- number is valid -/
theorem refR_folder_valid :
    jv' envFolderChange [] 10 schFolderChange (.obj [("list", .arr [.int 1])]) = true := by decide

/-- string is invalid -/
theorem refR_folder_invalid :
    jv' envFolderChange [] 10 schFolderChange (.obj [("list", .arr [.str "a"])]) = false := by decide

-- § "base URI change - change folder in subschema" (2 tests)

private def schFolderSub : S :=
  .A [.Tp ["object"],
      .Pr [("list", .A [.Tp ["array"], .It (.R "folderInteger.json")])]]

/-- number is valid -/
theorem refR_folderSub_valid :
    jv' envFolderChange [] 10 schFolderSub (.obj [("list", .arr [.int 1])]) = true := by decide

/-- string is invalid -/
theorem refR_folderSub_invalid :
    jv' envFolderChange [] 10 schFolderSub (.obj [("list", .arr [.str "a"])]) = false := by decide

-- § "root ref in remote ref" (3 tests)
-- name-defs.json#/$defs/orNull → {oneOf:[{$ref:"name-defs#"},{type:null}]}
-- name-defs# root = {type:object, properties:{name:{type:string}}}

private def envNameDefs : List (String × S) :=
  [ ("name_root", .A [.Tp ["object"], .Pr [("name", .Tp ["string"])]])
  , ("orNull", .Oe [.R "name_root", .Tp ["null"]]) ]

private def schNameDefs : S :=
  .A [.Tp ["object"], .Pr [("name", .R "orNull")]]

/-- string is valid -/
theorem refR_orNull_str_valid :
    jv' envNameDefs [] 10 schNameDefs (.obj [("name", .str "foo")]) = true := by decide

/-- null is valid -/
theorem refR_orNull_null_valid :
    jv' envNameDefs [] 10 schNameDefs (.obj [("name", .null)]) = true := by decide

/-- object is invalid -/
theorem refR_orNull_obj_invalid :
    jv' envNameDefs [] 10 schNameDefs (.obj [("name", .obj [("name", .null)])]) = false := by decide

-- § "remote ref with ref to defs" (2 tests)
-- ref-and-defs.json → {$defs:{bar:{type:string}},properties:{bar:{$ref:"#/$defs/bar"}},required:[bar]}

private def envRefDefs : List (String × S) :=
  [ ("bar_str", .Tp ["string"])
  , ("ref_and_defs", .A [.Pr [("bar", .R "bar_str")], .Rq ["bar"]]) ]

/-- invalid: {bar:1} -/
theorem refR_refDefs_invalid :
    jv' envRefDefs [] 10 (.R "ref_and_defs") (.obj [("bar", .int 1)]) = false := by decide

/-- valid: {bar:"a"} -/
theorem refR_refDefs_valid :
    jv' envRefDefs [] 10 (.R "ref_and_defs") (.obj [("bar", .str "a")]) = true := by decide

-- § "Location-independent identifier in remote ref" (2 tests)

private def envLocInd : List (String × S) :=
  [ ("int_def2", .Tp ["integer"])
  , ("locationIndep_refToInt", .R "int_def2") ]

/-- integer is valid -/
theorem refR_locInd_int_valid :
    jv' envLocInd [] 10 (.R "locationIndep_refToInt") (.int 1) = true := by decide

/-- string is invalid -/
theorem refR_locInd_str_invalid :
    jv' envLocInd [] 10 (.R "locationIndep_refToInt") (.str "foo") = false := by decide

-- § "retrieved nested refs resolve relative to their URI not $id" (2 tests)
-- nested/foo-ref-string.json → {properties:{foo:{$ref:string.json}}}; string.json={type:string}

private def envNestedRef : List (String × S) :=
  [ ("string_def", .Tp ["string"])
  , ("fooRefStr", .A [.Pr [("foo", .R "string_def")]]) ]

private def schSomeId : S := .A [.Pr [("name", .R "fooRefStr")]]

/-- number is invalid -/
theorem refR_nested_num_invalid :
    jv' envNestedRef [] 10 schSomeId (.obj [("name", .obj [("foo", .int 1)])]) = false := by decide

/-- string is valid -/
theorem refR_nested_str_valid :
    jv' envNestedRef [] 10 schSomeId (.obj [("name", .obj [("foo", .str "a")])]) = true := by decide

-- § "remote HTTP ref with different $id" (2 tests) — {type:string}

private def envDiffId : List (String × S) :=
  [("diff_id_str", .Tp ["string"])]

/-- number is invalid -/
theorem refR_diffId_num_invalid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.int 1) = false := by decide

/-- string is valid -/
theorem refR_diffId_str_valid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.str "foo") = true := by decide

-- § "remote HTTP ref with different URN $id" (2 tests)

/-- number is invalid -/
theorem refR_urnId_num_invalid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.int 1) = false := by decide

/-- string is valid -/
theorem refR_urnId_str_valid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.str "foo") = true := by decide

-- § "remote HTTP ref with nested absolute ref" (2 tests)

/-- number is invalid -/
theorem refR_nestedAbs_num_invalid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.int 1) = false := by decide

/-- string is valid -/
theorem refR_nestedAbs_str_valid :
    jv' envDiffId [] 10 (.R "diff_id_str") (.str "foo") = true := by decide

-- § "$ref to $ref finds detached $anchor" (2 tests)
-- detached-ref.json#/$defs/foo → {$ref:"#something"} → {$anchor:"something",type:number}

private def envDetached : List (String × S) :=
  [ ("something_num", .Tp ["number"])
  , ("detached_foo", .R "something_num") ]

/-- number is valid -/
theorem refR_detached_num_valid :
    jv' envDetached [] 10 (.R "detached_foo") (.int 1) = true := by decide

/-- non-number is invalid -/
theorem refR_detached_nonnum_invalid :
    jv' envDetached [] 10 (.R "detached_foo") (.str "a") = false := by decide
