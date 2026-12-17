/-!
# MODULE: resolution_test_cases
SOURCES: internal/jsonschema/resolve_test.go
The acceptance cases of `TestSchemaStructure`, `TestCheckLocal`, `TestPaths`,
`TestResolveURIs` and `TestRefCycle`.

## Source semantics
* `TestSchemaStructure`: a DAG (`Items` and `Contains` sharing a schema) and a cycle
  (`tree.Items = tree`) "do not form a tree"; a nil slice element and a nil map value "is nil".
* `TestCheckLocal`: resolving a schema whose `pattern` is `][` or whose `patternProperties` key
  is `*` fails with a regexp error.
* `TestPaths`: checkStructure assigns JSON-pointer paths and `all` visits root, contains,
  contains/properties/p, contains/properties/~01, prefixItems/0, prefixItems/1,
  prefixItems/1/items — fields and map keys in sorted order, `~` escaped.
* `TestResolveURIs`: for base "" and for base "http://a.com" the id table maps the base and
  "http://b.com" to the root, ".../foo.json", ".../bar.json" and ".../bar.json?items" to their
  schemas; anchors a, da (dynamic) and b are stored on contains, c on contains.items.items, and
  no other schema has anchors.
* `TestRefCycle`: root→a, a→b, b→a resolve without unbounded recursion, recording
  root.resolvedRef = a, a.resolvedRef = b, b.resolvedRef = a.

## Form template identifiers
Schema graph → STree / ITree; checkStructure → checkStructure; checkLocal + regexp.Compile →
checkLocal with goRegexOk; resolveURIs → resolveURIs; url.Parse(baseURI) → URI literal;
loader + resolver.loaded → chase.
-/

namespace ResolutionTestCases

-- § model (as in schema_resolution)

/-- Parsed URI. -/
structure URI where
  host : String := ""
  path : String := ""
  query : String := ""
  frag : String := ""
  deriving DecidableEq, Repr

/-- `IsAbs`. -/
def URI.isAbs (u : URI) : Bool := u.host ≠ ""

/-- Text of a URI. -/
def URI.str (u : URI) : String :=
  u.host ++ u.path ++ (if u.query = "" then "" else "?" ++ u.query) ++
    (if u.frag = "" then "" else "#" ++ u.frag)

/-- Directory of a path. -/
def dirOf (p : String) : String :=
  String.mk ((p.data.reverse.dropWhile (· ≠ '/')).reverse)

/-- `ResolveReference`. -/
def resolveRef (base ref : URI) : URI :=
  if ref.host ≠ "" then ref
  else if ref.path ≠ "" then
    { host := base.host,
      path := if ref.path.data.head? = some '/' then ref.path
              else if base.host ≠ "" ∧ base.path = "" then "/" ++ ref.path
              else dirOf base.path ++ ref.path,
      query := ref.query, frag := ref.frag }
  else if ref.query ≠ "" then { base with query := ref.query, frag := ref.frag }
  else { base with frag := ref.frag }

/-- Schema graph for checkStructure. -/
inductive STree | node (nid : Nat) (kids : List (String × Option STree))

mutual
/-- checkStructure's `check`. -/
def cs (raw : String) (acc : List (Nat × String)) : STree → Except String (List (Nat × String))
  | .node nid kids =>
    let p := if raw = "" then "root" else raw
    if acc.any (·.1 == nid) then .error "schemas do not form a tree"
    else csL raw ((nid, p) :: acc) kids
/-- Children. -/
def csL (raw : String) (acc : List (Nat × String)) :
    List (String × Option STree) → Except String (List (Nat × String))
  | [] => .ok acc
  | (_, none) :: _ => .error "schema is nil"
  | (seg, some t) :: r =>
    match cs (raw ++ "/" ++ seg) acc t with
    | .ok acc' => csL raw acc' r
    | .error e => .error e
end

/-- `checkStructure`. -/
def checkStructure (t : STree) : Except String (List (Nat × String)) := cs "" [] t

/-- JSON-pointer escaping of map keys. -/
def escapeKey (k : String) : String :=
  String.mk (k.data.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c])

/-- Fields used by checkLocal. -/
structure LocalS where
  pattern : String := ""
  patternProperties : List String := []

/-- checkLocal's regexp part. -/
def checkLocal (regexOk : String → Bool) (s : LocalS) : List String :=
  (if s.pattern ≠ "" ∧ regexOk s.pattern = false then ["pattern: error parsing regexp"] else []) ++
  (s.patternProperties.filter (fun r => !regexOk r)).map (fun r => "patternProperties[" ++ r ++ "]: error parsing regexp")

/-- `regexp.Compile` success on the two test patterns (RE2 rejects both). -/
def goRegexOk : String → Bool
  | "][" => false
  | "*" => false
  | _ => true

/-- Schema tree for resolveURIs. -/
inductive ITree | node (nid : Nat) (id : Option URI) (anchor dyn : String) (kids : List ITree)

/-- Resolution state. -/
structure RState where
  ids : List (String × Nat) := []
  bases : List (Nat × Nat) := []
  anchors : List (Nat × String × Nat × Bool) := []
  deriving DecidableEq, Repr

/-- setAnchor (duplicate ignored). -/
def setAnchor (st : RState) (baseN : Nat) (a : String) (target : Nat) (dynamic : Bool) : RState :=
  if a = "" then st
  else if st.anchors.any (fun e => e.1 == baseN && e.2.1 == a) then st
  else { st with anchors := st.anchors ++ [(baseN, a, target, dynamic)] }

mutual
/-- resolveURIs' `resolve`. -/
def go (bu : URI) (bn : Nat) (st : RState) : ITree → Except String RState
  | .node nid idOpt anc dyn kids =>
    match idOpt with
    | some idU =>
      if idU.frag ≠ "" then .error "$id must not have a fragment"
      else
        let u := resolveRef bu idU
        if u.isAbs = false then .error "$id does not resolve to an absolute URI"
        else
          let st := { st with ids := st.ids ++ [(u.str, nid)], bases := st.bases ++ [(nid, nid)] }
          let st := setAnchor (setAnchor st nid anc nid false) nid dyn nid true
          goL u nid st kids
    | none =>
      let st := { st with bases := st.bases ++ [(nid, bn)] }
      let st := setAnchor (setAnchor st bn anc nid false) bn dyn nid true
      goL bu bn st kids
/-- Children. -/
def goL (bu : URI) (bn : Nat) (st : RState) : List ITree → Except String RState
  | [] => .ok st
  | t :: ts => match go bu bn st t with
    | .ok st' => goL bu bn st' ts
    | .error e => .error e
end

/-- `resolveURIs`. -/
def resolveURIs (base : URI) : ITree → Except String RState
  | t@(.node nid _ _ _ _) => go base nid { ids := [(base.str, nid)] } t

/-- Ref chasing with the loaded cache. -/
def chase (refOf : String → Option String) : Nat → List String → String →
    List String × List (String × String)
  | 0, _, _ => ([], [])
  | fuel + 1, cache, s =>
    match refOf s with
    | none => ([], [])
    | some r =>
      if r ∈ cache then ([], [(s, r)])
      else
        let (ls, rs) := chase refOf fuel (r :: cache) r
        (r :: ls, (s, r) :: rs)

-- § TestSchemaStructure

/-- `dag = &Schema{Items: dag, Contains: dag}` — "do not form a tree". -/
theorem structure_dag :
    checkStructure (.node 0 [("contains", some (.node 1 [])), ("items", some (.node 1 []))]) =
    .error "schemas do not form a tree" := by rfl

/-- `tree.Items = tree` — "do not form a tree". -/
theorem structure_cycle :
    checkStructure (.node 0 [("items", some (.node 0 []))]) = .error "schemas do not form a tree" := by rfl

/-- `PrefixItems: []*Schema{nil}` — "is nil". -/
theorem structure_slice_nil :
    checkStructure (.node 0 [("prefixItems/0", none)]) = .error "schema is nil" := by rfl

/-- `Properties: {"a": nil}` — "is nil". -/
theorem structure_map_nil :
    checkStructure (.node 0 [("properties/a", none)]) = .error "schema is nil" := by rfl

-- § TestCheckLocal

/-- `&Schema{Pattern: "]["}` fails with a "regexp" error. -/
theorem checkLocal_pattern : checkLocal goRegexOk { pattern := "][" } = ["pattern: error parsing regexp"] := by rfl

/-- `PatternProperties: {"*": {}}` fails with a "regexp" error. -/
theorem checkLocal_pattern_properties :
    checkLocal goRegexOk { patternProperties := ["*"] } = ["patternProperties[*]: error parsing regexp"] := by rfl

/-- A compilable pattern passes ("unexpectedly passed" would be the failure otherwise). -/
theorem checkLocal_ok : checkLocal goRegexOk { pattern := "^a+$" } = [] := by rfl

-- § TestPaths

/-- The TestPaths schema: Type string, PrefixItems [{int}, {Items: null}],
Contains {Properties: {"~1": boolean, "p": {}}}. -/
def pathsTree : STree :=
  .node 0 [
    ("contains", some (.node 1 [("properties/p", some (.node 2 [])),
                                ("properties/" ++ escapeKey "~1", some (.node 3 []))])),
    ("prefixItems/0", some (.node 4 [])),
    ("prefixItems/1", some (.node 5 [("items", some (.node 6 []))]))]

/-- The visit order and paths wanted by TestPaths. -/
theorem test_paths :
    (checkStructure pathsTree).map List.reverse =
    .ok [(0, "root"), (1, "/contains"), (2, "/contains/properties/p"),
         (3, "/contains/properties/~01"), (4, "/prefixItems/0"), (5, "/prefixItems/1"),
         (6, "/prefixItems/1/items")] := by rfl

/-- The map keys are visited in sorted order ("p" before "~1"). -/
theorem test_paths_sorted : "p".data < "~1".data := by decide

-- § TestResolveURIs

/-- The TestResolveURIs schema. -/
def uriTree : ITree :=
  .node 0 (some { host := "http://b.com" }) "" "" [
    .node 1 (some { path := "/foo.json" }) "" "" [],
    .node 2 (some { path := "/bar.json" }) "a" "da" [
      .node 3 none "b" "" [
        .node 4 (some { query := "items" }) "c" "" []]]]

/-- Base "": wantIDs = {"": root, b.com: root, foo.json, bar.json, bar.json?items}. -/
theorem uris_base_empty_ids :
    (resolveURIs {} uriTree).map (·.ids) =
    .ok [("", 0), ("http://b.com", 0), ("http://b.com/foo.json", 1),
         ("http://b.com/bar.json", 2), ("http://b.com/bar.json?items", 4)] := by rfl

/-- Base "http://a.com": the base also names the root, alongside root.ID. -/
theorem uris_base_a_ids :
    (resolveURIs { host := "http://a.com" } uriTree).map (·.ids) =
    .ok [("http://a.com", 0), ("http://b.com", 0), ("http://b.com/foo.json", 1),
         ("http://b.com/bar.json", 2), ("http://b.com/bar.json?items", 4)] := by rfl

/-- wantAnchors: contains has a, da (dynamic), b; contains.items.items has c. -/
theorem uris_anchors :
    (resolveURIs {} uriTree).map (·.anchors) =
    .ok [(2, "a", 2, false), (2, "da", 2, true), (2, "b", 3, false), (4, "c", 4, false)] := by rfl

/-- The anchors do not depend on the base URI. -/
theorem uris_anchors_base_a :
    (resolveURIs { host := "http://a.com" } uriTree).map (·.anchors) =
    .ok [(2, "a", 2, false), (2, "da", 2, true), (2, "b", 3, false), (4, "c", 4, false)] := by rfl

/-- "non-nil anchors for %s" never fires: only schemas 2 and 4 hold anchor maps. -/
theorem uris_anchor_holders :
    (resolveURIs {} uriTree).map (fun st => (st.anchors.map (·.1)).eraseDups) = .ok [2, 4] := by rfl

-- § TestRefCycle

/-- The three schemas of TestRefCycle. -/
def cycleRefs : String → Option String
  | "root" => some "a"
  | "a" => some "b"
  | "b" => some "a"
  | _ => none

/-- "Verify that cycles of refs are OK": resolution terminates with
root→a, a→b, b→a, and each remote schema is loaded once. -/
theorem ref_cycle :
    chase cycleRefs 10 ["root"] "root" = (["a", "b"], [("root", "a"), ("a", "b"), ("b", "a")]) := by
  decide

/-- The loader of the test fails with "not found" for unknown names. -/
theorem ref_cycle_unknown : cycleRefs "c" = none := rfl

end ResolutionTestCases
