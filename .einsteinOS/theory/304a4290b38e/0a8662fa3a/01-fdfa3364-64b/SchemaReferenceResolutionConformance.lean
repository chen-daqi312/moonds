/-!
# MODULE: schema_reference_resolution_conformance
SOURCES: internal/jsonschema/resolve_test.go
TestSchemaStructure, TestResolveURIs and TestRefCycle: non-tree and nil schemas are rejected, ids and anchors resolve as expected, and ref cycles terminate. Each test case of the Go test file is a theorem here, over the same model as the
module for internal/jsonschema/resolve.go (definitions repeated so the file checks on its own).

## Source semantics
The expected results asserted by internal/jsonschema/resolve_test.go, each stated as a theorem and proved by
evaluation in the kernel.

## Form template identifiers
Resolve → `resolveEntry`; checkStructure → `checkTree`; checkLocal → `checkLocal`;
url.URL / ResolveReference → `URI` / `URI.resolveRef`; resolveURIs → `resolveURIs` over
`RTree`/`RForest`; anchorInfo → `AnchorRec`; resolveRef fragment test → `fragKind`;
dynamic ref outcome → `DynOutcome`; resolver.loaded + Loader → `Loader` / `loadAll`.
-/

namespace SchemaReferenceResolutionConformance

deriving instance DecidableEq for Except

-- § Tree structure

/-- Schema graph: each schema lists its subschema slots in field order; `none` is nil. -/
abbrev Graph := List (List (Option Nat))

/-- `checkStructure` as a DFS with the set of visited schemas; fuel bounds the depth. -/
def checkTree : Nat → Graph → List Nat → Option Nat → Except String (List Nat)
  | 0, _, _, _ => .error "too deep"
  | _ + 1, _, _, none => .error "jsonschema: schema is nil"
  | n + 1, g, seen, some i =>
    if i ∈ seen then .error "jsonschema: schemas do not form a tree"
    else (g.getD i []).foldlM (fun s c => checkTree n g s c) (i :: seen)

-- § URIs

/-- A parsed URI: `abs` = scheme and authority ("" if relative), path segments, whether the
path starts with `/`, query and fragment. -/
structure URI where
  abs : String := ""
  rooted : Bool := false
  path : List String := []
  query : String := ""
  frag : String := ""
deriving DecidableEq, Repr

/-- Absolute = has a scheme. -/
def URI.isAbs (u : URI) : Bool := u.abs ≠ ""

/-- `url.ResolveReference` (RFC 3986 §5.2, without dot-segment removal). -/
def URI.resolveRef (base ref : URI) : URI :=
  if ref.abs ≠ "" then ref
  else if ref.path = [] ∧ ¬ ref.rooted then
    { base with query := if ref.query ≠ "" then ref.query else base.query, frag := ref.frag }
  else if ref.rooted then { abs := base.abs, rooted := true, path := ref.path, query := ref.query, frag := ref.frag }
  else { abs := base.abs, rooted := base.rooted || base.abs ≠ "", path := base.path.dropLast ++ ref.path,
         query := ref.query, frag := ref.frag }

-- § Base URIs and anchors

mutual
/-- A schema for `resolveURIs`: its index, its $id (parsed), its $anchor and
$dynamicAnchor ("" if absent), and its children. -/
inductive RTree where
  | node (i : Nat) (sid : Option URI) (anchor dyn : String) (kids : RForest)
/-- Children. -/
inductive RForest where
  | nil | cons (t : RTree) (rest : RForest)
end

/-- `anchorInfo` keyed by its base schema and name. -/
structure AnchorRec where
  base : Nat
  name : String
  target : Nat
  dynamic : Bool
deriving DecidableEq, Repr

/-- Results of `resolveURIs`. -/
structure RState where
  ids : List (URI × Nat) := []        -- resolvedURIs
  bases : List (Nat × Nat) := []      -- schema ↦ its base schema
  anchors : List AnchorRec := []
deriving DecidableEq, Repr

/-- `setAnchor` with its error discarded by the caller: a duplicate keeps the first. -/
def setAnchor (st : RState) (base : Nat) (name : String) (target : Nat) (dyn : Bool) : RState :=
  if name = "" then st
  else if st.anchors.any (fun a => a.base = base ∧ a.name = name) then st
  else { st with anchors := st.anchors ++ [⟨base, name, target, dyn⟩] }

mutual
/-- The inner `resolve(s, base)`. -/
def resolveT (base : Nat) (bu : URI) (st : RState) : RTree → Except String RState
  | .node i sid a d ks =>
    match sid with
    | some idu =>
      if idu.frag ≠ "" then .error "$id must not have a fragment"
      else
        let u := bu.resolveRef idu
        if ¬ u.isAbs then .error "$id does not resolve to an absolute URI"
        else
          let st1 := { st with ids := st.ids ++ [(u, i)], bases := st.bases ++ [(i, i)] }
          resolveF i u (setAnchor (setAnchor st1 i a i false) i d i true) ks
    | none =>
      let st1 := { st with bases := st.bases ++ [(i, base)] }
      resolveF base bu (setAnchor (setAnchor st1 base a i false) base d i true) ks
/-- Children in order, all with the same base. -/
def resolveF (base : Nat) (bu : URI) (st : RState) : RForest → Except String RState
  | .nil => .ok st
  | .cons t r => match resolveT base bu st t with
    | .ok st' => resolveF base bu st' r
    | .error e => .error e
end

/-- `resolveURIs(root, baseURI)`: the root is registered under the base first. -/
def resolveURIs (root : RTree) (baseURI : URI) : Except String RState :=
  match root with
  | .node i .. => resolveT i baseURI { ids := [(baseURI, i)] } root

/-- TestResolveURIs (base ""): root `$id` http://b.com; items `$id` /foo.json; contains
`$id` /bar.json with anchors a, da (dynamic); its items has anchor b; that one's items has
`$id` ?items and anchor c. Indices: root 0, items 1, contains 2, 2.items 3, 3.items 4. -/
def bTree : RTree :=
  .node 0 (some { abs := "http://b.com" }) "" "" <|
    .cons (.node 1 (some { rooted := true, path := ["foo.json"] }) "" "" .nil) <|
    .cons (.node 2 (some { rooted := true, path := ["bar.json"] }) "a" "da"
      (.cons (.node 3 none "b" "" (.cons (.node 4 (some { query := "items" }) "c" "" .nil) .nil)) .nil)) .nil

-- § Loading and cycles

/-- A loader over named documents: each document's `$ref` target, if any. -/
abbrev Loader := List (String × Option String)

/-- Resolver state: documents in the cache, loader calls made, refs resolved. -/
structure LState where
  loaded : List String
  calls : List String
  refs : List (String × String)
deriving DecidableEq, Repr

/-- Resolve the refs of document `d`, loading its target if it is not cached. The cache
entry is made before recursing ("We must set the map before calling resolveRefs"). -/
def loadAll (ld : Loader) : Nat → String → LState → Except String LState
  | 0, _, _ => .error "fuel"
  | n + 1, d, st =>
    match (ld.lookup d).getD none with
    | none => .ok st
    | some t =>
      if t ∈ st.loaded then .ok { st with refs := st.refs ++ [(d, t)] }
      else if (ld.lookup t).isNone then .error "loading: not found"
      else
        match loadAll ld n t { st with loaded := st.loaded ++ [t], calls := st.calls ++ [t] } with
        | .ok st' => .ok { st' with refs := st'.refs ++ [(d, t)] }
        | .error e => .error e

-- § Test cases

/-- TestSchemaStructure "dag": items and contains share one schema. -/
theorem test_dag : (checkTree 10 [[some 1, some 1], []] [] (some 0)).toBool = false := by decide

/-- TestSchemaStructure "tree": a schema that is its own items (a cycle). -/
theorem test_cycle : checkTree 10 [[some 0]] [] (some 0) = .error "jsonschema: schemas do not form a tree" := by
  decide

/-- TestSchemaStructure: a nil in prefixItems / in properties "is nil". -/
theorem test_nil : checkTree 10 [[none]] [] (some 0) = .error "jsonschema: schema is nil" := by decide

/-- The ids and anchors TestResolveURIs expects. -/
theorem test_resolve_uris : (resolveURIs bTree {}).toOption.map (fun s => (s.ids, s.anchors)) = some
    ([({}, 0), ({ abs := "http://b.com" }, 0),
      ({ abs := "http://b.com", rooted := true, path := ["foo.json"] }, 1),
      ({ abs := "http://b.com", rooted := true, path := ["bar.json"] }, 2),
      ({ abs := "http://b.com", rooted := true, path := ["bar.json"], query := "items" }, 4)],
     [⟨2, "a", 2, false⟩, ⟨2, "da", 2, true⟩, ⟨2, "b", 3, false⟩, ⟨4, "c", 4, false⟩]) := by decide

/-- TestRefCycle: root → a → b → a. Resolution terminates, loads a and b once each, and
records root→a, a→b, b→a. -/
theorem test_ref_cycle :
    loadAll [("root", some "a"), ("a", some "b"), ("b", some "a")] 10 "root" ⟨["root"], [], []⟩ =
      .ok ⟨["root", "a", "b"], ["a", "b"], [("b", "a"), ("a", "b"), ("root", "a")]⟩ := by decide

/-- A reference to a document the loader does not know is an error ("loading …"). -/
theorem missing_document :
    loadAll [("root", some "x")] 5 "root" ⟨["root"], [], []⟩ = .error "loading: not found" := by decide

end SchemaReferenceResolutionConformance
