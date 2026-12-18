/-!
# MODULE: schema_reference_resolution
SOURCES: internal/jsonschema/resolve.go
Prepares a schema for validation: checks that it is a tree, checks each schema locally
(regexps, $vocabulary, required set), assigns base URIs from $id, records anchors, and
resolves $ref / $dynamicRef — loading remote documents at most once each, so that
reference cycles terminate.

## Source semantics
* `Resolve` refuses a schema that was already resolved, a base URI with a fragment, and,
  without a loader, any remote reference.
* `checkStructure`: the schemas reachable from the root must form a tree — a schema met
  twice (shared child or cycle) or a nil subschema is an error.
* `checkLocal`: every `pattern` / `patternProperties` key must compile; `$vocabulary` is only
  accepted on the 2020-12 meta-schema; `required` becomes a set.
* `resolveURIs`: a schema without $id inherits its parent's base; with $id its base is the
  $id resolved against the parent base, which must be absolute and fragment-free; the root
  is also reachable by the original base URI; anchors are scoped to their base (a duplicate
  anchor's error is discarded, so the first one stays).
* `resolveRef`: the fragment is a JSON pointer if empty or starting with `/`, else an anchor;
  a `$dynamicRef` to a dynamic anchor is resolved at validation time, otherwise it acts as
  `$ref` — exactly one of the two outcomes is recorded.
* Loaded documents are cached under both the URI they were loaded from and their canonical
  URI *before* their references are resolved, so the loader is never called twice for one
  URI and cycles of refs terminate.

## Form template identifiers
Resolve → `resolveEntry`; checkStructure → `checkTree`; checkLocal → `checkLocal`;
url.URL / ResolveReference → `URI` / `URI.resolveRef`; resolveURIs → `resolveURIs` over
`RTree`/`RForest`; anchorInfo → `AnchorRec`; resolveRef fragment test → `fragKind`;
dynamic ref outcome → `DynOutcome`; resolver.loaded + Loader → `Loader` / `loadAll`.
-/

namespace SchemaReferenceResolution

deriving instance DecidableEq for Except

-- § Resolve entry checks

/-- Inputs of `Schema.Resolve` that are checked before any work. -/
structure Entry where
  alreadyResolved : Bool      -- root.path != ""
  baseFragment : String       -- fragment of opts.BaseURI
  hasLoader : Bool

/-- The entry checks, in source order; `ok true` means "may load remote schemas". -/
def resolveEntry (e : Entry) : Except String Bool :=
  if e.alreadyResolved then .error "jsonschema: Resolve: already resolved"
  else if e.baseFragment ≠ "" then .error "base URI must not have a fragment"
  else .ok e.hasLoader

/-- What resolving a remote reference does without a loader. -/
def defaultLoad (hasLoader : Bool) : Except String Unit :=
  if hasLoader then .ok () else .error "cannot resolve remote schemas: no loader passed to Schema.Resolve"

/-- A schema can be resolved only once. -/
theorem resolve_twice (e : Entry) (h : e.alreadyResolved = true) :
    resolveEntry e = .error "jsonschema: Resolve: already resolved" := by simp [resolveEntry, h]

/-- "base URI … must not have a fragment". -/
theorem base_fragment (e : Entry) (h0 : e.alreadyResolved = false) (h : e.baseFragment ≠ "") :
    resolveEntry e = .error "base URI must not have a fragment" := by simp [resolveEntry, h0, h]

/-- "If nil, resolving a remote reference will return an error." -/
theorem no_loader : defaultLoad false = .error "cannot resolve remote schemas: no loader passed to Schema.Resolve" := rfl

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

/-- Folding nodup-preserving steps preserves nodup. -/
theorem foldlM_nodup (f : List Nat → Option Nat → Except String (List Nat))
    (hf : ∀ s c o, s.Nodup → f s c = .ok o → o.Nodup) :
    ∀ (cs : List (Option Nat)) (s o : List Nat), s.Nodup → cs.foldlM f s = .ok o → o.Nodup
  | [], s, o, hs, h => by simp [List.foldlM, pure, Except.pure] at h; subst h; exact hs
  | c :: cs, s, o, hs, h => by
    simp only [List.foldlM, bind, Except.bind] at h
    split at h
    · simp at h
    · next s' hs' => exact foldlM_nodup f hf cs s' o (hf s c s' hs hs') h

/-- A successful check visits every schema at most once — the visited list has no
duplicates, i.e. "the schema graph … is a tree". -/
theorem checkTree_nodup (g : Graph) : ∀ (n : Nat) (seen : List Nat) (c : Option Nat) (out : List Nat),
    seen.Nodup → checkTree n g seen c = .ok out → out.Nodup
  | 0, _, _, _, _, h => by simp [checkTree] at h
  | _ + 1, _, none, _, _, h => by simp [checkTree] at h
  | n + 1, seen, some i, out, hs, h => by
    simp only [checkTree] at h
    split at h
    · simp at h
    · next hi =>
      exact foldlM_nodup _ (fun s c o hs' ho => checkTree_nodup g n s c o hs' ho) _ _ _
        (List.nodup_cons.mpr ⟨hi, hs⟩) h

/-- A revisited schema is reported ("appears more than once"). -/
theorem checkTree_seen (n : Nat) (g : Graph) (seen : List Nat) (i : Nat) (h : i ∈ seen) :
    checkTree (n + 1) g seen (some i) = .error "jsonschema: schemas do not form a tree" := by
  simp [checkTree, h]

/-- A genuine tree passes and every schema is visited. -/
theorem test_tree_ok : checkTree 10 [[some 1, some 2], [some 3], [], []] [] (some 0) = .ok [2, 3, 1, 0] := by
  decide

-- § Local checks

/-- What `checkLocal` reads from one schema. -/
structure Local where
  basicOk : Bool := true
  hasVocabulary : Bool := false
  metaSchema : String := ""
  pattern : String := ""
  patternProps : List String := []
  required : List String := []

/-- The 2020-12 meta-schema URI. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `checkLocal`, with `compiles` standing for `regexp.Compile` succeeding; returns the
reported errors (one per problem) and the required-set predicate. -/
def checkLocal (compiles : String → Bool) (s : Local) : List String × (String → Bool) :=
  if ¬ s.basicOk then (["basic"], fun _ => false) else
  let e1 := if s.hasVocabulary ∧ s.metaSchema ≠ draft202012 then ["cannot validate a schema with $vocabulary"] else []
  let e2 := if s.pattern ≠ "" ∧ ¬ compiles s.pattern then ["pattern: regexp"] else []
  let e3 := (s.patternProps.filter (fun p => ¬ compiles p)).map (fun _ => "patternProperties: regexp")
  (e1 ++ e2 ++ e3, fun p => decide (p ∈ s.required))

/-- A failing basic check stops local checking. -/
theorem local_basic (c : String → Bool) (s : Local) (h : s.basicOk = false) : (checkLocal c s).1 = ["basic"] := by
  simp [checkLocal, h]

/-- An uncompilable `pattern` is reported (TestCheckLocal `"]["`). -/
theorem local_bad_pattern (c : String → Bool) (s : Local) (hb : s.basicOk = true)
    (hp : s.pattern ≠ "") (hc : c s.pattern = false) : "pattern: regexp" ∈ (checkLocal c s).1 := by
  simp [checkLocal, hb, hp, hc]

/-- An uncompilable `patternProperties` key is reported (TestCheckLocal `"*"`). -/
theorem local_bad_pattern_prop (c : String → Bool) (s : Local) (hb : s.basicOk = true) (k : String)
    (hk : k ∈ s.patternProps) (hc : c k = false) : "patternProperties: regexp" ∈ (checkLocal c s).1 := by
  simp only [checkLocal, hb, not_true_eq_false, ite_false, List.mem_append, List.mem_map, List.mem_filter]
  right; exact ⟨k, ⟨hk, by simp [hc]⟩, trivial⟩

/-- `$vocabulary` is rejected except on the 2020-12 meta-schema. -/
theorem local_vocabulary (c : String → Bool) (s : Local) (hb : s.basicOk = true)
    (hv : s.hasVocabulary = true) (hm : s.metaSchema ≠ draft202012) :
    "cannot validate a schema with $vocabulary" ∈ (checkLocal c s).1 := by
  simp [checkLocal, hb, hv, hm]

/-- The 2020-12 meta-schema may carry `$vocabulary`. -/
theorem local_vocabulary_meta (c : String → Bool) (s : Local) (hb : s.basicOk = true) (hm : s.metaSchema = draft202012) :
    "cannot validate a schema with $vocabulary" ∉ (checkLocal c s).1 := by
  simp [checkLocal, hb, hm]

/-- "Build a set of required properties": membership agrees with the list. -/
theorem local_required (c : String → Bool) (s : Local) (hb : s.basicOk = true) (p : String) :
    (checkLocal c s).2 p = decide (p ∈ s.required) := by simp [checkLocal, hb]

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

/-- An absolute $id ignores the base ("doesn't matter that it's not under the loaded URI"). -/
theorem resolve_abs (b r : URI) (h : r.isAbs = true) : b.resolveRef r = r := by
  simp [URI.isAbs] at h; simp [URI.resolveRef, h]

/-- A relative reference keeps the base's scheme and authority. -/
theorem resolve_keeps_authority (b r : URI) (h : r.abs = "") : (b.resolveRef r).abs = b.abs := by
  unfold URI.resolveRef; simp [h]; split <;> (try split) <;> rfl

/-- Resolving against an absolute base yields an absolute URI. -/
theorem resolve_abs_base (b r : URI) (hb : b.isAbs = true) : (b.resolveRef r).isAbs = true := by
  by_cases hr : r.abs = ""
  · simp [URI.isAbs, resolve_keeps_authority b r hr] at *; exact hb
  · simp [URI.resolveRef, hr, URI.isAbs]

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

/-- "A non-empty ID establishes a new base": its base is itself. -/
theorem id_is_own_base (base : Nat) (bu : URI) (st : RState) (i : Nat) (idu : URI) (a d : String)
    (ks : RForest) (hf : idu.frag = "") (habs : (bu.resolveRef idu).isAbs = true) (out : RState)
    (h : resolveT base bu st (.node i (some idu) a d ks) = .ok out) :
    ∃ st', resolveF i (bu.resolveRef idu) st' ks = .ok out ∧ (i, i) ∈ st'.bases ∧ (bu.resolveRef idu, i) ∈ st'.ids := by
  simp only [resolveT, hf, ne_eq, not_true_eq_false, ite_false, habs, not_true_eq_false] at h
  refine ⟨_, h, ?_, ?_⟩ <;> simp [setAnchor] <;> split <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- "If the schema has no $id property, the base URI of a schema is that of its parent." -/
theorem no_id_inherits (base : Nat) (bu : URI) (st : RState) (i : Nat) (a d : String) (ks : RForest) :
    resolveT base bu st (.node i none a d ks) =
      resolveF base bu (setAnchor (setAnchor { st with bases := st.bases ++ [(i, base)] } base a i false) base d i true) ks :=
  rfl

/-- "$id … must not have a fragment". -/
theorem id_fragment (base : Nat) (bu : URI) (st : RState) (i : Nat) (idu : URI) (a d : String) (ks : RForest)
    (hf : idu.frag ≠ "") : resolveT base bu st (.node i (some idu) a d ks) = .error "$id must not have a fragment" := by
  simp [resolveT, hf]

/-- "$id … does not resolve to an absolute URI". -/
theorem id_not_absolute (base : Nat) (bu : URI) (st : RState) (i : Nat) (idu : URI) (a d : String) (ks : RForest)
    (hf : idu.frag = "") (hn : (bu.resolveRef idu).isAbs = false) :
    resolveT base bu st (.node i (some idu) a d ks) = .error "$id does not resolve to an absolute URI" := by
  simp [resolveT, hf, hn]

/-- Anchors "are scoped to their base"; a second anchor with the same name in the same
base is dropped (its error is discarded), so the first stays. -/
theorem duplicate_anchor_kept_first (st : RState) (b : Nat) (n : String) (t t' : Nat) (dy dy' : Bool) (hn : n ≠ "")
    (h : ∀ a ∈ st.anchors, ¬ (a.base = b ∧ a.name = n)) :
    setAnchor (setAnchor st b n t dy) b n t' dy' = setAnchor st b n t dy := by
  have h1 : st.anchors.any (fun a => a.base = b ∧ a.name = n) = false := by
    simp only [List.any_eq_false]; intro a ha; simpa using h a ha
  have h2 : setAnchor st b n t dy = { st with anchors := st.anchors ++ [⟨b, n, t, dy⟩] } := by
    unfold setAnchor; simp only [hn, ite_false]; simp only [h1, Bool.false_eq_true, ite_false]
  rw [h2]; unfold setAnchor; simp only [hn, ite_false]
  have h3 : (st.anchors ++ [AnchorRec.mk b n t dy]).any (fun a => a.base = b ∧ a.name = n) = true := by simp
  simp only [h3, ite_true]

/-- An empty anchor name records nothing. -/
theorem empty_anchor (st : RState) (b t : Nat) (dy : Bool) : setAnchor st b "" t dy = st := by simp [setAnchor]

/-- The doc-comment example, loaded from http://a.com/root.json:
`allOf: [{$id: "sub1.json"}, {$id: "http://b.com"}, {not: {}}]` (indices 0..4). -/
def aRoot : URI := { abs := "http://a.com", rooted := true, path := ["root.json"] }
/-- The example tree. -/
def docTree : RTree :=
  .node 0 none "" "" <|
    .cons (.node 1 (some { path := ["sub1.json"] }) "" "" .nil) <|
    .cons (.node 2 (some { abs := "http://b.com" }) "" "" .nil) <|
    .cons (.node 3 none "" "" (.cons (.node 4 none "" "" .nil) .nil)) .nil

/-- The base URIs of the example: allOf/0 is a.com/sub1.json, allOf/1 is b.com (absolute),
allOf/2 and allOf/2/not inherit root.json. -/
theorem doc_example : (resolveURIs docTree aRoot).toOption.map (fun s => (s.ids, s.bases)) = some
    ([(aRoot, 0), ({ abs := "http://a.com", rooted := true, path := ["sub1.json"] }, 1), ({ abs := "http://b.com" }, 2)],
     [(0, 0), (1, 1), (2, 2), (3, 0), (4, 0)]) := by decide

/-- TestResolveURIs (base ""): root `$id` http://b.com; items `$id` /foo.json; contains
`$id` /bar.json with anchors a, da (dynamic); its items has anchor b; that one's items has
`$id` ?items and anchor c. Indices: root 0, items 1, contains 2, 2.items 3, 3.items 4. -/
def bTree : RTree :=
  .node 0 (some { abs := "http://b.com" }) "" "" <|
    .cons (.node 1 (some { rooted := true, path := ["foo.json"] }) "" "" .nil) <|
    .cons (.node 2 (some { rooted := true, path := ["bar.json"] }) "a" "da"
      (.cons (.node 3 none "b" "" (.cons (.node 4 (some { query := "items" }) "c" "" .nil) .nil)) .nil)) .nil

/-- (helper) setAnchor leaves the ids alone. -/
theorem setAnchor_ids (st : RState) (b : Nat) (n : String) (t : Nat) (d : Bool) : (setAnchor st b n t d).ids = st.ids := by
  unfold setAnchor; split <;> (try split) <;> rfl

mutual
/-- (helper) Registered ids are never removed while walking a tree. -/
theorem idsMonoT : ∀ (base : Nat) (bu : URI) (s0 : RState) (t : RTree) (s1 : RState),
    resolveT base bu s0 t = .ok s1 → ∀ x, x ∈ s0.ids → x ∈ s1.ids
  | base, bu, s0, .node i sid a d ks, s1, h, x, hx => by
    cases sid with
    | none =>
      simp only [resolveT] at h
      refine idsMonoF _ _ _ ks s1 h x ?_
      simp [setAnchor_ids, hx]
    | some idu =>
      simp only [resolveT] at h
      split at h; · simp at h
      split at h; · simp at h
      refine idsMonoF _ _ _ ks s1 h x ?_
      simp [setAnchor_ids, hx]
/-- (helper) Same over a forest. -/
theorem idsMonoF : ∀ (base : Nat) (bu : URI) (s0 : RState) (ks : RForest) (s1 : RState),
    resolveF base bu s0 ks = .ok s1 → ∀ x, x ∈ s0.ids → x ∈ s1.ids
  | _, _, s0, .nil, s1, h, x, hx => by simp [resolveF] at h; subst h; exact hx
  | base, bu, s0, .cons t r, s1, h, x, hx => by
    simp only [resolveF] at h
    split at h
    · next s' hs' => exact idsMonoF base bu s' r s1 h x (idsMonoT base bu s0 t s' hs' x hx)
    · simp at h
end

/-- "The original base, even if changed, is still a valid way to refer to the root." -/
theorem root_under_base (t : RTree) (b : URI) (st : RState) (h : resolveURIs t b = .ok st) :
    ∃ i, (b, i) ∈ st.ids := by
  cases t with
  | node i sid a d ks =>
    exact ⟨i, idsMonoT i b { ids := [(b, i)] } _ st h (b, i) (by simp)⟩

-- § Reference fragments

/-- How `resolveRef` reads a fragment. -/
inductive FragKind where
  | pointer | anchor
deriving DecidableEq, Repr

/-- "A JSON Pointer is either the empty string or begins with a '/', whereas anchors are
always non-empty strings that don't contain slashes." -/
def fragKind : List Char → FragKind
  | [] => .pointer
  | '/' :: _ => .pointer
  | _ => .anchor

/-- The empty fragment is the pointer to the document itself. -/
theorem frag_empty : fragKind [] = .pointer := rfl

/-- A fragment starting with `/` is a pointer. -/
theorem frag_slash (r : List Char) : fragKind ('/' :: r) = .pointer := rfl

/-- Any other fragment names an anchor. -/
theorem frag_anchor (c : Char) (r : List Char) (h : c ≠ '/') : fragKind (c :: r) = .anchor := by
  unfold fragKind; split <;> simp_all

/-- Outcome of resolving a `$dynamicRef`. -/
structure DynOutcome where
  resolvedDynamicRef : Option Nat
  dynamicRefAnchor : String
deriving DecidableEq, Repr

/-- `resolveRefs` for `$dynamicRef`: anchor lookup gives `(target, dynamic)`; a dynamic
anchor defers to validation time, otherwise it acts lexically like `$ref`. -/
def dynOutcome (frag : String) (target : Nat) (isDynamicAnchor : Bool) : DynOutcome :=
  if isDynamicAnchor ∧ frag ≠ "" then ⟨none, frag⟩ else ⟨some target, ""⟩

/-- "exactly one of the next two fields will be non-zero after successful resolution". -/
theorem dyn_exactly_one (frag : String) (t : Nat) (b : Bool) :
    let o := dynOutcome frag t b
    (o.resolvedDynamicRef.isNone) ≠ (o.dynamicRefAnchor = "") := by
  simp only [dynOutcome]; split
  · next h => simp [h.2]
  · simp

/-- A ref to a dynamic anchor is resolved at validation time. -/
theorem dyn_deferred (frag : String) (t : Nat) (hf : frag ≠ "") :
    dynOutcome frag t true = ⟨none, frag⟩ := by simp [dynOutcome, hf]

/-- "Whether or not the anchor referred to by $ref fragment is dynamic, the ref still treats
it lexically"; and a `$dynamicRef` without a dynamic anchor behaves the same way. -/
theorem dyn_lexical (frag : String) (t : Nat) : dynOutcome frag t false = ⟨some t, ""⟩ := by
  simp [dynOutcome]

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

/-- A cached document is not loaded again. -/
theorem cached_no_call (ld : Loader) (n : Nat) (d t : String) (st : LState)
    (hr : (ld.lookup d).getD none = some t) (hc : t ∈ st.loaded) :
    loadAll ld (n + 1) d st = .ok { st with refs := st.refs ++ [(d, t)] } := by
  simp [loadAll, hr, hc]

/-- The loader is only ever called for documents not yet cached, so it is never called
twice with the same URI. -/
theorem calls_subset_loaded (ld : Loader) : ∀ (n : Nat) (d : String) (st st' : LState),
    (∀ x ∈ st.calls, x ∈ st.loaded) → loadAll ld n d st = .ok st' → ∀ x ∈ st'.calls, x ∈ st'.loaded
  | 0, _, _, _, _, h => by simp [loadAll] at h
  | n + 1, d, st, st', hinv, h => by
    simp only [loadAll] at h
    split at h
    · simp at h; subst h; exact hinv
    · split at h
      · simp at h; subst h; exact hinv
      · split at h; · simp at h
        split at h
        · next s2 hs2 =>
          simp at h; subst h
          exact calls_subset_loaded ld n _ _ s2
            (by intro x hx; simp at hx ⊢; rcases hx with hx | hx
                · exact Or.inl (hinv x hx)
                · exact Or.inr hx) hs2
        · simp at h

end SchemaReferenceResolution
