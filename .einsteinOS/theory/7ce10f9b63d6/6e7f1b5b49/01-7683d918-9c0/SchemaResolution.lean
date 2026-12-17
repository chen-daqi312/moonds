/-!
# MODULE: schema_resolution
SOURCES: internal/jsonschema/resolve.go
Preparing a schema for validation: structural checks (the schema graph must be a tree, no nil
subschemas, JSON-pointer paths assigned), local checks, resolution of `$id` base URIs and
anchors, resolution of `$ref`/`$dynamicRef` (local, cached, or loaded remotely), and the
top-level `Resolve` pipeline.

## Source semantics
* `Resolve` refuses an already-resolved schema; a base URI must not carry a fragment; without a
  loader every remote reference fails with "cannot resolve remote schemas"; defaults are
  validated only when `ValidateDefaults` is set.
* `checkStructure` fails fast: a schema reachable twice (DAG or cycle) "do not form a tree",
  a nil subschema "is nil"; every schema gets the path "root" or its JSON pointer from the
  root, map keys escaped. `checkLocal` reports all problems (errors.Join): `$vocabulary`
  outside the 2020-12 meta-schema, uncompilable `pattern`/`patternProperties`; `Required`
  becomes a membership set.
* `resolveURIs`: a schema with `$id` has base = `$id` resolved against the parent base, which
  must be absolute and fragment-free; without `$id` it inherits its parent's base. The
  loading URI always names the root. Anchors live in the map of their base; a duplicate anchor
  is ignored (setAnchor's error is dropped), so the first binding wins.
* `resolveRef`: the fragment-less part of the ref (resolved against the base) is looked up
  locally, then in the cache of loaded schemas, then through the loader. A non-empty fragment
  without leading `/` is an anchor (missing → error; dynamic → returned as dynamic fragment);
  otherwise it is a JSON pointer.
* A `$dynamicRef` ends up with exactly one of: a lexical target, or a dynamic anchor name.
* The `loaded` cache is filled before references are resolved, so the loader is called at most
  once per URI and reference cycles terminate (TestRefCycle).

## Form template identifiers
url.URL → URI; ResolveReference → resolveRef; IsAbs → URI.isAbs; Schema tree → STree;
checkStructure → checkStructure (cs, csL); checkLocal → checkLocal; isRequired → isRequired;
resolveURIs → resolveURIs (go, goL) with RState.{ids, bases, anchors}; setAnchor → setAnchor;
fragment dispatch in resolveRef → classifyFrag / anchorLookup; resolveRefs (dynamic part) →
resolveDynamic; resolver.loaded + Loader → loadRun / chase; Schema.Resolve → resolveTop.
-/

namespace SchemaResolution

-- § URIs

/-- A parsed URI; `host` non-empty means absolute (has scheme and authority). -/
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

/-- Directory part of a path (up to and including the last `/`). -/
def dirOf (p : String) : String :=
  String.mk ((p.data.reverse.dropWhile (· ≠ '/')).reverse)

/-- `ResolveReference` (RFC 3986 §5.2, without dot-segment removal). -/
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

/-- "allOf/1 http://b.com (absolute $id; doesn't matter that it's not under the loaded URI)". -/
theorem resolve_absolute (base ref : URI) (h : ref.host ≠ "") : resolveRef base ref = ref := by
  simp [resolveRef, h]

/-- "allOf/0 http://a.com/sub1.json": a relative `$id` replaces the last path segment. -/
theorem resolve_sub1 :
    resolveRef { host := "http://a.com", path := "/root.json" } { path := "sub1.json" } =
    { host := "http://a.com", path := "/sub1.json" } := by decide

/-- A rooted path keeps the authority ("/foo.json" against http://b.com). -/
theorem resolve_rooted :
    resolveRef { host := "http://b.com" } { path := "/foo.json" } =
    { host := "http://b.com", path := "/foo.json" } := by decide

/-- A query-only reference keeps the base path ("?items"). -/
theorem resolve_query :
    resolveRef { host := "http://b.com", path := "/bar.json" } { query := "items" } =
    { host := "http://b.com", path := "/bar.json", query := "items" } := by decide

/-- Resolving a relative reference against a relative base stays relative, which is why such
an `$id` is rejected. -/
theorem resolve_rel_rel (b r : URI) (hb : b.host = "") (hr : r.host = "") :
    (resolveRef b r).isAbs = false := by
  unfold resolveRef URI.isAbs
  simp only [hr, ne_eq, not_true_eq_false, if_false]
  split <;> (try split) <;> simp [hb]

/-- The fragment of the reference is kept (it is split off later by resolveRef). -/
theorem resolve_keeps_frag (b r : URI) : (resolveRef b r).frag = r.frag := by
  unfold resolveRef; split
  · rfl
  · split <;> (try split) <;> rfl

-- § structural check

/-- A schema graph: `nid` identifies the Go pointer; children carry their path segment
(field name, `field/i`, or `field/key`) and may be nil. -/
inductive STree | node (nid : Nat) (kids : List (String × Option STree))

mutual
/-- `checkStructure`'s inner `check`: returns the (pointer, path) table built so far. -/
def cs (raw : String) (acc : List (Nat × String)) : STree → Except String (List (Nat × String))
  | .node nid kids =>
    let p := if raw = "" then "root" else raw
    if acc.any (·.1 == nid) then .error "schemas do not form a tree"
    else csL raw ((nid, p) :: acc) kids
/-- Children in field order. -/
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

/-- Test: `dag := {Items: d, Contains: d}` — "do not form a tree". -/
theorem dag_rejected :
    checkStructure (.node 0 [("contains", some (.node 1 [])), ("items", some (.node 1 []))]) =
    .error "schemas do not form a tree" := by rfl

/-- Test: `tree.Items = tree` (a cycle) — "do not form a tree". -/
theorem cycle_rejected :
    checkStructure (.node 0 [("items", some (.node 0 []))]) = .error "schemas do not form a tree" := by rfl

/-- Test: `PrefixItems: []*Schema{nil}` — "is nil". -/
theorem nil_item_rejected :
    checkStructure (.node 0 [("prefixItems/0", none)]) = .error "schema is nil" := by rfl

/-- Test: `Properties: {"a": nil}` — "is nil". -/
theorem nil_property_rejected :
    checkStructure (.node 0 [("properties/a", none)]) = .error "schema is nil" := by rfl

/-- "the root schema has path "root"". -/
theorem root_path (nid : Nat) : checkStructure (.node nid []) = .ok [(nid, "root")] := by rfl

/-- Map keys in paths are JSON-pointer escaped (`~` → `~0`, `/` → `~1`). -/
def escapeKey (k : String) : String :=
  String.mk (k.data.flatMap fun c => if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c])

/-- Test TestPaths: paths in preorder with sorted fields and keys (results listed newest
first). -/
theorem test_paths :
    checkStructure (.node 0 [
      ("contains", some (.node 1 [("properties/p", some (.node 2 [])),
                                  ("properties/" ++ escapeKey "~1", some (.node 3 []))])),
      ("prefixItems/0", some (.node 4 [])),
      ("prefixItems/1", some (.node 5 [("items", some (.node 6 []))]))]) =
    .ok [(6, "/prefixItems/1/items"), (5, "/prefixItems/1"), (4, "/prefixItems/0"),
         (3, "/contains/properties/~01"), (2, "/contains/properties/p"), (1, "/contains"),
         (0, "root")] := by rfl

-- § local checks

/-- The fields used by `checkLocal`; `regexOk` abstracts `regexp.Compile` success. -/
structure LocalS where
  vocabulary : Bool := false
  dollarSchema : String := ""
  pattern : String := ""
  patternProperties : List String := []
  required : List String := []

/-- The draft URI. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- `checkLocal`: every problem is reported. -/
def checkLocal (regexOk : String → Bool) (s : LocalS) : List String :=
  (if s.vocabulary ∧ s.dollarSchema ≠ draft202012 then ["cannot validate a schema with $vocabulary"] else []) ++
  (if s.pattern ≠ "" ∧ regexOk s.pattern = false then ["pattern"] else []) ++
  (s.patternProperties.filter (fun r => !regexOk r)).map (fun r => "patternProperties[" ++ r ++ "]")

/-- `isRequired`. -/
def isRequired (s : LocalS) (p : String) : Bool := s.required.contains p

/-- "$vocabulary … we can validate the 2020-12 meta-schema" only. -/
theorem vocab_rejected (ok : String → Bool) (s : LocalS) (h1 : s.vocabulary = true)
    (h2 : s.dollarSchema ≠ draft202012) :
    "cannot validate a schema with $vocabulary" ∈ checkLocal ok s := by
  simp [checkLocal, h1, h2]

/-- The 2020-12 meta-schema may carry `$vocabulary`. -/
theorem vocab_meta_ok (ok : String → Bool) (s : LocalS) (h2 : s.dollarSchema = draft202012) :
    "cannot validate a schema with $vocabulary" ∉ checkLocal ok s := by
  simp only [checkLocal, h2, ne_eq, not_true_eq_false, and_false, if_false, List.nil_append,
    List.mem_append, List.mem_map, not_or]
  refine ⟨by split <;> simp, ?_⟩
  rintro ⟨r, _, hr⟩
  have := congrArg (fun t : String => t.data.head?) hr
  simp [String.data_append] at this

/-- Test `Pattern: "]["`: an uncompilable pattern is an error. -/
theorem bad_pattern (ok : String → Bool) (s : LocalS) (h1 : s.pattern ≠ "") (h2 : ok s.pattern = false) :
    "pattern" ∈ checkLocal ok s := by
  simp [checkLocal, h1, h2]

/-- Test `PatternProperties: {"*": …}`: each bad key is reported, without stopping. -/
theorem bad_pattern_property (ok : String → Bool) (s : LocalS) (r : String)
    (hr : r ∈ s.patternProperties) (h : ok r = false) :
    ("patternProperties[" ++ r ++ "]") ∈ checkLocal ok s := by
  simp only [checkLocal, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨r, ⟨hr, by simp [h]⟩, rfl⟩

/-- "Build a set of required properties": membership agrees with `Required`. -/
theorem isRequired_iff (s : LocalS) (p : String) : isRequired s p = true ↔ p ∈ s.required := by
  simp [isRequired]

-- § base URIs and anchors

/-- A schema with optional `$id`, `$anchor`, `$dynamicAnchor`. -/
inductive ITree | node (nid : Nat) (id : Option URI) (anchor dyn : String) (kids : List ITree)

/-- Resolution state: id table, base of every schema, anchors (base, name, target, dynamic). -/
structure RState where
  ids : List (String × Nat) := []
  bases : List (Nat × Nat) := []
  anchors : List (Nat × String × Nat × Bool) := []
  deriving DecidableEq, Repr

/-- `setAnchor`; a duplicate is silently ignored because the caller drops the error. -/
def setAnchor (st : RState) (baseN : Nat) (a : String) (target : Nat) (dynamic : Bool) : RState :=
  if a = "" then st
  else if st.anchors.any (fun e => e.1 == baseN && e.2.1 == a) then st
  else { st with anchors := st.anchors ++ [(baseN, a, target, dynamic)] }

mutual
/-- `resolveURIs`' inner `resolve`. -/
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

/-- `resolveURIs`: the loading URI names the root, then the tree is walked from the root. -/
def resolveURIs (base : URI) : ITree → Except String RState
  | t@(.node nid _ _ _ _) => go base nid { ids := [(base.str, nid)] } t

/-- Doc example (loaded from http://a.com/root.json): bases of root, allOf/0 (sub1.json),
allOf/1 (http://b.com), allOf/2 and allOf/2/not (inherit the root). -/
theorem doc_example_bases :
    (resolveURIs { host := "http://a.com", path := "/root.json" }
      (.node 0 none "" "" [
        .node 1 (some { path := "sub1.json" }) "" "" [],
        .node 2 (some { host := "http://b.com" }) "" "" [],
        .node 3 none "" "" [.node 4 none "" "" []]])).map (·.bases) =
    .ok [(0, 0), (1, 1), (2, 2), (3, 0), (4, 0)] := by rfl

/-- … and its id table: root, http://a.com/sub1.json, http://b.com. -/
theorem doc_example_ids :
    (resolveURIs { host := "http://a.com", path := "/root.json" }
      (.node 0 none "" "" [
        .node 1 (some { path := "sub1.json" }) "" "" [],
        .node 2 (some { host := "http://b.com" }) "" "" [],
        .node 3 none "" "" [.node 4 none "" "" []]])).map (·.ids) =
    .ok [("http://a.com/root.json", 0), ("http://a.com/sub1.json", 1), ("http://b.com", 2)] := by rfl

/-- The TestResolveURIs schema. -/
def testTree : ITree :=
  .node 0 (some { host := "http://b.com" }) "" "" [
    .node 1 (some { path := "/foo.json" }) "" "" [],
    .node 2 (some { path := "/bar.json" }) "a" "da" [
      .node 3 none "b" "" [
        .node 4 (some { query := "items" }) "c" "" []]]]

/-- TestResolveURIs, base "": ids of root ("" and http://b.com), foo.json, bar.json, bar.json?items. -/
theorem test_resolve_ids :
    (resolveURIs {} testTree).map (·.ids) =
    .ok [("", 0), ("http://b.com", 0), ("http://b.com/foo.json", 1),
         ("http://b.com/bar.json", 2), ("http://b.com/bar.json?items", 4)] := by rfl

/-- TestResolveURIs anchors: a, da (dynamic), b live under bar.json; c under ?items. -/
theorem test_resolve_anchors :
    (resolveURIs {} testTree).map (·.anchors) =
    .ok [(2, "a", 2, false), (2, "da", 2, true), (2, "b", 3, false), (4, "c", 4, false)] := by rfl

/-- "$id … must not have a fragment". -/
theorem id_fragment_rejected :
    resolveURIs { host := "http://a.com" } (.node 0 none "" "" [.node 1 (some { path := "x", frag := "f" }) "" "" []])
    = .error "$id must not have a fragment" := by rfl

/-- "does not resolve to an absolute URI" when nothing absolute is available. -/
theorem id_relative_rejected :
    resolveURIs {} (.node 0 (some { path := "x.json" }) "" "" []) =
    .error "$id does not resolve to an absolute URI" := by rfl

/-- "duplicate anchor" is dropped by the caller: the first binding is kept, no error. -/
theorem duplicate_anchor_first_wins :
    (resolveURIs { host := "http://a.com" }
      (.node 0 none "x" "" [.node 1 none "x" "" []])).map (·.anchors) =
    .ok [(0, "x", 0, false)] := by rfl

/-- setAnchor never removes an existing binding. -/
theorem setAnchor_keeps (st : RState) (b : Nat) (a : String) (t : Nat) (d : Bool) (e)
    (h : e ∈ st.anchors) : e ∈ (setAnchor st b a t d).anchors := by
  unfold setAnchor; split
  · exact h
  · split
    · exact h
    · exact List.mem_append_left _ h

/-- An empty anchor name binds nothing. -/
theorem setAnchor_empty (st : RState) (b t : Nat) (d : Bool) : setAnchor st b "" t d = st := by
  simp [setAnchor]

-- § fragments and anchors in references

/-- How a ref fragment is interpreted. -/
inductive FragKind | pointer | anchor
  deriving DecidableEq, Repr

/-- "A JSON Pointer is either the empty string or begins with a '/', whereas anchors are always
non-empty strings that don't contain slashes." -/
def classifyFrag (f : String) : FragKind :=
  if f ≠ "" ∧ f.data.head? ≠ some '/' then .anchor else .pointer

/-- The empty fragment is the pointer to the whole schema. -/
theorem frag_empty : classifyFrag "" = .pointer := by decide
/-- `#/$defs/x` is a pointer. -/
theorem frag_slash : classifyFrag "/$defs/x" = .pointer := by decide
/-- `#foo` is an anchor. -/
theorem frag_anchor : classifyFrag "foo" = .anchor := by decide

/-- Anchor lookup: target and the dynamic fragment (empty when lexical). -/
def anchorLookup (anchors : List (Nat × String × Nat × Bool)) (base : Nat) (frag : String) :
    Except String (Nat × String) :=
  match anchors.find? (fun e => e.1 == base && e.2.1 == frag) with
  | none => .error "no anchor"
  | some (_, _, t, dyn) => .ok (t, if dyn then frag else "")

/-- "no anchor %q": a missing anchor is an error. -/
theorem anchor_missing (b : Nat) (f : String) : anchorLookup [] b f = .error "no anchor" := rfl

/-- "if info.dynamic { dynamicFragment = frag }". -/
theorem anchor_dynamic (b t : Nat) (f : String) :
    anchorLookup [(b, f, t, true)] b f = .ok (t, f) := by simp [anchorLookup]

/-- A lexical anchor yields no dynamic fragment. -/
theorem anchor_lexical (b t : Nat) (f : String) :
    anchorLookup [(b, f, t, false)] b f = .ok (t, "") := by simp [anchorLookup]

/-- The result of resolving a `$dynamicRef`. -/
structure DynRes where
  resolvedDynamicRef : Option Nat
  dynamicRefAnchor : String

/-- "if frag != "" … s.dynamicRefAnchor = frag … else s.resolvedDynamicRef = refSchema". -/
def resolveDynamic (target : Nat) (frag : String) : DynRes :=
  if frag ≠ "" then ⟨none, frag⟩ else ⟨some target, ""⟩

/-- "The ref behaves lexically or dynamically, but not both" (the validate-time assert). -/
theorem dynamic_exactly_one (t : Nat) (f : String) :
    ((resolveDynamic t f).resolvedDynamicRef = none) ≠ ((resolveDynamic t f).dynamicRefAnchor = "") := by
  unfold resolveDynamic; by_cases h : f = "" <;> simp [h]

-- § loading and caching

/-- URIs passed to the loader for a sequence of remote lookups, given the cache. -/
def loadRun : List String → List String → List String
  | _, [] => []
  | cache, u :: us => if u ∈ cache then loadRun cache us else u :: loadRun (u :: cache) us

/-- Loads are fresh: never a URI already cached. -/
theorem loadRun_fresh : ∀ (us cache : List String) (x : String), x ∈ loadRun cache us → x ∉ cache
  | [], _, _, h => by simp [loadRun] at h
  | u :: us, cache, x, h => by
    unfold loadRun at h; split at h
    · exact loadRun_fresh us cache x h
    · rename_i hu
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact hu
      · exact fun hx => loadRun_fresh us (u :: cache) x h (List.mem_cons_of_mem _ hx)

/-- "the loader will never be called more than once with the same URI". -/
theorem loadRun_nodup : ∀ (us cache : List String), (loadRun cache us).Nodup
  | [], _ => by simp [loadRun]
  | u :: us, cache => by
    unfold loadRun; split
    · exact loadRun_nodup us cache
    · refine List.nodup_cons.mpr ⟨?_, loadRun_nodup us (u :: cache)⟩
      intro h; exact loadRun_fresh us (u :: cache) u h (List.mem_cons_self ..)

/-- Following `$ref` chains with the cache filled before refs are resolved. Returns the
loads and the resolved-ref table; `fuel` bounds the walk. -/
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

/-- TestRefCycle: root→a, a→b, b→a. -/
def cycleRefs : String → Option String
  | "root" => some "a"
  | "a" => some "b"
  | "b" => some "a"
  | _ => none

/-- TestRefCycle: resolution terminates, each schema is loaded once, and
root→a, a→b, b→a are recorded. -/
theorem test_ref_cycle :
    chase cycleRefs 10 ["root"] "root" = (["a", "b"], [("root", "a"), ("a", "b"), ("b", "a")]) := by
  decide

-- § the Resolve pipeline

/-- Inputs of `Schema.Resolve`. -/
structure ResolveIn where
  alreadyPath : String := ""
  baseFrag : String := ""
  hasLoader : Bool := false
  validateDefaults : Bool := false
  needsRemote : Bool := false
  defaultsOk : Bool := true

/-- `Schema.Resolve` outcome. -/
def resolveTop (i : ResolveIn) : Except String Unit :=
  if i.alreadyPath ≠ "" then .error "already resolved"
  else if i.baseFrag ≠ "" then .error "base URI must not have a fragment"
  else if i.needsRemote ∧ i.hasLoader = false then
    .error "cannot resolve remote schemas: no loader passed to Schema.Resolve"
  else if i.validateDefaults ∧ i.defaultsOk = false then .error "invalid default"
  else .ok ()

/-- "%s already resolved": resolving twice is an error. -/
theorem resolve_twice (i : ResolveIn) (h : i.alreadyPath ≠ "") : resolveTop i = .error "already resolved" := by
  simp [resolveTop, h]

/-- "base URI %s must not have a fragment". -/
theorem resolve_base_frag (i : ResolveIn) (h0 : i.alreadyPath = "") (h : i.baseFrag ≠ "") :
    resolveTop i = .error "base URI must not have a fragment" := by
  simp [resolveTop, h0, h]

/-- The default loader: "cannot resolve remote schemas". -/
theorem resolve_no_loader (i : ResolveIn) (h0 : i.alreadyPath = "") (h1 : i.baseFrag = "")
    (h2 : i.needsRemote = true) (h3 : i.hasLoader = false) :
    resolveTop i = .error "cannot resolve remote schemas: no loader passed to Schema.Resolve" := by
  simp [resolveTop, h0, h1, h2, h3]

/-- Step 5 is optional: bad defaults matter only with ValidateDefaults. -/
theorem resolve_defaults_optional (i : ResolveIn) (h0 : i.alreadyPath = "") (h1 : i.baseFrag = "")
    (h2 : i.needsRemote = false) (h3 : i.validateDefaults = false) : resolveTop i = .ok () := by
  simp [resolveTop, h0, h1, h2, h3]

end SchemaResolution
