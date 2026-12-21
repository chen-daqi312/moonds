/-!
# MODULE: schema_resolution
SOURCES: internal/jsonschema/resolve.go
Preparing a schema for validation: refusing re-resolution, checking that subschemas
form a tree, local well-formedness checks (regexps, $vocabulary, required set),
assigning base URIs and anchors, and resolving `$ref` / `$dynamicRef` locally,
through a cache of loaded schemas, or through the loader.

## Source semantics
* `Resolve` fails if the root already has a path ("already resolved"); a nil loader is
  replaced by one that always fails; the base URI must not have a fragment.
* `checkStructure` fails if a schema is nil or is reached twice (DAG or cycle): the
  schemas must form a tree. On success every schema was visited exactly once.
* `checkLocal` reports every error (they are joined): bad `pattern`, bad
  `patternProperties` keys, `$vocabulary` with a non-2020-12 `$schema`; it builds
  `isRequired` so that `isRequired[p]` iff `p ∈ Required`.
* `resolveURIs`: the root's URI is the base URI, which always maps to the root.
  A schema with `$id` gets URI = id resolved against the parent base, must have no
  fragment and must be absolute, is registered, and becomes its own base; a schema
  without `$id` inherits its parent's base. Anchors are recorded in the base; the
  error from a duplicate anchor is discarded, so the first anchor wins.
* `resolveRef`: the fragment-less part is looked up locally, then in the loaded cache,
  then loaded (at most once per URI, because the cache is filled before refs are
  resolved — which also makes ref cycles terminate). A fragment that is empty or starts
  with `/` is a JSON pointer; otherwise it names an anchor (missing → error), and a
  dynamic anchor is reported as the dynamic fragment.
* For `$dynamicRef`, exactly one of `dynamicRefAnchor` / `resolvedDynamicRef` is set.

## Form template identifiers
* `Resolve` precheck → `resolveEntry`, `checkStructure` → `checkTree`, `checkLocal` → `checkLocal`
* `resolveURIs` → `resolveURIs` (state `St`), `setAnchor` → `setAnchor`
* fragment classification → `classifyFrag`, `resolveRef` lookup chain → `lookupDoc`
* `$dynamicRef` bookkeeping → `dynRefFields`
-/

namespace EinsteinOS.SchemaResolution

abbrev Str := List Char

-- § entry

/-- The checks `Resolve` makes before resolving. -/
def resolveEntry (path : Str) (baseHasFragment : Bool) : Except Str Unit :=
  if path ≠ [] then .error "already resolved".toList
  else if baseHasFragment then .error "base URI must not have a fragment".toList
  else .ok ()

/-- A schema that already has a path cannot be resolved again. -/
theorem resolve_twice (p : Str) (h : p ≠ []) (f : Bool) : ∃ e, resolveEntry p f = .error e := by
  simp [resolveEntry, h]

/-- The base URI must not have a fragment. -/
theorem resolve_base_fragment : ∃ e, resolveEntry [] true = .error e := ⟨_, rfl⟩

/-- A fresh schema with a fragment-free base passes the entry checks. -/
theorem resolve_fresh : resolveEntry [] false = .ok () := rfl

/-- The loader actually used: the given one, or one that always fails. -/
def effectiveLoader (l : Option (Str → Except Str Nat)) : Str → Except Str Nat :=
  match l with
  | some f => f
  | none => fun _ => .error "cannot resolve remote schemas: no loader passed to Schema.Resolve".toList

/-- With no loader, every remote reference fails. -/
theorem no_loader_fails (u : Str) : ∃ e, effectiveLoader none u = .error e := ⟨_, rfl⟩

/-- A given loader is used as is. -/
theorem given_loader (f : Str → Except Str Nat) : effectiveLoader (some f) = f := rfl

-- § tree check

/-- Walk the children of a node with a checker for each child. -/
def checkAll (chk : List Nat → Option Nat → Except Str (List Nat)) :
    List Nat → List (Option Nat) → Except Str (List Nat)
  | vis, [] => .ok vis
  | vis, c :: cs => match chk vis c with
    | .ok v => checkAll chk v cs
    | .error e => .error e

/-- `checkStructure` on a graph `g` (children per node; `none` is a nil schema). -/
def checkTree (g : Nat → List (Option Nat)) : Nat → List Nat → Option Nat → Except Str (List Nat)
  | 0, _, _ => .error "too deep".toList
  | _ + 1, _, none => .error "schema is nil".toList
  | f + 1, vis, some n =>
    if n ∈ vis then .error "schemas do not form a tree".toList
    else checkAll (checkTree g f) (n :: vis) (g n)

/-- checkAll preserves duplicate-freedom if each child check does. -/
theorem checkAll_nodup (chk : List Nat → Option Nat → Except Str (List Nat))
    (hchk : ∀ v c v', v.Nodup → chk v c = .ok v' → v'.Nodup) :
    ∀ cs vis out, vis.Nodup → checkAll chk vis cs = .ok out → out.Nodup := by
  intro cs
  induction cs with
  | nil => intro vis out h e; simp [checkAll] at e; subst e; exact h
  | cons c cs ih =>
    intro vis out h e
    simp only [checkAll] at e
    split at e
    · rename_i v hv; exact ih v out (hchk _ _ _ h hv) e
    · cases e

/-- On success every schema was visited exactly once: the visited list has no duplicates. -/
theorem checkTree_nodup (g : Nat → List (Option Nat)) :
    ∀ f vis c out, vis.Nodup → checkTree g f vis c = .ok out → out.Nodup := by
  intro f
  induction f with
  | zero => intro vis c out _ e; simp [checkTree] at e
  | succ f ih =>
    intro vis c out h e
    cases c with
    | none => simp [checkTree] at e
    | some n =>
      simp only [checkTree] at e
      split at e
      · cases e
      · rename_i hn
        exact checkAll_nodup _ (fun v c v' hv e' => ih v c v' hv e') _ _ _ (List.nodup_cons.2 ⟨hn, h⟩) e

/-- A DAG (Items and Contains share a schema) is rejected. -/
theorem checkTree_dag :
    ∃ e, checkTree (fun n => if n = 0 then [some 1, some 1] else []) 10 [] (some 0) = .error e :=
  ⟨_, rfl⟩

/-- A cycle (tree.Items = tree) is rejected. -/
theorem checkTree_cycle : ∃ e, checkTree (fun _ => [some 0]) 10 [] (some 0) = .error e := ⟨_, rfl⟩

/-- A nil subschema (in a slice or map) is rejected. -/
theorem checkTree_nil : ∃ e, checkTree (fun n => if n = 0 then [none] else []) 10 [] (some 0) = .error e :=
  ⟨_, rfl⟩

/-- A genuine tree passes, visiting every node. -/
theorem checkTree_tree :
    checkTree (fun n => if n = 0 then [some 1, some 2] else if n = 1 then [some 3] else []) 10 [] (some 0)
      = .ok [2, 3, 1, 0] := rfl

-- § local checks

/-- What `checkLocal` inspects. -/
structure Local where
  pattern : Str := []
  patternProperties : List Str := []
  hasVocabulary : Bool := false
  schemaVersion : Str := []
  required : List Str := []

/-- The 2020-12 meta-schema URI. -/
def draft202012 : Str := "https://json-schema.org/draft/2020-12/schema".toList

/-- `checkLocal`: every error, given a regexp-validity oracle. -/
def checkLocal (reOk : Str → Bool) (s : Local) : List Str :=
  (if s.hasVocabulary ∧ s.schemaVersion ≠ draft202012 then ["cannot validate a schema with $vocabulary".toList] else []) ++
  (if s.pattern ≠ [] ∧ !reOk s.pattern then ["pattern".toList] else []) ++
  (s.patternProperties.filter (fun p => !reOk p)).map (fun p => "patternProperties[".toList ++ p ++ ['ʼ', ']'])

/-- `isRequired`. -/
def isRequired (s : Local) (p : Str) : Bool := s.required.contains p

/-- An invalid `pattern` is reported. -/
theorem checkLocal_pattern (reOk : Str → Bool) (s : Local) (h1 : s.pattern ≠ []) (h2 : reOk s.pattern = false) :
    "pattern".toList ∈ checkLocal reOk s := by
  simp [checkLocal, h1, h2]

/-- Each invalid `patternProperties` key is reported. -/
theorem checkLocal_patternProperties (reOk : Str → Bool) (s : Local) (p : Str)
    (hp : p ∈ s.patternProperties) (h : reOk p = false) :
    ("patternProperties[".toList ++ p ++ ['ʼ', ']']) ∈ checkLocal reOk s := by
  simp only [checkLocal, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inr ⟨p, ⟨hp, by simp [h]⟩, rfl⟩

/-- `$vocabulary` is only accepted on the 2020-12 meta-schema. -/
theorem checkLocal_vocabulary (reOk : Str → Bool) (s : Local) (h1 : s.hasVocabulary = true)
    (h2 : s.schemaVersion ≠ draft202012) :
    "cannot validate a schema with $vocabulary".toList ∈ checkLocal reOk s := by
  simp [checkLocal, h1, h2]

/-- With valid regexps and no vocabulary, there are no local errors. -/
theorem checkLocal_clean (reOk : Str → Bool) (s : Local) (h1 : s.hasVocabulary = false)
    (h2 : s.pattern = [] ∨ reOk s.pattern = true) (h3 : ∀ p ∈ s.patternProperties, reOk p = true) :
    checkLocal reOk s = [] := by
  have hf : s.patternProperties.filter (fun p => !reOk p) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [h3 p hp]
  rcases h2 with h2 | h2 <;> simp [checkLocal, h1, h2, hf]

/-- isRequired[p] holds exactly for the listed required properties. -/
theorem isRequired_iff (s : Local) (p : Str) : isRequired s p = true ↔ p ∈ s.required := by
  simp [isRequired]

/-- `check` joins the errors of every subschema: it succeeds iff each subschema is clean. -/
theorem check_joins (reOk : Str → Bool) (ss : List Local) :
    (ss.flatMap (checkLocal reOk)) = [] ↔ ∀ s ∈ ss, checkLocal reOk s = [] := by
  simp [List.flatMap_eq_nil_iff]

-- § URIs and anchors

mutual
/-- A schema for URI resolution: node id, optional `$id`, anchor, dynamic anchor, children. -/
inductive T where
  | node (n : Nat) (sid : Str) (anchor : Str) (dyn : Str) (kids : TL)
/-- Children. -/
inductive TL where
  | nil
  | cons (t : T) (r : TL)
end

/-- What resolution records. -/
structure St where
  uris : List (Str × Nat) := []
  anchors : List (Nat × Str × Nat × Bool) := []
  bases : List (Nat × Nat) := []
  uriOf : List (Nat × Str) := []

/-- `setAnchor`: the first anchor of a name in a base wins (later duplicates are ignored). -/
def setAnchor (st : St) (base : Nat) (a : Str) (n : Nat) (dyn : Bool) : St :=
  if a = [] then st
  else if st.anchors.any (fun x => x.1 = base ∧ x.2.1 = a) then st
  else { st with anchors := st.anchors ++ [(base, a, n, dyn)] }

section
variable (R : Str → Str → Str) (isAbs : Str → Bool) (hasFrag : Str → Bool)

mutual
/-- `resolve` inside `resolveURIs`; `bU` is the URI of the parent base `b`. -/
def resolveT : T → Nat → Str → St → Except Str St
  | .node n sid anc dyn kids, b, bU, st =>
    if sid ≠ [] then
      if hasFrag sid then .error "$id must not have a fragment".toList
      else
        let u := R bU sid
        if !isAbs u then .error "$id does not resolve to an absolute URI".toList
        else
          let st := { st with uris := st.uris ++ [(u, n)], uriOf := st.uriOf ++ [(n, u)],
                              bases := st.bases ++ [(n, n)] }
          let st := setAnchor (setAnchor st n anc n false) n dyn n true
          resolveTL kids n u st
    else
      let st := { st with bases := st.bases ++ [(n, b)] }
      let st := setAnchor (setAnchor st b anc n false) b dyn n true
      resolveTL kids b bU st
/-- Over children. -/
def resolveTL : TL → Nat → Str → St → Except Str St
  | .nil, _, _, st => .ok st
  | .cons t r, b, bU, st => match resolveT t b bU st with
    | .ok st' => resolveTL r b bU st'
    | .error e => .error e
end

/-- `resolveURIs`: the base URI refers to the root; then resolve from the root. -/
def resolveURIs (root : T) (baseURI : Str) : Except Str St :=
  match root with
  | .node n _ _ _ _ => resolveT R isAbs hasFrag root n baseURI
      { uris := [(baseURI, n)], uriOf := [(n, baseURI)] }

/-- A `$id` with a fragment is rejected. -/
theorem id_fragment (n b : Nat) (sid anc dyn bU : Str) (kids : TL) (st : St)
    (hs : sid ≠ []) (hf : hasFrag sid = true) :
    ∃ e, resolveT R isAbs hasFrag (.node n sid anc dyn kids) b bU st = .error e := by
  simp [resolveT, hs, hf]

/-- A `$id` that does not resolve to an absolute URI is rejected. -/
theorem id_not_absolute (n b : Nat) (sid anc dyn bU : Str) (kids : TL) (st : St)
    (hs : sid ≠ []) (hf : hasFrag sid = false) (ha : isAbs (R bU sid) = false) :
    ∃ e, resolveT R isAbs hasFrag (.node n sid anc dyn kids) b bU st = .error e := by
  simp [resolveT, hs, hf, ha]

/-- A schema with `$id` is registered under its resolved URI and becomes its own base. -/
theorem id_registers (n b : Nat) (sid bU : Str) (st : St)
    (hs : sid ≠ []) (hf : hasFrag sid = false) (ha : isAbs (R bU sid) = true) :
    resolveT R isAbs hasFrag (.node n sid [] [] .nil) b bU st =
      .ok { st with uris := st.uris ++ [(R bU sid, n)], uriOf := st.uriOf ++ [(n, R bU sid)],
                    bases := st.bases ++ [(n, n)] } := by
  simp [resolveT, hs, hf, ha, setAnchor, resolveTL]

/-- A schema without `$id` inherits the parent's base. -/
theorem no_id_inherits (n b : Nat) (bU : Str) (st : St) :
    resolveT R isAbs hasFrag (.node n [] [] [] .nil) b bU st =
      .ok { st with bases := st.bases ++ [(n, b)] } := by
  simp [resolveT, setAnchor, resolveTL]

/-- The original base URI still refers to the root, even when the root has no `$id`. -/
theorem base_maps_root (n : Nat) (baseURI : Str) :
    resolveURIs R isAbs hasFrag (.node n [] [] [] .nil) baseURI =
      .ok { uris := [(baseURI, n)], uriOf := [(n, baseURI)], bases := [(n, n)] } := by
  simp [resolveURIs, resolveT, setAnchor, resolveTL]

/-- Anchors are recorded in the base schema, with whether they are dynamic. -/
theorem anchor_in_base (n b : Nat) (anc bU : Str) (h : anc ≠ []) :
    resolveT R isAbs hasFrag (.node n [] anc [] .nil) b bU {} =
      .ok { bases := [(n, b)], anchors := [(b, anc, n, false)] } := by
  simp [resolveT, setAnchor, h, resolveTL]

end

/-- A duplicate anchor in the same base is ignored (the error is discarded): the first wins. -/
theorem duplicate_anchor_first_wins (st : St) (b : Nat) (a : Str) (n m : Nat) (h : a ≠ []) :
    setAnchor (setAnchor st b a n false) b a m false = setAnchor st b a n false := by
  unfold setAnchor
  simp only [h, ite_false]
  split
  · simp [*]
  · simp

-- § references

/-- How a reference fragment is interpreted. -/
inductive Frag where
  | pointer (p : Str)
  | anchor (a : Str)

/-- Empty or "/"-prefixed fragments are JSON pointers; others are anchor names. -/
def classifyFrag : Str → Frag
  | [] => .pointer []
  | '/' :: r => .pointer ('/' :: r)
  | c :: r => .anchor (c :: r)

/-- The empty fragment is the pointer to the whole document. -/
theorem frag_empty : classifyFrag [] = .pointer [] := rfl

/-- A fragment starting with "/" is a JSON pointer. -/
theorem frag_slash (r : Str) : classifyFrag ('/' :: r) = .pointer ('/' :: r) := rfl

/-- Any other fragment names an anchor. -/
theorem frag_anchor (c : Char) (r : Str) (h : c ≠ '/') : classifyFrag (c :: r) = .anchor (c :: r) := by
  unfold classifyFrag; split <;> simp_all

/-- Resolve an anchor fragment: the target and, if the anchor is dynamic, the fragment. -/
def anchorRef (anchors : List (Str × Nat × Bool)) (a : Str) : Except Str (Nat × Str) :=
  match anchors.lookup a with
  | none => .error "no anchor".toList
  | some (t, dyn) => .ok (t, if dyn then a else [])

/-- A missing anchor is an error. -/
theorem anchorRef_missing (a : Str) : ∃ e, anchorRef [] a = .error e := ⟨_, rfl⟩

/-- A lexical anchor resolves with no dynamic fragment. -/
theorem anchorRef_static (a : Str) (t : Nat) : anchorRef [(a, t, false)] a = .ok (t, []) := by
  simp [anchorRef]

/-- A dynamic anchor resolves and reports itself as the dynamic fragment. -/
theorem anchorRef_dynamic (a : Str) (t : Nat) : anchorRef [(a, t, true)] a = .ok (t, a) := by
  simp [anchorRef]

/-- The document lookup chain: local URIs, then the loaded cache, then the loader.
    Returns the root and the (possibly grown) cache. -/
def lookupDoc (local_ cache : List (Str × Nat)) (load : Str → Except Str Nat) (u : Str) :
    Except Str (Nat × List (Str × Nat)) :=
  match local_.lookup u with
  | some r => .ok (r, cache)
  | none => match cache.lookup u with
    | some r => .ok (r, cache)
    | none => match load u with
      | .ok r => .ok (r, cache ++ [(u, r)])
      | .error e => .error ("loading ".toList ++ u ++ ": ".toList ++ e)

/-- A local URI never touches the loader. -/
theorem lookup_local (l c : List (Str × Nat)) (load : Str → Except Str Nat) (u : Str) (r : Nat)
    (h : l.lookup u = some r) : lookupDoc l c load u = .ok (r, c) := by
  simp [lookupDoc, h]

/-- A cached remote URI is not loaded again. -/
theorem lookup_cached (l c : List (Str × Nat)) (load : Str → Except Str Nat) (u : Str) (r : Nat)
    (hl : l.lookup u = none) (hc : c.lookup u = some r) : lookupDoc l c load u = .ok (r, c) := by
  simp [lookupDoc, hl, hc]

/-- After a load, the URI is cached, so the loader is called at most once per URI. -/
theorem load_then_cached (c : List (Str × Nat)) (load : Str → Except Str Nat) (u : Str) (r : Nat)
    (hc : c.lookup u = none) (hl : load u = .ok r) (c' : List (Str × Nat))
    (h : lookupDoc [] c load u = .ok (r, c')) :
    lookupDoc [] c' (fun _ => .error []) u = .ok (r, c') := by
  simp [lookupDoc, hc, hl] at h
  obtain ⟨_, rfl⟩ := h
  have : (c ++ [(u, r)]).lookup u = some r := by
    induction c with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨k, v⟩ := x
      rw [List.cons_append]
      simp only [List.lookup] at hc ⊢
      cases hk : (u == k) with
      | true => rw [hk] at hc; cases hc
      | false => rw [hk] at hc; simp only; exact ih hc
  simp [lookupDoc, this]

/-- A loader failure is reported as "loading <uri>: ...". -/
theorem load_error (u e : Str) :
    lookupDoc [] [] (fun _ => .error e) u = .error ("loading ".toList ++ u ++ ": ".toList ++ e) := rfl

/-- `$dynamicRef` bookkeeping: `(resolvedDynamicRef, dynamicRefAnchor)`. -/
def dynRefFields (target : Nat) (frag : Str) : Option Nat × Str :=
  if frag ≠ [] then (none, frag) else (some target, [])

/-- Exactly one of resolvedDynamicRef and dynamicRefAnchor is set (the ref is lexical or dynamic, not both). -/
theorem dynRef_exactly_one (t : Nat) (frag : Str) :
    ((dynRefFields t frag).1 = none) ↔ ((dynRefFields t frag).2 ≠ []) := by
  by_cases h : frag = [] <;> simp [dynRefFields, h]

end EinsteinOS.SchemaResolution
