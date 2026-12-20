/-!
# MODULE: schema_reference_resolution
SOURCES: internal/jsonschema/resolve.go
Preparing a schema for validation: rejecting double resolution, checking that the
subschemas form a tree, local well-formedness checks, assigning base URIs and
anchors, resolving `$ref`/`$dynamicRef`, and loading remote schemas through a cache.

## Source semantics
* `Resolve` fails on a schema that has already been resolved (its root path is set);
  without a `Loader`, every remote reference fails; the base URI must have no fragment.
* `checkStructure` fails as soon as a schema value is reached twice (the graph is not a
  tree); the root's displayed path is `root`.
* `check` runs `checkLocal` on every schema and joins all errors; `checkLocal` stops
  at a `basicChecks` failure, rejects `$vocabulary` unless `$schema` is draft 2020-12,
  reports every regexp that fails to compile, and builds the required-property set.
* `resolveURIs`: a schema without `$id` inherits its parent's base; an `$id` must have
  no fragment and must resolve against the parent base to an absolute URI, which then
  becomes the base and is registered; the root is registered under the base URI.
* Anchors live in the base schema's map; `setAnchor`'s duplicate error is discarded by
  its caller, so the first anchor of a name wins.
* A ref fragment that is empty or starts with `/` is a JSON Pointer, otherwise an anchor
  name; an unknown anchor is an error; only a dynamic anchor yields a dynamic fragment.
* `resolveRefs`: `$ref` is always lexical; a `$dynamicRef` gets exactly one of a lexical
  target (no dynamic fragment) or a dynamic anchor name.
* The loader cache is consulted before the loader, so each URI is loaded at most once,
  and a schema is cached under both its load URI and its canonical URI before its
  references are resolved (so reference cycles terminate).

## Form template identifiers
Schema.Resolve's guard → `resolveGuard`; ResolveOptions.Loader default → `loaderOrDefault`;
resolver.resolve's fragment guard → `baseGuard`; checkStructure → `checkTree` (schema pointer
identity = `Nat`); checkLocal → `checkLocal` over `LocalIn`; isRequired → `isRequired`;
check (errors.Join) → `checkAll`; resolveURIs' per-schema step → `baseStep` over abstract
URIs `U` with ResolveReference = `res`, IsAbs = `isAbs`, Fragment ≠ "" = `hasFrag`;
anchors/setAnchor → `AnchorMap`/`setAnchor`; resolveRef's fragment dispatch → `classify`,
`lookupAnchor`; resolveRefs' dynamic case → `dynResult` (`DynRes`); resolver.loaded → `Cache`,
`fetch`, `register`.
-/

namespace EinsteinOS.Resolve

-- § Entry guards

/-- `Resolve`'s guard: a schema whose root path is set has already been resolved. -/
def resolveGuard (rootPath : String) : Except String Unit :=
  if rootPath ≠ "" then .error "jsonschema: Resolve: already resolved" else .ok ()

/-- Resolving an already-resolved schema fails. -/
theorem resolveGuard_resolved (p : String) (h : p ≠ "") : (resolveGuard p).toOption = none := by
  simp [resolveGuard, h, Except.toOption]

/-- A fresh schema passes the guard. -/
theorem resolveGuard_fresh : resolveGuard "" = .ok () := rfl

/-- `checkStructure` assigns the root the displayed path `root`, so a second `Resolve` fails. -/
theorem resolve_twice : (resolveGuard "root").toOption = none := by decide

/-- The loader actually used: the given one, or one that always fails. -/
def loaderOrDefault {U S : Type} (l : Option (U → Except String S)) : U → Except String S :=
  match l with
  | some f => f
  | none => fun _ => .error "cannot resolve remote schemas: no loader passed to Schema.Resolve"

/-- Without a loader, every remote reference fails to load. -/
theorem default_loader_fails {U S : Type} (u : U) :
    (loaderOrDefault (none : Option (U → Except String S)) u).toOption = none := rfl

/-- A given loader is used as is. -/
theorem given_loader {U S : Type} (f : U → Except String S) : loaderOrDefault (some f) = f := rfl

/-- `resolver.resolve`'s guard: the base URI must not have a fragment. -/
def baseGuard (fragment : String) : Except String Unit :=
  if fragment ≠ "" then .error "base URI must not have a fragment" else .ok ()

/-- A base URI with a fragment is rejected. -/
theorem baseGuard_fragment (f : String) (h : f ≠ "") : (baseGuard f).toOption = none := by
  simp [baseGuard, h, Except.toOption]

-- § The tree check

/-- `checkStructure` over the preorder of visited schema identities. -/
def checkTree : List Nat → List Nat → Bool
  | _, [] => true
  | seen, x :: xs => if x ∈ seen then false else checkTree (x :: seen) xs

/-- The check succeeds iff no schema repeats and none was seen before. -/
theorem checkTree_iff : ∀ (seen xs : List Nat),
    checkTree seen xs = true ↔ xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen
  | seen, [] => by simp [checkTree]
  | seen, x :: xs => by
    rw [checkTree]
    by_cases h : x ∈ seen
    · simp only [h, ite_true]
      constructor
      · intro e; cases e
      · intro ⟨_, hall⟩; exact absurd h (hall x (by simp))
    · simp only [h, ite_false, checkTree_iff (x :: seen) xs, List.nodup_cons]
      constructor
      · intro ⟨hnd, hall⟩
        refine ⟨⟨fun hx => hall x hx (by simp), hnd⟩, ?_⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact h
        · exact fun hs => hall y hy (List.mem_cons_of_mem _ hs)
      · intro ⟨⟨hx, hnd⟩, hall⟩
        refine ⟨hnd, fun y hy hs => ?_⟩
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hx hy
        · exact hall y (List.mem_cons_of_mem _ hy) hs

/-- The subschemas pass the tree check exactly when no schema value appears twice. -/
theorem checkTree_nodup (xs : List Nat) : checkTree [] xs = true ↔ xs.Nodup := by
  rw [checkTree_iff]; simp

/-- A schema shared between two places (e.g. a cycle) fails the tree check. -/
theorem checkTree_shared : checkTree [] [0, 1, 0] = false := by decide

/-- The displayed path of a schema: `root` for the root, else its JSON Pointer. -/
def displayPath (ptr : String) : String := if ptr = "" then "root" else ptr

/-- The root's displayed path is `root`. -/
theorem displayPath_root : displayPath "" = "root" := rfl

/-- Every displayed path is non-empty, so every checked schema counts as resolved. -/
theorem displayPath_ne_empty (p : String) : displayPath p ≠ "" := by
  unfold displayPath; split
  · decide
  · assumption

-- § Local checks

/-- The draft we can validate. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- What `checkLocal` looks at. -/
structure LocalIn where
  basicOk : Bool := true
  schemaDecl : String := ""
  hasVocabulary : Bool := false
  pattern : Option String := none
  patternProps : List String := []
  required : List String := []

/-- `checkLocal`: the errors reported for one schema, given which regexps compile. -/
def checkLocal (compiles : String → Bool) (s : LocalIn) : List String :=
  if !s.basicOk then ["basicChecks"]
  else
    (if s.hasVocabulary ∧ s.schemaDecl ≠ draft202012 then ["cannot validate a schema with $vocabulary"] else []) ++
    (match s.pattern with
     | some p => if compiles p then [] else ["pattern: " ++ p]
     | none => []) ++
    s.patternProps.filterMap (fun p => if compiles p then none else some ("patternProperties: " ++ p))

/-- The required-property set built by `checkLocal`. -/
def isRequired (s : LocalIn) (p : String) : Bool := decide (p ∈ s.required)

/-- A `basicChecks` failure is reported on its own: no further checks run. -/
theorem checkLocal_basic (c : String → Bool) (s : LocalIn) (h : s.basicOk = false) :
    checkLocal c s = ["basicChecks"] := by simp [checkLocal, h]

/-- `$vocabulary` is rejected unless `$schema` is draft 2020-12. -/
theorem checkLocal_vocabulary (c : String → Bool) (d : String) (h : d ≠ draft202012) :
    checkLocal c { schemaDecl := d, hasVocabulary := true } =
      ["cannot validate a schema with $vocabulary"] := by
  simp [checkLocal, h]

/-- The 2020-12 meta-schema may carry `$vocabulary`. -/
theorem checkLocal_vocabulary_meta (c : String → Bool) :
    checkLocal c { schemaDecl := draft202012, hasVocabulary := true } = [] := by
  simp [checkLocal]

/-- A `pattern` that does not compile is reported. -/
theorem checkLocal_bad_pattern (c : String → Bool) (p : String) (h : c p = false) :
    checkLocal c { pattern := some p } = ["pattern: " ++ p] := by
  simp [checkLocal, h]

/-- Every bad `patternProperties` key is reported (errors are collected, not fail-fast). -/
theorem checkLocal_patternProps_count (c : String → Bool) (ps : List String) :
    (checkLocal c { patternProps := ps }).length = (ps.filter (fun p => !c p)).length := by
  simp only [checkLocal, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [false_and, ite_false, List.nil_append]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : c p = true
    · simp [hp, ih]
    · simp [hp, ih]

/-- A schema whose regexps all compile and that has no `$vocabulary` passes. -/
theorem checkLocal_ok (c : String → Bool) (s : LocalIn) (h1 : s.basicOk = true)
    (h2 : s.hasVocabulary = false) (h3 : ∀ p, s.pattern = some p → c p = true)
    (h4 : ∀ p ∈ s.patternProps, c p = true) : checkLocal c s = [] := by
  simp only [checkLocal, h1, h2, Bool.not_true, Bool.false_eq_true, ite_false]
  simp only [false_and, ite_false, List.nil_append]
  cases hp : s.pattern with
  | none =>
    simp only [List.nil_append, List.filterMap_eq_nil_iff]
    intro p hm; simp [h4 p hm]
  | some p =>
    simp only [h3 p hp, ite_true, List.nil_append, List.filterMap_eq_nil_iff]
    intro q hm; simp [h4 q hm]

/-- A property is required exactly when it is listed in `required`. -/
theorem isRequired_iff (s : LocalIn) (p : String) : isRequired s p = true ↔ p ∈ s.required := by
  simp [isRequired]

/-- `check`: the joined errors of every schema in the tree. -/
def checkAll (compiles : String → Bool) (schemas : List LocalIn) : List String :=
  schemas.flatMap (checkLocal compiles)

/-- `check` succeeds iff every schema in the tree passes its local check. -/
theorem checkAll_ok_iff (c : String → Bool) (ss : List LocalIn) :
    checkAll c ss = [] ↔ ∀ s ∈ ss, checkLocal c s = [] := by
  simp [checkAll, List.flatMap_eq_nil_iff]

-- § Base URIs

section Uris
variable {U : Type} (res : U → U → U) (isAbs : U → Bool) (hasFrag : U → Bool)

/-- The base URI of a schema from its parent base and its `$id` (if any). -/
def baseStep (parentBase : U) (id : Option U) : Except String U :=
  match id with
  | none => .ok parentBase
  | some i =>
    if hasFrag i then .error "$id must not have a fragment"
    else if isAbs (res parentBase i) then .ok (res parentBase i)
    else .error "$id does not resolve to an absolute URI"

/-- A schema without `$id` inherits its parent's base URI. -/
theorem baseStep_inherit (b : U) : baseStep res isAbs hasFrag b none = .ok b := rfl

/-- An `$id` with a fragment is rejected. -/
theorem baseStep_fragment (b i : U) (h : hasFrag i = true) :
    (baseStep res isAbs hasFrag b (some i)).toOption = none := by
  simp [baseStep, h, Except.toOption]

/-- An `$id` that does not resolve to an absolute URI is rejected. -/
theorem baseStep_relative (b i : U) (h1 : hasFrag i = false) (h2 : isAbs (res b i) = false) :
    (baseStep res isAbs hasFrag b (some i)).toOption = none := by
  simp [baseStep, h1, h2, Except.toOption]

/-- A valid `$id` becomes the new base: the `$id` resolved against the parent base. -/
theorem baseStep_id (b i : U) (h1 : hasFrag i = false) (h2 : isAbs (res b i) = true) :
    baseStep res isAbs hasFrag b (some i) = .ok (res b i) := by
  simp [baseStep, h1, h2]

/-- Every base established by an `$id` is absolute. -/
theorem baseStep_abs (b i u : U) (h : baseStep res isAbs hasFrag b (some i) = .ok u) :
    isAbs u = true := by
  simp only [baseStep] at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

mutual
/-- A schema subtree: identity, optional `$id`, and children. -/
inductive UTree (U : Type) where
  | node (sid : Nat) (id : Option U) (cs : UForest U)
/-- Children of a schema. -/
inductive UForest (U : Type) where
  | nil
  | cons (t : UTree U) (r : UForest U)
end

mutual
/-- `resolveURIs`' traversal: the (URI, schema) pairs registered for schemas with an `$id`. -/
def regTree (base : U) : UTree U → Except String (List (U × Nat))
  | .node sid id cs =>
    match baseStep res isAbs hasFrag base id with
    | .error e => .error e
    | .ok b =>
      match regForest b cs with
      | .error e => .error e
      | .ok rs => .ok (match id with
          | some _ => (b, sid) :: rs
          | none => rs)
/-- Registration over the children, all sharing the parent's base. -/
def regForest (base : U) : UForest U → Except String (List (U × Nat))
  | .nil => .ok []
  | .cons t r =>
    match regTree base t, regForest base r with
    | .ok a, .ok b => .ok (a ++ b)
    | .error e, _ => .error e
    | _, .error e => .error e
end

/-- `resolveURIs`: the root is registered under the base URI first. -/
def resolveURIs (base : U) (root : UTree U) : Except String (List (U × Nat)) :=
  match root, regTree res isAbs hasFrag base root with
  | .node sid _ _, .ok rs => .ok ((base, sid) :: rs)
  | _, .error e => .error e

/-- The original base URI always refers to the root, even if the root has an `$id`. -/
theorem resolveURIs_root (base : U) (sid : Nat) (id : Option U) (cs : UForest U)
    (m : List (U × Nat)) (h : resolveURIs res isAbs hasFrag base (.node sid id cs) = .ok m) :
    (base, sid) ∈ m := by
  simp only [resolveURIs] at h
  split at h
  · next sid' _ _ rs heq _ =>
    simp only [UTree.node.injEq] at heq
    cases h; simp [heq.1]
  · cases h

/-- A root with a valid `$id` is also registered under its canonical URI. -/
theorem resolveURIs_root_id (base i : U) (sid : Nat) (h1 : hasFrag i = false)
    (h2 : isAbs (res base i) = true) :
    resolveURIs res isAbs hasFrag base (.node sid (some i) .nil) =
      .ok [(base, sid), (res base i, sid)] := by
  simp [resolveURIs, regTree, regForest, baseStep, h1, h2]

/-- A child without `$id` registers nothing of its own. -/
theorem regTree_no_id (base : U) (sid : Nat) :
    regTree res isAbs hasFrag base (.node sid none .nil) = .ok [] := by
  simp [regTree, regForest, baseStep]

/-- A bad `$id` anywhere below fails the whole resolution. -/
theorem regTree_child_error (base i : U) (sid cid : Nat) (h : hasFrag i = true) :
    (regTree res isAbs hasFrag base
      (.node sid none (.cons (.node cid (some i) .nil) .nil))).toOption = none := by
  simp [regTree, regForest, baseStep, h, Except.toOption]

end Uris

-- § Anchors

/-- An anchor map: anchor name ↦ (schema, is it a `$dynamicAnchor`). -/
abbrev AnchorMap := List (String × (Nat × Bool))

/-- Lookup in an anchor map. -/
def AnchorMap.find (m : AnchorMap) (a : String) : Option (Nat × Bool) :=
  match m.find? (fun e => e.1 = a) with
  | some e => some e.2
  | none => none

/-- `setAnchor` with its error discarded by the caller: a duplicate leaves the map unchanged. -/
def setAnchor (m : AnchorMap) (a : String) (sid : Nat) (dyn : Bool) : AnchorMap :=
  if a = "" then m
  else match m.find a with
    | some _ => m
    | none => (a, (sid, dyn)) :: m

/-- An empty anchor name records nothing. -/
theorem setAnchor_empty (m : AnchorMap) (sid : Nat) (d : Bool) : setAnchor m "" sid d = m := by
  simp [setAnchor]

/-- A new anchor refers to its schema, with its dynamic flag. -/
theorem setAnchor_find (m : AnchorMap) (a : String) (sid : Nat) (d : Bool) (ha : a ≠ "")
    (hn : m.find a = none) : (setAnchor m a sid d).find a = some (sid, d) := by
  simp only [setAnchor, ha, ite_false, hn]
  simp [AnchorMap.find]

/-- A duplicate anchor does not replace the first one (the duplicate error is ignored). -/
theorem setAnchor_duplicate (m : AnchorMap) (a : String) (sid : Nat) (d : Bool)
    (e : Nat × Bool) (h : m.find a = some e) : (setAnchor m a sid d).find a = some e := by
  unfold setAnchor
  split
  · exact h
  · rw [h]; exact h

/-- On one schema `$anchor` is set before `$dynamicAnchor`, so a clash keeps the static one. -/
theorem anchor_before_dynamic (a : String) (sid : Nat) (ha : a ≠ "") :
    (setAnchor (setAnchor [] a sid false) a sid true).find a = some (sid, false) := by
  apply setAnchor_duplicate
  exact setAnchor_find [] a sid false ha rfl

-- § Reference fragments

/-- How `resolveRef` reads a ref fragment. -/
inductive FragKind where
  | pointer
  | anchor
  deriving DecidableEq

/-- The fragment dispatch: empty or `/`-prefixed is a JSON Pointer, else an anchor name. -/
def classify (frag : List Char) : FragKind :=
  match frag with
  | [] => .pointer
  | c :: _ => if c = '/' then .pointer else .anchor

/-- An empty fragment is the empty JSON Pointer (the whole referenced schema). -/
theorem classify_empty : classify [] = .pointer := rfl

/-- A fragment starting with `/` is a JSON Pointer. -/
theorem classify_slash (cs : List Char) : classify ('/' :: cs) = .pointer := by simp [classify]

/-- Any other fragment names an anchor. -/
theorem classify_anchor (c : Char) (cs : List Char) (h : c ≠ '/') : classify (c :: cs) = .anchor := by
  simp [classify, h]

/-- Anchor lookup in the referenced schema: the target and the dynamic fragment. -/
def lookupAnchor (m : AnchorMap) (frag : String) : Except String (Nat × String) :=
  match m.find frag with
  | none => .error "no anchor"
  | some (sid, dyn) => .ok (sid, if dyn then frag else "")

/-- An anchor that is not defined is an error. -/
theorem lookupAnchor_missing (m : AnchorMap) (f : String) (h : m.find f = none) :
    (lookupAnchor m f).toOption = none := by
  simp [lookupAnchor, h, Except.toOption]

/-- A static anchor resolves with no dynamic fragment. -/
theorem lookupAnchor_static (m : AnchorMap) (f : String) (sid : Nat)
    (h : m.find f = some (sid, false)) : lookupAnchor m f = .ok (sid, "") := by
  simp [lookupAnchor, h]

/-- A dynamic anchor resolves with the fragment as dynamic fragment. -/
theorem lookupAnchor_dynamic (m : AnchorMap) (f : String) (sid : Nat)
    (h : m.find f = some (sid, true)) : lookupAnchor m f = .ok (sid, f) := by
  simp [lookupAnchor, h]

-- § resolveRefs

/-- How a `$dynamicRef` is recorded. -/
structure DynRes where
  resolvedDynamicRef : Option Nat
  dynamicRefAnchor : String

/-- `resolveRefs` for `$dynamicRef`: dynamic if the fragment names a dynamic anchor. -/
def dynResult (refSchema : Nat) (frag : String) : DynRes :=
  if frag ≠ "" then ⟨none, frag⟩ else ⟨some refSchema, ""⟩

/-- Exactly one of the two dynamic-ref fields is set (the invariant `validate` asserts). -/
theorem dynResult_exclusive (r : Nat) (f : String) :
    ((dynResult r f).resolvedDynamicRef = none) ≠ ((dynResult r f).dynamicRefAnchor = "") := by
  unfold dynResult
  by_cases h : f ≠ ""
  · simp [h]
  · simp at h; simp [h]

/-- With a dynamic fragment, the reference is resolved at validation time. -/
theorem dynResult_dynamic (r : Nat) (f : String) (h : f ≠ "") :
    dynResult r f = ⟨none, f⟩ := by simp [dynResult, h]

/-- Without a dynamic fragment, a `$dynamicRef` behaves like a lexical `$ref`. -/
theorem dynResult_lexical (r : Nat) : dynResult r "" = ⟨some r, ""⟩ := by simp [dynResult]

/-- `$ref` is always lexical: its target is the looked-up schema whatever the anchor kind. -/
def refResult (looked : Nat × String) : Nat := looked.1

/-- A `$ref` to a dynamic anchor still resolves to that anchor's schema. -/
theorem refResult_dynamic_anchor (m : AnchorMap) (f : String) (sid : Nat)
    (h : m.find f = some (sid, true)) :
    (lookupAnchor m f).map refResult = .ok sid := by
  simp [lookupAnchor_dynamic m f sid h, refResult, Except.map]

-- § The load cache

section Cache
variable {U : Type} [DecidableEq U]

/-- `resolver.loaded`: URI ↦ resolved schema. -/
abbrev Cache (U : Type) := List (U × Nat)

/-- Cache lookup. -/
def Cache.get (c : Cache U) (u : U) : Option Nat :=
  match c.find? (fun e => e.1 = u) with
  | some e => some e.2
  | none => none

/-- The remote branch of `resolveRef`: the cached schema, or a fresh load.
    The flag records whether the loader was called. -/
def fetch (c : Cache U) (loader : U → Except String Nat) (u : U) : Except String (Nat × Bool) :=
  match c.get u with
  | some s => .ok (s, false)
  | none =>
    match loader u with
    | .ok s => .ok (s, true)
    | .error e => .error ("loading: " ++ e)

/-- `resolver.resolve` caches the schema under its load URI and its canonical URI. -/
def register (c : Cache U) (loadUri canonUri : U) (s : Nat) : Cache U :=
  (loadUri, s) :: (canonUri, s) :: c

/-- A cached URI is never loaded again. -/
theorem fetch_cached (c : Cache U) (l : U → Except String Nat) (u : U) (s : Nat)
    (h : c.get u = some s) : fetch c l u = .ok (s, false) := by
  simp [fetch, h]

/-- An uncached URI is loaded with the loader. -/
theorem fetch_load (c : Cache U) (l : U → Except String Nat) (u : U) (s : Nat)
    (h : c.get u = none) (hl : l u = .ok s) : fetch c l u = .ok (s, true) := by
  simp [fetch, h, hl]

/-- A loader error is reported. -/
theorem fetch_error (c : Cache U) (l : U → Except String Nat) (u : U) (e : String)
    (h : c.get u = none) (hl : l u = .error e) : (fetch c l u).toOption = none := by
  simp [fetch, h, hl, Except.toOption]

/-- After registration, the load URI hits the cache. -/
theorem register_load (c : Cache U) (a b : U) (s : Nat) : (register c a b s).get a = some s := by
  simp [register, Cache.get]

/-- After registration, the canonical URI hits the cache too. -/
theorem register_canon (c : Cache U) (a b : U) (s : Nat) : (register c a b s).get b = some s := by
  by_cases h : a = b
  · subst h; simp [register, Cache.get]
  · simp [register, Cache.get, h]

/-- Because registration precedes ref resolution, a reference cycle back to the schema
    is served from the cache without calling the loader. -/
theorem cycle_no_reload (c : Cache U) (l : U → Except String Nat) (a b : U) (s : Nat) :
    fetch (register c a b s) l b = .ok (s, false) :=
  fetch_cached _ _ _ _ (register_canon c a b s)

end Cache

end EinsteinOS.Resolve
