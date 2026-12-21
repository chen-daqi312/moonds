/-!
# MODULE: resolution_test_cases
SOURCES: internal/jsonschema/resolve_test.go
The resolution tests: non-tree schemas and nil subschemas are rejected
(`TestSchemaStructure`), bad regexps fail resolution (`TestCheckLocal`), paths are
assigned in sorted preorder (`TestPaths`), `$id`s and anchors resolve to the expected
URIs and bases for two base URIs (`TestResolveURIs`), and reference cycles resolve
(`TestRefCycle`).

## Source semantics
* A DAG (`Items` and `Contains` sharing a schema) and a self-cycle give
  "do not form a tree"; a nil slice item or map value gives "is nil".
* `pattern: "]["` and `patternProperties: {"*": …}` fail to resolve with a regexp error.
* Paths: the root is "root", others are JSON pointers; fields are visited in JSON-name
  order, map keys sorted, keys escaped (`~1` → `~01`).
* With root `$id` "http://b.com", `/foo.json` and `/bar.json` resolve against it,
  `?items` against `http://b.com/bar.json`; the base URI (whatever it is) also maps to the
  root; anchors `a`, `da` (dynamic) and `b` live in the `/bar.json` base and `c` in the
  `?items` base; no other schema has anchors.
* Ref cycle root→a→b→a resolves, each loaded schema's ref pointing at the next.

## Form template identifiers
* `checkStructure` → `checkTree`, regexp compile → `reValid`, `checkLocal` → `localErrors`
* schema tree with JSON names → `Sch`/`FL`/`SL`/`ML`, `path` assignment → `paths`
* `url.ResolveReference` → `resolveRef`, `resolveURIs` → `resolveURIs`
* loader + cache + `resolvedRef` → `resolveCycle`
-/

namespace EinsteinOS.ResolutionTests

abbrev Str := List Char

/-- Does `pat` occur in `s`? (`strings.Contains`) -/
def contains (s pat : Str) : Bool :=
  (List.range (s.length + 1)).any fun i => (s.drop i).take pat.length == pat

-- § TestSchemaStructure

/-- Walk children with a per-child checker. -/
def checkAll (chk : List Nat → Option Nat → Except Str (List Nat)) :
    List Nat → List (Option Nat) → Except Str (List Nat)
  | vis, [] => .ok vis
  | vis, c :: cs => match chk vis c with
    | .ok v => checkAll chk v cs
    | .error e => .error e

/-- `checkStructure` on a graph of node ids. -/
def checkTree (g : Nat → List (Option Nat)) : Nat → List Nat → Option Nat → Except Str (List Nat)
  | 0, _, _ => .error "too deep".toList
  | _ + 1, _, none => .error "jsonschema: schema at p is nil".toList
  | f + 1, vis, some n =>
    if n ∈ vis then .error "jsonschema: schemas at root do not form a tree".toList
    else checkAll (checkTree g f) (n :: vis) (g n)

/-- The error text, or empty on success. -/
def errText : Except Str (List Nat) → Str
  | .error e => e
  | .ok _ => []

/-- dag: Items and Contains are the same schema → "do not form a tree". -/
theorem structure_dag :
    contains (errText (checkTree (fun n => if n = 0 then [some 1, some 1] else []) 10 [] (some 0)))
      "do not form a tree".toList = true := by decide

/-- tree.Items = tree → "do not form a tree". -/
theorem structure_cycle :
    contains (errText (checkTree (fun _ => [some 0]) 10 [] (some 0))) "do not form a tree".toList = true := by
  decide

/-- sliceNil: PrefixItems [nil] → "is nil". -/
theorem structure_slice_nil :
    contains (errText (checkTree (fun n => if n = 0 then [none] else []) 10 [] (some 0))) "is nil".toList = true := by
  decide

/-- sliceMap: Properties {"a": nil} → "is nil". -/
theorem structure_map_nil :
    contains (errText (checkTree (fun n => if n = 0 then [none] else []) 10 [] (some 0))) "is nil".toList = true ∧
    contains (errText (checkTree (fun n => if n = 0 then [none] else []) 10 [] (some 0))) "tree".toList = false := by
  decide

-- § TestCheckLocal

/-- A tiny regexp checker: brackets must close, and a repetition needs an argument. -/
def reValid (r : Str) : Bool :=
  let rec go : Str → Bool → Bool
    | [], inClass => !inClass
    | '[' :: rest, false => go rest true
    | ']' :: rest, true => go rest false
    | _ :: rest, b => go rest b
  !(r.head? == some '*') && go r false

/-- `checkLocal`'s regexp errors. -/
def localErrors (pattern : Str) (patternProps : List Str) : List Str :=
  (if pattern ≠ [] ∧ !reValid pattern then ["pattern: error parsing regexp".toList] else []) ++
  (patternProps.filter (fun p => !reValid p)).map fun _ => "patternProperties: error parsing regexp".toList

/-- pattern "][" fails with a regexp error. -/
theorem checkLocal_bad_pattern :
    (localErrors "][".toList []).any (contains · "regexp".toList) = true := by decide

/-- patternProperties {"*": {}} fails with a regexp error. -/
theorem checkLocal_bad_patternProperties :
    (localErrors [] ["*".toList]).any (contains · "regexp".toList) = true := by decide

/-- A valid pattern is accepted. -/
theorem checkLocal_good_pattern : localErrors "[a-z]+".toList [] = [] := by decide

-- § TestPaths

mutual
/-- A schema with named schema-valued fields (in JSON-name order). -/
inductive Sch where
  | node (fs : FL)
/-- Fields. -/
inductive FL where
  | nil
  | single (name : Str) (c : Sch) (r : FL)
  | slice (name : Str) (cs : SL) (r : FL)
  | map (name : Str) (kvs : ML) (r : FL)
/-- Slice items. -/
inductive SL where
  | nil
  | cons (c : Sch) (r : SL)
/-- Map entries. -/
inductive ML where
  | nil
  | cons (k : Str) (c : Sch) (r : ML)
end

/-- `escapeJSONPointerSegment`. -/
def escape : Str → Str
  | [] => []
  | c :: r => if c = '~' then '~' :: '0' :: escape r else if c = '/' then '~' :: '1' :: escape r else c :: escape r

/-- Decimal digits (`%d`). -/
def digits (n : Nat) : Str :=
  let rec go : Nat → Nat → Str → Str
    | 0, _, acc => acc
    | f + 1, m, acc => if m < 10 then Char.ofNat (48 + m) :: acc else go f (m / 10) (Char.ofNat (48 + m % 10) :: acc)
  go (n + 1) n []

/-- Lexicographic key order. -/
def keyLe : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a = b then keyLe r s else a.toNat < b.toNat

/-- Insert by key. -/
def ins {β} (e : Str × β) : List (Str × β) → List (Str × β)
  | [] => [e]
  | x :: xs => if keyLe e.1 x.1 then e :: x :: xs else x :: ins e xs

/-- Sort by key. -/
def sortKeys {β} : List (Str × β) → List (Str × β)
  | [] => []
  | e :: es => ins e (sortKeys es)

mutual
/-- Paths in preorder; `p` is the JSON pointer bytes (empty for the root). -/
def paths : Sch → Str → List Str
  | .node fs, p => (if p = [] then "root".toList else p) :: pathsF fs p
/-- Over fields. -/
def pathsF : FL → Str → List Str
  | .nil, _ => []
  | .single n c r, p => paths c (p ++ '/' :: n) ++ pathsF r p
  | .slice n cs r, p => pathsS cs (p ++ '/' :: n) 0 ++ pathsF r p
  | .map n kvs r, p => (sortKeys (pathsM kvs (p ++ '/' :: n))).flatMap Prod.snd ++ pathsF r p
/-- Over slice items, by index. -/
def pathsS : SL → Str → Nat → List Str
  | .nil, _, _ => []
  | .cons c r, p, i => paths c (p ++ '/' :: digits i) ++ pathsS r p (i + 1)
/-- Over map entries, keyed by the raw key, path with the escaped key. -/
def pathsM : ML → Str → List (Str × List Str)
  | .nil, _ => []
  | .cons k c r, p => (k, paths c (p ++ '/' :: escape k)) :: pathsM r p
end

/-- The TestPaths root: contains{properties{"~1","p"}} and prefixItems[{}, {items:{}}]. -/
def pathsRoot : Sch :=
  .node (.single "contains".toList
      (.node (.map "properties".toList (.cons "~1".toList (.node .nil) (.cons ['p'] (.node .nil) .nil)) .nil))
    (.slice "prefixItems".toList (.cons (.node .nil) (.cons (.node (.single "items".toList (.node .nil) .nil)) .nil)) .nil))

/-- checkStructure assigns these paths, and `all` visits maps in sorted order. -/
theorem test_paths :
    paths pathsRoot [] = ["root".toList, "/contains".toList, "/contains/properties/p".toList,
      "/contains/properties/~01".toList, "/prefixItems/0".toList, "/prefixItems/1".toList,
      "/prefixItems/1/items".toList] := by decide

-- § TestResolveURIs

/-- Prefix test. -/
def startsWith : Str → Str → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: r, b :: s => a == b && startsWith r s

/-- Absolute (has a scheme). -/
def isAbs (u : Str) : Bool := startsWith u "http://".toList || startsWith u "https://".toList

/-- scheme://authority. -/
def authority (u : Str) : Str :=
  let pre := if startsWith u "https://".toList then 8 else 7
  u.take pre ++ (u.drop pre).takeWhile (· ≠ '/')

/-- Reference resolution for the reference forms used by the tests (RFC 3986 §5.2). -/
def resolveRef (base ref : Str) : Str :=
  if isAbs ref then ref
  else match ref with
    | [] => base
    | '/' :: _ => authority base ++ ref
    | '?' :: _ => base.takeWhile (· ≠ '?') ++ ref
    | _ => (base.reverse.dropWhile (· ≠ '/')).reverse ++ ref

/-- The URI reference with a fragment. -/
def hasFrag (u : Str) : Bool := u.contains '#'

mutual
/-- Schema for URI resolution: id, `$id`, anchor, dynamic anchor, children. -/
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
  deriving DecidableEq

/-- `setAnchor` (first wins). -/
def setAnchor (st : St) (base : Nat) (a : Str) (n : Nat) (dyn : Bool) : St :=
  if a = [] then st
  else if st.anchors.any (fun x => x.1 = base ∧ x.2.1 = a) then st
  else { st with anchors := st.anchors ++ [(base, a, n, dyn)] }

mutual
/-- `resolve` inside `resolveURIs`. -/
def resolveT : T → Nat → Str → St → Except Str St
  | .node n sid anc dyn kids, b, bU, st =>
    if sid ≠ [] then
      if hasFrag sid then .error "$id must not have a fragment".toList
      else
        let u := resolveRef bU sid
        if !isAbs u then .error "$id does not resolve to an absolute URI".toList
        else
          let st := { st with uris := st.uris ++ [(u, n)], bases := st.bases ++ [(n, n)] }
          resolveTL kids n u (setAnchor (setAnchor st n anc n false) n dyn n true)
    else
      let st := { st with bases := st.bases ++ [(n, b)] }
      resolveTL kids b bU (setAnchor (setAnchor st b anc n false) b dyn n true)
/-- Over children. -/
def resolveTL : TL → Nat → Str → St → Except Str St
  | .nil, _, _, st => .ok st
  | .cons t r, b, bU, st => match resolveT t b bU st with
    | .ok st' => resolveTL r b bU st'
    | .error e => .error e
end

/-- `resolveURIs`. -/
def resolveURIs (root : T) (baseURI : Str) : Except Str St :=
  match root with
  | .node n _ _ _ _ => resolveT root n baseURI { uris := [(baseURI, n)] }

/-- Node ids: 0 root, 1 Items, 2 Contains, 3 Contains.Items, 4 Contains.Items.Items. -/
def uriRoot : T :=
  .node 0 "http://b.com".toList [] []
    (.cons (.node 1 "/foo.json".toList [] [] .nil)
    (.cons (.node 2 "/bar.json".toList ['a'] ['d', 'a']
      (.cons (.node 3 [] ['b'] []
        (.cons (.node 4 "?items".toList ['c'] [] .nil) .nil)) .nil)) .nil))

/-- Expected anchors: a, da (dynamic), b in base 2; c in base 4. -/
def wantAnchors : List (Nat × Str × Nat × Bool) :=
  [(2, ['a'], 2, false), (2, ['d', 'a'], 2, true), (2, ['b'], 3, false), (4, ['c'], 4, false)]

/-- Expected bases: 0,1,2,4 are their own bases; 3 inherits base 2. -/
def wantBases : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (3, 2), (4, 4)]

/-- baseURI "": the empty base and the root $id both map to the root. -/
theorem resolveURIs_empty_base :
    (resolveURIs uriRoot []).toOption = some
      { uris := [([], 0), ("http://b.com".toList, 0), ("http://b.com/foo.json".toList, 1),
                 ("http://b.com/bar.json".toList, 2), ("http://b.com/bar.json?items".toList, 4)],
        anchors := wantAnchors, bases := wantBases } := by decide

/-- baseURI "http://a.com": it maps to the root too, and the absolute $id is unaffected by it. -/
theorem resolveURIs_a_base :
    (resolveURIs uriRoot "http://a.com".toList).toOption = some
      { uris := [("http://a.com".toList, 0), ("http://b.com".toList, 0), ("http://b.com/foo.json".toList, 1),
                 ("http://b.com/bar.json".toList, 2), ("http://b.com/bar.json?items".toList, 4)],
        anchors := wantAnchors, bases := wantBases } := by decide

/-- Only schemas 2 and 4 hold anchors. -/
theorem anchors_only_in_bases : wantAnchors.map Prod.fst = [2, 2, 2, 4] := rfl

-- § TestRefCycle

/-- Resolve the refs of `name` and everything it reaches; the cache is filled before
    following refs. Returns (cache, loaded, resolvedRef pairs). -/
def resolveCycle (refOf : Str → Option Str) : Nat → Str → List Str × List Str × List (Str × Str) →
    Except Str (List Str × List Str × List (Str × Str))
  | 0, _, _ => .error "depth".toList
  | f + 1, name, (cache, loaded, out) =>
    let cache := cache ++ [name]
    match refOf name with
    | none => .error "not found".toList
    | some r =>
      if r ∈ cache then .ok (cache, loaded, out ++ [(name, r)])
      else match refOf r with
        | none => .error ("loading ".toList ++ r ++ ": not found".toList)
        | some _ => match resolveCycle refOf f r (cache, loaded ++ [r], out) with
          | .ok (c, l, o) => .ok (c, l, o ++ [(name, r)])
          | .error e => .error e

/-- The cycle schemas: root → a → b → a. -/
def cycleRefs (n : Str) : Option Str :=
  if n = "root".toList then some ['a'] else if n = ['a'] then some ['b'] else if n = ['b'] then some ['a'] else none

/-- Ref cycles are OK: root resolves to a, a to b, b to a; each of a and b is loaded once. -/
theorem ref_cycle :
    (resolveCycle cycleRefs 10 "root".toList ([], [], [])).toOption =
      some (["root".toList, ['a'], ['b']], [['a'], ['b']],
           [(['b'], ['a']), (['a'], ['b']), ("root".toList, ['a'])]) := by decide

end EinsteinOS.ResolutionTests
