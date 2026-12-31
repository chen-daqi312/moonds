/-!
# MODULE: json_schema_vendor_update
SOURCES: internal/gen_test.go
The `go generate` hook that re-vendors `jsonschema` and `util` from
golang.org/x/tools@master into `internal/`: guarded by `-update`, checks the
working directory, deletes the old copies, downloads the module, copies the two
directories and rewrites their import paths.

## Source semantics
* Without `-update` the test is skipped and nothing changes.
* It must run with working directory basename "internal", else it aborts.
* It removes `jsonschema` and `util` first; a later failure (download, copy,
  rewrite) aborts with those directories already gone.
* `copyDir(src, dest)` reproduces every file under `src` at `dest/<rel>` with the
  same bytes, and nothing from outside `src`.
* Import rewriting only touches `.go` files inside the two directories, replaces
  every occurrence of each old import path with its new one, and writes a file
  only if its content changed. The order of the two replacements is irrelevant.

## Form template identifiers
file tree → `FS := List (Path × Content)` (Path = list of components,
Content = list of tokens) · os.RemoveAll → `removeDir` · copyDir → `copyDir` ·
bytes.ReplaceAll → `replaceTok` · oldToNew → `oldToNew` / `rewrite` ·
filepath.Walk rewrite loop → `rewriteDir` (with write count) ·
TestUpdateJSONSchema → `run` returning `Result` · log.Fatalf → `Result.fatal` ·
t.Skip → `Result.skipped` · strings.HasSuffix(".go") → `isGo`.
-/

namespace JsonSchemaVendorUpdate

abbrev Path := List String
abbrev Content := List String
abbrev FS := List (Path × Content)

def isGo (p : Path) : Bool :=
  match p.getLast? with
  | some n => n.toList.reverse.take 3 == ['o', 'g', '.']
  | none => false

def under (d : String) (p : Path) : Bool := p.head? == some d

def removeDir (d : String) (fs : FS) : FS := fs.filter (fun f => !under d f.1)

def copyDir (src : Path) (dest : String) (cache : FS) : FS :=
  cache.filterMap fun f => if src.isPrefixOf f.1 then some (dest :: f.1.drop src.length, f.2) else none

def replaceTok (old new : String) (c : Content) : Content :=
  c.map fun t => if t = old then new else t

def oldToNew : List (String × String) :=
  [("golang.org/x/tools/internal/mcp/jsonschema", "github.com/google/adk-go/internal/jsonschema"),
   ("golang.org/x/tools/internal/mcp/internal/util", "github.com/google/adk-go/internal/util")]

def rewrite (c : Content) : Content :=
  oldToNew.foldl (fun acc p => replaceTok p.1 p.2 acc) c

/-- Rewrite the `.go` files under `d`; returns the new tree and the number of writes. -/
def rewriteDir (d : String) : FS → FS × Nat
  | [] => ([], 0)
  | f :: fs =>
    let r := rewriteDir d fs
    if under d f.1 && isGo f.1 && rewrite f.2 != f.2 then ((f.1, rewrite f.2) :: r.1, r.2 + 1)
    else (f :: r.1, r.2)

inductive Result where
  | skipped
  | fatal (msg : String) (left : FS)
  | done (fs : FS)

def run (update : Bool) (cwdBase : String) (download : Except String FS) (fs : FS) : Result :=
  if !update then .skipped
  else if cwdBase ≠ "internal" then .fatal "This program must be run from the 'internal' directory." fs
  else
    let fs1 := removeDir "util" (removeDir "jsonschema" fs)
    match download with
    | .error e => .fatal e fs1
    | .ok cache =>
      let fs2 := fs1 ++ copyDir ["internal", "mcp", "jsonschema"] "jsonschema" cache
                     ++ copyDir ["internal", "mcp", "internal", "util"] "util" cache
      .done (rewriteDir "util" (rewriteDir "jsonschema" fs2).1).1

-- § guards

/-- Without the `-update` flag the test is skipped. -/
theorem skip_without_update (cwd : String) (dl : Except String FS) (fs : FS) :
    run false cwd dl fs = .skipped := rfl

/-- Outside a directory named "internal" the update aborts before touching files. -/
theorem wrong_cwd_aborts (cwd : String) (dl : Except String FS) (fs : FS) (h : cwd ≠ "internal") :
    run true cwd dl fs = .fatal "This program must be run from the 'internal' directory." fs := by
  simp [run, h]

-- § removal

/-- After `os.RemoveAll(dir)` nothing remains under `dir`. -/
theorem remove_clears (d : String) (fs : FS) : ∀ f ∈ removeDir d fs, under d f.1 = false := by
  intro f hf; simpa using (List.mem_filter.mp hf).2

/-- `os.RemoveAll(dir)` keeps everything outside `dir`. -/
theorem remove_keeps (d : String) (fs : FS) (f : Path × Content) (hf : f ∈ fs)
    (h : under d f.1 = false) : f ∈ removeDir d fs := by
  simp [removeDir, hf, h]

/-- A failed download aborts after the old `jsonschema` and `util` were already deleted. -/
theorem download_failure_leaves_removed (fs : FS) (e : String) :
    run true "internal" (.error e) fs =
      .fatal e (removeDir "util" (removeDir "jsonschema" fs)) := by
  simp [run]

-- § copying

/-- `copyDir` places each file under `src` at `dest/<rel>` with identical content. -/
theorem copy_present (src : Path) (dest : String) (cache : FS) (rel : Path) (c : Content)
    (h : (src ++ rel, c) ∈ cache) : (dest :: rel, c) ∈ copyDir src dest cache := by
  simp only [copyDir, List.mem_filterMap]
  exact ⟨(src ++ rel, c), h, by simp [List.isPrefixOf_iff_prefix]⟩

/-- `copyDir` only copies files from under `src`, and only into `dest`. -/
theorem copy_only_src (src : Path) (dest : String) (cache : FS) (g : Path × Content)
    (h : g ∈ copyDir src dest cache) :
    ∃ rel, g.1 = dest :: rel ∧ (src ++ rel, g.2) ∈ cache := by
  simp only [copyDir, List.mem_filterMap] at h
  obtain ⟨f, hf, hs⟩ := h
  split at hs
  · rename_i hp
    cases hs
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp hp
    refine ⟨t, ?_, ?_⟩
    · simp [← ht]
    · obtain ⟨p, q⟩ := f
      simp only at ht ⊢
      rw [ht]; exact hf
  · cases hs

-- § import rewriting

/-- `bytes.ReplaceAll` leaves no occurrence of the old import path. -/
theorem replace_removes (old new : String) (c : Content) (h : old ≠ new) :
    old ∉ replaceTok old new c := by
  simp only [replaceTok, List.mem_map, not_exists, not_and]
  intro t _; split <;> simp_all [eq_comm]

/-- Replacing is idempotent. -/
theorem replace_idem (old new : String) (c : Content) :
    replaceTok old new (replaceTok old new c) = replaceTok old new c := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    simp only [replaceTok, List.map_cons] at ih ⊢
    rw [ih]; congr 1; by_cases h : t = old <;> by_cases h2 : new = old <;> simp_all

/-- Tokens that are not the old import path are kept. -/
theorem replace_keeps (old new t : String) (c : Content) (ht : t ∈ c) (h : t ≠ old) :
    t ∈ replaceTok old new c := by
  simp only [replaceTok, List.mem_map]; exact ⟨t, ht, by simp [h]⟩

/-- The two rewrites commute, so Go's random map iteration order does not matter. -/
theorem replace_commute (a b c d : String) (x : Content) (hac : a ≠ c) (hbc : b ≠ c) (hda : d ≠ a) :
    replaceTok a b (replaceTok c d x) = replaceTok c d (replaceTok a b x) := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    simp only [replaceTok, List.map_cons] at ih ⊢
    rw [ih]; congr 1
    by_cases h1 : t = a <;> by_cases h2 : t = c <;> simp_all

/-- The import table maps x/tools' mcp/jsonschema and mcp/internal/util to adk-go/internal. -/
theorem import_table :
    oldToNew.lookup "golang.org/x/tools/internal/mcp/jsonschema" =
      some "github.com/google/adk-go/internal/jsonschema" ∧
    oldToNew.lookup "golang.org/x/tools/internal/mcp/internal/util" =
      some "github.com/google/adk-go/internal/util" := by decide

/-- The rewrite never changes the number of files. -/
theorem rewrite_preserves_count (d : String) (fs : FS) : (rewriteDir d fs).1.length = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [rewriteDir]; split <;> simp [ih]

/-- A file is written only if its content changes: the write count never exceeds the file count. -/
theorem writes_le (d : String) (fs : FS) : (rewriteDir d fs).2 ≤ fs.length := by
  induction fs with
  | nil => simp [rewriteDir]
  | cons f fs ih => simp only [rewriteDir]; split <;> simp <;> omega

/-- Files whose content is unchanged by the rewrite cause no write. -/
theorem no_write_if_unchanged (d : String) (fs : FS) (h : ∀ f ∈ fs, rewrite f.2 = f.2) :
    rewriteDir d fs = (fs, 0) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := h f (by simp)
    have := ih (fun g hg => h g (by simp [hg]))
    simp [rewriteDir, hf, this]

/-- Non-`.go` files and files outside the walked directory are left as they are. -/
theorem rewrite_scope (d : String) (fs : FS) (f : Path × Content) (hf : f ∈ fs)
    (h : under d f.1 = false ∨ isGo f.1 = false) : f ∈ (rewriteDir d fs).1 := by
  induction fs with
  | nil => cases hf
  | cons g fs ih =>
    simp only [rewriteDir]
    rcases List.mem_cons.mp hf with rfl | hf'
    · rcases h with h | h <;> simp [h]
    · split <;> simp [ih hf']

end JsonSchemaVendorUpdate