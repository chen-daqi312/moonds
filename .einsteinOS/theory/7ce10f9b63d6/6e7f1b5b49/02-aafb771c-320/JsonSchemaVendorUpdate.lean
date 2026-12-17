/-!
# MODULE: jsonschema_vendor_update
SOURCES: internal/gen_test.go
Models the opt-in maintenance test `TestUpdateJSONSchema`, which re-vendors the
`jsonschema` and `util` packages from `golang.org/x/tools@master`, rewrites their
import paths, and the recursive helper `copyDir`. Side effects (cwd, rm -rf, go mod
download, file walk, file writes) are abstract inputs of an environment record, so the
theorems state exactly the control flow and the pure data transformations.

## Source semantics
* The test is skipped unless the `-update` flag (default `false`) is set.
* Every failure is fatal (`log.Fatalf`): the procedure stops at the first failing task,
  in the order: get cwd → check base name is `internal` → remove `jsonschema`, `util`
  → `go mod download -json golang.org/x/tools@master` → parse `Dir` → copy the two
  source directories → rewrite import paths in both packages.
* Import rewriting only touches regular files whose name ends in `.go`; an old import
  is replaced (everywhere) only when the ORIGINAL content contains it; the file is
  written back only when the new content differs from the original.
* `copyDir` walks `src`, maps each entry to `dest/rel(src, entry)`, creates
  directories with mode 0755 and copies file bytes unchanged with mode 0644; the
  first walk error aborts the copy.
* Go map iteration order (`sourceDirs`, `oldToNew`) is unspecified; success of the
  copy phase does not depend on that order.

## Form template identifiers
* `TestUpdateJSONSchema` → `run`
* `update` flag → `Env.update`, `updateFlagDefault`
* `os.Getwd` / `filepath.Base` → `Env.cwd` / `Env.base`
* `os.RemoveAll` → `Env.removeAll`, loop → `removeEach`
* `go mod download` / `json.Unmarshal` → `Env.download` / `Env.parseDir`
* `sourceDirs` → `sourceDirs`, copy loop → `copyEach`
* `oldToNew` → `oldToNew`; `bytes.ReplaceAll` → `replaceTok`; per-file body → `rewriteFile`
* walk over a package dir → `Env.rewriteDir`, loop → `rewriteEach`
* `copyDir` → `copyWalk` / `copyAction`; `filepath.Join` → `joinPath`
* `log.Fatalf` → `Outcome.fatal`; `t.Skip` → `Outcome.skipped`
-/

namespace JsonSchemaVendorUpdate

-- § directive_and_flag

/-- The `go:generate` directive: arguments of the command it runs. -/
def goGenerateCommand : List String :=
  ["go", "test", "github.com/google/adk-go/internal", "-update"]

/-- `//go:generate go test github.com/google/adk-go/internal -update`:
the generator runs `go test` on the `internal` package with the `-update` flag. -/
theorem go_generate_runs_test_with_update :
    goGenerateCommand.take 2 = ["go", "test"] ∧
    goGenerateCommand.getLast? = some "-update" := by decide

/-- Flag name. -/
def updateFlagName : String := "update"
/-- Flag default value. -/
def updateFlagDefault : Bool := false
/-- Flag usage text. -/
def updateFlagUsage : String :=
  "Update the JSON schema and util directories from golang.org/x/tools@master"

/-- `flag.Bool("update", false, ...)`: the flag is named `update` and defaults to `false`. -/
theorem update_flag_default_false :
    updateFlagName = "update" ∧ updateFlagDefault = false := ⟨rfl, rfl⟩

/-- The flag usage says the update source is `golang.org/x/tools@master`. -/
theorem update_flag_usage_text :
    updateFlagUsage =
      "Update the JSON schema and util directories from golang.org/x/tools@master" := rfl

-- § environment_and_outcome

/-- Abstract effects observed by the test. -/
structure Env where
  update     : Bool
  cwd        : Except String String
  base       : String → String
  removeAll  : String → Except String Unit
  download   : Except String String
  parseDir   : String → Except String String
  copyDir    : String → String → Except String Unit   -- src → dest
  rewriteDir : String → Except String Unit

/-- Result of the test function. -/
inductive Outcome where
  | skipped
  | fatal (msg : String)
  | completed
  deriving DecidableEq, Repr

/-- Run an effect over a list, aborting with a wrapped message at the first error. -/
def runAll {α : Type} (f : α → Except String Unit) (wrap : α → String → String) :
    List α → Except String Unit
  | [] => .ok ()
  | a :: as =>
    match f a with
    | .error m => .error (wrap a m)
    | .ok _ => runAll f wrap as

/-- `runAll` succeeds exactly when every element's effect succeeds (order-independent). -/
theorem runAll_ok_iff {α : Type} (f : α → Except String Unit) (wrap : α → String → String)
    (l : List α) : runAll f wrap l = .ok () ↔ ∀ a ∈ l, f a = .ok () := by
  induction l with
  | nil => simp [runAll]
  | cons a as ih =>
    simp only [runAll, List.mem_cons, forall_eq_or_imp]
    cases h : f a with
    | error m => simp
    | ok u => cases u; simp [ih]

/-- `runAll` aborts at the first failing element, without consulting the rest. -/
theorem runAll_stops_at_first_error {α : Type} (f : α → Except String Unit)
    (wrap : α → String → String) (a : α) (as : List α) (m : String)
    (h : f a = .error m) : runAll f wrap (a :: as) = .error (wrap a m) := by
  simp [runAll, h]

-- § task2_remove

/-- `packagesToUpdate`. -/
def packagesToUpdate : List String := ["jsonschema", "util"]

/-- Task 2 deletes exactly the `jsonschema` and `util` directories, each once. -/
theorem packages_to_update_exact :
    packagesToUpdate = ["jsonschema", "util"] ∧ packagesToUpdate.Nodup := by decide

/-- Removal loop with the Go error message. -/
def removeEach (e : Env) : Except String Unit :=
  runAll e.removeAll (fun d m => "Failed to remove directory " ++ d ++ ": " ++ m)
    packagesToUpdate

-- § task4_copy_sources

/-- `sourceDirs` as (dest, src) pairs. -/
def sourceDirs (dir : String) : List (String × String) :=
  [("jsonschema", dir ++ "/internal/mcp/jsonschema"),
   ("util", dir ++ "/internal/mcp/internal/util")]

/-- `jsonschema` is copied from `<Dir>/internal/mcp/jsonschema` and `util` from
`<Dir>/internal/mcp/internal/util`. -/
theorem source_dirs_mapping (dir : String) :
    (sourceDirs dir).lookup "jsonschema" = some (dir ++ "/internal/mcp/jsonschema") ∧
    (sourceDirs dir).lookup "util" = some (dir ++ "/internal/mcp/internal/util") := by
  simp [sourceDirs, List.lookup]

/-- The copy destinations are exactly the removed packages. -/
theorem source_dirs_dest_eq_packages (dir : String) :
    (sourceDirs dir).map Prod.fst = packagesToUpdate := rfl

/-- Copy loop with the Go error message. -/
def copyEach (e : Env) (dir : String) : Except String Unit :=
  runAll (fun p => e.copyDir p.2 p.1)
    (fun p m => "Failed to copy directory from " ++ p.2 ++ " to " ++ p.1 ++ ": " ++ m)
    (sourceDirs dir)

/-- Copy phase success does not depend on (unspecified) map iteration order. -/
theorem copy_each_ok_iff (e : Env) (dir : String) :
    copyEach e dir = .ok () ↔
      e.copyDir (dir ++ "/internal/mcp/jsonschema") "jsonschema" = .ok () ∧
      e.copyDir (dir ++ "/internal/mcp/internal/util") "util" = .ok () := by
  unfold copyEach
  rw [runAll_ok_iff]
  simp [sourceDirs]

-- § task5_rewrite_imports

/-- Old vendored import path of `jsonschema`. -/
def oldJsonschema : String := "golang.org/x/tools/internal/mcp/jsonschema"
/-- Old vendored import path of `util`. -/
def oldUtil : String := "golang.org/x/tools/internal/mcp/internal/util"
/-- New import path of `jsonschema`. -/
def newJsonschema : String := "github.com/google/adk-go/internal/jsonschema"
/-- New import path of `util`. -/
def newUtil : String := "github.com/google/adk-go/internal/util"

/-- `oldToNew`. -/
def oldToNew : List (String × String) :=
  [(oldJsonschema, newJsonschema), (oldUtil, newUtil)]

/-- The import map sends the x/tools paths to the adk-go `internal` paths. -/
theorem old_to_new_mapping :
    oldToNew.lookup "golang.org/x/tools/internal/mcp/jsonschema" =
      some "github.com/google/adk-go/internal/jsonschema" ∧
    oldToNew.lookup "golang.org/x/tools/internal/mcp/internal/util" =
      some "github.com/google/adk-go/internal/util" := by decide

/-- No import path is both an old and a new path (rewrite cannot cascade). -/
theorem old_new_disjoint :
    oldJsonschema ≠ newJsonschema ∧ oldJsonschema ≠ newUtil ∧
    oldUtil ≠ newJsonschema ∧ oldUtil ≠ newUtil ∧ oldJsonschema ≠ oldUtil := by decide

/-- File content in token form: import paths are atomic tokens. -/
abbrev Content := List String

/-- `bytes.ReplaceAll(content, old, new)` on token content. -/
def replaceTok (o n : String) (c : Content) : Content :=
  c.map (fun t => if t = o then n else t)

/-- Replacement preserves the number of tokens. -/
theorem replaceTok_length (o n : String) (c : Content) :
    (replaceTok o n c).length = c.length := by simp [replaceTok]

/-- Every token after replacement is the new path or an untouched original token. -/
theorem mem_replaceTok {o n x : String} {c : Content} (h : x ∈ replaceTok o n c) :
    x = n ∨ (x ∈ c ∧ x ≠ o) := by
  unfold replaceTok at h
  rw [List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  by_cases hto : t = o
  · left; simp [hto]
  · right; simp [hto, ht]

/-- `ReplaceAll` replaces *all* occurrences: none of `old` remains (when old ≠ new). -/
theorem not_mem_replaceTok_self {o n : String} (c : Content) (h : o ≠ n) :
    o ∉ replaceTok o n c := by
  intro hm
  rcases mem_replaceTok hm with h1 | ⟨_, h2⟩
  · exact h h1
  · exact h2 rfl

/-- A token absent from the input and different from `new` stays absent. -/
theorem not_mem_replaceTok_of {o n x : String} {c : Content} (hx : x ∉ c) (hn : x ≠ n) :
    x ∉ replaceTok o n c := by
  intro hm
  rcases mem_replaceTok hm with h1 | ⟨h2, _⟩
  · exact hn h1
  · exact hx h2

/-- The per-file rewrite: `strings.Contains` is tested on the ORIGINAL `content`,
replacement is applied to the copy `newContent`. -/
def rewriteContent (m : List (String × String)) (c : Content) : Content :=
  m.foldl (fun acc p => if p.1 ∈ c then replaceTok p.1 p.2 acc else acc) c

/-- "Create a copy of the content to modify": with no old import present, the copy
equals the original. -/
theorem rewrite_noop_of_absent (c : Content)
    (h1 : oldJsonschema ∉ c) (h2 : oldUtil ∉ c) : rewriteContent oldToNew c = c := by
  simp [rewriteContent, oldToNew, h1, h2]

/-- After rewriting, neither old x/tools import path remains in the file. -/
theorem rewrite_removes_old_imports (c : Content) :
    oldJsonschema ∉ rewriteContent oldToNew c ∧ oldUtil ∉ rewriteContent oldToNew c := by
  have d := old_new_disjoint
  obtain ⟨dA, dAB', dBA', dB, dAB⟩ := d
  simp only [rewriteContent, oldToNew, List.foldl]
  -- first step
  have s1A : oldJsonschema ∉ (if oldJsonschema ∈ c then replaceTok oldJsonschema newJsonschema c else c) := by
    split
    · exact not_mem_replaceTok_self c dA
    · assumption
  have s1B : oldUtil ∈ c ∨ oldUtil ∉ (if oldJsonschema ∈ c then replaceTok oldJsonschema newJsonschema c else c) := by
    by_cases hB : oldUtil ∈ c
    · exact Or.inl hB
    · right
      split
      · exact not_mem_replaceTok_of hB dBA'
      · exact hB
  generalize hr : (if oldJsonschema ∈ c then replaceTok oldJsonschema newJsonschema c else c) = r at s1A s1B
  constructor
  · split
    · exact not_mem_replaceTok_of s1A dAB'
    · exact s1A
  · split
    · exact not_mem_replaceTok_self r dB
    · rename_i hB
      rcases s1B with h | h
      · exact absurd h hB
      · exact h

/-- Suffix test on characters (`strings.HasSuffix`). -/
def hasSuffix (suf s : String) : Bool := suf.toList.isSuffixOf s.toList

/-- A walked file entry. -/
structure FileEntry where
  name    : String
  isDir   : Bool
  content : Content

/-- Only regular files with the `.go` suffix are considered. -/
def eligible (f : FileEntry) : Bool := !f.isDir && hasSuffix ".go" f.name

/-- Per-file step: `some c'` means `os.WriteFile(path, c', 0644)` happens. -/
def rewriteFile (f : FileEntry) : Option Content :=
  if eligible f then
    let c' := rewriteContent oldToNew f.content
    if c' = f.content then none else some c'
  else none

/-- Directories are never rewritten. -/
theorem rewrite_skips_dirs (f : FileEntry) (h : f.isDir = true) : rewriteFile f = none := by
  simp [rewriteFile, eligible, h]

/-- Non-`.go` files are never rewritten (example: the JSON meta-schemas). -/
theorem rewrite_skips_json :
    eligible ⟨"validation.json", false, []⟩ = false ∧
    eligible ⟨"schema.go", false, []⟩ = true := by decide

/-- `if !bytes.Equal(content, newContent)`: a write happens only when content changed. -/
theorem rewrite_writes_only_if_changed (f : FileEntry) (c : Content)
    (h : rewriteFile f = some c) : eligible f = true ∧ c ≠ f.content ∧
      c = rewriteContent oldToNew f.content := by
  unfold rewriteFile at h
  split at h
  · rename_i he
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨he, hne, rfl⟩
  · cases h

/-- A file containing no old import is not written. -/
theorem rewrite_no_write_of_absent (f : FileEntry)
    (h1 : oldJsonschema ∉ f.content) (h2 : oldUtil ∉ f.content) : rewriteFile f = none := by
  simp [rewriteFile, rewrite_noop_of_absent _ h1 h2]

/-- Every written file is free of the old import paths. -/
theorem rewrite_written_clean (f : FileEntry) (c : Content) (h : rewriteFile f = some c) :
    oldJsonschema ∉ c ∧ oldUtil ∉ c := by
  obtain ⟨_, _, rfl⟩ := rewrite_writes_only_if_changed f c h
  exact rewrite_removes_old_imports _

/-- Rewrite loop over both packages with the Go error message. -/
def rewriteEach (e : Env) : Except String Unit :=
  runAll e.rewriteDir (fun _ m => "Failed to replace import paths: " ++ m) packagesToUpdate

-- § test_control_flow

/-- `TestUpdateJSONSchema`. -/
def run (e : Env) : Outcome :=
  if e.update = false then .skipped else
  match e.cwd with
  | .error m => .fatal ("Failed to get current working directory: " ++ m)
  | .ok cwd =>
    if e.base cwd ≠ "internal" then
      .fatal "This program must be run from the 'internal' directory."
    else
    match removeEach e with
    | .error m => .fatal m
    | .ok _ =>
    match e.download with
    | .error m => .fatal ("Failed to download golang.org/x/tools: " ++ m)
    | .ok out =>
    match e.parseDir out with
    | .error m => .fatal ("Failed to parse JSON output: " ++ m)
    | .ok dir =>
    match copyEach e dir with
    | .error m => .fatal m
    | .ok _ =>
    match rewriteEach e with
    | .error m => .fatal m
    | .ok _ => .completed

/-- "Skipping update; use -update flag to run this test". -/
theorem skipped_without_update (e : Env) (h : e.update = false) : run e = .skipped := by
  simp [run, h]

/-- With the default flag value the test is skipped. -/
theorem default_is_skipped (e : Env) (h : e.update = updateFlagDefault) :
    run e = .skipped := skipped_without_update e h

/-- Task 1: failure to get the cwd is fatal. -/
theorem fatal_on_getwd_error (e : Env) (m : String) (hu : e.update = true)
    (hc : e.cwd = .error m) :
    run e = .fatal ("Failed to get current working directory: " ++ m) := by
  simp [run, hu, hc]

/-- Task 1: running outside a directory named `internal` is fatal. -/
theorem fatal_outside_internal (e : Env) (cwd : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd ≠ "internal") :
    run e = .fatal "This program must be run from the 'internal' directory." := by
  simp [run, hu, hc, hb]

/-- Task 2: a failed removal is fatal, before anything is downloaded. -/
theorem fatal_on_remove_error (e : Env) (cwd m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .error m) :
    run e = .fatal m := by
  simp [run, hu, hc, hb, hr]

/-- Task 2: if removing `jsonschema` fails, `util` is not removed and the message names it. -/
theorem remove_jsonschema_error_message (e : Env) (m : String)
    (h : e.removeAll "jsonschema" = .error m) :
    removeEach e = .error ("Failed to remove directory jsonschema: " ++ m) := by
  simp [removeEach, packagesToUpdate, runAll, h]

/-- Task 3: a failed `go mod download` is fatal. -/
theorem fatal_on_download_error (e : Env) (cwd m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .error m) :
    run e = .fatal ("Failed to download golang.org/x/tools: " ++ m) := by
  simp [run, hu, hc, hb, hr, hd]

/-- Task 3: unparseable download JSON is fatal. -/
theorem fatal_on_parse_error (e : Env) (cwd out m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .error m) :
    run e = .fatal ("Failed to parse JSON output: " ++ m) := by
  simp [run, hu, hc, hb, hr, hd, hp]

/-- Task 4: a failed copy is fatal, before any import is rewritten. -/
theorem fatal_on_copy_error (e : Env) (cwd out dir m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .ok dir)
    (hcp : copyEach e dir = .error m) : run e = .fatal m := by
  simp [run, hu, hc, hb, hr, hd, hp, hcp]

/-- Task 5: a failed rewrite is fatal and is reported as "Failed to replace import paths". -/
theorem fatal_on_rewrite_error (e : Env) (cwd out dir m : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .ok dir)
    (hcp : copyEach e dir = .ok ()) (hw : e.rewriteDir "jsonschema" = .error m) :
    run e = .fatal ("Failed to replace import paths: " ++ m) := by
  simp [run, hu, hc, hb, hr, hd, hp, hcp, rewriteEach, packagesToUpdate, runAll, hw]

/-- "Successfully completed all tasks." when every task succeeds. -/
theorem completed_when_all_ok (e : Env) (cwd out dir : String) (hu : e.update = true)
    (hc : e.cwd = .ok cwd) (hb : e.base cwd = "internal") (hr : removeEach e = .ok ())
    (hd : e.download = .ok out) (hp : e.parseDir out = .ok dir)
    (hcp : copyEach e dir = .ok ()) (hw : rewriteEach e = .ok ()) :
    run e = .completed := by
  simp [run, hu, hc, hb, hr, hd, hp, hcp, hw]

/-- Completion implies the flag was set. -/
theorem completed_implies_update (e : Env) (h : run e = .completed) : e.update = true := by
  cases hu : e.update
  · rw [skipped_without_update e hu] at h; cases h
  · rfl

-- § copy_dir

/-- Directory mode `0755`. -/
def dirMode : Nat := 0o755
/-- File mode `0644`. -/
def fileMode : Nat := 0o644

/-- The modes used by `copyDir` and the rewrite step. -/
theorem modes_values : dirMode = 493 ∧ fileMode = 420 := by decide

/-- `filepath.Join(dest, rel)`; the walk root has `rel = "."`. -/
def joinPath (d r : String) : String := if r = "." then d else d ++ "/" ++ r

/-- One entry produced by `filepath.Walk(src)`. -/
structure WalkEntry where
  rel   : String      -- filepath.Rel(src, path)
  isDir : Bool
  data  : String

/-- Effect performed for one entry. -/
inductive Action where
  | mkdir (path : String) (mode : Nat)
  | write (path : String) (data : String) (mode : Nat)
  deriving DecidableEq, Repr

/-- Per-entry body of `copyDir`. -/
def copyAction (dest : String) (w : WalkEntry) : Action :=
  if w.isDir then .mkdir (joinPath dest w.rel) dirMode
  else .write (joinPath dest w.rel) w.data fileMode

/-- `copyDir`: walk entries (each may be a walk/Rel/read error) to actions; first error aborts. -/
def copyWalk (dest : String) : List (Except String WalkEntry) → Except String (List Action)
  | [] => .ok []
  | .error m :: _ => .error m
  | .ok w :: ws =>
    match copyWalk dest ws with
    | .error m => .error m
    | .ok as => .ok (copyAction dest w :: as)

/-- The walk root maps to `dest` itself. -/
theorem join_root (d : String) : joinPath d "." = d := by simp [joinPath]

/-- Directories are recreated with `os.MkdirAll(destPath, 0755)`. -/
theorem copy_dir_entry (dest : String) (w : WalkEntry) (h : w.isDir = true) :
    copyAction dest w = .mkdir (joinPath dest w.rel) 493 := by
  simp [copyAction, h, dirMode]

/-- Files are copied byte-for-byte with `os.WriteFile(destPath, data, 0644)`. -/
theorem copy_file_entry (dest : String) (w : WalkEntry) (h : w.isDir = false) :
    copyAction dest w = .write (joinPath dest w.rel) w.data 420 := by
  simp [copyAction, h, fileMode]

/-- A walk error returns immediately ("if err != nil { return err }"). -/
theorem copy_first_error (dest m : String) (rest : List (Except String WalkEntry)) :
    copyWalk dest (.error m :: rest) = .error m := rfl

/-- "copyDir recursively copies a directory": without errors, every entry is copied,
in walk order, one action per entry. -/
theorem copy_all_ok (dest : String) (ws : List WalkEntry) :
    copyWalk dest (ws.map .ok) = .ok (ws.map (copyAction dest)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [copyWalk, ih]

end JsonSchemaVendorUpdate
