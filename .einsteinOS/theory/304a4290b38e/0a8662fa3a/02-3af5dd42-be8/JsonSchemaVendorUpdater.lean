/-!
# MODULE: json_schema_vendor_updater
SOURCES: internal/gen_test.go
Models the `-update`-gated maintenance test that re-vendors the `jsonschema` and `util`
packages from `golang.org/x/tools@master`: directory guard, removal, module download,
recursive copy, and import-path rewriting, each stage aborting fatally on error.

## Source semantics
* `go:generate` runs `go test github.com/google/adk-go/internal -update`; the package is
  `internal`; the `update` flag defaults to false.
* Without `-update` the test is skipped and nothing else happens.
* The working directory must be readable and its base name must be `internal`; otherwise
  the run is fatal before anything is deleted.
* The packages updated are `jsonschema` and `util`, removed in that order; the first
  removal failure is fatal.
* `go mod download -json golang.org/x/tools@master` is run and its `Dir` parsed; a
  failure of either is fatal, and happens only after the removals succeeded.
* `jsonschema` is copied from `<Dir>/internal/mcp/jsonschema` and `util` from
  `<Dir>/internal/mcp/internal/util`; a copy failure is fatal.
* In each updated directory every non-directory `.go` file has each old import path
  (that occurs in the original content) replaced by its new path; the file is written
  back (mode 0644) only if its content changed; a walk error is fatal.
* The run succeeds only if every stage succeeded.
* `copyDir` walks `src`, maps each path to `dest` joined with its path relative to `src`,
  creates directories with mode 0755 and writes files with mode 0644; the walk stops at
  the first error and returns it.

## Form template identifiers
* `World`              ↔ the environment observed by the test (flag, cwd, fs, go tool)
* `run`                ↔ `TestUpdateJSONSchema`
* `Result` / `Stage`   ↔ skip / `log.Fatalf` site / success
* `rewriteImports`     ↔ the per-file body of the `filepath.Walk` in Task 5
* `copyDir`, `destPath`, `copyAction`, `walk` ↔ `copyDir` and `filepath.Walk`
* Paths are lists of components (`["a","b"]` ↔ `a/b`).
-/

namespace EinsteinOS.JsonSchemaVendorUpdater

-- § constants

def goGenerate : String := "go test github.com/google/adk-go/internal -update"
def packageName : String := "internal"
def flagName : String := "update"
def flagDefault : Bool := false
def requiredDir : String := "internal"
def packagesToUpdate : List String := ["jsonschema", "util"]
def downloadCmd : List String := ["go", "mod", "download", "-json", "golang.org/x/tools@master"]
def dirMode : Nat := 0o755
def fileMode : Nat := 0o644

/-- `go:generate` invokes this package's tests with `-update`. -/
theorem go_generate_runs_update :
    goGenerate = "go test github.com/google/adk-go/internal -update" := rfl

/-- The file belongs to package `internal`. -/
theorem package_is_internal : packageName = "internal" := rfl

/-- The flag is named `update` and defaults to false. -/
theorem flag_update_default_false : flagName = "update" ∧ flagDefault = false := ⟨rfl, rfl⟩

/-- Exactly two packages are updated: `jsonschema`, then `util`. -/
theorem packages_updated : packagesToUpdate = ["jsonschema", "util"] := rfl

/-- The module is fetched with `go mod download -json golang.org/x/tools@master`. -/
theorem download_command :
    downloadCmd = ["go", "mod", "download", "-json", "golang.org/x/tools@master"] := rfl

/-- Directories are created with mode 0755 (= 493). -/
theorem dir_mode_0755 : dirMode = 493 := rfl

/-- Files are written with mode 0644 (= 420). -/
theorem file_mode_0644 : fileMode = 420 := rfl

-- § sources and import mapping

/-- Copy sources inside the downloaded module directory, keyed by destination. -/
def sourceDirs (modDir : List String) : List (String × List String) :=
  [("jsonschema", modDir ++ ["internal", "mcp", "jsonschema"]),
   ("util", modDir ++ ["internal", "mcp", "internal", "util"])]

/-- `jsonschema` comes from `<Dir>/internal/mcp/jsonschema`. -/
theorem source_jsonschema (d : List String) :
    ("jsonschema", d ++ ["internal", "mcp", "jsonschema"]) ∈ sourceDirs d := by
  simp [sourceDirs]

/-- `util` comes from `<Dir>/internal/mcp/internal/util`. -/
theorem source_util (d : List String) :
    ("util", d ++ ["internal", "mcp", "internal", "util"]) ∈ sourceDirs d := by
  simp [sourceDirs]

/-- The copy destinations are exactly the packages that were removed. -/
theorem copy_dests_are_packages (d : List String) :
    (sourceDirs d).map Prod.fst = packagesToUpdate := rfl

/-- Import path rewrites: old x/tools path ↦ new adk-go path. -/
def oldToNew : List (String × String) :=
  [("golang.org/x/tools/internal/mcp/jsonschema",
    "github.com/google/adk-go/internal/jsonschema"),
   ("golang.org/x/tools/internal/mcp/internal/util",
    "github.com/google/adk-go/internal/util")]

/-- Every old import lives under `golang.org/x/tools/internal/mcp`. -/
theorem old_imports_from_x_tools :
    ∀ p ∈ oldToNew, ∃ s, p.1 = "golang.org/x/tools/internal/mcp" ++ s := by
  simp only [oldToNew, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl)
  · exact ⟨"/jsonschema", by simp⟩
  · exact ⟨"/internal/util", by simp⟩

/-- Every new import lives under `github.com/google/adk-go/internal/`. -/
theorem new_imports_in_adk_go :
    ∀ p ∈ oldToNew, ∃ s, p.2 = "github.com/google/adk-go/internal/" ++ s := by
  simp only [oldToNew, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl)
  · exact ⟨"jsonschema", by simp⟩
  · exact ⟨"util", by simp⟩

-- § auxiliary facts about oldToNew

/-- The two old import paths are distinct: neither is the other. -/
theorem import_paths_distinct :
    "golang.org/x/tools/internal/mcp/jsonschema" ≠
    "golang.org/x/tools/internal/mcp/internal/util" := by decide

/-- oldToNew has exactly two entries. -/
theorem oldToNew_length : oldToNew.length = 2 := rfl

-- § the test as a staged run

/-- Where a run stopped with `log.Fatalf`. -/
inductive Stage where
  | getwd
  | wrongDir
  | remove (dir : String)
  | download
  | copy (dir : String)
  | rewrite (dir : String)
  deriving DecidableEq

inductive Result where
  | skip
  | fatal (s : Stage)
  | success
  deriving DecidableEq

/-- Everything the test observes. `none` / membership in a fail list = that call errors. -/
structure World where
  update : Bool
  cwd : Option (List String)
  removeFails : List String
  modDir : Option (List String)
  copyFails : List String
  rewriteFails : List String

/-- First item of `xs` that fails, if any (Go iterates and aborts at the first error). -/
def firstFail (fails : List String) : List String → Option String
  | [] => none
  | x :: xs => if x ∈ fails then some x else firstFail fails xs

/-- `TestUpdateJSONSchema`. -/
def run (w : World) : Result :=
  if w.update = false then .skip else
  match w.cwd with
  | none => .fatal .getwd
  | some c =>
    if c.getLast? ≠ some requiredDir then .fatal .wrongDir else
    match firstFail w.removeFails packagesToUpdate with
    | some d => .fatal (.remove d)
    | none =>
      match w.modDir with
      | none => .fatal .download
      | some m =>
        match firstFail w.copyFails ((sourceDirs m).map Prod.fst) with
        | some d => .fatal (.copy d)
        | none =>
          match firstFail w.rewriteFails packagesToUpdate with
          | some d => .fatal (.rewrite d)
          | none => .success

/-- `firstFail` on a single-element list: exactly when that element is in `fails`. -/
theorem firstFail_singleton (fails : List String) (x : String) :
    firstFail fails [x] = if x ∈ fails then some x else none := by
  simp [firstFail]

/-- There are exactly two packages: `packagesToUpdate.length = 2`. -/
theorem packages_count : packagesToUpdate.length = 2 := rfl

/-- The two package names have no duplicates: `packagesToUpdate` is a nodup list. -/
theorem packagesToUpdate_nodup : packagesToUpdate.Nodup := by decide

theorem firstFail_none_iff (fails xs : List String) :
    firstFail fails xs = none ↔ ∀ x ∈ xs, x ∉ fails := by
  induction xs with
  | nil => simp [firstFail]
  | cons y ys ih =>
    by_cases hy : y ∈ fails <;> simp [firstFail, hy, ih]

theorem firstFail_mem (fails xs : List String) (d : String) (h : firstFail fails xs = some d) :
    d ∈ xs ∧ d ∈ fails := by
  induction xs with
  | nil => simp [firstFail] at h
  | cons y ys ih =>
    by_cases hy : y ∈ fails
    · simp [firstFail, hy] at h; subst h; exact ⟨List.mem_cons_self, hy⟩
    · simp [firstFail, hy] at h; have := ih h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- Without `-update` the test is skipped. -/
theorem skip_without_update (w : World) (h : w.update = false) : run w = .skip := by
  simp [run, h]

/-- With the default flag value the test is skipped. -/
theorem default_flag_skips (w : World) (h : w.update = flagDefault) : run w = .skip :=
  skip_without_update w h

/-- A skipped run means the flag was not given (nothing else happened). -/
theorem skip_only_without_update (w : World) (h : run w = .skip) : w.update = false := by
  cases hu : w.update with
  | false => rfl
  | true =>
    simp only [run, hu] at h
    repeat' split at h
    all_goals simp_all

/-- A skipped run is not a fatal at any stage ("nothing else happens"). -/
theorem skip_disjoint_fatal (w : World) (s : Stage) (h : run w = .skip) :
    run w ≠ .fatal s := by rw [h]; intro h'; exact Result.noConfusion h'

/-- A skipped run is not a success ("nothing else happens"). -/
theorem skip_disjoint_success (w : World) (h : run w = .skip) : run w ≠ .success := by
  rw [h]; intro h'; exact Result.noConfusion h'

/-- "Nothing else happens": when `update = false`, every other World field is irrelevant.
The skip outcome is independent of cwd, removeFails, modDir, copyFails, and rewriteFails. -/
theorem skip_independent_of_world
    (cwd : Option (List String)) (rf : List String)
    (md : Option (List String)) (cf rf2 : List String) :
    run { update := false, cwd, removeFails := rf,
          modDir := md, copyFails := cf, rewriteFails := rf2 } = .skip := by
  simp [run]

/-- `go generate` passes `-update`, making the flag true: the command ends with `-update`. -/
theorem go_generate_passes_update_flag :
    goGenerate = "go test github.com/google/adk-go/internal -" ++ flagName := rfl

/-- With `update = true` (the flag given on the command line) the run is never skipped. -/
theorem update_true_not_skip (w : World) (h : w.update = true) : run w ≠ .skip := fun hs =>
  absurd (skip_only_without_update w hs) (by simp [h])

/-- If the working directory cannot be read, the run is fatal. -/
theorem getwd_failure_fatal (w : World) (hu : w.update = true) (hc : w.cwd = none) :
    run w = .fatal .getwd := by
  simp [run, hu, hc]

/-- If the base name of the cwd is not `internal`, the run is fatal. -/
theorem wrong_dir_fatal (w : World) (c : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? ≠ some "internal") :
    run w = .fatal .wrongDir := by
  simp [run, hu, hc, requiredDir, hb]

/-- A `getwd` fatal precedes any removal: neither package's removal was attempted. -/
theorem getwd_fatal_no_removal (w : World) (hu : w.update = true)
    (hc : w.cwd = none) (d : String) : run w ≠ .fatal (.remove d) := by
  rw [getwd_failure_fatal w hu hc]; intro h; exact Stage.noConfusion (Result.fatal.inj h)

/-- A `wrongDir` fatal precedes any removal: nothing is deleted before the guard passes. -/
theorem wrongDir_fatal_no_removal (w : World) (c : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? ≠ some "internal") (d : String) :
    run w ≠ .fatal (.remove d) := by
  rw [wrong_dir_fatal w c hu hc hb]; intro h; exact Stage.noConfusion (Result.fatal.inj h)

/-- When the cwd IS readable (`cwd = some c`), the `getwd` fatal does not occur:
the `getwd` case in `run` only fires when `cwd = none`, which contradicts `hc`. -/
theorem correct_cwd_no_getwd_fatal (w : World) (c : List String)
    (hu : w.update = true) (hc : w.cwd = some c) : run w ≠ .fatal .getwd := by
  intro h
  simp only [run, hu, hc, Bool.true_eq_false, ite_false] at h
  repeat' (first | exact Stage.noConfusion (Result.fatal.inj h)
                 | exact Result.noConfusion h
                 | (split at h))

/-- When the base name IS `internal`, the `wrongDir` fatal does not occur. -/
theorem correct_dir_no_wrongDir_fatal (w : World) (c : List String)
    (hu : w.update = true) (hc : w.cwd = some c) (hb : c.getLast? = some "internal") :
    run w ≠ .fatal .wrongDir := by
  intro h
  simp only [run, hu, hc, requiredDir, hb, ne_eq, not_true, ite_false] at h
  repeat' (first | exact Stage.noConfusion (Result.fatal.inj h)
                 | exact Result.noConfusion h
                 | (split at h))

/-- Any stage after the directory guard can only be reached from inside `internal`:
nothing is removed, downloaded, copied or rewritten elsewhere. -/
theorem later_stages_require_internal (w : World) (s : Stage) (h : run w = .fatal s)
    (hs : s ≠ .getwd ∧ s ≠ .wrongDir) :
    w.update = true ∧ ∃ c, w.cwd = some c ∧ c.getLast? = some "internal" := by
  cases hu : w.update with
  | false => simp [run, hu] at h
  | true =>
    refine ⟨rfl, ?_⟩
    cases hc : w.cwd with
    | none => simp [run, hu, hc] at h; exact absurd h.symm hs.1
    | some c =>
      refine ⟨c, rfl, ?_⟩
      by_cases hb : c.getLast? = some "internal"
      · exact hb
      · simp [run, hu, hc, requiredDir, hb] at h; exact absurd h.symm hs.2

/-- Removal goes in order: if `jsonschema` cannot be removed, that is the reported fatal. -/
theorem remove_jsonschema_first (w : World) (c : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : "jsonschema" ∈ w.removeFails) : run w = .fatal (.remove "jsonschema") := by
  simp [run, hu, hc, hb, requiredDir, packagesToUpdate, firstFail, hr]

/-- A removal fatal names one of the updated packages whose removal failed. -/
theorem remove_fatal_names_package (w : World) (d : String)
    (h : run w = .fatal (.remove d)) : d ∈ packagesToUpdate ∧ d ∈ w.removeFails := by
  simp only [run] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i d' hd; cases h; exact firstFail_mem _ _ _ hd
  · split at h; · cases h
    split at h; · cases h
    split at h <;> cases h

/-- The module is downloaded only after both removals succeeded. -/
theorem download_after_removals (w : World) (h : run w = .fatal .download) :
    ∀ d ∈ packagesToUpdate, d ∉ w.removeFails := by
  simp only [run] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · rename_i hn; exact (firstFail_none_iff _ _).1 hn

/-- A failing download (or unparsable `-json` output) is fatal. -/
theorem download_failure_fatal (w : World) (c : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) (hm : w.modDir = none) :
    run w = .fatal .download := by
  have hn : firstFail w.removeFails packagesToUpdate = none := (firstFail_none_iff _ _).2 hr
  simp [run, hu, hc, hb, requiredDir, hn, hm]

/-- A successfully-parsed `Dir` (`modDir = some m`) means the download stage passes:
the run does not stop at `fatal .download` when the parsed directory is available. -/
theorem modDir_some_passes_download (w : World) (m : List String)
    (hu : w.update = true) (hm : w.modDir = some m)
    (hc : ∃ c, w.cwd = some c ∧ c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) :
    run w ≠ .fatal .download := by
  obtain ⟨c, hc', hb⟩ := hc
  have h1 := (firstFail_none_iff _ _).2 hr
  simp only [run, hu, hc', hb, requiredDir, h1, hm]
  intro heq
  repeat' split at heq
  all_goals (first | exact Result.noConfusion heq | exact Stage.noConfusion (Result.fatal.inj heq))

/-- A copy fatal implies the download produced a module directory. -/
theorem copy_after_download (w : World) (d : String) (h : run w = .fatal (.copy d)) :
    ∃ m, w.modDir = some m := by
  cases hm : w.modDir with
  | some m => exact ⟨m, rfl⟩
  | none =>
    simp only [run, hm] at h
    repeat' split at h
    all_goals simp_all

/-- A rewrite fatal names an updated package (walk error while replacing imports). -/
theorem rewrite_fatal_names_package (w : World) (d : String)
    (h : run w = .fatal (.rewrite d)) : d ∈ packagesToUpdate ∧ d ∈ w.rewriteFails := by
  simp only [run] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hd; cases h; exact firstFail_mem _ _ _ hd
  · cases h

/-- `util` is removed second: if `jsonschema` was removed but `util` cannot be, that is
the reported fatal. -/
theorem remove_util_second (w : World) (c : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hj : "jsonschema" ∉ w.removeFails) (hr : "util" ∈ w.removeFails) :
    run w = .fatal (.remove "util") := by
  simp [run, hu, hc, hb, requiredDir, packagesToUpdate, firstFail, hj, hr]

/-- A copy failure is fatal: once the download succeeded, the first destination whose
copy fails is reported. -/
theorem copy_failure_fatal (w : World) (c m : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) (hm : w.modDir = some m)
    (d : String) (hd : firstFail w.copyFails packagesToUpdate = some d) :
    run w = .fatal (.copy d) := by
  have h1 := (firstFail_none_iff _ _).2 hr
  have h2 : firstFail w.copyFails ((sourceDirs m).map Prod.fst) = some d := by
    rw [copy_dests_are_packages]; exact hd
  simp [run, hu, hc, hb, requiredDir, h1, hm, h2]

/-- A walk error while replacing imports is fatal: once all copies succeeded, the first
directory whose rewrite fails is reported. -/
theorem rewrite_failure_fatal (w : World) (c m : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) (hm : w.modDir = some m)
    (hcp : ∀ d ∈ packagesToUpdate, d ∉ w.copyFails)
    (d : String) (hd : firstFail w.rewriteFails packagesToUpdate = some d) :
    run w = .fatal (.rewrite d) := by
  have h1 := (firstFail_none_iff _ _).2 hr
  have h2 : firstFail w.copyFails ((sourceDirs m).map Prod.fst) = none :=
    (firstFail_none_iff _ _).2 (by rw [copy_dests_are_packages]; exact hcp)
  simp [run, hu, hc, hb, requiredDir, h1, hm, h2, hd]

/-- Rewritten files are written back with mode 0644. -/
theorem rewrite_write_mode : fileMode = 0o644 := rfl

/-- When every stage succeeds the run reports success. -/
theorem all_ok_success (w : World) (c m : List String) (hu : w.update = true)
    (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) (hm : w.modDir = some m)
    (hcp : ∀ d ∈ packagesToUpdate, d ∉ w.copyFails)
    (hrw : ∀ d ∈ packagesToUpdate, d ∉ w.rewriteFails) : run w = .success := by
  have h1 := (firstFail_none_iff _ _).2 hr
  have h2 : firstFail w.copyFails ((sourceDirs m).map Prod.fst) = none :=
    (firstFail_none_iff _ _).2 (by rw [copy_dests_are_packages]; exact hcp)
  have h3 := (firstFail_none_iff _ _).2 hrw
  simp [run, hu, hc, hb, requiredDir, h1, hm, h2, h3]

/-- Success implies every stage succeeded. -/
theorem success_implies_all_ok (w : World) (h : run w = .success) :
    w.update = true ∧ (∃ c, w.cwd = some c ∧ c.getLast? = some "internal") ∧
    (∀ d ∈ packagesToUpdate, d ∉ w.removeFails) ∧ (∃ m, w.modDir = some m) ∧
    (∀ d ∈ packagesToUpdate, d ∉ w.copyFails) ∧
    (∀ d ∈ packagesToUpdate, d ∉ w.rewriteFails) := by
  simp only [run] at h
  split at h; · cases h
  rename_i hu
  split at h; · cases h
  rename_i c hc
  split at h; · cases h
  rename_i hb
  split at h; · cases h
  rename_i hr
  split at h; · cases h
  rename_i m hm
  split at h; · cases h
  rename_i hcp
  split at h; · cases h
  rename_i hrw
  refine ⟨by simpa using hu, ⟨c, hc, by simpa [requiredDir] using hb⟩,
    (firstFail_none_iff _ _).1 hr, ⟨m, hm⟩, ?_, (firstFail_none_iff _ _).1 hrw⟩
  have := (firstFail_none_iff _ _).1 hcp
  rwa [copy_dests_are_packages] at this

/-- `util` is rewritten after `jsonschema`: if `jsonschema` succeeds but `util` fails,
the reported fatal is for `util`. -/
theorem rewrite_util_fatal_after_jsonschema_ok (w : World) (c m : List String)
    (hu : w.update = true) (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) (hm : w.modDir = some m)
    (hcp : ∀ d ∈ packagesToUpdate, d ∉ w.copyFails)
    (hj : "jsonschema" ∉ w.rewriteFails) (hu2 : "util" ∈ w.rewriteFails) :
    run w = .fatal (.rewrite "util") :=
  rewrite_failure_fatal w c m hu hc hb hr hm hcp "util"
    (by simp [packagesToUpdate, firstFail, hj, hu2])

-- § per-package success corollaries

/-- In a successful run, `jsonschema` was removed without error. -/
theorem success_jsonschema_removed (w : World) (h : run w = .success) :
    "jsonschema" ∉ w.removeFails :=
  (success_implies_all_ok w h).2.2.1 "jsonschema" (by simp [packagesToUpdate])

/-- In a successful run, `util` was removed without error. -/
theorem success_util_removed (w : World) (h : run w = .success) :
    "util" ∉ w.removeFails :=
  (success_implies_all_ok w h).2.2.1 "util" (by simp [packagesToUpdate])

/-- In a successful run, `jsonschema` was copied without error. -/
theorem success_jsonschema_copied (w : World) (h : run w = .success) :
    "jsonschema" ∉ w.copyFails :=
  (success_implies_all_ok w h).2.2.2.2.1 "jsonschema" (by simp [packagesToUpdate])

/-- In a successful run, `util` was copied without error. -/
theorem success_util_copied (w : World) (h : run w = .success) :
    "util" ∉ w.copyFails :=
  (success_implies_all_ok w h).2.2.2.2.1 "util" (by simp [packagesToUpdate])

/-- In a successful run, `jsonschema`'s import paths were rewritten without error. -/
theorem success_jsonschema_rewritten (w : World) (h : run w = .success) :
    "jsonschema" ∉ w.rewriteFails :=
  (success_implies_all_ok w h).2.2.2.2.2 "jsonschema" (by simp [packagesToUpdate])

/-- In a successful run, `util`'s import paths were rewritten without error. -/
theorem success_util_rewritten (w : World) (h : run w = .success) :
    "util" ∉ w.rewriteFails :=
  (success_implies_all_ok w h).2.2.2.2.2 "util" (by simp [packagesToUpdate])

-- § result exhaustiveness

/-- Every run produces exactly one of three outcomes: skip, a specific fatal, or success.
No other result is possible. -/
theorem run_result_exhaustive (w : World) :
    run w = .skip ∨ (∃ s, run w = .fatal s) ∨ run w = .success := by
  cases h : run w with
  | skip => exact .inl rfl
  | fatal s => exact .inr (.inl ⟨s, rfl⟩)
  | success => exact .inr (.inr rfl)

/-- `skip`, `fatal`, and `success` are mutually exclusive outcomes. -/
theorem skip_ne_success : (.skip : Result) ≠ .success := Result.noConfusion

/-- A `fatal` at one stage is never confused with a `fatal` at a different stage. -/
theorem fatal_stage_unique (s1 s2 : Stage) (h : (.fatal s1 : Result) = .fatal s2) :
    s1 = s2 := Result.fatal.inj h

-- § import rewriting (Task 5)

/-- Only non-directory files whose name ends in `.go` are rewritten
(file names as character lists; `strings.HasSuffix(name, ".go")`). -/
def selected (isDir : Bool) (name : List Char) : Bool :=
  !isDir && ['.', 'g', 'o'].isSuffixOf name

/-- `selected` is true iff not a directory AND name ends in `.go`. -/
theorem selected_iff (isDir : Bool) (name : List Char) :
    selected isDir name = true ↔ !isDir = true ∧ ['.', 'g', 'o'].isSuffixOf name = true := by
  simp [selected, Bool.and_eq_true]

/-- The two package names are distinct: `"jsonschema" ≠ "util"`. -/
theorem packages_distinct : ("jsonschema" : String) ≠ "util" := by decide

/-- Directories are never rewritten. -/
theorem dirs_not_selected (name : List Char) : selected true name = false := rfl

/-- Every file named `<stem>.go` is selected. -/
theorem go_file_selected (stem : List Char) :
    selected false (stem ++ ['.', 'g', 'o']) = true := by
  simp only [selected, Bool.not_false, Bool.true_and]
  rw [List.isSuffixOf_iff_suffix]; exact List.suffix_append _ _

/-- A non-`.go` file (e.g. `x.json` test data) is left untouched. -/
theorem json_file_not_selected :
    selected false ['x', '.', 'j', 's', 'o', 'n'] = false := by decide

/-- New content: for each mapping whose old path occurs in the ORIGINAL content,
replace all occurrences in the running copy. `contains`/`replaceAll` are the string
primitives (`strings.Contains`, `bytes.ReplaceAll`). -/
def rewriteImports (contains : String → String → Bool)
    (replaceAll : String → String → String → String) (content : String) : String :=
  oldToNew.foldl
    (fun acc p => if contains content p.1 then replaceAll acc p.1 p.2 else acc) content

/-- `os.WriteFile` mode for the import-rewrite step (Task 5): 0644. -/
def rewriteWriteFileMode : Nat := 0o644

/-- Task 5's write-back uses the same mode as copyDir's file writes. -/
theorem rewrite_write_back_mode_eq_file_mode :
    rewriteWriteFileMode = fileMode := rfl

/-- Task 5's write-back mode is 0644 (= 420). -/
theorem rewrite_write_back_mode_0644 : rewriteWriteFileMode = 420 := rfl

/-- `rewriteImports` starts from a copy of `content` as its initial accumulator; with an
identity `replaceAll` the result equals the original content regardless of `contains`. -/
theorem rewriteImports_starts_as_copy (contains : String → String → Bool) (content : String) :
    rewriteImports contains (fun s _ _ => s) content = content := by
  simp [rewriteImports, oldToNew]

/-- A file is written back iff its content changed. -/
def writesBack (content newContent : String) : Bool := content != newContent

/-- If no old import occurs, the content is unchanged. -/
theorem no_old_import_unchanged (contains : String → String → Bool)
    (replaceAll : String → String → String → String) (content : String)
    (h : ∀ p ∈ oldToNew, contains content p.1 = false) :
    rewriteImports contains replaceAll content = content := by
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp [rewriteImports, oldToNew] at h1 h2 ⊢
  simp [h1, h2]

/-- Unchanged files are not written. -/
theorem unchanged_not_written (content : String) : writesBack content content = false := by
  simp [writesBack]

/-- Hence a file without any old import is never rewritten on disk. -/
theorem no_old_import_no_write (contains : String → String → Bool)
    (replaceAll : String → String → String → String) (content : String)
    (h : ∀ p ∈ oldToNew, contains content p.1 = false) :
    writesBack content (rewriteImports contains replaceAll content) = false := by
  rw [no_old_import_unchanged contains replaceAll content h]; exact unchanged_not_written _

/-- Changed files are written. -/
theorem changed_written (a b : String) (h : a ≠ b) : writesBack a b = true := by
  simp [writesBack, h]

/-- The `jsonschema` mapping is applied when its old path occurs (and only that one when
the `util` path does not). -/
theorem rewrite_jsonschema_only (contains : String → String → Bool)
    (replaceAll : String → String → String → String) (content : String)
    (h1 : contains content "golang.org/x/tools/internal/mcp/jsonschema" = true)
    (h2 : contains content "golang.org/x/tools/internal/mcp/internal/util" = false) :
    rewriteImports contains replaceAll content =
      replaceAll content "golang.org/x/tools/internal/mcp/jsonschema"
        "github.com/google/adk-go/internal/jsonschema" := by
  simp [rewriteImports, oldToNew, h1, h2]

/-- The `util` mapping is applied when its old path occurs (and only that one when
the `jsonschema` path does not) — the symmetric case to `rewrite_jsonschema_only`. -/
theorem rewrite_util_only (contains : String → String → Bool)
    (replaceAll : String → String → String → String) (content : String)
    (h1 : contains content "golang.org/x/tools/internal/mcp/jsonschema" = false)
    (h2 : contains content "golang.org/x/tools/internal/mcp/internal/util" = true) :
    rewriteImports contains replaceAll content =
      replaceAll content "golang.org/x/tools/internal/mcp/internal/util"
        "github.com/google/adk-go/internal/util" := by
  simp [rewriteImports, oldToNew, h1, h2]

/-- Containment is tested on the original content, replacement on the running copy:
with both paths present, both replacements are chained. -/
theorem rewrite_both (contains : String → String → Bool)
    (replaceAll : String → String → String → String) (content : String)
    (h1 : contains content "golang.org/x/tools/internal/mcp/jsonschema" = true)
    (h2 : contains content "golang.org/x/tools/internal/mcp/internal/util" = true) :
    rewriteImports contains replaceAll content =
      replaceAll (replaceAll content "golang.org/x/tools/internal/mcp/jsonschema"
        "github.com/google/adk-go/internal/jsonschema")
        "golang.org/x/tools/internal/mcp/internal/util"
        "github.com/google/adk-go/internal/util" := by
  simp [rewriteImports, oldToNew, h1, h2]

/-- "that occurs in the original content": the containment guard uses the ORIGINAL file
content, not the running accumulator.  Even if the first replacement injects the second
old path into the accumulator, the second replacement is still not triggered, because the
guard `contains content p.1` was false on the original. -/
theorem rewrite_checks_original_not_accumulator
    (contains : String → String → Bool)
    (replaceAll : String → String → String → String)
    (content : String)
    (h1 : contains content "golang.org/x/tools/internal/mcp/jsonschema" = true)
    (h2 : contains content "golang.org/x/tools/internal/mcp/internal/util" = false)
    -- The first replacement may introduce the util path in the accumulator:
    (_h_inj : contains
        (replaceAll content
          "golang.org/x/tools/internal/mcp/jsonschema"
          "github.com/google/adk-go/internal/jsonschema")
        "golang.org/x/tools/internal/mcp/internal/util" = true) :
    -- The util replacement is NOT applied, because the check was on `content`:
    rewriteImports contains replaceAll content =
      replaceAll content
        "golang.org/x/tools/internal/mcp/jsonschema"
        "github.com/google/adk-go/internal/jsonschema" := by
  simp [rewriteImports, oldToNew, h1, h2]

/-- The import-rewrite walk processes `jsonschema` before `util`; if the `jsonschema`
walk fails, the `util` walk is never started. -/
theorem rewrite_jsonschema_before_util_walk (w : World) (c m : List String)
    (hu : w.update = true) (hc : w.cwd = some c) (hb : c.getLast? = some "internal")
    (hr : ∀ d ∈ packagesToUpdate, d ∉ w.removeFails) (hm : w.modDir = some m)
    (hcp : ∀ d ∈ packagesToUpdate, d ∉ w.copyFails)
    (hj : "jsonschema" ∈ w.rewriteFails) :
    run w = .fatal (.rewrite "jsonschema") :=
  rewrite_failure_fatal w c m hu hc hb hr hm hcp "jsonschema"
    (by simp [packagesToUpdate, firstFail, hj])

-- § copyDir

/-- `filepath.Walk` with a callback: stops at, and returns, the first error. -/
def walk {α ε : Type} (f : α → Except ε Unit) : List α → Except ε Unit
  | [] => .ok ()
  | x :: xs =>
    match f x with
    | .error e => .error e
    | .ok () => walk f xs

/-- Walking an empty list of entries always succeeds immediately (base case of walk). -/
theorem walk_empty {α ε : Type} (f : α → Except ε Unit) : walk f [] = Except.ok () := rfl

/-- If every visit succeeds, the walk succeeds. -/
theorem walk_all_ok {α ε : Type} (f : α → Except ε Unit) (xs : List α)
    (h : ∀ x ∈ xs, f x = .ok ()) : walk f xs = .ok () := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [walk, h y List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The first failing visit's error is returned and later entries are not visited. -/
theorem walk_first_error {α ε : Type} (f : α → Except ε Unit) (xs ys : List α) (x : α)
    (e : ε) (hok : ∀ y ∈ xs, f y = .ok ()) (hx : f x = .error e) :
    walk f (xs ++ x :: ys) = .error e := by
  induction xs with
  | nil => simp [walk, hx]
  | cons z zs ih =>
    simp only [List.cons_append, walk, hok z List.mem_cons_self]
    exact ih (fun y hy => hok y (List.mem_cons_of_mem _ hy))

/-- Walk callback: if the walker itself reports an error (e.g. a directory is unreadable),
the callback's first line `if err != nil { return err }` returns it immediately. -/
theorem walk_error_passthrough {α ε : Type} (e : ε) (xs : List α) :
    walk (fun _ => Except.error e) xs =
    if xs.isEmpty then Except.ok () else Except.error e := by
  cases xs with
  | nil => rfl
  | cons _ _ => simp [walk]

/-- `filepath.Rel(src, path)` for a path under `src`. -/
def relPath (src path : List String) : Option (List String) :=
  if src.isPrefixOf path then some (path.drop src.length) else none

/-- `filepath.Join(dest, rel)`. -/
def destPath (dest src path : List String) : Option (List String) :=
  (relPath src path).map (dest ++ ·)

/-- Each path under `src` is copied to the same relative location under `dest`. -/
theorem dest_preserves_relative (dest src r : List String) :
    destPath dest src (src ++ r) = some (dest ++ r) := by
  have : src.isPrefixOf (src ++ r) = true := by
    rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append _ _
  simp [destPath, relPath, this]

/-- The walk root `src` itself maps to `dest`. -/
theorem root_maps_to_dest (dest src : List String) :
    destPath dest src src = some dest := by
  simpa using dest_preserves_relative dest src []

/-- A file-system action of `copyDir`. -/
inductive Action where
  | mkdirAll (path : List String) (mode : Nat)
  | writeFile (path : List String) (mode : Nat)
  deriving DecidableEq

/-- Directories become `MkdirAll(dest, 0755)`, files `WriteFile(dest, data, 0644)`. -/
def copyAction (isDir : Bool) (destP : List String) : Action :=
  if isDir then .mkdirAll destP dirMode else .writeFile destP fileMode

/-- `copyAction` as a single if-then-else: `info.IsDir()` selects between directory and file. -/
theorem copyDir_dir_vs_file (isDir : Bool) (destP : List String) :
    copyAction isDir destP =
      if isDir then .mkdirAll destP dirMode else .writeFile destP fileMode := by
  cases isDir <;> rfl

/-- Directories are created with mode 0755. -/
theorem copy_dir_action (p : List String) : copyAction true p = .mkdirAll p 0o755 := rfl

/-- Files are written with mode 0644. -/
theorem copy_file_action (p : List String) : copyAction false p = .writeFile p 0o644 := rfl

/-- `copyDir`: map every walked entry under `src` to its action under `dest`. -/
def copyDir (_src dest : List String) (entries : List (List String × Bool)) :
    List Action :=
  entries.map (fun e => copyAction e.2 (dest ++ e.1))
  -- entries are given by their path relative to `src`

/-- `copyDir` on an empty entry list produces no actions (nothing to copy). -/
theorem copyDir_no_actions_for_empty (_src dest : List String) :
    copyDir _src dest [] = [] := rfl

/-- `copyDir` performs exactly one action per walked entry. -/
theorem copyDir_one_action_each (src dest : List String) (es : List (List String × Bool)) :
    (copyDir src dest es).length = es.length := by
  simp [copyDir]

/-- Every action of `copyDir` targets a path inside `dest`. -/
theorem copyDir_stays_in_dest (src dest : List String) (es : List (List String × Bool))
    (a : Action) (h : a ∈ copyDir src dest es) :
    ∃ r m, a = .mkdirAll (dest ++ r) m ∨ a = .writeFile (dest ++ r) m := by
  simp only [copyDir, List.mem_map] at h
  obtain ⟨⟨r, d⟩, _, rfl⟩ := h
  cases d
  · exact ⟨r, fileMode, .inr rfl⟩
  · exact ⟨r, dirMode, .inl rfl⟩

end EinsteinOS.JsonSchemaVendorUpdater
