/-!
# MODULE: vendored_schema_update
SOURCES: internal/gen_test.go
Formal model of the opt-in maintenance test `TestUpdateJSONSchema`, which re-vendors the
`jsonschema` and `util` packages from `golang.org/x/tools@master`, rewrites their import paths,
and the helper `copyDir` that mirrors a directory tree.

## Source semantics
* The test is skipped unless the `-update` flag is set; nothing else happens when skipped.
* Failing to read the working directory, or a working directory whose base name is not
  `internal`, is fatal and happens before any directory is removed.
* The directories `jsonschema` then `util` are removed (in that order); a removal error is fatal.
* `go mod download -json golang.org/x/tools@master` is run; a command error or an
  unparsable JSON answer is fatal; the `Dir` field of the answer is the module root.
* `jsonschema` is copied from `<Dir>/internal/mcp/jsonschema`, `util` from
  `<Dir>/internal/mcp/internal/util`; a copy error is fatal.
* Within the two packages every regular file whose name ends in `.go` is read; for each of the
  two import mappings whose old path occurs in the ORIGINAL content, all occurrences in the
  working copy are replaced; the file is written back (mode 0644) only if it changed.
  Directories and non-`.go` files are never read or written. A walk error is fatal.
* `copyDir src dest` maps every walked path `src/rel` to `dest/rel`; directories are created
  with mode 0755, files are copied byte-for-byte with mode 0644; the first error aborts.

## Form template identifiers
TestUpdateJSONSchema → `run`; copyDir → `copyEntry`/`copyDir`; packagesToUpdate → `packagesToUpdate`;
sourceDirs → `sourceDir`; oldToNew → `oldToNew`; strings.Contains → `containsB`;
bytes.ReplaceAll → `replaceAll`; strings.HasSuffix(_, ".go") → `isGoName`;
bytes.Equal / os.WriteFile guard → `needsWrite`; filepath.Join → `join` (list append);
filepath.Rel → `rel?`; log.Fatalf → `Outcome.fatal`; t.Skip → `Outcome.skipped`.
-/

namespace EinsteinOS.VendoredSchemaUpdate

/-- A path is a list of components; `filepath.Join` is list append. -/
abbrev Path := List String

/-- `filepath.Join` on component lists. -/
def join (a b : Path) : Path := a ++ b

/-- `filepath.Base`: the last component (empty path has none). -/
def base (p : Path) : Option String := p.getLast?

/-- Final result of the test function. -/
inductive Outcome where
  | skipped
  | fatal (step : String)
  | completed
  deriving DecidableEq, Repr

/-- Observable side effects, in order. -/
inductive Action where
  | remove (dir : String)
  | exec (argv : List String)
  | copy (src : Path) (dest : String)
  | rewrite (dir : String)
  deriving DecidableEq, Repr

/-- The environment: the flag and the result of each effectful primitive. -/
structure Env where
  update : Bool
  getwd : Except String Path
  removeAll : String → Except String Unit
  exec : List String → Except String String
  parseDir : String → Except String Path
  copyDir : Path → String → Except String Unit
  rewriteDir : String → Except String Unit

-- § constants

/-- The packages that are deleted, re-copied and rewritten: `jsonschema` then `util`. -/
def packagesToUpdate : List String := ["jsonschema", "util"]

/-- The download command line. -/
def downloadArgv : List String := ["go", "mod", "download", "-json", "golang.org/x/tools@master"]

/-- Where each package is copied from, relative to the module root `Dir`. -/
def sourceDir (dir : Path) : String → Path
  | "jsonschema" => join dir ["internal", "mcp", "jsonschema"]
  | _ => join dir ["internal", "mcp", "internal", "util"]

/-- The import-path rewrite table (old prefix, new prefix). -/
def oldToNew : List (String × String) :=
  [("golang.org/x/tools/internal/mcp/jsonschema", "github.com/google/adk-go/internal/jsonschema"),
   ("golang.org/x/tools/internal/mcp/internal/util", "github.com/google/adk-go/internal/util")]

/-- File mode for written files, `0644`. -/
def fileMode : Nat := 0o644

/-- Directory mode for created directories, `0755`. -/
def dirMode : Nat := 0o755

/-- "packagesToUpdate := []string{"jsonschema", "util"}": exactly two packages, in this order. -/
theorem packages_exact : packagesToUpdate = ["jsonschema", "util"] := rfl

/-- The two package names are distinct, so each directory is handled once. -/
theorem packages_nodup : packagesToUpdate.Nodup := by decide

/-- `exec.Command("go", "mod", "download", "-json", "golang.org/x/tools@master")`. -/
theorem download_argv_exact :
    downloadArgv = ["go", "mod", "download", "-json", "golang.org/x/tools@master"] := rfl

/-- The download always targets the `master` revision of `golang.org/x/tools`. -/
theorem download_targets_master : downloadArgv.getLast? = some "golang.org/x/tools@master" := rfl

/-- "jsonschema": filepath.Join(modInfo.Dir, "internal", "mcp", "jsonschema"). -/
theorem source_jsonschema (d : Path) :
    sourceDir d "jsonschema" = d ++ ["internal", "mcp", "jsonschema"] := rfl

/-- "util": filepath.Join(modInfo.Dir, "internal", "mcp", "internal", "util"). -/
theorem source_util (d : Path) :
    sourceDir d "util" = d ++ ["internal", "mcp", "internal", "util"] := rfl

/-- Both source directories lie inside the downloaded module directory. -/
theorem source_under_module (d : Path) (pkg : String) :
    ∃ r, sourceDir d pkg = d ++ r := by
  unfold sourceDir join
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The rewrite table has exactly two entries. -/
theorem oldToNew_length : oldToNew.length = 2 := rfl

/-- Every old import path lives under `golang.org/x/tools/internal/mcp/`. -/
theorem oldToNew_old_prefix :
    oldToNew.all (fun e => "golang.org/x/tools/internal/mcp/".toList.isPrefixOf e.1.toList) = true := by
  decide

/-- Every new import path lives under `github.com/google/adk-go/internal/`. -/
theorem oldToNew_new_prefix :
    oldToNew.all (fun e => "github.com/google/adk-go/internal/".toList.isPrefixOf e.2.toList) = true := by
  decide

/-- The old keys are distinct. -/
theorem oldToNew_keys_nodup : (oldToNew.map Prod.fst).Nodup := by decide

/-- Written files use mode 0644 (= 420). -/
theorem fileMode_val : fileMode = 420 := rfl

/-- Created directories use mode 0755 (= 493). -/
theorem dirMode_val : dirMode = 493 := rfl

-- § main procedure

/-- Remove each package in order; the first error is fatal. -/
def removeAllPkgs (env : Env) : List String → List Action × Bool
  | [] => ([], true)
  | p :: ps =>
    match env.removeAll p with
    | .error _ => ([.remove p], false)
    | .ok () =>
      let r := removeAllPkgs env ps
      (.remove p :: r.1, r.2)

/-- Copy each package from its source directory; the first error is fatal. -/
def copyAllPkgs (env : Env) (dir : Path) : List String → List Action × Bool
  | [] => ([], true)
  | p :: ps =>
    match env.copyDir (sourceDir dir p) p with
    | .error _ => ([.copy (sourceDir dir p) p], false)
    | .ok () =>
      let r := copyAllPkgs env dir ps
      (.copy (sourceDir dir p) p :: r.1, r.2)

/-- Rewrite imports in each package; the first walk error is fatal. -/
def rewriteAllPkgs (env : Env) : List String → List Action × Bool
  | [] => ([], true)
  | p :: ps =>
    match env.rewriteDir p with
    | .error _ => ([.rewrite p], false)
    | .ok () =>
      let r := rewriteAllPkgs env ps
      (.rewrite p :: r.1, r.2)

/-- `TestUpdateJSONSchema` as a trace of actions and an outcome. -/
def run (env : Env) : List Action × Outcome :=
  if env.update = false then ([], .skipped) else
  match env.getwd with
  | .error _ => ([], .fatal "getwd")
  | .ok cwd =>
    if base cwd ≠ some "internal" then ([], .fatal "cwd") else
    let (rm, okRm) := removeAllPkgs env packagesToUpdate
    if okRm = false then (rm, .fatal "remove") else
    match env.exec downloadArgv with
    | .error _ => (rm ++ [.exec downloadArgv], .fatal "download")
    | .ok out =>
      match env.parseDir out with
      | .error _ => (rm ++ [.exec downloadArgv], .fatal "json")
      | .ok dir =>
        let (cp, okCp) := copyAllPkgs env dir packagesToUpdate
        let pre := rm ++ [.exec downloadArgv] ++ cp
        if okCp = false then (pre, .fatal "copy") else
        let (rw, okRw) := rewriteAllPkgs env packagesToUpdate
        if okRw = false then (pre ++ rw, .fatal "rewrite") else
        (pre ++ rw, .completed)

/-- "if !*update { t.Skip(...) }": without the flag the test is skipped. -/
theorem skip_without_flag (env : Env) (h : env.update = false) : (run env).2 = .skipped := by
  simp [run, h]

/-- A skipped test performs no side effect at all. -/
theorem skip_no_actions (env : Env) (h : env.update = false) : (run env).1 = [] := by
  simp [run, h]

/-- A run that is not skipped had the update flag set. -/
theorem not_skipped_imp_flag (env : Env) (h : (run env).2 ≠ .skipped) : env.update = true := by
  cases hu : env.update
  · exact absurd (skip_without_flag env hu) h
  · rfl

/-- "Failed to get current working directory" is fatal and has no effects. -/
theorem getwd_error_fatal (env : Env) (e : String) (hu : env.update = true)
    (hg : env.getwd = .error e) : run env = ([], .fatal "getwd") := by
  simp [run, hu, hg]

/-- "This program must be run from the 'internal' directory": fatal before any removal. -/
theorem wrong_dir_fatal (env : Env) (cwd : Path) (hu : env.update = true)
    (hg : env.getwd = .ok cwd) (hb : base cwd ≠ some "internal") :
    run env = ([], .fatal "cwd") := by
  simp [run, hu, hg, hb]

/-- Removal visits `jsonschema` before `util` when both succeed. -/
theorem remove_order (env : Env) (h1 : env.removeAll "jsonschema" = .ok ())
    (h2 : env.removeAll "util" = .ok ()) :
    removeAllPkgs env packagesToUpdate = ([.remove "jsonschema", .remove "util"], true) := by
  simp [removeAllPkgs, packagesToUpdate, h1, h2]

/-- "Failed to remove directory": an error removing `jsonschema` stops before `util`. -/
theorem remove_first_error_stops (env : Env) (e : String)
    (h1 : env.removeAll "jsonschema" = .error e) :
    removeAllPkgs env packagesToUpdate = ([.remove "jsonschema"], false) := by
  simp [removeAllPkgs, packagesToUpdate, h1]

/-- A removal error makes the whole run fatal, before the download is attempted. -/
theorem remove_error_fatal (env : Env) (cwd : Path) (hu : env.update = true)
    (hg : env.getwd = .ok cwd) (hb : base cwd = some "internal")
    (hr : (removeAllPkgs env packagesToUpdate).2 = false) :
    run env = ((removeAllPkgs env packagesToUpdate).1, .fatal "remove") := by
  simp only [run, hu, hg, hb]
  simp [hr]

/-- The trace of a failed removal contains no `exec` action. -/
theorem remove_trace_no_exec (env : Env) (ps : List String) (a : Action)
    (ha : a ∈ (removeAllPkgs env ps).1) : ∃ p, a = .remove p := by
  induction ps with
  | nil => simp [removeAllPkgs] at ha
  | cons p ps ih =>
    simp only [removeAllPkgs] at ha
    split at ha
    · simp at ha; exact ⟨p, ha⟩
    · simp at ha
      rcases ha with h | h
      · exact ⟨p, h⟩
      · exact ih h

/-- Copying visits `jsonschema` before `util` when both succeed. -/
theorem copy_order (env : Env) (d : Path)
    (h1 : env.copyDir (sourceDir d "jsonschema") "jsonschema" = .ok ())
    (h2 : env.copyDir (sourceDir d "util") "util" = .ok ()) :
    copyAllPkgs env d packagesToUpdate =
      ([.copy (sourceDir d "jsonschema") "jsonschema", .copy (sourceDir d "util") "util"], true) := by
  simp [copyAllPkgs, packagesToUpdate, h1, h2]

/-- Rewriting visits `jsonschema` before `util` when both succeed. -/
theorem rewrite_order (env : Env) (h1 : env.rewriteDir "jsonschema" = .ok ())
    (h2 : env.rewriteDir "util" = .ok ()) :
    rewriteAllPkgs env packagesToUpdate = ([.rewrite "jsonschema", .rewrite "util"], true) := by
  simp [rewriteAllPkgs, packagesToUpdate, h1, h2]

/-- The happy path: remove, download, copy, rewrite — in exactly this order — then complete. -/
theorem happy_path (env : Env) (cwd : Path) (out : String) (d : Path)
    (hu : env.update = true) (hg : env.getwd = .ok cwd) (hb : base cwd = some "internal")
    (hr : ∀ p, env.removeAll p = .ok ()) (he : env.exec downloadArgv = .ok out)
    (hp : env.parseDir out = .ok d) (hc : ∀ s p, env.copyDir s p = .ok ())
    (hw : ∀ p, env.rewriteDir p = .ok ()) :
    run env =
      ([.remove "jsonschema", .remove "util", .exec downloadArgv,
        .copy (sourceDir d "jsonschema") "jsonschema", .copy (sourceDir d "util") "util",
        .rewrite "jsonschema", .rewrite "util"], .completed) := by
  simp [run, hu, hg, hb, he, hp, removeAllPkgs, copyAllPkgs, rewriteAllPkgs,
    packagesToUpdate, hr, hc, hw]

/-- "Failed to download golang.org/x/tools": fatal right after the exec attempt. -/
theorem download_error_fatal (env : Env) (cwd : Path) (e : String)
    (hu : env.update = true) (hg : env.getwd = .ok cwd) (hb : base cwd = some "internal")
    (hr : ∀ p, env.removeAll p = .ok ()) (he : env.exec downloadArgv = .error e) :
    (run env).2 = .fatal "download" := by
  simp [run, hu, hg, hb, he, removeAllPkgs, packagesToUpdate, hr]

/-- "Failed to parse JSON output": fatal, and no copy happens. -/
theorem json_error_fatal (env : Env) (cwd : Path) (out e : String)
    (hu : env.update = true) (hg : env.getwd = .ok cwd) (hb : base cwd = some "internal")
    (hr : ∀ p, env.removeAll p = .ok ()) (he : env.exec downloadArgv = .ok out)
    (hp : env.parseDir out = .error e) :
    run env = ([.remove "jsonschema", .remove "util", .exec downloadArgv], .fatal "json") := by
  simp [run, hu, hg, hb, he, hp, removeAllPkgs, packagesToUpdate, hr]

/-- "Failed to copy directory": fatal, and no rewrite happens. -/
theorem copy_error_fatal (env : Env) (cwd : Path) (out e : String) (d : Path)
    (hu : env.update = true) (hg : env.getwd = .ok cwd) (hb : base cwd = some "internal")
    (hr : ∀ p, env.removeAll p = .ok ()) (he : env.exec downloadArgv = .ok out)
    (hp : env.parseDir out = .ok d) (hc : env.copyDir (sourceDir d "jsonschema") "jsonschema" = .error e) :
    run env = ([.remove "jsonschema", .remove "util", .exec downloadArgv,
      .copy (sourceDir d "jsonschema") "jsonschema"], .fatal "copy") := by
  simp [run, hu, hg, hb, he, hp, hc, removeAllPkgs, copyAllPkgs, packagesToUpdate, hr]

/-- "Failed to replace import paths": a walk error is fatal. -/
theorem rewrite_error_fatal (env : Env) (cwd : Path) (out e : String) (d : Path)
    (hu : env.update = true) (hg : env.getwd = .ok cwd) (hb : base cwd = some "internal")
    (hr : ∀ p, env.removeAll p = .ok ()) (he : env.exec downloadArgv = .ok out)
    (hp : env.parseDir out = .ok d) (hc : ∀ s p, env.copyDir s p = .ok ())
    (hw : env.rewriteDir "jsonschema" = .error e) :
    (run env).2 = .fatal "rewrite" := by
  simp [run, hu, hg, hb, he, hp, removeAllPkgs, copyAllPkgs, rewriteAllPkgs,
    packagesToUpdate, hr, hc, hw]

/-- "Successfully completed all tasks" is reached only with the flag set. -/
theorem completed_imp_flag (env : Env) (h : (run env).2 = .completed) : env.update = true :=
  not_skipped_imp_flag env (by rw [h]; decide)

-- § import rewriting of a single file

/-- `strings.Contains`: does `pat` occur in `l`? -/
def containsB (pat : List Char) : List Char → Bool
  | [] => pat.isPrefixOf []
  | l@(_ :: xs) => pat.isPrefixOf l || containsB pat xs

/-- Fuel-bounded `bytes.ReplaceAll` for a non-empty pattern. -/
def replaceAux (pat new : List Char) : Nat → List Char → List Char
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, l@(x :: xs) =>
    if pat ≠ [] ∧ pat.isPrefixOf l = true then new ++ replaceAux pat new n (l.drop pat.length)
    else x :: replaceAux pat new n xs

/-- `bytes.ReplaceAll(l, pat, new)`; fuel `l.length` suffices since each step consumes input. -/
def replaceAll (pat new l : List Char) : List Char := replaceAux pat new l.length l

/-- One table entry: replace only if the ORIGINAL content contains the old path. -/
def applyEntry (orig : List Char) (acc : List Char) (e : String × String) : List Char :=
  if containsB e.1.toList orig then replaceAll e.1.toList e.2.toList acc else acc

/-- New content of a file after applying the whole table. -/
def rewriteContent (orig : List Char) : List Char := oldToNew.foldl (applyEntry orig) orig

/-- `strings.HasSuffix(name, ".go")`. -/
def isGoName (name : String) : Bool := ".go".toList.reverse.isPrefixOf name.toList.reverse

/-- A walked entry. -/
structure Entry where
  name : String
  isDir : Bool
  content : List Char

/-- The effect on one entry: `none` = not touched, `some c` = written with content `c`. -/
def processEntry (e : Entry) : Option (List Char) :=
  if e.isDir then none
  else if isGoName e.name = false then none
  else
    let n := rewriteContent e.content
    if n = e.content then none else some n

/-- `needsWrite`: the `!bytes.Equal(content, newContent)` guard. -/
def needsWrite (orig : List Char) : Bool := !(rewriteContent orig == orig)

/-- Replacement with no fuel left is the identity. -/
theorem replaceAux_zero (pat new l : List Char) : replaceAux pat new 0 l = l := by
  cases l <;> rfl

/-- `bytes.ReplaceAll` without an occurrence leaves the content unchanged. -/
theorem replaceAux_absent (pat new : List Char) (_hp : pat ≠ []) :
    ∀ n l, containsB pat l = false → replaceAux pat new n l = l := by
  intro n
  induction n with
  | zero => intro l _; exact replaceAux_zero pat new l
  | succ n ih =>
    intro l h
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [containsB, Bool.or_eq_false_iff] at h
      simp only [replaceAux, h.1]
      simp [ih xs h.2]

/-- If the original content contains no old import path, the content is unchanged. -/
theorem replaceAll_absent (pat new l : List Char) (hp : pat ≠ []) (h : containsB pat l = false) :
    replaceAll pat new l = l := replaceAux_absent pat new hp _ _ h

/-- An entry whose key does not occur in the original content changes nothing. -/
theorem applyEntry_absent (orig acc : List Char) (e : String × String)
    (h : containsB e.1.toList orig = false) : applyEntry orig acc e = acc := by
  simp [applyEntry, h]

/-- Files with no old import path keep their content. -/
theorem rewrite_noop (orig : List Char)
    (h : ∀ e ∈ oldToNew, containsB e.1.toList orig = false) : rewriteContent orig = orig := by
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp [rewriteContent, oldToNew, List.foldl, applyEntry_absent _ _ _ h1, applyEntry_absent _ _ _ h2]

/-- "if !info.IsDir()": directories are never read or written. -/
theorem dir_untouched (e : Entry) (h : e.isDir = true) : processEntry e = none := by
  simp [processEntry, h]

/-- "strings.HasSuffix(info.Name(), \".go\")": non-Go files are never written. -/
theorem non_go_untouched (e : Entry) (h : isGoName e.name = false) : processEntry e = none := by
  simp [processEntry, h]

/-- "if !bytes.Equal(content, newContent)": unchanged files are not written. -/
theorem unchanged_not_written (e : Entry) (h : rewriteContent e.content = e.content) :
    processEntry e = none := by
  simp [processEntry, h]

/-- A written file always carries the rewritten content, which differs from the original. -/
theorem written_is_rewrite (e : Entry) (c : List Char) (h : processEntry e = some c) :
    c = rewriteContent e.content ∧ c ≠ e.content ∧ e.isDir = false ∧ isGoName e.name = true := by
  unfold processEntry at h
  by_cases hd : e.isDir = true
  · simp [hd] at h
  · by_cases hg : isGoName e.name = false
    · simp [hg] at h
    · by_cases he : rewriteContent e.content = e.content
      · simp [he] at h
      · simp [hd, hg, he] at h
        subst h
        simp_all

/-- A `.go` file whose content changes is written. -/
theorem changed_go_written (e : Entry) (hd : e.isDir = false) (hg : isGoName e.name = true)
    (hc : rewriteContent e.content ≠ e.content) :
    processEntry e = some (rewriteContent e.content) := by
  simp [processEntry, hd, hg, hc]

/-- `needsWrite` is exactly the change test. -/
theorem needsWrite_iff (orig : List Char) : needsWrite orig = true ↔ rewriteContent orig ≠ orig := by
  simp [needsWrite]

/-- Example: `gen.go` passes the suffix test. -/
theorem isGoName_example : isGoName "schema.go" = true := by decide

/-- Example: `README.md` fails the suffix test. -/
theorem isGoName_md : isGoName "README.md" = false := by decide

/-- Example: the bare name `go` (no dot) fails the suffix test. -/
theorem isGoName_bare : isGoName "go" = false := by decide

/-- No old key occurs inside any replacement value, so one rewrite never re-triggers another. -/
theorem keys_not_in_values :
    oldToNew.all (fun e => oldToNew.all (fun f => containsB e.1.toList f.2.toList = false)) = true := by
  decide

/-- Neither old key occurs inside the other, so Go's random map order does not matter. -/
theorem keys_not_nested :
    containsB (oldToNew[0]!).1.toList (oldToNew[1]!).1.toList = false ∧
    containsB (oldToNew[1]!).1.toList (oldToNew[0]!).1.toList = false := by
  decide

/-- Concrete check: an `import` of the old jsonschema path is rewritten to the adk-go path. -/
theorem rewrite_example :
    rewriteContent "import \"golang.org/x/tools/internal/mcp/jsonschema\"".toList =
      "import \"github.com/google/adk-go/internal/jsonschema\"".toList := by
  decide

-- § copyDir

/-- `filepath.Rel(src, path)`: the remainder when `src` is a prefix of `path`. -/
def rel? (src path : Path) : Option Path :=
  if src.isPrefixOf path then some (path.drop src.length) else none

/-- What `copyDir` does to one walked entry. -/
inductive CopyOp where
  | mkdirAll (dest : Path) (mode : Nat)
  | writeFile (dest : Path) (data : List Char) (mode : Nat)
  deriving DecidableEq, Repr

/-- A walked source entry. -/
structure SrcEntry where
  path : Path
  isDir : Bool
  data : List Char

/-- The operation for one entry, or `none` if `filepath.Rel` fails. -/
def copyEntry (src dest : Path) (e : SrcEntry) : Option CopyOp :=
  match rel? src e.path with
  | none => none
  | some r => some (if e.isDir then .mkdirAll (join dest r) dirMode else .writeFile (join dest r) e.data fileMode)

/-- `copyDir` over a walk; the first error (here: a failed `Rel` or read) aborts the rest. -/
def copyDir (src dest : Path) (read : SrcEntry → Except String SrcEntry) :
    List SrcEntry → List CopyOp × Bool
  | [] => ([], true)
  | e :: es =>
    match read e with
    | .error _ => ([], false)
    | .ok e' =>
      match copyEntry src dest e' with
      | none => ([], false)
      | some op =>
        let r := copyDir src dest read es
        (op :: r.1, r.2)

/-- `relPath` of `src/r` is `r`. -/
theorem rel_append (src r : Path) : rel? src (src ++ r) = some r := by
  simp [rel?, List.isPrefixOf_iff_prefix]

/-- "destPath := filepath.Join(dest, relPath)": `src/r` is copied to `dest/r`. -/
theorem copy_target (src dest r : Path) (d : Bool) (x : List Char) :
    copyEntry src dest ⟨src ++ r, d, x⟩ =
      some (if d then .mkdirAll (dest ++ r) dirMode else .writeFile (dest ++ r) x fileMode) := by
  simp [copyEntry, rel_append, join]

/-- The walk root itself (relative path ".") maps onto `dest`. -/
theorem copy_root (src dest : Path) :
    copyEntry src dest ⟨src, true, []⟩ = some (.mkdirAll dest dirMode) := by
  have := copy_target src dest [] true []
  simpa using this

/-- "os.MkdirAll(destPath, 0755)": directories are created with mode 0755. -/
theorem copy_dir_mode (src dest r : Path) (x : List Char) :
    copyEntry src dest ⟨src ++ r, true, x⟩ = some (.mkdirAll (dest ++ r) 0o755) := by
  simp [copy_target, dirMode]

/-- "os.WriteFile(destPath, data, 0644)": files are copied byte-for-byte with mode 0644. -/
theorem copy_file_bytes (src dest r : Path) (x : List Char) :
    copyEntry src dest ⟨src ++ r, false, x⟩ = some (.writeFile (dest ++ r) x 0o644) := by
  simp [copy_target, fileMode]

/-- A walk error aborts `copyDir` with no further operations. -/
theorem copy_error_aborts (src dest : Path) (read : SrcEntry → Except String SrcEntry)
    (e : SrcEntry) (es : List SrcEntry) (msg : String) (h : read e = .error msg) :
    copyDir src dest read (e :: es) = ([], false) := by
  simp [copyDir, h]

/-- With no errors, `copyDir` emits one operation per walked entry, in walk order. -/
theorem copy_all_ok (src dest : Path) (es : List SrcEntry)
    (hs : ∀ e ∈ es, src.isPrefixOf e.path = true) :
    copyDir src dest (fun e => .ok e) es = (es.filterMap (copyEntry src dest), true) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hs e (List.mem_cons_self ..)
    have hrest : ∀ x ∈ es, src.isPrefixOf x.path = true := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    simp only [copyDir]
    have hc : copyEntry src dest e =
        some (if e.isDir then .mkdirAll (join dest (e.path.drop src.length)) dirMode
              else .writeFile (join dest (e.path.drop src.length)) e.data fileMode) := by
      simp [copyEntry, rel?, he]
    simp [hc, ih hrest]

end EinsteinOS.VendoredSchemaUpdate
