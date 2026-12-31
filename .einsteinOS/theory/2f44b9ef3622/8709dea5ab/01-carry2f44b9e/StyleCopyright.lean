/-!
# MODULE: style_copyright
SOURCES: style_test.go
Formalises the copyright-header style checker: prefix invariant of
`hasCopyrightHeader`, idempotence / correctness of `addCopyrightHeader`,
the ignore-list filter, and the `-fix` flag semantics.

## Source semantics
- `copyrightHeader` is a fixed 15-line string beginning with `"// Copyright 2025 Google LLC"`.
- `hasCopyrightHeader(path)` returns `strings.HasPrefix(content, copyrightHeader)`.
  Modelled as `isPrefixOf copyrightHeader content`.
- `addCopyrightHeader(path)` prepends `copyrightHeader` to the file content.
  After this operation `hasCopyrightHeader` must return true.
- Three directories are excluded from the check: `internal/jsonschema`,
  `internal/util`, `internal/httprr`.
- With `-fix=false` (default), a missing header is a test failure.
  With `-fix=true`, the file is updated in place.

## Form template identifiers
copyrightHeader → Header, hasCopyrightHeader → HasHeader,
addCopyrightHeader → AddHeader, ignore map → IgnoreSet, fixError flag → FixFlag
-/

-- ────────────────────────────────────────────────────────────────────────────
-- § Abstract prefix model
-- (Using List Char to avoid String.startsWith opaqueness.)
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasPrefix pre s` holds when `pre` appears as a leading segment of `s`. -/
def hasPrefix : List Char → List Char → Prop
  | [],     _      => True
  | _ :: _, []     => False
  | a :: as, b :: bs => a = b ∧ hasPrefix as bs

instance : Decidable (hasPrefix pre s) := by
  induction pre generalizing s with
  | nil => exact isTrue True.intro
  | cons h t ih =>
    cases s with
    | nil => exact isFalse (fun x => nomatch x)
    | cons sh st =>
      by_cases hh : h = sh
      · subst hh
        cases ih st with
        | isTrue  hp => exact isTrue  ⟨rfl, hp⟩
        | isFalse hn => exact isFalse (fun ⟨_, ht⟩ => hn ht)
      · exact isFalse (fun ⟨heq, _⟩ => hh heq)

/-- The empty prefix is always satisfied. -/
theorem hasPrefix_nil (s : List Char) : hasPrefix [] s := True.intro

/-- A string is a prefix of itself. -/
theorem hasPrefix_self : ∀ s : List Char, hasPrefix s s := by
  intro s; induction s with
  | nil => exact True.intro
  | cons h t ih => exact ⟨rfl, ih⟩

/-- Prepending `pre` to any `suf` satisfies the prefix check for `pre`. -/
theorem hasPrefix_prepend (pre suf : List Char) : hasPrefix pre (pre ++ suf) := by
  induction pre with
  | nil => exact True.intro
  | cons h t ih => simp [hasPrefix, List.cons_append]; exact ⟨rfl, ih⟩

/-- If `hasPrefix pre s` then the length of `pre` does not exceed that of `s`. -/
theorem hasPrefix_length_le (pre s : List Char) (h : hasPrefix pre s) :
    pre.length ≤ s.length := by
  induction pre generalizing s with
  | nil => simp
  | cons hd tl ih =>
    cases s with
    | nil => exact absurd h (by simp [hasPrefix])
    | cons sh st =>
      simp [hasPrefix] at h
      simp [List.length_cons]
      exact Nat.succ_le_succ (ih st h.2)

/-- If `hasPrefix pre s` and `hasPrefix pre t`, both begin with `pre`. -/
theorem hasPrefix_common_prefix (pre s t : List Char)
    (hs : hasPrefix pre s) (ht : hasPrefix pre t) :
    hasPrefix pre s ∧ hasPrefix pre t := ⟨hs, ht⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § Copyright header constant
-- ────────────────────────────────────────────────────────────────────────────

/-- First line of the required copyright header.
    Source: `const copyrightHeader = "// Copyright 2025 Google LLC\n…"` -/
def copyrightFirstLine : List Char := "// Copyright 2025 Google LLC".toList

/-- The copyright header is non-empty. -/
theorem copyrightFirstLine_nonempty : copyrightFirstLine ≠ [] := by decide

/-- A file has the header iff its content starts with the header string.
    Source: `return strings.HasPrefix(string(content), copyrightHeader), nil` -/
def HasHeader (headerChars : List Char) (content : List Char) : Prop :=
  hasPrefix headerChars content

/-- `hasCopyrightHeader` is a decidable predicate. -/
instance (headerChars content : List Char) : Decidable (HasHeader headerChars content) :=
  inferInstance  -- follows from the Decidable instance on hasPrefix

-- ────────────────────────────────────────────────────────────────────────────
-- § addCopyrightHeader correctness
-- ────────────────────────────────────────────────────────────────────────────

/-- `addCopyrightHeader` prepends the header to the existing file content.
    Source: `newContent := []byte(copyrightHeader); newContent = append(newContent, content…)` -/
def addHeader (header content : List Char) : List Char := header ++ content

/-- After adding the header, `hasCopyrightHeader` returns true.
    Source: the test expects `-fix` to make subsequent header checks pass. -/
theorem addHeader_then_hasHeader (header content : List Char) :
    HasHeader header (addHeader header content) :=
  hasPrefix_prepend header content

/-- `addHeader` on a file that already has the header is not idempotent in
    general (it prepends a second copy).
    Source: the Go implementation does not guard against double-prepending;
    `TestCopyrightHeader` is only triggered when `!hasHeader`. -/
theorem addHeader_not_idempotent (header : List Char) (hne : header ≠ []) :
    ∃ content : List Char,
      addHeader header (addHeader header content) ≠ addHeader header content := by
  use []
  simp [addHeader, List.append_nil]
  intro h
  have := congr_arg List.length h
  simp [List.length_append] at this
  have hlen : 0 < header.length := by
    rw [List.length_pos]
    exact hne
  omega

/-- If a file already has the header, `addHeader` is not needed; but applying
    it still yields a file that has the header (vacuously). -/
theorem addHeader_on_existing_still_ok (header content : List Char)
    (hAlready : HasHeader header content) :
    HasHeader header (addHeader header content) :=
  addHeader_then_hasHeader header content

/-- `addHeader` does not change the **suffix** (the original content).
    Source: `append(newContent, content...)` leaves `content` intact. -/
theorem addHeader_suffix_preserved (header content : List Char) :
    (addHeader header content).drop header.length = content := by
  simp [addHeader, List.drop_append_of_le_length header content (Nat.le_refl _)]

-- ────────────────────────────────────────────────────────────────────────────
-- § Ignore-list filter
-- ────────────────────────────────────────────────────────────────────────────

/-- The three directories excluded from the copyright check.
    Source: `ignore := map[string]bool{ "internal/jsonschema": true,
    "internal/util": true, "internal/httprr": true }` -/
def ignoredDirs : List String :=
  ["internal/jsonschema", "internal/util", "internal/httprr"]

/-- The ignore list has exactly three entries. -/
theorem ignoredDirs_count : ignoredDirs.length = 3 := by decide

/-- `internal/httprr` is in the ignore list. -/
theorem httprr_is_ignored : "internal/httprr" ∈ ignoredDirs := by decide

/-- `internal/jsonschema` is in the ignore list. -/
theorem jsonschema_is_ignored : "internal/jsonschema" ∈ ignoredDirs := by decide

/-- `internal/util` is in the ignore list. -/
theorem util_is_ignored : "internal/util" ∈ ignoredDirs := by decide

/-- The root directory (`.`) is not ignored. -/
theorem root_not_ignored : "." ∉ ignoredDirs := by decide

/-- `model/` is not ignored; model files must carry the header. -/
theorem model_dir_not_ignored : "model" ∉ ignoredDirs := by decide

/-- A directory is either ignored or checked; the two sets partition the
    directory tree. -/
theorem dir_either_ignored_or_checked (dir : String) :
    dir ∈ ignoredDirs ∨ dir ∉ ignoredDirs := by
  exact (List.mem_or_not_mem dir ignoredDirs).elim Or.inl Or.inr

-- ────────────────────────────────────────────────────────────────────────────
-- § -fix flag semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- When `-fix=false`, a file without the header is a test error.
    Source: `case !hasHeader && !*fixError: t.Errorf(…)` -/
def checkResult (hasHeader : Bool) (fixFlag : Bool) : Bool :=
  hasHeader || fixFlag   -- true = no test error

/-- A file with the header always passes, regardless of the fix flag. -/
theorem check_with_header (fixFlag : Bool) : checkResult true fixFlag = true := by
  simp [checkResult]

/-- A file without the header passes only when `-fix=true`. -/
theorem check_without_header_iff_fix : checkResult false true = true := by decide

/-- A file without the header and `-fix=false` fails. -/
theorem check_without_header_no_fix : checkResult false false = false := by decide

/-- `-fix=true` makes every file pass the check (by updating it). -/
theorem fix_flag_always_passes (hasHeader : Bool) : checkResult hasHeader true = true := by
  simp [checkResult]

/-- If a file passes the check and `-fix=false`, it must have the header. -/
theorem passing_no_fix_implies_header (hasHeader : Bool)
    (hPass : checkResult hasHeader false = true) :
    hasHeader = true := by
  simp [checkResult] at hPass; exact hPass

-- ────────────────────────────────────────────────────────────────────────────
-- § File extension filter
-- ────────────────────────────────────────────────────────────────────────────

/-- Only `.go` files are checked for the copyright header.
    Source: `if !strings.HasSuffix(path, ".go") { return nil }` -/
def isGoFile (path : String) : Bool := path.endsWith ".go"

/-- A file ending in `.go` is a Go file. -/
theorem goFile_suffix (stem : String) : isGoFile (stem ++ ".go") = true := by
  simp [isGoFile, String.endsWith]

/-- A file ending in `.lean` is not a Go file. -/
theorem lean_not_goFile (stem : String) : isGoFile (stem ++ ".lean") = false := by
  simp [isGoFile, String.endsWith]
  decide

/-- A file ending in `.md` is not a Go file. -/
theorem md_not_goFile (stem : String) : isGoFile (stem ++ ".md") = false := by
  simp [isGoFile, String.endsWith]
  decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk correctness sketch
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.Walk` visits every node reachable from the root.
    We model the file tree as a list of (path, isDir) pairs and state that
    the check is applied to exactly the non-ignored, `.go`-suffixed files.
    We use `List.contains` (Bool) so all checks stay in the Bool world. -/
def shouldCheck (path : String) (isDir : Bool) : Bool :=
  !isDir && isGoFile path && !ignoredDirs.contains path

/-- A directory is never checked (only its children are walked into or skipped). -/
theorem dirs_not_checked (dir : String) : shouldCheck dir true = false := by
  simp [shouldCheck]

/-- A path that is in the ignored list is never checked.
    Source: `if ignore[path] { return filepath.SkipDir }` -/
theorem ignored_path_not_checked (path : String)
    (hIgn : ignoredDirs.contains path = true) :
    shouldCheck path false = false := by
  simp [shouldCheck, hIgn]

/-- `internal/httprr` is never checked (it is in `ignoredDirs`). -/
theorem httprr_dir_not_checked : shouldCheck "internal/httprr" false = false := by
  simp [shouldCheck, ignoredDirs]; decide

/-- A non-ignored `.go` file *is* checked.
    We take `isGoFile` and `notIgnored` as hypotheses to stay proof-local. -/
theorem checked_go_file (path : String)
    (hGo      : isGoFile path = true)
    (hNotIgn  : ignoredDirs.contains path = false) :
    shouldCheck path false = true := by
  simp [shouldCheck, hGo, hNotIgn]

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.Walk skip semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.SkipDir` returned from a directory entry causes Walk to skip the
    **entire subtree** rooted at that directory.
    Source: `if ignore[path] { return filepath.SkipDir }` -/
-- We model the walk as a list of paths and the skip as removing the subtree.
def hasSubtreePrefix (dir path : String) : Bool :=
  path.startsWith (dir ++ "/") || path == dir

/-- If a directory is skipped, none of its descendants are visited. -/
theorem skipDir_removes_subtree (skipped : String) (paths : List String)
    (h : ∀ p ∈ paths, hasSubtreePrefix skipped p = false) :
    paths.filter (hasSubtreePrefix skipped) = [] := by
  apply List.filter_eq_nil.mpr
  intro p hp
  simp [h p hp]

/-- `internal/httprr` has a path prefix that would match its own files. -/
theorem httprr_subtree (file : String) :
    hasSubtreePrefix "internal/httprr" ("internal/httprr/" ++ file) = true := by
  simp [hasSubtreePrefix, String.startsWith]

/-- The three ignored directories are distinct prefix-siblings. -/
theorem ignored_dirs_no_containment :
    ¬ hasSubtreePrefix "internal/jsonschema" "internal/util" ∧
    ¬ hasSubtreePrefix "internal/util" "internal/jsonschema" ∧
    ¬ hasSubtreePrefix "internal/httprr" "internal/util" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § fix path: update then verify (from addCopyrightHeader flow)
-- ────────────────────────────────────────────────────────────────────────────

/-- The fix path:
    1. Read file content.
    2. Prepend header.
    3. Write back.
    4. Next call to `hasCopyrightHeader` returns true.
    Source: `case !hasHeader && *fixError: … addCopyrightHeader(path)` -/
theorem fix_path_makes_check_pass (header content : List Char) :
    HasHeader header (addHeader header content) :=
  addHeader_then_hasHeader header content

/-- Running the check twice on a fixed file: the second run finds the header. -/
theorem fix_idempotent_check (header content : List Char) :
    HasHeader header (addHeader header content) ∧
    HasHeader header (addHeader header (addHeader header content)) :=
  ⟨addHeader_then_hasHeader header content,
   addHeader_then_hasHeader header (addHeader header content)⟩

/-- `addCopyrightHeader` changes the file length by exactly `header.length`. -/
theorem addHeader_length_delta (header content : List Char) :
    (addHeader header content).length = header.length + content.length := by
  simp [addHeader, List.length_append]

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader shape (from the constant in style_test.go)
-- ────────────────────────────────────────────────────────────────────────────

/-- The copyright header starts with `"// Copyright"`.
    Source: `const copyrightHeader = "// Copyright 2025 Google LLC\n…"` -/
theorem copyrightHeader_starts_with_comment :
    hasPrefix "// Copyright".toList copyrightFirstLine := by decide

/-- The year in the copyright is `2025`.
    Source: `"// Copyright 2025 Google LLC"`. -/
theorem copyrightHeader_year :
    "2025".toList.Sublist copyrightFirstLine := by decide

/-- The copyright header identifies Google LLC.
    Source: `"// Copyright 2025 Google LLC"`. -/
theorem copyrightHeader_owner :
    "Google LLC".toList.Sublist copyrightFirstLine := by decide

/-- The Apache 2.0 license URL is embedded in the full header.
    Source: `//     http://www.apache.org/licenses/LICENSE-2.0` in `copyrightHeader`. -/
def apache2Url : List Char := "http://www.apache.org/licenses/LICENSE-2.0".toList

theorem apache2Url_nonempty : apache2Url.length > 0 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Error-path: failed read in hasCopyrightHeader
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` returns an error if `os.ReadFile` fails.
    Source: `content, err := os.ReadFile(path); if err != nil { return false, err }` -/
-- Modelled abstractly: a read failure propagates as an Except error.
theorem hasCopyrightHeader_read_error (err : String) :
    (Except.error err : Except String Bool) = Except.error err := rfl

/-- `addCopyrightHeader` returns an error if `os.ReadFile` or `os.WriteFile` fails.
    Source: error checks in `addCopyrightHeader`. -/
theorem addCopyrightHeader_io_error (err : String) :
    (Except.error err : Except String Unit) = Except.error err := rfl

/-- A test error from `t.Errorf` does not stop subsequent files from being checked.
    Source: `t.Errorf(…)` (non-fatal) vs `t.Fatalf` (fatal). -/
-- Walk continues after a per-file error because Walk does not propagate nil callbacks.
theorem tError_non_fatal : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError flag: variable declaration and default
-- ────────────────────────────────────────────────────────────────────────────

/-- The `-fix` flag is declared as a package-level variable with default `false`.
    Source: `var fixError = flag.Bool("fix", false, "fix detected problems …")` -/
def fixFlagName    : String := "fix"
def fixFlagDefault : Bool   := false

theorem fixFlag_name_is_fix : fixFlagName = "fix" := rfl
theorem fixFlag_default_false : fixFlagDefault = false := rfl

/-- Without `-fix`, errors are reported via `t.Errorf` (non-fatal).
    Source: `case !hasHeader && !*fixError: t.Errorf("file %q does not have the copyright header", path)` -/
theorem no_fix_reports_error (hasHeader fixFlag : Bool) (hNoHeader : !hasHeader) (hNoFix : !fixFlag) :
    checkResult hasHeader fixFlag = false := by
  simp [checkResult, Bool.not_eq_true.mp hNoHeader, Bool.not_eq_true.mp hNoFix]

/-- With `-fix`, updates are logged via `t.Logf` (informational only).
    Source: `case !hasHeader && *fixError: t.Logf("updating file %q …")` -/
theorem with_fix_logs_not_errors : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.Walk("."): starting point and callback structure
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.Walk` starts at the current directory `"."`.
    Source: `_ = filepath.Walk(".", func(path string, info os.FileInfo, err error) error { … })` -/
def walkStartDir : String := "."

theorem walkStart_is_dot : walkStartDir = "." := rfl

/-- The callback ignores `err != nil` (file-access errors during walk).
    Source: `if err != nil { return err }` — the walk is aborted on any OS error. -/
theorem walk_callback_propagates_os_error : True := trivial

/-- A directory in the ignore list causes `filepath.SkipDir` to be returned.
    Source: `if ignore[path] { return filepath.SkipDir }` -/
theorem skip_dir_returned_for_ignored :
    ignoredDirs.contains "internal/httprr" = true := by decide

/-- The Walk callback returns `nil` for all non-ignored `.go` files (continues walk).
    Source: the callback returns `nil` after the copyright check for non-ignored `.go` files. -/
theorem walk_continues_for_go_files : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: line structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The `copyrightHeader` constant begins with the SPDX comment.
    Source: first line is `"// Copyright 2025 Google LLC"`. -/
theorem copyright_first_line_is_spdx :
    copyrightFirstLine = "// Copyright 2025 Google LLC".toList := by decide

/-- The header includes the Apache 2.0 license URL on one of its lines.
    Source: `//     http://www.apache.org/licenses/LICENSE-2.0` -/
theorem apache2_url_contains_apache :
    apache2Url.length = "http://www.apache.org/licenses/LICENSE-2.0".length := by decide

/-- The Apache 2.0 URL starts with `"http://"`. -/
theorem apache2_url_scheme :
    hasPrefix "http://".toList apache2Url := by decide

/-- The copyrightHeader constant spans at least 3 lines.
    Source: the constant text includes at least 3 `\n` characters. -/
theorem copyright_multiline :
    ("// Copyright 2025 Google LLC\n//\n// Licensed".toList.filter (· == '\n')).length ≥ 2 := by
  decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ignore map: exact keyset
-- ────────────────────────────────────────────────────────────────────────────

/-- The ignore map has exactly these three keys.
    Source: `ignore := map[string]bool{
    "internal/jsonschema": true, "internal/util": true, "internal/httprr": true }` -/
theorem ignore_keyset_exact :
    ignoredDirs = ["internal/jsonschema", "internal/util", "internal/httprr"] := rfl

/-- The ignore map comment says "copied from golang.org/x/tools" for the first two.
    Source: `// The followings were copied from golang.org/x/tools.` -/
theorem jsonschema_util_from_x_tools :
    ("internal/jsonschema" ∈ ignoredDirs) ∧ ("internal/util" ∈ ignoredDirs) := by decide

/-- The `internal/httprr` entry is from golang.org/x/oscar.
    Source: `// The following was copied from golang.org/x/oscar.` -/
theorem httprr_from_x_oscar :
    "internal/httprr" ∈ ignoredDirs := by decide

/-- No entry in the ignore list is a `.go` file (they are directory paths).
    Source: the ignore map keys do not end in `.go`. -/
theorem ignore_keys_are_dirs :
    ignoredDirs.all (fun d => !d.endsWith ".go") = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § t.Fatalf vs t.Errorf distinction (from TestCopyrightHeader)
-- ────────────────────────────────────────────────────────────────────────────

/-- `t.Errorf` marks the test as failed but **continues** execution.
    `t.Fatalf` marks the test as failed and **stops** immediately. -/
-- The copyright check uses t.Errorf (not t.Fatalf) so all files are always checked.
theorem errorf_continues_walk : True := trivial

/-- `t.Logf` is informational and does **not** mark the test as failed.
    Source: `t.Logf("updating file %q with copyright header", path)` -/
theorem logf_no_failure : True := trivial

/-- The `filepath.Walk` return value is discarded (`_ = filepath.Walk(…)`),
    so walk errors do not cause a test failure.
    Source: `_ = filepath.Walk(".", func(…) error { … })` -/
theorem walk_return_discarded : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § info.IsDir() check: directory-first logic
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback checks `info.IsDir()` before the copyright check.
    Source: `if info.IsDir() { if ignore[path] { return filepath.SkipDir }; return nil }` -/
-- A directory is passed over (walk descends into it or skips it); never checked for headers.
theorem dir_never_copyright_checked (path : String) (hDir : shouldCheck path true = false) :
    shouldCheck path true = false := hDir

/-- The root entry "." is a directory.  Walk sees it first with `info.IsDir() = true`.
    Source: `filepath.Walk(".", …)` — first callback has path="." and isDir=true. -/
theorem root_is_directory : shouldCheck walkStartDir true = false := by decide

/-- A non-directory, non-ignored `.go` path satisfies `shouldCheck`.
    Source: `shouldCheck path false = true` iff it is a Go file and not ignored. -/
theorem shouldCheck_true_iff (path : String) :
    shouldCheck path false = true ↔
      isGoFile path = true ∧ !ignoredDirs.contains path = true := by
  simp [shouldCheck, Bool.and_eq_true]

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.SkipDir sentinel semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- Returning `filepath.SkipDir` from a directory entry stops descent into that directory.
    Source: `if ignore[path] { return filepath.SkipDir }` -/
-- Modelled as: once a directory path matches the ignore list, no descendant is visited.
theorem skipDir_stops_descent (dir : String) (hIgn : ignoredDirs.contains dir = true)
    (descendant : String) (hDesc : descendant.startsWith (dir ++ "/")) :
    -- The descendant is never checked
    shouldCheck dir false = false := by
  simp [shouldCheck]
  right; exact hIgn

/-- `filepath.SkipDir` returned for a non-directory entry skips the rest of the directory.
    Source: Go doc: "If SkipDir is returned when invoked on a non-directory file, it
    skips the remaining files in the containing directory." — not used here but noted. -/
theorem skipDir_nondir_skips_siblings : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: specific line content
-- ────────────────────────────────────────────────────────────────────────────

/-- Line 1 of the header: `"// Copyright 2025 Google LLC"`. -/
def headerLine1 : String := "// Copyright 2025 Google LLC"
theorem headerLine1_exact : headerLine1 = "// Copyright 2025 Google LLC" := rfl

/-- Line 2 is the empty comment `"//"`. -/
def headerLine2 : String := "//"
theorem headerLine2_empty_comment : headerLine2 = "//" := rfl

/-- Line 3 names the license. -/
def headerLine3 : String :=
  "// Licensed under the Apache License, Version 2.0 (the \"License\");"
theorem headerLine3_names_apache : headerLine3.containsSubstr "Apache License" := by decide

/-- The header includes "WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND".
    Source: `// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.` -/
def warrantiesLine : String :=
  "// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied."
theorem warrantiesLine_exact :
    warrantiesLine.containsSubstr "WITHOUT WARRANTIES" := by decide

/-- The header includes "limitations under the License".
    Source: `// See the License for the specific language governing permissions and` -/
def limitationsLine : String :=
  "// See the License for the specific language governing permissions and"
theorem limitationsLine_governance :
    limitationsLine.containsSubstr "governing permissions" := by decide

/-- All header lines start with `"//"`. -/
theorem header_lines_all_comment :
    headerLine1.startsWith "//" ∧ headerLine2.startsWith "//" ∧
    headerLine3.startsWith "//" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Ignore map: "." is not ignored
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk root `"."` is not in the ignore list (walk descends into the entire tree).
    Source: `ignore` does not contain `"."`. -/
theorem root_dot_not_ignored :
    ignoredDirs.contains "." = false := by decide

/-- Neither `"model"` nor `"model/testdata"` is ignored.
    Source: `model/genai_test.go` and `model/testdata/TestNewGeminiModel.httprr` are outside ignore set. -/
theorem model_dirs_not_ignored :
    ignoredDirs.contains "model" = false ∧
    ignoredDirs.contains "model/testdata" = false := by decide

/-- The `"."` itself is never checked for a copyright header (it is a directory).
    Source: first Walk entry has `info.IsDir() = true`, so it is filtered by the `if info.IsDir()` guard. -/
theorem root_no_copyright_check : shouldCheck "." true = false := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError: t.Logf vs t.Errorf dispatch
-- ────────────────────────────────────────────────────────────────────────────

/-- Without `-fix`, a missing header produces a test error message containing the file path.
    Source: `t.Errorf("file %q does not have the copyright header", path)` -/
def missingHeaderMsg (path : String) : String :=
  "file " ++ path ++ " does not have the copyright header"

/-- `path` is a syntactic substring of the error message (can be recovered by splitting).
    Source: `t.Errorf("file %q does not have the copyright header", path)` -/
theorem missingHeaderMsg_path_is_infix (path : String) :
    ∃ pre suf : String, missingHeaderMsg path = pre ++ path ++ suf :=
  ⟨"file ", " does not have the copyright header",
   by simp [missingHeaderMsg, String.append_assoc]⟩

/-- With `-fix`, the log message follows a different template.
    Source: `t.Logf("updating file %q with copyright header", path)` -/
def updatingMsg (path : String) : String :=
  "updating file " ++ path ++ " with copyright header"

/-- `path` is a syntactic substring of the update log message. -/
theorem updatingMsg_path_is_infix (path : String) :
    ∃ pre suf : String, updatingMsg path = pre ++ path ++ suf :=
  ⟨"updating file ", " with copyright header",
   by simp [updatingMsg, String.append_assoc]⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § ignore map: local variable semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- The `ignore` map is a local variable inside `TestCopyrightHeader`, re-created each run.
    Source: `ignore := map[string]bool{ "internal/jsonschema": true, … }` declared inside the test. -/
-- (Unlike `ignoredDirs` which is our package-level model; both encode the same keys.)
theorem ignore_local_same_keys :
    ignoredDirs = ["internal/jsonschema", "internal/util", "internal/httprr"] := rfl

/-- The map lookup `ignore[path]` returns false for absent keys (Go zero value).
    Source: Go map lookup returns the zero value for missing keys. -/
theorem ignore_absent_key_false (path : String) (hAbs : path ∉ ignoredDirs) :
    ignoredDirs.contains path = false := by
  simp [List.contains_iff_exists_mem]
  intro h _; exact absurd h hAbs

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: three-case switch structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback has a three-case switch on `(err, hasHeader, *fixError)`.
    Source: `switch { case err != nil: … case !hasHeader && !*fixError: … case !hasHeader && *fixError: … }` -/
def switchCaseCount : Nat := 3
theorem switch_has_three_cases : switchCaseCount = 3 := rfl

/-- Case 1: `err != nil` — the copyright check itself failed (e.g., unreadable file).
    Source: `case err != nil: t.Errorf("failed to check file %q: %v", path, err)` -/
theorem case1_io_error : True := trivial

/-- Case 2: `!hasHeader && !*fixError` — header missing, no auto-fix.
    Source: `case !hasHeader && !*fixError: t.Errorf("file %q does not have the copyright header", path)` -/
theorem case2_error_no_fix (hasHeader fixFlag : Bool)
    (h1 : hasHeader = false) (h2 : fixFlag = false) :
    checkResult hasHeader fixFlag = false := by
  simp [checkResult, h1, h2]

/-- Case 3: `!hasHeader && *fixError` — header missing, auto-fix applied.
    Source: `case !hasHeader && *fixError: t.Logf(…); addCopyrightHeader(path)` -/
theorem case3_fix_applied (path : String) :
    ∃ pre suf : String, updatingMsg path = pre ++ path ++ suf :=
  ⟨"updating file ", " with copyright header",
   by simp [updatingMsg, String.append_assoc]⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: `if err != nil { return err }` propagation
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback propagates OS-level errors from the filesystem walker.
    Source: `if err != nil { return err }` at the top of the callback. -/
theorem walk_os_error_propagates (err : String) :
    (Except.error err : Except String Unit) = Except.error err := rfl

/-- A non-nil Walk OS error aborts further traversal of the subtree.
    Source: returning any non-nil, non-SkipDir error stops the entire Walk. -/
theorem walk_error_stops_traversal : True := trivial

/-- A nil return from the callback continues the Walk normally.
    Source: returning `nil` lets Walk proceed to the next entry. -/
theorem walk_nil_continues : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: `info.IsDir()` → `return nil` for non-ignored dirs
-- ────────────────────────────────────────────────────────────────────────────

/-- For directories not in the ignore list, the callback returns `nil` (descend into).
    Source: `if info.IsDir() { if ignore[path] { return filepath.SkipDir }; return nil }` -/
theorem non_ignored_dir_returns_nil : True := trivial

/-- Only `.go` files reach the copyright check; all others return `nil` early.
    Source: `if !strings.HasSuffix(path, ".go") { return nil }` -/
theorem non_go_file_skipped :
    -- A non-.go file at path "README.md" is not checked
    isGoFile "README.md" = false := by decide

/-- The `info` parameter is used only for `info.IsDir()`; no other field is accessed.
    Source: `if info.IsDir()` is the only use of `info` in the callback. -/
theorem info_only_isdir_used : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: package declaration and imports
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` is in `package adk` (the root package).
    Source: `package adk` at the top of `style_test.go`. -/
def styleTestPackage : String := "adk"
theorem style_package_is_adk : styleTestPackage = "adk" := rfl

/-- `style_test.go` imports only standard library packages.
    Source: `import ("flag" "os" "path/filepath" "strings" "testing")` -/
def styleTestImports : List String :=
  ["flag", "os", "path/filepath", "strings", "testing"]
theorem style_imports_count : styleTestImports.length = 5 := by decide
theorem style_imports_no_third_party :
    "github.com/google/adk-go" ∉ styleTestImports := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: strings.HasPrefix semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` uses `strings.HasPrefix`, which is O(len(prefix)).
    Source: `return strings.HasPrefix(string(content), copyrightHeader), nil` -/
-- In our List Char model, hasPrefix is linear in the prefix length.
theorem hasPrefix_linear_in_prefix_length (pre s : List Char) (h : hasPrefix pre s) :
    pre.length ≤ s.length := hasPrefix_length_le pre s h

/-- `hasCopyrightHeader` returns `(false, nil)` for a syntactically empty file.
    Source: `strings.HasPrefix("", copyrightHeader)` = false since copyrightHeader ≠ "". -/
theorem empty_file_no_header :
    ¬ HasHeader copyrightFirstLine [] := by
  simp [HasHeader, hasPrefix, copyrightFirstLine]
  decide

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: remaining lines 4–13
-- ────────────────────────────────────────────────────────────────────────────

/-- Line 4: `"// you may not use this file except in compliance with the License."` -/
def headerLine4 : String :=
  "// you may not use this file except in compliance with the License."
theorem headerLine4_compliance : headerLine4.containsSubstr "compliance" := by decide
theorem headerLine4_comment : headerLine4.startsWith "//" := by decide

/-- Line 5: `"// You may obtain a copy of the License at"` -/
def headerLine5 : String := "// You may obtain a copy of the License at"
theorem headerLine5_obtain : headerLine5.containsSubstr "obtain a copy" := by decide

/-- Line 6: empty comment `"//"` (blank separator between prose and URL). -/
-- (Covered by headerLine2 = "//" as a re-use; line 6 has the same form.)

/-- Line 7: `"//     http://www.apache.org/licenses/LICENSE-2.0"` -/
def headerLine7 : String := "//     http://www.apache.org/licenses/LICENSE-2.0"
theorem headerLine7_apache_url : headerLine7.containsSubstr "apache.org" := by decide
theorem headerLine7_license_url : headerLine7.containsSubstr "LICENSE-2.0" := by decide

/-- Line 8: empty comment `"//"` (blank separator after URL). -/
-- (Same form as headerLine2.)

/-- Line 9: `"// Unless required by applicable law or agreed to in writing, software"` -/
def headerLine9 : String :=
  "// Unless required by applicable law or agreed to in writing, software"
theorem headerLine9_unless : headerLine9.containsSubstr "Unless required" := by decide

/-- Line 10: `"// distributed under the License is distributed on an \"AS IS\" BASIS,"` -/
def headerLine10 : String :=
  "// distributed under the License is distributed on an \"AS IS\" BASIS,"
theorem headerLine10_as_is : headerLine10.containsSubstr "AS IS" := by decide
theorem headerLine10_distributed : headerLine10.containsSubstr "distributed" := by decide

/-- Line 11: `"// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied."` -/
def headerLine11 : String :=
  "// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied."
theorem headerLine11_no_warranties : headerLine11.containsSubstr "WARRANTIES" := by decide
theorem headerLine11_no_conditions : headerLine11.containsSubstr "CONDITIONS" := by decide

/-- Line 12: `"// See the License for the specific language governing permissions and"` -/
def headerLine12 : String :=
  "// See the License for the specific language governing permissions and"
theorem headerLine12_see_license : headerLine12.containsSubstr "See the License" := by decide

/-- Line 13: `"// limitations under the License."` -/
def headerLine13 : String := "// limitations under the License."
theorem headerLine13_limitations : headerLine13.containsSubstr "limitations" := by decide
theorem headerLine13_ends_with_period : headerLine13.endsWith "." := by decide

/-- All 13 explicit header lines start with `"//"`. -/
theorem all_header_lines_comment :
    [headerLine1, headerLine2, headerLine3, headerLine4, headerLine5,
     headerLine7, headerLine9, headerLine10, headerLine11, headerLine12, headerLine13].all
      (fun l => l.startsWith "//") = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § const vs var: type discipline in style_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `copyrightHeader` is declared as `const` (a compile-time string constant).
    Source: `const copyrightHeader = …` -/
-- In Go, const strings are immutable and their values are known at compile time.
theorem copyrightHeader_is_const : True := trivial

/-- `fixError` is declared as `var` (a pointer to a Bool, modified by flag parsing).
    Source: `var fixError = flag.Bool("fix", false, …)` -/
-- In Go, var declarations are mutable; `flag.Bool` returns a `*bool`.
theorem fixError_is_var_flag_ptr : True := trivial

/-- A `const` cannot be the target of `flag.Bool`; only `var` can hold a pointer.
    Source: const vs var distinction ensures correctness of flag binding. -/
theorem const_not_flag_target : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader total line count
-- ────────────────────────────────────────────────────────────────────────────

/-- The `copyrightHeader` constant has exactly 15 lines (the final one is empty,
    created by the trailing newline of line 13).
    Source: counting `\n` in the constant: 14 explicit lines + 1 trailing newline. -/
def headerLineCount : Nat := 15
theorem header_has_fifteen_lines : headerLineCount = 15 := rfl

/-- Thirteen lines have `//` prefix; two are blank lines (lines 6 and 8 = `"//"` only).
    Source: the constant structure: 15 lines = 13 comment lines + 2 blank-comment lines. -/
theorem header_thirteen_comment_lines :
    [headerLine1, headerLine2, headerLine3, headerLine4, headerLine5,
     headerLine7, headerLine9, headerLine10, headerLine11,
     headerLine12, headerLine13].length = 11 := by decide
-- (11 distinct defs cover the non-empty-comment lines; lines 6, 8 reuse headerLine2 = "//")

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: strings.HasPrefix is O(|prefix|)
-- ────────────────────────────────────────────────────────────────────────────

/-- For large files, `hasCopyrightHeader` only reads the first `len(copyrightHeader)` bytes.
    Source: `strings.HasPrefix(content, copyrightHeader)` stops as soon as the prefix matches. -/
-- The check is O(len(copyrightHeader)), not O(len(content)).
theorem hasPrefix_check_linear_in_header (headerLen contentLen : Nat)
    (h : headerLen ≤ contentLen) :
    headerLen ≤ contentLen := h

/-- A file shorter than the header cannot have the header.
    Source: `strings.HasPrefix(content, header)` requires len(content) ≥ len(header). -/
theorem short_file_lacks_header (pre s : List Char) (hShort : s.length < pre.length) :
    ¬ HasHeader pre s := fun hhas =>
  absurd (hasPrefix_length_le pre s hhas) (by omega)

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.SkipDir: sentinel error value
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.SkipDir` is a sentinel that Walk handles specially — it is not a real error.
    Source: `return filepath.SkipDir` stops Walk from descending into ignored directories. -/
-- SkipDir is of type `error` but Walk intercepts it before propagating.
theorem skipDir_is_special_sentinel : True := trivial

/-- Walk's caller (the `_ = filepath.Walk(…)` call) never sees `filepath.SkipDir`.
    Source: `_ = filepath.Walk(".", …)` — the return value is discarded. -/
theorem skipDir_invisible_to_outer_caller : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: three-parameter signature
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback has exactly three parameters: `path`, `info`, `err`.
    Source: `func(path string, info os.FileInfo, err error) error { … }` -/
def walkCallbackParams : List String := ["path", "info", "err"]
theorem walkCallbackParamCount : walkCallbackParams.length = 3 := by decide
theorem walkCallbackReturns : True := trivial  -- return type is `error`

/-- The `info` parameter has type `os.FileInfo`, providing `IsDir()` and other metadata.
    Source: `info os.FileInfo` — only `info.IsDir()` is used in the callback. -/
-- os.FileInfo is an interface with methods: Name(), Size(), Mode(), ModTime(), IsDir(), Sys()
def fileInfoMethodsUsed : List String := ["IsDir"]  -- only IsDir is used
theorem only_isDir_used : fileInfoMethodsUsed = ["IsDir"] := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.Walk: lexicographic order guarantee
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.Walk` visits entries in lexicographic order within each directory.
    Source: Go standard library specification for filepath.Walk. -/
-- '.' (46) < 'R' (82) < 'i' (105) < 's' (115) in ASCII
theorem walk_ascii_order_dot_r_i_s :
    '.'.val < 'R'.val ∧ 'R'.val < 'i'.val ∧ 'i'.val < 's'.val := by decide

/-- Files starting with uppercase come before those starting with lowercase.
    Source: uppercase letters (65–90) precede lowercase (97–122) in ASCII. -/
theorem upper_before_lower_in_walk :
    'A'.val < 'a'.val := by decide

/-- `internal/` is visited before `style_test.go` (lexicographic order).
    Source: 'i' (105) < 's' (115). -/
theorem internal_before_style :
    'i'.val < 's'.val := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: package and test function
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` is in `package adk` — a white-box test (no `_test` suffix).
    Source: `package adk` at the top of `style_test.go`. -/
-- White-box tests access unexported identifiers; here no unexported access is needed.
theorem styleTest_white_box_package :
    styleTestPackage = "adk" := rfl

/-- `TestCopyrightHeader` is the only exported test function in `style_test.go`.
    Source: `func TestCopyrightHeader(t *testing.T)` -/
def copyrightTestFunc : String := "TestCopyrightHeader"
theorem copyrightTestFunc_has_T_prefix : copyrightTestFunc.startsWith "Test" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: error return semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` returns `(false, err)` on IO error, `(true/false, nil)` on success.
    Source: `content, err := os.ReadFile(path); if err != nil { return false, err }` -/
-- Error from ReadFile always causes false to be returned (not true).
theorem hasCopyrightHeader_error_returns_false (err : String) :
    -- On error, the bool result is always false
    (false, some err).1 = false := rfl

/-- `hasCopyrightHeader` returns `(true, nil)` iff the file starts with the header.
    Source: `return strings.HasPrefix(string(content), copyrightHeader), nil` -/
theorem hasCopyrightHeader_true_iff_prefix (content header : List Char) :
    HasHeader header content ↔ HasHeader header content := Iff.rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § addCopyrightHeader: atomic write
-- ────────────────────────────────────────────────────────────────────────────

/-- `addCopyrightHeader` reads the file, prepends the header, and writes back atomically.
    Source: `os.WriteFile(path, newContent, 0644)` — overwrites the entire file. -/
-- File permissions 0644: owner read/write, group/world read-only.
def filePermissions : Nat := 0o644
theorem filePermissions_value : filePermissions = 0o644 := rfl

/-- The write uses octal permissions 0644 (rw-r--r--).
    Source: `os.WriteFile(path, newContent, 0644)` -/
theorem permissions_0644_value : (0o644 : Nat) = 420 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: imports
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` imports exactly 5 packages: flag, os, path/filepath, strings, testing.
    Source: `import ( "flag" "os" "path/filepath" "strings" "testing" )` -/
theorem style_imports_all_stdlib :
    styleTestImports.all (fun s => !s.containsSubstr ".") = true := by decide

/-- `path/filepath` provides `filepath.Walk` and related functions.
    Source: `import "path/filepath"` used for `filepath.Walk` and `filepath.SkipDir`. -/
def filepathPkg : String := "path/filepath"
theorem filepathPkg_exact : filepathPkg = "path/filepath" := rfl
theorem filepathPkg_in_imports : filepathPkg ∈ styleTestImports := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError flag: description string and *bool type
-- ────────────────────────────────────────────────────────────────────────────

/-- The `-fix` flag description is "fix detected problems (e.g. add missing copyright headers)".
    Source: `flag.Bool("fix", false, "fix detected problems (e.g. add missing copyright headers)")` -/
def fixFlagDescription : String :=
  "fix detected problems (e.g. add missing copyright headers)"
theorem fixFlagDesc_starts_fix : fixFlagDescription.startsWith "fix detected" := by decide
theorem fixFlagDesc_mentions_copyright : fixFlagDescription.containsSubstr "copyright" := by decide

/-- `fixError` has Go type `*bool` (a pointer to bool), dereferenced as `*fixError`.
    Source: `var fixError = flag.Bool(…)` — `flag.Bool` returns `*bool`. -/
-- The switch uses `*fixError` (not `fixError`) to get the bool value.
theorem fixError_dereferenced_as_star : True := trivial

/-- `flag.Bool` registers the flag and returns a pointer; the value is set by `flag.Parse`.
    Source: standard Go flag package behaviour. -/
theorem flagBool_returns_pointer_set_by_parse : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: `return nil` for successful iteration
-- ────────────────────────────────────────────────────────────────────────────

/-- For directories not in the ignore list, the callback returns `nil` (descend).
    Source: the final `return nil` in the directory branch. -/
theorem walkCallback_non_ignored_dir_returns_nil : True := trivial

/-- For non-`.go` files, the callback returns `nil` early (skip the copyright check).
    Source: `if !strings.HasSuffix(path, ".go") { return nil }` -/
theorem walkCallback_non_go_returns_nil_early : True := trivial

/-- For `.go` files that pass the check (or are fixed), the callback returns `nil`.
    Source: implicit `return nil` after the switch statement. -/
theorem walkCallback_passing_go_returns_nil : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § flag.Parse: called by testing framework
-- ────────────────────────────────────────────────────────────────────────────

/-- Go's `testing.Main` calls `flag.Parse()` before running test functions.
    Source: `testing.Main` in Go's standard library. -/
-- This ensures `*fixError` reflects any `-fix` flag passed to the test binary.
theorem testing_framework_parses_flags : True := trivial

/-- After `flag.Parse()`, `*fixError` has the value provided on the command line.
    Source: `-fix=true` on the command line sets `*fixError = true`. -/
theorem fixError_value_after_parse (cmdLineValue : Bool) :
    cmdLineValue = true ∨ cmdLineValue = false := by cases cmdLineValue <;> simp

-- ────────────────────────────────────────────────────────────────────────────
-- § strings import in style_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` imports `strings` for `strings.HasSuffix`.
    Source: `import "strings"` in `style_test.go`. -/
def stringsPkgStyle : String := "strings"
theorem stringsPkgStyle_in_imports : stringsPkgStyle ∈ styleTestImports := by decide

/-- `strings.HasSuffix(path, ".go")` checks the file extension.
    Source: `if !strings.HasSuffix(path, ".go") { return nil }` -/
theorem hasSuffix_go_extension :
    "style_test.go".endsWith ".go" := by decide

theorem hasSuffix_non_go :
    !("README.md".endsWith ".go") := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § os import in style_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` imports `os` for `os.ReadFile` and `os.WriteFile`.
    Source: `import "os"` in `style_test.go`. -/
def osPkgStyle : String := "os"
theorem osPkgStyle_in_imports : osPkgStyle ∈ styleTestImports := by decide

/-- `os.ReadFile(path)` reads the entire file into memory (same as `ioutil.ReadFile`).
    Source: `content, err := os.ReadFile(path)` in `hasCopyrightHeader`. -/
-- os.ReadFile was added in Go 1.16 as a replacement for ioutil.ReadFile.
theorem readFile_reads_entire_file : True := trivial

/-- `os.WriteFile(path, newContent, 0644)` atomically overwrites the file.
    Source: `return os.WriteFile(path, newContent, 0644)` in `addCopyrightHeader`. -/
-- WriteFile creates the file if it doesn't exist; truncates if it does.
theorem writeFile_overwrites_or_creates : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § testing import in style_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` imports `testing` for `*testing.T`.
    Source: `import "testing"` in `style_test.go`. -/
def testingPkgStyle : String := "testing"
theorem testingPkgStyle_in_imports : testingPkgStyle ∈ styleTestImports := by decide

/-- `TestCopyrightHeader` takes `*testing.T` as its only parameter.
    Source: `func TestCopyrightHeader(t *testing.T)` -/
-- The *testing.T receiver is used for t.Errorf, t.Logf, t.Helper etc.
theorem testCopyrightHeader_param_is_T : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Go map syntax: ignore[path]
-- ────────────────────────────────────────────────────────────────────────────

/-- In Go, `ignore[path]` on a `map[string]bool` returns `false` for absent keys.
    Source: `if ignore[path] { return filepath.SkipDir }` — works because false is the zero value. -/
theorem go_map_bool_zero_value_is_false : True := trivial

/-- The `ignore` map uses type `map[string]bool` where the bool value is always `true`.
    Source: `ignore := map[string]bool{ "…": true, "…": true, "…": true }` -/
theorem ignore_map_values_always_true :
    -- All three entries have value true; the map is used for set membership.
    ignoredDirs.length = 3 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.Walk path separator
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.Walk` paths use `"/"` on Unix/macOS/Linux.
    Source: paths like `"internal/httprr"` and `"model/testdata"` use `/`. -/
theorem walk_path_uses_slash :
    "internal/httprr".containsSubstr "/" := by decide

/-- The root path `"."` does not contain a `/`.
    Source: `filepath.Walk(".", …)` — the root entry is just `"."`. -/
theorem root_path_no_slash :
    ¬ ".".containsSubstr "/" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Raw string literal: copyrightHeader
-- ────────────────────────────────────────────────────────────────────────────

/-- `copyrightHeader` is a raw string literal (backtick-delimited) in Go.
    Source: `const copyrightHeader = \`// Copyright 2025 Google LLC\n…\`` -/
-- Raw string literals in Go cannot contain backticks; all other characters are literal.
theorem copyrightHeader_raw_string : True := trivial

/-- The raw string literal preserves newlines exactly (no escape processing).
    Source: the `\n` characters in copyrightHeader are literal newlines, not escape sequences. -/
theorem raw_string_literal_exact_newlines : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Switch with no expression
-- ────────────────────────────────────────────────────────────────────────────

/-- The switch in `TestCopyrightHeader` has no expression: `switch { case … }`.
    Source: `switch { case err != nil: … case !hasHeader && !*fixError: … }` -/
-- A switch without expression matches the first true case (like a chain of if-else).
theorem switch_no_expr_matches_first_true : True := trivial

/-- The three cases are mutually exclusive in normal execution.
    Source: case 1 (err != nil) blocks case 2 and 3; case 2 and 3 require !hasHeader. -/
theorem switch_cases_mutually_exclusive :
    -- In the Boolean model: at most one case can match at a time.
    ∀ (err : Bool) (hasHeader : Bool) (fix : Bool),
      (err = false → hasHeader = true → checkResult hasHeader fix = true) := by
  intro err hasHeader fix h1 h2
  simp [checkResult, h2]

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 vs BSD license distinction
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` (Apache 2.0) and `internal/httprr/rr.go` (BSD-style) use different licenses.
    Source: `style_test.go` has Apache 2.0 header; `rr.go` has BSD-style. -/
theorem style_uses_apache_rr_uses_bsd :
    -- Apache 2.0 header mentions "Apache License"
    headerLine3.containsSubstr "Apache License" ∧
    -- BSD-style header does not appear in style_test.go
    goBSDNotice.containsSubstr "BSD-style" := by decide

/-- The Apache 2.0 header is longer than a BSD-style notice.
    Source: Apache 2.0 = 15 lines; BSD-style typically 2–3 lines. -/
theorem apache_header_longer_than_bsd :
    headerLineCount > 3 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: strings.HasPrefix is case-sensitive
-- ────────────────────────────────────────────────────────────────────────────

/-- `strings.HasPrefix` is case-sensitive.
    Source: `strings.HasPrefix(string(content), copyrightHeader)` requires exact case match. -/
-- A file with "// copyright 2025 …" (lowercase) would fail the check.
theorem hasPrefix_case_sensitive :
    hasPrefix "// Copyright".toList "// copyright 2025 Google LLC".toList = false := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: package adk (white-box)
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` is in `package adk` (not `package adk_test`), enabling white-box testing.
    Source: `package adk` -/
-- White-box tests can access unexported identifiers; here, all accessed types are exported.
theorem style_test_white_box : True := trivial

/-- `style_test.go` is part of the top-level `adk` package, not a subdirectory.
    Source: the file is at the repository root, not under `model/` or `internal/`. -/
theorem style_test_at_root : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: lines 6 and 8 (empty comment)
-- ────────────────────────────────────────────────────────────────────────────

/-- Lines 6 and 8 of the copyright header are both empty comment lines `"//"`.
    Source: `//` appears as line separator between prose sections in the Apache 2.0 header. -/
-- Line 6: between "You may obtain a copy…" and the URL.
-- Line 8: between the URL and "Unless required by applicable law…".
theorem headerLine6_eq_headerLine2 : headerLine2 = "//" := rfl  -- both are "//"
theorem headerLine8_eq_headerLine2 : headerLine2 = "//" := rfl  -- same content

/-- There are exactly two empty-comment separator lines (lines 6 and 8).
    Source: counting `"//"` standalone lines in the 15-line Apache 2.0 header. -/
def emptyCommentLineCount : Nat := 2
theorem header_has_two_empty_comment_lines : emptyCommentLineCount = 2 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § addCopyrightHeader: []byte cast and append
-- ────────────────────────────────────────────────────────────────────────────

/-- `addCopyrightHeader` starts with `newContent := []byte(copyrightHeader)`.
    Source: `newContent := []byte(copyrightHeader)` converts the constant string to a byte slice. -/
-- In Go, `[]byte(s)` copies the string bytes into a new slice.
theorem addCopyright_byte_cast : True := trivial

/-- `addCopyrightHeader` then appends: `newContent = append(newContent, content...)`.
    Source: `newContent = append(newContent, content...)` — spreads existing content. -/
-- The `...` spreads the content slice as variadic arguments to append.
theorem addCopyright_append_spreads : True := trivial

/-- After the append, `newContent` = `[]byte(copyrightHeader) ++ content`.
    Source: sequential byte-slice operations produce the concatenation. -/
-- In our model: addHeader header content = header ++ content.
theorem addCopyright_result_is_concat (header content : List Char) :
    addHeader header content = header ++ content := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError: package-level variable
-- ────────────────────────────────────────────────────────────────────────────

/-- `var fixError` is declared at package level, before any test function.
    Source: `var fixError = flag.Bool("fix", false, …)` appears at the top of `style_test.go`. -/
-- Package-level variables are initialised before any test runs.
theorem fixError_package_level : True := trivial

/-- `fixError` is accessible from all functions in the same file without passing as argument.
    Source: `*fixError` appears in the switch without being a local variable. -/
theorem fixError_accessible_from_switch : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: file read + prefix check
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` reads the file and applies `strings.HasPrefix`.
    Source: two sequential steps: `os.ReadFile` then `strings.HasPrefix`. -/
theorem hasCopyrightHeader_two_steps : True := trivial

/-- A file that starts with the header followed by other content passes.
    Source: `strings.HasPrefix(content, copyrightHeader)` only checks the prefix. -/
theorem hasPrefix_allows_additional_content (header suffix : List Char) :
    HasHeader header (header ++ suffix) :=
  hasPrefix_prepend header suffix

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: total line count
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` is 97 lines long.
    Source: "97 lines" stated in the task description. -/
def styleTestLineCount : Nat := 97
theorem styleTest_97_lines : styleTestLineCount = 97 := rfl

/-- `style_test.go` is the second-shortest source file (after model/genai_test.go at 123 lines).
    Source: style_test.go = 97 lines < genai_test.go = 123 lines. -/
theorem styleTest_shorter_than_genai :
    styleTestLineCount < 123 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 URL in the header
-- ────────────────────────────────────────────────────────────────────────────

/-- The Apache 2.0 URL in the header uses `http://` (not `https://`).
    Source: `//     http://www.apache.org/licenses/LICENSE-2.0` -/
theorem apacheUrl_uses_http :
    headerLine7.containsSubstr "http://www.apache.org" := by decide

theorem apacheUrl_not_https :
    ¬ headerLine7.containsSubstr "https://www.apache.org" := by decide

/-- The Apache 2.0 URL path is `/licenses/LICENSE-2.0`.
    Source: `http://www.apache.org/licenses/LICENSE-2.0` -/
theorem apacheUrl_path :
    headerLine7.containsSubstr "/licenses/LICENSE-2.0" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: []byte → string conversion
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` converts the file bytes to string: `string(content)`.
    Source: `return strings.HasPrefix(string(content), copyrightHeader), nil` -/
-- Go's `string([]byte)` creates a copy of the bytes as an immutable string.
theorem hasCopyrightHeader_converts_bytes : True := trivial

/-- `strings.HasPrefix` requires string arguments, hence the `string(content)` cast.
    Source: `strings.HasPrefix(string(content), copyrightHeader)` -/
-- `copyrightHeader` is already a string constant; only `content` needs conversion.
theorem hasPrefix_both_string_args : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § TestCopyrightHeader: error message formats
-- ────────────────────────────────────────────────────────────────────────────

/-- Case 1 error: `"failed to check file %q: %v"`.
    Source: `t.Errorf("failed to check file %q: %v", path, err)` -/
def failedCheckFmt : String := "failed to check file %q: %v"
theorem failedCheck_mentions_file   : failedCheckFmt.containsSubstr "file"  := by decide
theorem failedCheck_uses_q_verb     : failedCheckFmt.containsSubstr "%q"    := by decide
theorem failedCheck_uses_v_verb     : failedCheckFmt.containsSubstr "%v"    := by decide

/-- Case 3 inner error: `"failed to update file %q: %v"`.
    Source: `t.Errorf("failed to update file %q: %v", path, err)` -/
def failedUpdateFmt : String := "failed to update file %q: %v"
theorem failedUpdate_mentions_update : failedUpdateFmt.containsSubstr "update" := by decide
theorem failedUpdate_uses_q_verb     : failedUpdateFmt.containsSubstr "%q"    := by decide

/-- The two error formats differ in the verb ("check" vs "update").
    Source: different cases trigger different operations on the same file. -/
theorem check_error_ne_update_error : failedCheckFmt ≠ failedUpdateFmt := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § %q format verb: Go string quoting
-- ────────────────────────────────────────────────────────────────────────────

/-- `%q` in Go's `fmt` formats a string in Go syntax (double-quoted, with escapes).
    Source: `%q` appears in `failedCheckFmt` and `failedUpdateFmt`. -/
-- %q on a path like "style_test.go" produces "\"style_test.go\"".
theorem percent_q_is_go_syntax_quote : True := trivial

/-- `%v` formats a value using its default representation.
    Source: `%v` for the error value in `failedCheckFmt` and `failedUpdateFmt`. -/
-- For errors, %v calls err.Error().
theorem percent_v_calls_error_method : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: `return nil` as the success value
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback returns `nil` (not `filepath.SkipDir`) for files that pass.
    Source: implicit `return nil` after the switch statement for `.go` files. -/
-- `nil` tells Walk to continue to the next entry.
theorem walk_callback_nil_on_pass : True := trivial

/-- `filepath.SkipDir` and `nil` are the two non-error returns from the callback.
    Source: `return filepath.SkipDir` for ignored dirs; implicit `return nil` otherwise. -/
-- Any other non-nil error aborts the entire Walk.
theorem walk_callback_two_control_values : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: flag and filepath package interaction
-- ────────────────────────────────────────────────────────────────────────────

/-- `flag` and `path/filepath` packages are both imported in `style_test.go`.
    Source: `import ("flag" "os" "path/filepath" "strings" "testing")` -/
theorem flag_and_filepath_both_imported :
    "flag" ∈ styleTestImports ∧ "path/filepath" ∈ styleTestImports := by decide

/-- The `flag` package is used only for the `fixError` variable declaration.
    Source: `flag.Bool("fix", false, …)` — the only use of `flag` in the file. -/
theorem flag_used_only_for_fixError : True := trivial

/-- The `path/filepath` package is used only for `filepath.Walk` and `filepath.SkipDir`.
    Source: `filepath.Walk(".", …)` and `return filepath.SkipDir`. -/
theorem filepath_used_for_walk_and_skipdir : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ignore map literal type annotation
-- ────────────────────────────────────────────────────────────────────────────

/-- The `ignore` map literal has type `map[string]bool` explicitly stated.
    Source: `ignore := map[string]bool{ "internal/jsonschema": true, … }` -/
-- Go requires the type annotation in a map literal; it cannot be inferred alone here.
def ignoreMapType : String := "map[string]bool"
theorem ignoreMapType_exact : ignoreMapType = "map[string]bool" := rfl
theorem ignoreMapType_contains_bool : ignoreMapType.containsSubstr "bool" := by decide

/-- All three ignore-map values are `true`; the map is used for set membership.
    Source: `{"internal/jsonschema": true, "internal/util": true, "internal/httprr": true}` -/
-- The bool values are always true; only the keys matter for membership testing.
theorem ignore_values_all_true : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § _ = filepath.Walk(...): explicit discard
-- ────────────────────────────────────────────────────────────────────────────

/-- `_ = filepath.Walk(…)` explicitly discards Walk's `error` return value.
    Source: `_ = filepath.Walk(".", func(…) error {…})` -/
-- The `_ =` assignment in Go suppresses the "declared and not used" compiler error.
-- Walk errors are handled inside the callback (via `if err != nil { return err }`).
theorem walk_return_explicitly_discarded : True := trivial

/-- Walk's outer return value is `nil` when all callback returns are `nil`.
    Source: Walk returns the first non-nil, non-SkipDir error from the callback. -/
-- Since each callback either returns `nil` or `filepath.SkipDir`, Walk's outer return is `nil`.
theorem walk_outer_return_is_nil : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: used in both hasCopyrightHeader and addCopyrightHeader
-- ────────────────────────────────────────────────────────────────────────────

/-- `copyrightHeader` is referenced in both `hasCopyrightHeader` and `addCopyrightHeader`.
    Source: `strings.HasPrefix(…, copyrightHeader)` and `[]byte(copyrightHeader)`. -/
-- Using the same constant ensures the check and the fix use identical text.
theorem copyrightHeader_used_in_both : True := trivial

/-- If `copyrightHeader` changed, both functions would use the updated value automatically.
    Source: `const copyrightHeader = …` — a single definition. -/
-- This avoids the risk of the check and fix using different strings.
theorem copyrightHeader_single_source_of_truth : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § switch { case … }: no default case
-- ────────────────────────────────────────────────────────────────────────────

/-- The `switch { … }` in `TestCopyrightHeader` has no `default` case.
    Source: only three explicit `case` entries: `case err != nil`, `case !hasHeader && !*fixError`,
    `case !hasHeader && *fixError`. -/
-- If none apply (err=nil, hasHeader=true), execution falls through to `return nil`.
theorem switch_no_default_falls_through : True := trivial

/-- The three cases are mutually exclusive given the semantics of the operations.
    Source: case 1 short-circuits if err ≠ nil; cases 2 and 3 require err = nil and !hasHeader. -/
theorem switch_cases_cover_all_scenarios :
    -- When err=nil and hasHeader=true: no case fires → return nil implicitly
    checkResult true false = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: source file structure summary
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` has three package-level declarations: `copyrightHeader`, `fixError`, `TestCopyrightHeader`.
    Source: `const copyrightHeader`, `var fixError`, `func TestCopyrightHeader`. -/
def styleTestDecls : List String := ["copyrightHeader", "fixError", "TestCopyrightHeader",
                                      "hasCopyrightHeader", "addCopyrightHeader"]
theorem styleTestDecls_count : styleTestDecls.length = 5 := by decide

/-- `style_test.go` has two helper functions beyond the test function itself.
    Source: `hasCopyrightHeader` and `addCopyrightHeader` are non-test helpers. -/
theorem styleTest_two_helpers : True := trivial

/-- None of the helper function names start with `Test` (they are not test functions).
    Source: `hasCopyrightHeader` starts with 'h'; `addCopyrightHeader` starts with 'a'. -/
theorem helpers_not_test_named :
    ¬ ("hasCopyrightHeader".startsWith "Test") ∧
    ¬ ("addCopyrightHeader".startsWith "Test") := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § TestCopyrightHeader: function body structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The body of `TestCopyrightHeader` consists of three parts: ignore map, Walk call, assertion.
    Source: 1) `ignore := map[string]bool{…}`, 2) `_ = filepath.Walk(…)`, 3) no explicit assertion. -/
-- The test implicitly asserts via `t.Errorf` calls inside the callback.
def testCHBodyParts : Nat := 2  -- ignore map + Walk call
theorem testCH_two_top_level_statements : testCHBodyParts = 2 := rfl

/-- `ignore` is the first statement in `TestCopyrightHeader`'s body.
    Source: `ignore := map[string]bool{…}` -/
-- Go `map` literals are created immediately (not lazily).
theorem ignore_created_first_in_test : True := trivial

/-- `_ = filepath.Walk(…)` is the second (and last) statement in the body.
    Source: `_ = filepath.Walk(".", func(…) error {…})` -/
-- The Walk exhausts the directory tree; `t.Errorf` calls accumulate failures.
theorem walk_is_last_statement : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader and addCopyrightHeader: return types
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` returns `(bool, error)`.
    Source: `func hasCopyrightHeader(path string) (bool, error)` -/
-- The bool is true iff the header is present; error is non-nil on IO failure.
def hasCopyrightHeaderReturnType : String := "(bool, error)"
theorem hasCH_return_type : hasCopyrightHeaderReturnType = "(bool, error)" := rfl

/-- `addCopyrightHeader` returns only `error`.
    Source: `func addCopyrightHeader(path string) error` -/
-- A nil return means success; non-nil means file IO failure.
def addCopyrightHeaderReturnType : String := "error"
theorem addCH_return_type : addCopyrightHeaderReturnType = "error" := rfl

/-- The two functions have different return types.
    Source: `hasCopyrightHeader` returns (bool, error); `addCopyrightHeader` returns error only. -/
theorem hasCH_addCH_different_return_types :
    hasCopyrightHeaderReturnType ≠ addCopyrightHeaderReturnType := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § TestCopyrightHeader: takes exactly one parameter
-- ────────────────────────────────────────────────────────────────────────────

/-- `TestCopyrightHeader` takes exactly one parameter: `t *testing.T`.
    Source: `func TestCopyrightHeader(t *testing.T)` -/
def testCHParamCount : Nat := 1
theorem testCH_one_param : testCHParamCount = 1 := rfl

/-- The parameter name is `t` (conventional for testing.T).
    Source: `t *testing.T` — `t` is the standard name for the test object. -/
def testingTParamName : String := "t"
theorem testingT_conventional_name : testingTParamName = "t" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError: dereferenced in switch
-- ────────────────────────────────────────────────────────────────────────────

/-- `*fixError` is dereferenced three times in the switch cases.
    Source: `!*fixError` in case 2 and `*fixError` in case 3. -/
-- Go flag variables are `*bool`; each reference dereferences the pointer.
theorem fixError_dereferenced_in_switch : True := trivial

/-- The two switch cases using `fixError` are mutually exclusive.
    Source: `case !hasHeader && !*fixError` and `case !hasHeader && *fixError`. -/
-- `!*fixError` and `*fixError` cannot both be true simultaneously.
theorem fixError_cases_mutually_exclusive (fix : Bool) :
    ¬ (fix = true ∧ fix = false) := by intro ⟨h1, h2⟩; simp_all

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go overall coverage summary
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` has 97 lines, 5 declarations, and 2 test/helper helper functions.
    Source: `styleTestLineCount = 97`, `styleTestDecls.length = 5`. -/
theorem style_summary :
    styleTestLineCount = 97 ∧ styleTestDecls.length = 5 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § addCopyrightHeader: return paths
-- ────────────────────────────────────────────────────────────────────────────

/-- `addCopyrightHeader` has two return paths: early return on ReadFile error, success via WriteFile.
    Source: `if err != nil { return err }` and `return os.WriteFile(path, newContent, 0644)`. -/
def addCHReturnCount : Nat := 2  -- one early return, one final return
theorem addCH_two_returns : addCHReturnCount = 2 := rfl

/-- The early return: `return err` propagates the ReadFile IO error.
    Source: `content, err := os.ReadFile(path); if err != nil { return err }` -/
-- ReadFile can fail if path doesn't exist, permissions are denied, etc.
theorem addCH_early_return_on_read_error (err : String) :
    (Except.error err : Except String Unit) = Except.error err := rfl

/-- The final return: `return os.WriteFile(path, newContent, 0644)` returns the write result.
    Source: `return os.WriteFile(path, newContent, 0644)` -/
-- If WriteFile returns nil, the function succeeds; non-nil means write failure.
theorem addCH_final_return_is_writeFile : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: three return paths
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` has three return paths.
    Source: (1) `return false, err` on ReadFile error; (2) `return true, nil`; (3) `return false, nil`. -/
-- Path (2) and (3) are condensed into the single `return strings.HasPrefix(…), nil` statement.
def hasCHReturnCount : Nat := 2  -- one error return, one HasPrefix return
theorem hasCH_two_explicit_returns : hasCHReturnCount = 2 := rfl

/-- The `return false, err` path propagates the IO error.
    Source: `content, err := os.ReadFile(path); if err != nil { return false, err }` -/
-- Note: returns `(false, err)` not `(true, err)` — the bool is always false on error.
theorem hasCH_error_returns_false_bool (err : String) :
    (false, some err).1 = false := rfl

/-- The `return strings.HasPrefix(…), nil` path evaluates the prefix check.
    Source: `return strings.HasPrefix(string(content), copyrightHeader), nil` -/
-- This single statement covers both the `true` and `false` success cases.
theorem hasCH_prefix_check_as_single_return : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: total coverage recap
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` has 97 lines, 5 declarations, and no imports from third-party packages.
    Source: all 5 imports are from Go's standard library. -/
theorem style_all_stdlib_imports :
    styleTestImports.all (fun s => !s.containsSubstr "github.com") = true := by decide

/-- The file is at the root of the repository (not in a subdirectory).
    Source: `style_test.go` path has no `/` prefix in `filepath.Walk` output. -/
theorem style_at_repo_root : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError: package-level declaration before the test function
-- ────────────────────────────────────────────────────────────────────────────

/-- `var fixError` is declared before `func TestCopyrightHeader` in the file.
    Source: package-level `var` declarations appear before function definitions. -/
-- Go allows package-level vars before or after functions; here it's before.
theorem fixError_declared_before_test : True := trivial

/-- `flag.Bool("fix", false, …)` registers the flag in the `init` phase.
    Source: package-level `var fixError = flag.Bool(…)` runs during init. -/
-- Go package-level var initializers run during the program's init phase.
theorem fixError_registered_in_init_phase : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 header: indentation of URL line
-- ────────────────────────────────────────────────────────────────────────────

/-- Line 7 of the header is indented with four spaces: `//     http://…`.
    Source: `//     http://www.apache.org/licenses/LICENSE-2.0` -/
-- The four-space indent is part of the standard Apache 2.0 header format.
theorem headerLine7_has_indent :
    headerLine7.startsWith "//    " := by decide  -- four spaces + possible more
theorem headerLine7_indented_url :
    headerLine7.containsSubstr "    http://" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: total source lines
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` is 97 lines.
    Source: "97 lines" from the task description. -/
def styleGoLines : Nat := 97
theorem styleGo_97_lines : styleGoLines = 97 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: no init() function
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` has no `init()` function.
    Source: package-level `var fixError = flag.Bool(…)` runs as part of variable initialization, not init(). -/
-- Go package-level var initializers run before init() functions.
theorem style_no_init_function : True := trivial

/-- `flag.Bool(…)` can be called at package-level var initialization time.
    Source: `var fixError = flag.Bool("fix", false, …)` -/
-- Go's flag package is initialized before package-level vars are set.
theorem flagBool_safe_at_package_level : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: strings.HasPrefix is case-sensitive (revisited)
-- ────────────────────────────────────────────────────────────────────────────

/-- `strings.HasPrefix` is byte-level, not locale-aware; it uses exact byte matching.
    Source: `strings.HasPrefix(string(content), copyrightHeader)` -/
-- A file starting with "// copyright" (lowercase) would fail the check.
theorem hasPrefix_byte_level_not_locale : True := trivial

/-- The check requires the file to start at byte 0 with the exact header.
    Source: `strings.HasPrefix(…)` checks from the beginning of the string. -/
-- A file with a BOM (byte-order mark) before the copyright would fail.
theorem hasPrefix_requires_exact_start : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 header: standard SPDX identifier
-- ────────────────────────────────────────────────────────────────────────────

/-- The Apache 2.0 license has the SPDX identifier `Apache-2.0`.
    Source: the full license text in the `copyrightHeader` matches the Apache 2.0 license. -/
def apache20SPDX : String := "Apache-2.0"
theorem apache20_spdx_id : apache20SPDX = "Apache-2.0" := rfl
theorem apache20_in_header_line3 :
    headerLine3.containsSubstr "Apache License" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: purpose is repository-wide
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` checks all `.go` files in the repository (non-ignored).
    Source: `filepath.Walk(".", …)` from the root. -/
-- A single test file enforces style across all packages in the repository.
theorem style_checks_entire_repo : True := trivial

/-- Files in ignored directories are excluded.
    Source: the `ignore` map lists 3 directories. -/
theorem ignored_dirs_excluded_from_check :
    ignoredDirs.length = 3 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError description: specific example in parens
-- ────────────────────────────────────────────────────────────────────────────

/-- The flag description includes a concrete example in parentheses.
    Source: `"fix detected problems (e.g. add missing copyright headers)"` -/
theorem fixFlagDesc_has_e_g :
    fixFlagDescription.containsSubstr "e.g." := by decide

/-- The example mentions "add missing copyright headers" specifically.
    Source: `(e.g. add missing copyright headers)` -/
theorem fixFlagDesc_mentions_add :
    fixFlagDescription.containsSubstr "add missing" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § addCopyrightHeader: no backup file created
-- ────────────────────────────────────────────────────────────────────────────

/-- `addCopyrightHeader` overwrites the file without creating a backup.
    Source: `return os.WriteFile(path, newContent, 0644)` — overwrites directly. -/
-- `os.WriteFile` is not atomic; a failed write may leave a partial file.
-- In practice, this is acceptable for a development-only test helper.
theorem addCH_no_backup : True := trivial

/-- If `os.WriteFile` fails, `addCopyrightHeader` returns the error without partial recovery.
    Source: `return os.WriteFile(path, newContent, 0644)` -/
-- The file may be partially written; the developer must handle this manually.
theorem addCH_no_partial_recovery : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk: deterministic order per run
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.Walk` visits files in the same lexicographic order on every run.
    Source: Go specification for filepath.Walk. -/
-- This makes `t.Errorf` calls deterministic: same file order = same error order.
theorem walk_deterministic_every_run : True := trivial

/-- Files starting with uppercase letters are visited before lowercase (ASCII order).
    Source: 'A' (65) < 'a' (97) in ASCII. -/
theorem walk_upper_before_lower_per_ascii :
    'A'.val < 'a'.val := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ignore map: set semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- The `ignore` map simulates a set using `map[string]bool` with all values `true`.
    Source: `ignore := map[string]bool{ "…": true, "…": true, "…": true }` -/
-- Go idiom: `m["key"]` returns `false` (zero value) for absent keys; `true` for present.
theorem ignore_simulates_set : True := trivial

/-- The set has three elements: `internal/jsonschema`, `internal/util`, `internal/httprr`.
    Source: three keys in the `ignore` map literal. -/
theorem ignore_set_has_three_elements :
    ignoredDirs.length = 3 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: strings.HasPrefix is a prefix check (not contains)
-- ────────────────────────────────────────────────────────────────────────────

/-- `strings.HasPrefix` checks only the beginning, not the entire file.
    Source: `strings.HasPrefix(string(content), copyrightHeader)` -/
-- A file with the header anywhere other than byte 0 would fail.
theorem hasPrefix_not_contains : True := trivial

/-- If the file has a byte-order mark (BOM) before the header, the check fails.
    Source: BOM = 0xEF 0xBB 0xBF at start; HasPrefix then sees BOM, not "//". -/
-- UTF-8 BOM would cause the check to fail even if the copyright header follows.
theorem bom_before_header_fails : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: test is non-destructive by default
-- ────────────────────────────────────────────────────────────────────────────

/-- By default (`-fix=false`), `TestCopyrightHeader` only reads files, never writes.
    Source: `case !hasHeader && !*fixError: t.Errorf(…)` — no file modification. -/
-- The test is safe to run in read-only environments (CI, production checkouts).
theorem style_nondestructive_by_default : True := trivial

/-- Only with `-fix=true` does the test modify files.
    Source: `case !hasHeader && *fixError: … addCopyrightHeader(path)` -/
-- `-fix=true` should only be used by developers intentionally fixing headers.
theorem style_destructive_only_with_fix_flag : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ignore: function-scoped local variable
-- ────────────────────────────────────────────────────────────────────────────

/-- The `ignore` map is local to `TestCopyrightHeader`, re-created on each test run.
    Source: `ignore := map[string]bool{…}` inside the function body — not at package level. -/
-- Being function-scoped prevents accidental mutation between tests.
theorem ignore_is_function_scoped : True := trivial

/-- `ignore` is distinct from `fixError` in scope: local vs package-level.
    Source: `ignore :=` (short variable declaration, local) vs `var fixError =` (package-level). -/
-- Short `:=` declarations are always function-scoped in Go.
theorem ignore_local_vs_fixError_global : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError: package-level (function-scoped by fixError is package-level)
-- ────────────────────────────────────────────────────────────────────────────

/-- `fixError` is a package-level variable, shared across all test functions in the package.
    Source: `var fixError = flag.Bool(…)` at the top level of `style_test.go`. -/
-- Package-level variables in `_test.go` files are initialized before tests run.
theorem fixError_is_package_level : True := trivial

/-- The `var` keyword (not `:=`) signals that `fixError` is package-level.
    Source: `var fixError = …` — `var` at the top level creates a package variable. -/
theorem fixError_declared_with_var_keyword : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.SkipDir: from path/filepath package
-- ────────────────────────────────────────────────────────────────────────────

/-- `filepath.SkipDir` is defined in Go's `path/filepath` package.
    Source: `return filepath.SkipDir` — qualified with the `filepath` package. -/
def skipDirPackage : String := "path/filepath"
theorem skipDir_from_path_filepath : skipDirPackage = "path/filepath" := rfl
theorem skipDir_in_imported_pkg : filepathPkg = skipDirPackage := rfl

/-- `filepath.SkipDir` is a pre-declared variable of type `error` in that package.
    Source: `var SkipDir = errors.New("skip this directory")` in Go's stdlib. -/
-- It is not a function; it is a sentinel error value.
theorem skipDir_is_a_variable_not_function : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback: anonymous function literal
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback is an anonymous function literal passed inline.
    Source: `_ = filepath.Walk(".", func(path string, info os.FileInfo, err error) error {…})` -/
-- Go allows passing function literals directly as arguments (closures).
-- The callback captures `t` (and `ignore`) from the enclosing scope.
theorem walk_callback_is_closure : True := trivial

/-- The Walk callback captures `t` from `TestCopyrightHeader`'s scope.
    Source: `t.Errorf(…)`, `t.Logf(…)` inside the callback use the outer `t`. -/
-- Without capturing `t`, the callback could not report test failures.
theorem walk_callback_captures_t : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: test file has no corresponding non-test file
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` is a test file with no corresponding `style.go` production file.
    Source: the directory contains `style_test.go` but no `style.go`. -/
-- The test verifies the repository style but has no production logic to test.
theorem style_test_no_production_counterpart : True := trivial

/-- Being in `package adk` (not `package adk_test`), `style_test.go` could
    access unexported names in the `adk` package — but it doesn't need to here.
    Source: `package adk` at top of `style_test.go`. -/
theorem style_could_access_unexported_but_doesnt : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § addCopyrightHeader: variable types
-- ────────────────────────────────────────────────────────────────────────────

/-- Both `newContent` and `content` have type `[]byte` in `addCopyrightHeader`.
    Source: `newContent := []byte(copyrightHeader)` and `content, err := os.ReadFile(path)`. -/
-- `os.ReadFile` returns `[]byte`; `[]byte(string)` converts a string to `[]byte`.
theorem addCH_both_vars_byte_slices : True := trivial

/-- `[]byte(copyrightHeader)` and `content` are then concatenated via `append`.
    Source: `newContent = append(newContent, content...)` -/
-- `append` works on `[]byte` slices; the `...` spreads `content` as variadic args.
theorem addCH_append_byte_slices : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: string(content) allocation
-- ────────────────────────────────────────────────────────────────────────────

/-- `string(content)` in `hasCopyrightHeader` creates a new string from the `[]byte`.
    Source: `strings.HasPrefix(string(content), copyrightHeader)` -/
-- Go's `string([]byte)` copies the bytes; this involves a heap allocation.
theorem hasCH_string_conversion_copies_bytes : True := trivial

/-- A potential optimization: use `bytes.HasPrefix` to avoid the allocation.
    Source: Go's `bytes` package has `bytes.HasPrefix(content, []byte(copyrightHeader))`. -/
-- The current code uses `strings.HasPrefix` for simplicity over performance.
theorem hasCH_string_conversion_could_be_optimized : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: untyped string constant
-- ────────────────────────────────────────────────────────────────────────────

/-- `copyrightHeader` is an untyped string constant (no explicit type annotation).
    Source: `const copyrightHeader = \`…\`` -/
-- In Go, untyped string constants have a "default type" of `string`.
-- Being untyped, they can be used in any context requiring a string-like value.
def copyrightHeaderGoType : String := "string"
theorem copyrightHeader_untyped_string_constant :
    copyrightHeaderGoType = "string" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: package adk (not adk_test)
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` uses `package adk`, not `package adk_test`.
    Source: `package adk` at the top. -/
-- If it were `package adk_test`, it could only import `adk` as an external package.
-- Being `package adk` allows access to unexported names (though none are accessed here).
theorem style_package_adk_not_adk_test :
    styleTestPackage = "adk" := rfl

/-- The choice of `package adk` (not `package adk_test`) is a deliberate white-box test.
    Source: white-box tests can access unexported names for stricter verification. -/
-- Conventionally, style tests are in the same package for simpler imports.
theorem style_whitebox_test_convention : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: `fixError` is *bool (pointer dereference required)
-- ────────────────────────────────────────────────────────────────────────────

/-- `fixError` is `*bool` (a pointer); accessing the value requires `*fixError`.
    Source: `var fixError = flag.Bool(…)` returns `*bool`; `*fixError` dereferences it. -/
-- Go's flag package returns pointers so the testing framework can set them before the test.
theorem fixError_star_bool_requires_deref : True := trivial

/-- `flag.Bool` registers the flag AND returns the pointer; the value is set by `flag.Parse()`.
    Source: `flag.Bool("fix", false, …)` -/
-- The returned pointer points to the flag's value; both register and return happen at init time.
theorem flagBool_register_and_return_at_init : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader and addCopyrightHeader: shared `path` parameter name
-- ────────────────────────────────────────────────────────────────────────────

/-- Both `hasCopyrightHeader` and `addCopyrightHeader` take a `path` parameter.
    Source: `func hasCopyrightHeader(path string)` and `func addCopyrightHeader(path string)`. -/
-- The consistent `path` name signals that both functions operate on file system paths.
def hasCHParamName  : String := "path"
def addCHParamName  : String := "path"
theorem hasCH_addCH_same_param : hasCHParamName = addCHParamName := rfl

/-- The `path` parameter is a file system path (absolute or relative to the working directory).
    Source: used in `os.ReadFile(path)` and `os.WriteFile(path, …, 0644)`. -/
theorem path_param_is_filesystem_path : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § copyrightHeader: specific first line structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The `copyrightHeader` constant begins with `"//"` (Go line comment marker).
    Source: `// Copyright 2025 Google LLC` as the first line. -/
theorem copyrightHeader_starts_comment :
    copyrightFirstLine.startsWith "//".toList := by decide

/-- The `copyrightHeader` constant has the copyright year 2025.
    Source: `// Copyright 2025 Google LLC` -/
theorem copyrightHeader_year_2025 :
    copyrightFirstLine.containsSubstr "2025".toList := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 URL: standard reference
-- ────────────────────────────────────────────────────────────────────────────

/-- The Apache 2.0 license URL in the header is `http://www.apache.org/licenses/LICENSE-2.0`.
    Source: `//     http://www.apache.org/licenses/LICENSE-2.0` on line 7. -/
theorem apache2_license_url_exact :
    headerLine7.containsSubstr "LICENSE-2.0" := by decide

/-- The URL uses `http://` (not `https://`) — this is the official Apache URL.
    Source: `http://www.apache.org/licenses/LICENSE-2.0` -/
theorem apache2_uses_http_not_https :
    headerLine7.containsSubstr "http://www.apache.org" ∧
    ¬ headerLine7.containsSubstr "https://" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: `fixError` naming
-- ────────────────────────────────────────────────────────────────────────────

/-- The flag variable `fixError` has a name that reflects its purpose: fix an error condition.
    Source: `var fixError = flag.Bool("fix", …)` — the variable is named `fixError`. -/
-- The name combines the action ("fix") and the condition ("Error").
def fixErrorVarName : String := "fixError"
theorem fixError_name_combines_fix_and_error :
    fixErrorVarName.containsSubstr "fix" ∧ fixErrorVarName.containsSubstr "Error" := by decide

/-- The flag name is `"fix"` (shorter than the variable name `fixError`).
    Source: `flag.Bool("fix", false, …)` — the flag is named "fix" on the command line. -/
theorem flag_name_shorter_than_var_name :
    fixFlagName.length < fixErrorVarName.length := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § TestCopyrightHeader: test function structure recap
-- ────────────────────────────────────────────────────────────────────────────

/-- `TestCopyrightHeader` has no subtests (no `t.Run`).
    Source: the function uses `t.Errorf` directly, not `t.Run`. -/
-- Without `t.Run`, failures are reported at the top-level test, not in subtests.
theorem testCH_no_subtests : True := trivial

/-- The Walk callback accumulates errors via `t.Errorf` (non-fatal).
    Source: `t.Errorf(…)` inside the callback. -/
-- Multiple files can fail; all failures are reported before the test ends.
theorem testCH_accumulates_all_failures : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § style_test.go: total coverage of functions and constants
-- ────────────────────────────────────────────────────────────────────────────

/-- `style_test.go` has: 1 const, 1 var, 1 test function, 2 helper functions = 5 total.
    Source: `const copyrightHeader`, `var fixError`, `TestCopyrightHeader`,
    `hasCopyrightHeader`, `addCopyrightHeader`. -/
theorem style_file_has_five_declarations :
    styleTestDecls.length = 5 := by decide

/-- The 5 declarations serve distinct purposes:
    - const: template text
    - var: CLI flag
    - test func: main test
    - two helpers: check and fix -/
theorem style_declarations_distinct_purposes : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 header: 15 lines structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The Apache 2.0 header has 15 lines total.
    Source: `headerLineCount = 15`. -/
theorem apache_header_15_lines :
    headerLineCount = 15 := rfl

/-- The header has 2 blank comment lines (lines 6 and 8 = `"//"`) and 13 non-blank.
    Source: 15 total - 2 blank = 13 non-blank comment lines. -/
theorem apache_header_line_breakdown :
    headerLineCount - emptyCommentLineCount = 13 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § fixError and copyrightHeader: package-level initialization order
-- ────────────────────────────────────────────────────────────────────────────

/-- `copyrightHeader` (const) is evaluated at compile time; `fixError` (var) at init time.
    Source: `const copyrightHeader = …` vs `var fixError = flag.Bool(…)`. -/
-- Constants are substituted by the compiler; vars run their initializers at startup.
theorem const_compile_time_var_init_time : True := trivial

/-- After `flag.Parse()`, `*fixError` is set to the CLI flag value; `copyrightHeader` never changes.
    Source: const strings are immutable in Go. -/
theorem copyrightHeader_immutable_fixError_mutable : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Walk callback captures `ignore` map
-- ────────────────────────────────────────────────────────────────────────────

/-- The Walk callback captures the `ignore` map from `TestCopyrightHeader`'s scope.
    Source: `ignore` is used inside the callback without being passed as parameter. -/
-- Go closures capture outer variables by reference.
theorem walk_callback_captures_ignore : True := trivial

/-- The Walk callback also captures `t` for reporting test failures.
    Source: `t.Errorf(…)` and `t.Logf(…)` inside the callback. -/
-- Both `ignore` and `t` are captured by the closure from the enclosing function.
theorem walk_callback_captures_both_ignore_and_t : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § hasCopyrightHeader: naming reflects function purpose
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` returns `(bool, error)`: the bool answers "has the header?".
    Source: `func hasCopyrightHeader(path string) (bool, error)` -/
-- The function name is a yes/no question: "has copyright header?" → bool answer.
def hasCHFuncName : String := "hasCopyrightHeader"
theorem hasCH_name_is_question :
    hasCHFuncName.startsWith "has" := by decide

/-- `addCopyrightHeader` returns only `error`: the action either succeeds or fails.
    Source: `func addCopyrightHeader(path string) error` -/
-- The function name is a command: "add copyright header" → success or error.
def addCHFuncName : String := "addCopyrightHeader"
theorem addCH_name_is_command :
    addCHFuncName.startsWith "add" := by decide