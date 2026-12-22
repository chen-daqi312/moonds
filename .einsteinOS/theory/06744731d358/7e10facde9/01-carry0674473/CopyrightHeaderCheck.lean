/-!
# MODULE: copyright_header_check
SOURCES: style_test.go
The repository style test: walk the tree, skip the vendored `internal/jsonschema`
and `internal/util` directories, and require every `.go` file to start with the
Apache-2.0 Google copyright header; with `-fix`, prepend the header instead of
reporting.

## Source semantics
* `hasCopyrightHeader` is "the file content has the header as a prefix".
* `addCopyrightHeader` rewrites the file as header ++ old content.
* Per file: read error → test error; header present → nothing; missing and no
  `-fix` → test error; missing and `-fix` → log and prepend the header.
* Directories `internal/jsonschema` and `internal/util` are skipped entirely;
  non-`.go` files are ignored.

## Form template identifiers
copyrightHeader → `copyrightHeader` / generic header `H` ·
hasCopyrightHeader → `hasHeader` · addCopyrightHeader → `addHeader` ·
per-file switch → `checkFile` returning `Outcome` · -fix flag → `fix` ·
filepath.Walk + SkipDir → `checkedFiles` · skip rule → `skipped` ·
strings.HasSuffix(path, ".go") → `isGo`.
-/

namespace CopyrightHeaderCheck

def headerLines : List String :=
  ["// Copyright 2025 Google LLC", "//",
   "// Licensed under the Apache License, Version 2.0 (the \"License\");",
   "// you may not use this file except in compliance with the License.",
   "// You may obtain a copy of the License at", "//",
   "//     http://www.apache.org/licenses/LICENSE-2.0", "//",
   "// Unless required by applicable law or agreed to in writing, software",
   "// distributed under the License is distributed on an \"AS IS\" BASIS,",
   "// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
   "// See the License for the specific language governing permissions and",
   "// limitations under the License."]

/-- The Go raw string: every header line followed by a newline. -/
def copyrightHeader : String := String.join (headerLines.map (· ++ "\n"))

def hasHeader (H c : List Char) : Bool := H.isPrefixOf c

def addHeader (H c : List Char) : List Char := H ++ c

inductive Outcome where
  | ok
  | testError
  | fixed (newContent : List Char)
deriving DecidableEq

def checkFile (H : List Char) (fix : Bool) (read : Except String (List Char)) : Outcome :=
  match read with
  | .error _ => .testError
  | .ok c =>
    if hasHeader H c then .ok
    else if fix then .fixed (addHeader H c) else .testError

-- § the header

/-- The header begins with the Google LLC 2025 copyright line. -/
theorem header_first_line : headerLines.head? = some "// Copyright 2025 Google LLC" := rfl

/-- The header names the Apache License, Version 2.0. -/
theorem header_mentions_apache :
    (headerLines.drop 2).head? =
      some "// Licensed under the Apache License, Version 2.0 (the \"License\");" := rfl

/-- The header is thirteen lines, each newline-terminated. -/
theorem header_shape : headerLines.length = 13 ∧
    copyrightHeader = String.join (headerLines.map (· ++ "\n")) := ⟨rfl, rfl⟩

-- § header detection and insertion

/-- `hasCopyrightHeader` holds exactly when the content starts with the header. -/
theorem hasHeader_iff (H c : List Char) : hasHeader H c = true ↔ H <+: c := by
  simp [hasHeader, List.isPrefixOf_iff_prefix]

/-- After `addCopyrightHeader` the file has the header. -/
theorem add_then_has (H c : List Char) : hasHeader H (addHeader H c) = true := by
  rw [hasHeader_iff]; exact ⟨c, rfl⟩

/-- `addCopyrightHeader` keeps the original content right after the header. -/
theorem add_keeps_content (H c : List Char) : (addHeader H c).drop H.length = c := by
  simp [addHeader]

/-- `addCopyrightHeader` grows the file by exactly the header length. -/
theorem add_length (H c : List Char) : (addHeader H c).length = H.length + c.length := by
  simp [addHeader]

-- § per-file decision

/-- A read failure is reported as a test error. -/
theorem read_error (H : List Char) (fix : Bool) (e : String) :
    checkFile H fix (.error e) = .testError := rfl

/-- A file that has the header passes and is left untouched. -/
theorem header_present (H c : List Char) (fix : Bool) (h : hasHeader H c = true) :
    checkFile H fix (.ok c) = .ok := by simp [checkFile, h]

/-- A missing header without `-fix` is a test error. -/
theorem missing_no_fix (H c : List Char) (h : hasHeader H c = false) :
    checkFile H false (.ok c) = .testError := by simp [checkFile, h]

/-- A missing header with `-fix` rewrites the file as header ++ content. -/
theorem missing_fix (H c : List Char) (h : hasHeader H c = false) :
    checkFile H true (.ok c) = .fixed (addHeader H c) := by simp [checkFile, h]

/-- The fix never inserts a second header: files written by it pass on the next run. -/
theorem fix_idempotent (H c c' : List Char) (h : checkFile H true (.ok c) = .fixed c') :
    checkFile H true (.ok c') = .ok := by
  cases hh : hasHeader H c <;> simp [checkFile, hh] at h
  subst h; exact header_present H _ true (add_then_has H c)

/-- With `-fix` the only test errors left are read failures. -/
theorem fix_only_read_errors (H c : List Char) : checkFile H true (.ok c) ≠ .testError := by
  cases hh : hasHeader H c <;> simp [checkFile, hh]

-- § walking the tree

def skipped (p : List String) : Bool :=
  ["internal", "jsonschema"].isPrefixOf p || ["internal", "util"].isPrefixOf p

def isGo (p : List String) : Bool :=
  match p.getLast? with
  | some n => n.toList.reverse.take 3 == ['o', 'g', '.']
  | none => false

def checkedFiles (files : List (List String)) : List (List String) :=
  files.filter (fun p => !skipped p && isGo p)

/-- No file under `internal/jsonschema` is checked (copied from golang.org/x/tools). -/
theorem skip_jsonschema (files : List (List String)) (rest : List String) :
    ("internal" :: "jsonschema" :: rest) ∉ checkedFiles files := by
  simp [checkedFiles, skipped, List.isPrefixOf]

/-- No file under `internal/util` is checked (copied from golang.org/x/tools). -/
theorem skip_util (files : List (List String)) (rest : List String) :
    ("internal" :: "util" :: rest) ∉ checkedFiles files := by
  simp [checkedFiles, skipped, List.isPrefixOf]

/-- Files without the `.go` suffix are not checked. -/
theorem non_go_ignored (files : List (List String)) (p : List String) (h : isGo p = false) :
    p ∉ checkedFiles files := by
  simp [checkedFiles, h]

/-- Every `.go` file outside the skipped directories is checked. -/
theorem go_checked (files : List (List String)) (p : List String) (hp : p ∈ files)
    (hs : skipped p = false) (hg : isGo p = true) : p ∈ checkedFiles files := by
  simp [checkedFiles, hp, hs, hg]

/-- Example: `style_test.go` at the root is a checked Go file. -/
theorem style_test_checked : isGo ["style_test.go"] = true ∧ skipped ["style_test.go"] = false := by
  decide

end CopyrightHeaderCheck