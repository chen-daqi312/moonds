/-!
# MODULE: participant_test_build
SOURCES: utils/pcTests/ParticipantTest/Makefile
The test's build: one source compiled in debug and release variants, each linked into its
own binary against the matching RTPS library. This module fixes the contract a CMake port
must reproduce (names, link libraries, object paths, goals).

## Source semantics
[S1] The debug binary is bin/<target>/ParticipantTestd and the release binary is bin/<target>/ParticipantTest.
[S2] The debug binary links the debug library (eprosimartpsd), the release binary the release library (eprosimartps), and both link boost_system and boost_thread.
[S3] Both variants compile with -std=c++0x.
[S4] Each source maps to one object per variant, at <outdir>/ParticipantTest/<variant>/<file name>.o, and debug and release objects never collide.
[S5] The output-directory path is sed-escaped by turning every '/' into '\/', so no unescaped '/' remains.
[S6] Each source directory is listed once (sort | uniq).
[S7] The ParticipantTest goal depends on the directory check and both binaries, and the directory check creates six directories.
[S8] The `all` goal names `Participant`, a target the file never defines, so `make all` fails (the port must point it at ParticipantTest).
[S9] `clean` removes every object and dependency file, and dependency files are included only when the goal is not `clean`.

## Form template identifiers
PARTICIPANTTEST_TARGET(_DEBUG) → binary; PARTICIPANTTEST_LIBS_* → libs; *_CFLAGS → cflags;
*_OBJS_* → objPath; PARTICIPANTTEST_SED_OUTPUT_DIR_* → sedEscape; *_SOURCES_DIRS → dedup;
checkParticipantTestDirectories → checkDirs; all → allPrereqs; clean → clean.
-/

namespace ParticipantTestBuild

inductive Variant | debug | release
  deriving DecidableEq, Repr

def binary (target : String) : Variant → List String
  | .debug => ["bin", target, "ParticipantTestd"]
  | .release => ["bin", target, "ParticipantTest"]

def libs : Variant → List String
  | .debug => ["eprosimartpsd", "boost_system", "boost_thread"]
  | .release => ["eprosimartps", "boost_system", "boost_thread"]

def cflags (base : List String) (_v : Variant) : List String := base ++ ["-std=c++0x"]

def variantDir : Variant → String
  | .debug => "debug"
  | .release => "release"

/-- Object path as components: `<outdir>/ParticipantTest/<variant>/<file>.o`. -/
def objPath (outdir : String) (v : Variant) (file : String) : List String :=
  [outdir, "ParticipantTest", variantDir v, file ++ ".o"]

-- § binaries and linking

/-- [S1] The two binaries' paths. -/
theorem binary_spec (t : String) :
    binary t .debug = ["bin", t, "ParticipantTestd"] ∧
    binary t .release = ["bin", t, "ParticipantTest"] := ⟨rfl, rfl⟩

/-- [S1] The two variants produce different binaries. -/
theorem binary_distinct (t : String) : binary t .debug ≠ binary t .release := by
  simp [binary]

/-- [S2] Each variant links its own RTPS library plus both boost libraries. -/
theorem libs_spec :
    libs .debug = ["eprosimartpsd", "boost_system", "boost_thread"] ∧
    libs .release = ["eprosimartps", "boost_system", "boost_thread"] := ⟨rfl, rfl⟩

/-- [S2] Both variants link boost_system and boost_thread. -/
theorem libs_boost (v : Variant) : "boost_system" ∈ libs v ∧ "boost_thread" ∈ libs v := by
  cases v <;> simp [libs]

/-- [S3] Both variants compile with -std=c++0x. -/
theorem cflags_std (base : List String) (v : Variant) : "-std=c++0x" ∈ cflags base v := by
  simp [cflags]

-- § objects

/-- [S4] The object path of the test source. -/
theorem objPath_example :
    objPath "./output" .debug "ParticipantTest.cpp" =
      ["./output", "ParticipantTest", "debug", "ParticipantTest.cpp.o"] := rfl

/-- [S4] Debug and release objects of the same source never collide. -/
theorem objPath_no_collision (o f : String) : objPath o .debug f ≠ objPath o .release f := by
  simp [objPath, variantDir]

/-- [S4] Distinct file names give distinct objects within a variant. -/
theorem objPath_injective (o : String) (v : Variant) (f g : String)
    (h : objPath o v f = objPath o v g) : f = g := by
  simp [objPath] at h; exact h

-- § sed escaping

def sedEscape : List Char → List Char
  | [] => []
  | c :: cs => if c = '/' then '\\' :: '/' :: sedEscape cs else c :: sedEscape cs

/-- Every '/' after the first character is immediately preceded by a backslash. -/
def Pre : List Char → Prop
  | [] => True
  | [_] => True
  | c :: d :: cs => (d = '/' → c = '\\') ∧ Pre (d :: cs)

/-- Escaped: no leading '/', and every other '/' follows a backslash. -/
def Escaped (xs : List Char) : Prop := xs.head? ≠ some '/' ∧ Pre xs

theorem sedEscape_head (cs : List Char) :
    ∀ d ds, sedEscape cs = d :: ds → d ≠ '/' := by
  intro d ds h
  cases cs with
  | nil => simp [sedEscape] at h
  | cons c cs =>
    unfold sedEscape at h
    split at h
    · simp at h; rw [← h.1]; decide
    · rename_i hc; simp at h; rw [← h.1]; exact hc

theorem pre_cons (c : Char) (xs : List Char) (hx : Pre xs)
    (hb : ∀ d ds, xs = d :: ds → d = '/' → c = '\\') : Pre (c :: xs) := by
  cases xs with
  | nil => trivial
  | cons d ds => exact ⟨hb d ds rfl, hx⟩

theorem sedEscape_pre (cs : List Char) : Pre (sedEscape cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    unfold sedEscape
    split
    · refine pre_cons _ _ (pre_cons _ _ ih ?_) (fun _ _ _ _ => rfl)
      intro d ds h hd; exact absurd hd (sedEscape_head cs d ds h)
    · refine pre_cons _ _ ih ?_
      intro d ds h hd; exact absurd hd (sedEscape_head cs d ds h)

/-- [S5] After escaping, no '/' is left unescaped. -/
theorem sedEscape_escaped (cs : List Char) : Escaped (sedEscape cs) := by
  refine ⟨?_, sedEscape_pre cs⟩
  cases h : sedEscape cs with
  | nil => simp
  | cons d ds => simp only [List.head?_cons, ne_eq, Option.some.injEq]; exact sedEscape_head cs d ds h

/-- [S5] The escaped form of the debug output directory. -/
theorem sedEscape_example :
    sedEscape "./output/ParticipantTest/debug".toList =
      ".\\/output\\/ParticipantTest\\/debug".toList := by decide

-- § source directories

def dedup : List String → List String
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup (xs : List String) (y : String) : y ∈ dedup xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    unfold dedup; split
    · rename_i h; rw [ih]; simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hy); exact ih.1 h; exact hy
    · simp [ih]

/-- [S6] Every source directory is listed once. -/
theorem dedup_nodup (xs : List String) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold dedup; split
    · exact ih
    · rename_i h; exact List.nodup_cons.2 ⟨h, ih⟩

/-- [S6] No directory is lost by deduplication. -/
theorem dedup_complete (xs : List String) : ∀ y ∈ xs, y ∈ dedup xs :=
  fun y hy => (mem_dedup xs y).2 hy

-- § goals

def definedTargets : List String :=
  ["ParticipantTest", "checkParticipantTestDirectories", "all", "clean"]

def participantTestPrereqs (t : String) : List (List String) :=
  [["checkParticipantTestDirectories"], binary t .debug, binary t .release]

def checkDirs (out t : String) : List (List String) :=
  [[out], [out, "ParticipantTest"], [out, "ParticipantTest", "debug"],
   [out, "ParticipantTest", "release"], ["bin"], ["bin", t]]

def allPrereqs : List String := ["Participant"]

/-- [S7] ParticipantTest depends on the directory check and both binaries. -/
theorem participantTest_prereqs (t : String) :
    ["checkParticipantTestDirectories"] ∈ participantTestPrereqs t ∧
    binary t .debug ∈ participantTestPrereqs t ∧ binary t .release ∈ participantTestPrereqs t := by
  simp [participantTestPrereqs]

/-- [S7] The directory check creates six directories. -/
theorem checkDirs_count (o t : String) : (checkDirs o t).length = 6 := rfl

/-- [S8] `all` names a target the file never defines. -/
theorem all_broken : ∃ p ∈ allPrereqs, p ∉ definedTargets :=
  ⟨"Participant", by decide, by decide⟩

-- § clean

def clean (objs deps files : List String) : List String :=
  files.filter (fun f => !(objs.contains f) && !(deps.contains f))

def includeDeps (goals : List String) : Bool := !(goals.contains "clean")

/-- [S9] After `clean`, no object or dependency file remains. -/
theorem clean_removes (objs deps files : List String) :
    ∀ f ∈ clean objs deps files, f ∉ objs ∧ f ∉ deps := by
  intro f hf
  simp [clean] at hf
  exact ⟨hf.2.1, hf.2.2⟩

/-- [S9] `clean` keeps every other file. -/
theorem clean_keeps (objs deps files : List String) (f : String) (hf : f ∈ files)
    (ho : f ∉ objs) (hd : f ∉ deps) : f ∈ clean objs deps files := by
  simp [clean, hf, ho, hd]

/-- [S9] Dependency files are included unless the goal is `clean`. -/
theorem includeDeps_spec : includeDeps ["clean"] = false ∧ includeDeps ["ParticipantTest"] = true := by
  decide

end ParticipantTestBuild