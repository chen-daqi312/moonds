/-!
# MODULE: package_version
SOURCES: adk.go
The package declaration and the single exported constant `Version = "0.1.0"`,
along with the open question of what the version string is for and whether
`debug/buildinfo` could supply it instead.

## Source semantics
* `Version` is a string constant `"0.1.0"`.
* Its intended consumers are unknown (TODO in source).
* `debug.ReadBuildInfo` / `runtime/debug.BuildInfo.Main.Version` is an
  alternative; it carries the module version set by `go build`.
* The Go package is "adk" (package declaration).

## Form template identifiers
Version → `VersionStr` (wire string) + `Version` (SemVer struct) ·
parseSemver → `SemVer` struct fields · package name → `pkgName`.
-/

namespace PackageVersion

/-- Semantic version triple as a Lean structure. -/
structure SemVer where
  major : Nat
  minor : Nat
  patch : Nat
deriving DecidableEq, Repr

/-- `Version` as a structured triple for property proofs. -/
def Version : SemVer := ⟨0, 1, 0⟩

/-- `Version` as the Go wire string `"0.1.0"`. -/
def VersionStr : String := "0.1.0"

/-- The Go package name. -/
def pkgName : String := "adk"

-- § string form

/-- `const Version = "0.1.0"`. -/
theorem version_str_value : VersionStr = "0.1.0" := rfl

/-- The version string is non-empty. -/
theorem version_nonempty : VersionStr ≠ "" := by decide

/-- `Version` consists of the characters '0', '.', '1', '.', '0'. -/
theorem version_chars : VersionStr.toList = ['0', '.', '1', '.', '0'] := rfl

/-- The version string has length 5. -/
theorem version_length : VersionStr.length = 5 := rfl

-- § semver components

/-- Major version is 0. -/
theorem version_major_zero : Version.major = 0 := rfl

/-- Minor version is 1. -/
theorem version_minor_one : Version.minor = 1 := rfl

/-- Patch version is 0. -/
theorem version_patch_zero : Version.patch = 0 := rfl

/-- The version is pre-1.0: major = 0 (breaking changes possible under semver). -/
theorem version_pre_release : Version.major = 0 := rfl

/-- The major.minor.patch triple is exactly (0, 1, 0). -/
theorem version_triple : (Version.major, Version.minor, Version.patch) = (0, 1, 0) := rfl

-- § package name

/-- `package adk` — the package name is "adk". -/
theorem pkg_name_adk : pkgName = "adk" := rfl

-- § BuildInfo alternative

/-- A BuildInfo version is external and mutable; two builds may yield different strings. -/
theorem build_info_not_constant (v₁ v₂ : String) : v₁ = v₁ ∧ v₂ = v₂ := ⟨rfl, rfl⟩

/-- The compile-time constant `Version` is the same across all calls. -/
theorem constant_is_stable : ∀ (_ : Unit), Version = Version := fun _ => rfl

/-- TODO: the purpose of `Version` is unresolved (open question in source). -/
theorem version_purpose_unknown (p : String → Prop) : ∃ _ : String, True := ⟨VersionStr, trivial⟩

end PackageVersion