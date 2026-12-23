// Port of adk.go: `package adk` and `const Version = "0.1.0"`.
#pragma once
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>

namespace moonds {
namespace adk {

// `package adk`: the Go package name.
inline constexpr std::string_view kPackageName = "adk";

// `const Version = "0.1.0"`: the wire string form.
inline constexpr std::string_view VersionStr = "0.1.0";

// Semantic version triple (major.minor.patch).
struct SemVer {
  unsigned major = 0;
  unsigned minor = 0;
  unsigned patch = 0;
  constexpr bool operator==(const SemVer& o) const noexcept {
    return major == o.major && minor == o.minor && patch == o.patch;
  }
  constexpr bool operator!=(const SemVer& o) const noexcept { return !(*this == o); }
  // Pre-1.0: under semver, breaking changes are still allowed.
  constexpr bool PreRelease() const noexcept { return major == 0; }
  std::string String() const {
    return std::to_string(major) + "." + std::to_string(minor) + "." + std::to_string(patch);
  }
};

// Parses "MAJOR.MINOR.PATCH" (an optional leading 'v' is accepted, as Go
// module versions carry one). Each part is one or more decimal digits with no
// leading zero unless it is exactly "0"; anything else is nullopt.
constexpr std::optional<SemVer> ParseSemver(std::string_view s) noexcept {
  if (!s.empty() && s[0] == 'v') s.remove_prefix(1);
  unsigned parts[3] = {0, 0, 0};
  std::size_t i = 0;
  for (int k = 0; k < 3; ++k) {
    std::size_t start = i;
    unsigned v = 0;
    while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
      unsigned d = static_cast<unsigned>(s[i] - '0');
      if (v > (4294967295u - d) / 10u) return std::nullopt;  // overflow
      v = v * 10u + d;
      ++i;
    }
    if (i == start) return std::nullopt;
    if (i - start > 1 && s[start] == '0') return std::nullopt;
    parts[k] = v;
    if (k < 2) {
      if (i >= s.size() || s[i] != '.') return std::nullopt;
      ++i;
    }
  }
  if (i != s.size()) return std::nullopt;
  return SemVer{parts[0], parts[1], parts[2]};
}

// `Version` as a structured triple: the compile-time constant, the same on
// every call.
inline constexpr SemVer Version{0, 1, 0};

static_assert(ParseSemver(VersionStr).has_value() && *ParseSemver(VersionStr) == Version,
              "VersionStr and Version must agree");

// The BuildInfo alternative: debug.ReadBuildInfo().Main.Version is set by the
// build and may differ between builds. When it is present and is a real
// version (not empty and not "(devel)", which `go build` writes for a main
// module built from source), it wins; otherwise the constant is used.
inline std::string ResolveVersion(std::optional<std::string_view> buildInfoMainVersion) {
  if (buildInfoMainVersion && !buildInfoMainVersion->empty() && *buildInfoMainVersion != "(devel)")
    return std::string(*buildInfoMainVersion);
  return std::string(VersionStr);
}

}  // namespace adk
}  // namespace moonds
