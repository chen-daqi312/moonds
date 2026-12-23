// PackageVersion: package adk, const Version = "0.1.0", BuildInfo alternative.
#include <string>
#include "moonds/adk/version.h"
#include "check.h"
using namespace moonds::adk;

int main() {
  // const Version = "0.1.0": value, non-empty, characters, length.
  CHECK(VersionStr == "0.1.0");
  CHECK(!VersionStr.empty());
  CHECK(std::string(VersionStr) == std::string{'0', '.', '1', '.', '0'});
  CHECK(VersionStr.size() == 5);
  // Semver components: 0.1.0, pre-1.0.
  CHECK(Version.major == 0);
  CHECK(Version.minor == 1);
  CHECK(Version.patch == 0);
  CHECK(Version.PreRelease());
  CHECK((Version == SemVer{0, 1, 0}));
  CHECK(Version.String() == VersionStr);
  // The string and the triple are the same version.
  auto parsed = ParseSemver(VersionStr);
  CHECK(parsed && *parsed == Version);
  // package adk.
  CHECK(kPackageName == "adk");
  // ParseSemver accepts exactly MAJOR.MINOR.PATCH (optional leading v).
  CHECK((ParseSemver("v1.2.3") == SemVer{1, 2, 3}));
  CHECK((ParseSemver("10.20.30") == SemVer{10, 20, 30}));
  CHECK(!ParseSemver(""));
  CHECK(!ParseSemver("1.2"));
  CHECK(!ParseSemver("1.2.3.4"));
  CHECK(!ParseSemver("01.2.3"));
  CHECK(!ParseSemver("1.2.x"));
  CHECK(!ParseSemver("1..3"));
  CHECK(!ParseSemver("99999999999.0.0"));
  // BuildInfo: an external, per-build value; two builds may differ.
  CHECK(ResolveVersion(std::string_view("v1.4.0")) == "v1.4.0");
  CHECK(ResolveVersion(std::string_view("v2.0.0")) != ResolveVersion(std::string_view("v1.4.0")));
  // Without a usable BuildInfo version the constant is used, stably.
  CHECK(ResolveVersion(std::nullopt) == "0.1.0");
  CHECK(ResolveVersion(std::string_view("")) == "0.1.0");
  CHECK(ResolveVersion(std::string_view("(devel)")) == "0.1.0");
  CHECK(ResolveVersion(std::nullopt) == ResolveVersion(std::nullopt));
  CHECK_EXIT("adk_version_test");
}
