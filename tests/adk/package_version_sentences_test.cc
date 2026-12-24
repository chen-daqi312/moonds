// Unit uc7d1330714, module PackageVersion (adk.go): one group per sentence
// of its "Source semantics".
#include <optional>
#include <string>
#include <string_view>

#include "../sentences.h"
#include "moonds/adk/version.h"

using namespace moonds::adk;

namespace {
sentences::Register s1("Version is a string constant \"0.1.0\".", [] {
  static_assert(VersionStr == "0.1.0", "const Version = \"0.1.0\"");
  SCHECK(std::string(VersionStr) == "0.1.0");
  SCHECK(VersionStr.size() == 5 && !VersionStr.empty());
  SCHECK((Version == SemVer{0, 1, 0}) && Version.String() == VersionStr);
  SCHECK(Version.PreRelease());
});
sentences::Register s2("Its intended consumers are unknown (TODO in source).", [] {
  // Nothing in moonds reads the constant for a purpose of its own: it is
  // only exposed. The one thing asked of it is that it is a usable version,
  // the same on every read.
  SCHECK(ParseSemver(VersionStr).has_value());
  SCHECK(ResolveVersion(std::nullopt) == ResolveVersion(std::nullopt));
  SCHECK(ResolveVersion(std::nullopt) == std::string(VersionStr));
});
sentences::Register s3("debug.ReadBuildInfo / BuildInfo.Main.Version is an alternative set by the build.", [] {
  SCHECK(ResolveVersion(std::string_view("v1.4.0")) == "v1.4.0");
  SCHECK(ResolveVersion(std::string_view("v1.4.0")) != ResolveVersion(std::string_view("v1.5.0")));
  SCHECK(ResolveVersion(std::string_view("(devel)")) == "0.1.0");  // built from source: no module version
  SCHECK(ResolveVersion(std::string_view("")) == "0.1.0");
});
sentences::Register s4("The Go package is \"adk\" (package declaration).", [] {
  static_assert(kPackageName == "adk", "package adk");
  SCHECK(std::string(kPackageName) == "adk");
});
}  // namespace

int main() {
  return sentences::run("package_version_sentences_test", 0
                        + 1
                        + 1
                        + 1
                        + 1
  );
}
