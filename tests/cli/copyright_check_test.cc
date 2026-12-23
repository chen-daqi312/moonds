// CopyrightHeaderCheck: header, detection/insertion, per-file decision, tree walk.
#include <unistd.h>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include "moonds/cli/copyright_check.h"
#include "../adk/check.h"
using namespace moonds::cli;
namespace fs = std::filesystem;

static void Write(const fs::path& p, const std::string& s) {
  fs::create_directories(p.parent_path());
  std::ofstream(p, std::ios::binary) << s;
}
static std::string Read(const fs::path& p) {
  std::ifstream in(p, std::ios::binary);
  std::stringstream b;
  b << in.rdbuf();
  return b.str();
}

int main() {
  const std::string& H = CopyrightHeader();
  // The header: 13 newline-terminated lines, Google LLC 2025, Apache 2.0.
  CHECK(CopyrightHeaderLines().size() == 13);
  CHECK(CopyrightHeaderLines()[0] == "// Copyright 2025 Google LLC");
  CHECK(CopyrightHeaderLines()[2] == "// Licensed under the Apache License, Version 2.0 (the \"License\");");
  std::string joined;
  for (const auto& l : CopyrightHeaderLines()) joined += l + "\n";
  CHECK(H == joined);
  CHECK(!H.empty() && H.back() == '\n');

  // hasCopyrightHeader is "has H as a prefix".
  CHECK(HasCopyrightHeader(H, H));
  CHECK(HasCopyrightHeader(H, H + "package adk\n"));
  CHECK(!HasCopyrightHeader(H, "package adk\n" + H));
  CHECK(!HasCopyrightHeader(H, H.substr(0, H.size() - 1)));
  CHECK(!HasCopyrightHeader(H, ""));
  CHECK(HasCopyrightHeader("", "anything"));
  // addCopyrightHeader: header ++ content; after it the header is present,
  // the content follows unchanged, length grows by exactly |H|.
  const std::string c = "package adk\n";
  const std::string added = AddCopyrightHeader(H, c);
  CHECK(HasCopyrightHeader(H, added));
  CHECK(added.substr(H.size()) == c);
  CHECK(added.size() == H.size() + c.size());

  // Per-file decision.
  ReadResult bad{false, "", "permission denied"};
  CHECK(std::holds_alternative<CheckTestError>(CheckFile(H, false, bad, "x.go")));
  CHECK(std::holds_alternative<CheckTestError>(CheckFile(H, true, bad, "x.go")));
  ReadResult good{true, H + c, ""};
  CHECK(std::holds_alternative<CheckOk>(CheckFile(H, false, good)));
  CHECK(std::holds_alternative<CheckOk>(CheckFile(H, true, good)));
  ReadResult missing{true, c, ""};
  CHECK(std::holds_alternative<CheckTestError>(CheckFile(H, false, missing, "x.go")));
  auto fixed = CheckFile(H, true, missing);
  CHECK(std::holds_alternative<CheckFixed>(fixed) && std::get<CheckFixed>(fixed).newContent == H + c);
  // The fix is idempotent: a fixed file passes the next run.
  ReadResult again{true, std::get<CheckFixed>(fixed).newContent, ""};
  CHECK(std::holds_alternative<CheckOk>(CheckFile(H, true, again)));
  // With -fix only read failures are test errors.
  for (const std::string& body : {std::string(), c, H.substr(0, 10), std::string("// Copyright 2024 Other\n")})
    CHECK(!std::holds_alternative<CheckTestError>(CheckFile(H, true, ReadResult{true, body, ""})));

  // Skip rules and the .go filter.
  CHECK(SkippedDir({"internal", "jsonschema"}));
  CHECK(SkippedDir({"internal", "jsonschema", "a", "b.go"}));
  CHECK(SkippedDir({"internal", "util", "x.go"}));
  CHECK(!SkippedDir({"internal", "cli", "x.go"}));
  CHECK(!SkippedDir({"jsonschema", "x.go"}));
  CHECK(IsGo({"style_test.go"}) && !SkippedDir({"style_test.go"}));
  CHECK(!IsGo({"README.md"}));
  CHECK(!IsGo({"go"}));
  CHECK(!IsGo({}));
  auto cf = CheckedFiles({{"a.go"}, {"internal", "util", "u.go"}, {"internal", "jsonschema", "j.go"}, {"b.txt"}, {"x", "y.go"}});
  CHECK(cf.size() == 2 && cf[0] == PathParts{"a.go"} && cf[1] == PathParts{"x", "y.go"});

  // The walk over a real tree (in a temp dir, never the source tree).
  fs::path root = fs::temp_directory_path() / ("moonds_copyright_" + std::to_string(::getpid()));
  fs::remove_all(root);
  Write(root / "ok.go", H + c);
  Write(root / "missing.go", c);
  Write(root / "notes.txt", "no header");
  Write(root / "internal" / "util" / "u.go", c);
  Write(root / "internal" / "jsonschema" / "deep" / "j.go", c);
  Write(root / "internal" / "cli" / "cmd.go", c);
  TreeReport r = CheckTree(root, false);
  CHECK(r.checked == 3);
  CHECK(r.errors.size() == 2 && r.fixed.empty());
  CHECK(Read(root / "missing.go") == c);  // no -fix: untouched
  r = CheckTree(root, true);
  CHECK(r.errors.empty() && r.fixed.size() == 2);
  CHECK(Read(root / "missing.go") == H + c);
  CHECK(Read(root / "internal" / "cli" / "cmd.go") == H + c);
  CHECK(Read(root / "internal" / "util" / "u.go") == c);  // skipped dirs untouched
  CHECK(Read(root / "internal" / "jsonschema" / "deep" / "j.go") == c);
  CHECK(Read(root / "notes.txt") == "no header");
  r = CheckTree(root, false);  // the fixed tree passes
  CHECK(r.errors.empty() && r.checked == 3);
  r = CheckTree(root / "absent", false);
  CHECK(r.errors.size() == 1);
  fs::remove_all(root);
  CHECK_EXIT("cli_copyright_check_test");
}
