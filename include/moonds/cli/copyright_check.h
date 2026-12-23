// Port of style_test.go: every Go source file must start with the Apache-2.0
// Google copyright header; with -fix the header is prepended instead.
#pragma once
#include <filesystem>
#include <fstream>
#include <iterator>
#include <sstream>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

namespace moonds {
namespace cli {

// The Go raw string: thirteen lines, each newline-terminated.
inline const std::vector<std::string>& CopyrightHeaderLines() {
  static const std::vector<std::string> lines = {
      "// Copyright 2025 Google LLC",
      "//",
      "// Licensed under the Apache License, Version 2.0 (the \"License\");",
      "// you may not use this file except in compliance with the License.",
      "// You may obtain a copy of the License at",
      "//",
      "//     http://www.apache.org/licenses/LICENSE-2.0",
      "//",
      "// Unless required by applicable law or agreed to in writing, software",
      "// distributed under the License is distributed on an \"AS IS\" BASIS,",
      "// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
      "// See the License for the specific language governing permissions and",
      "// limitations under the License.",
  };
  return lines;
}

inline const std::string& CopyrightHeader() {
  static const std::string h = [] {
    std::string s;
    for (const auto& l : CopyrightHeaderLines()) s += l + "\n";
    return s;
  }();
  return h;
}

// hasCopyrightHeader: the content has the header as a prefix.
inline bool HasCopyrightHeader(std::string_view header, std::string_view content) noexcept {
  return content.substr(0, header.size()) == header;
}

// addCopyrightHeader: header ++ old content.
inline std::string AddCopyrightHeader(std::string_view header, std::string_view content) {
  std::string out(header);
  out.append(content.data(), content.size());
  return out;
}

// The per-file decision.
struct CheckOk {};
struct CheckTestError {
  std::string msg;
};
struct CheckFixed {
  std::string newContent;
};
using CheckOutcome = std::variant<CheckOk, CheckTestError, CheckFixed>;

// A read: the file content, or the read error.
struct ReadResult {
  bool ok = true;
  std::string content;  // when ok
  std::string error;    // when !ok
};

// Read error -> test error; header present -> nothing; missing without fix
// -> test error; missing with fix -> rewrite as header ++ content.
inline CheckOutcome CheckFile(std::string_view header, bool fix, const ReadResult& read,
                              const std::string& path = std::string()) {
  if (!read.ok) return CheckTestError{"failed to read " + path + ": " + read.error};
  if (HasCopyrightHeader(header, read.content)) return CheckOk{};
  if (fix) return CheckFixed{AddCopyrightHeader(header, read.content)};
  return CheckTestError{path + " doesn't have the copyright header"};
}

// Path components relative to the repository root.
using PathParts = std::vector<std::string>;

// internal/jsonschema and internal/util are copied from golang.org/x/tools
// and are skipped entirely.
inline bool SkippedDir(const PathParts& p) {
  auto under = [&](const char* a, const char* b) { return p.size() >= 2 && p[0] == a && p[1] == b; };
  return under("internal", "jsonschema") || under("internal", "util");
}

// strings.HasSuffix(path, ".go").
inline bool IsGo(const PathParts& p) {
  if (p.empty()) return false;
  const std::string& n = p.back();
  return n.size() >= 3 && n.compare(n.size() - 3, 3, ".go") == 0;
}

inline std::vector<PathParts> CheckedFiles(const std::vector<PathParts>& files) {
  std::vector<PathParts> out;
  for (const auto& p : files)
    if (!SkippedDir(p) && IsGo(p)) out.push_back(p);
  return out;
}

// One reported problem (a test error) or one fix applied.
struct TreeReport {
  std::vector<std::string> errors;
  std::vector<std::string> fixed;  // relative paths rewritten by -fix
  std::size_t checked = 0;
};

// filepath.Walk over root: skipped directories are not descended into
// (SkipDir), non-.go files are ignored, every other file goes through
// CheckFile; with fix the missing header is written to the file.
inline TreeReport CheckTree(const std::filesystem::path& root, bool fix,
                            std::string_view header = CopyrightHeader()) {
  namespace fs = std::filesystem;
  TreeReport rep;
  std::error_code ec;
  fs::recursive_directory_iterator it(root, ec), end;
  if (ec) {
    rep.errors.push_back("failed to walk " + root.string() + ": " + ec.message());
    return rep;
  }
  for (; it != end; it.increment(ec)) {
    if (ec) {
      rep.errors.push_back("walk error: " + ec.message());
      break;
    }
    PathParts parts;
    for (const auto& c : fs::relative(it->path(), root)) parts.push_back(c.string());
    if (it->is_directory()) {
      if (SkippedDir(parts)) it.disable_recursion_pending();
      continue;
    }
    if (SkippedDir(parts) || !IsGo(parts)) continue;
    ++rep.checked;
    const std::string rel = fs::relative(it->path(), root).generic_string();
    ReadResult rr;
    std::ifstream in(it->path(), std::ios::binary);
    if (!in) {
      rr.ok = false;
      rr.error = "cannot open";
    } else {
      rr.content.assign(std::istreambuf_iterator<char>(in), std::istreambuf_iterator<char>());
      if (in.bad()) {
        rr.ok = false;
        rr.error = "read failed";
      }
    }
    CheckOutcome o = CheckFile(header, fix, rr, rel);
    if (auto* e = std::get_if<CheckTestError>(&o)) {
      rep.errors.push_back(e->msg);
    } else if (auto* f = std::get_if<CheckFixed>(&o)) {
      std::ofstream out(it->path(), std::ios::binary | std::ios::trunc);
      out << f->newContent;
      if (!out) rep.errors.push_back("failed to write " + rel);
      else rep.fixed.push_back(rel);
    }
  }
  return rep;
}

}  // namespace cli
}  // namespace moonds
