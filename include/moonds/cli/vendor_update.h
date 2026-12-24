// Port of internal/gen_test.go (theory module JsonSchemaVendorUpdate): the
// `go generate` hook that re-vendors `jsonschema` and `util` from
// golang.org/x/tools into `internal/`. moonds carries its own C++ ports of
// those packages, so this is the same procedure as a C++ tool: an in-memory
// model over a file tree (the theory's FS) and the same steps on disk.
#pragma once
#include <cstddef>
#include <filesystem>
#include <functional>
#include <string>
#include <utility>
#include <vector>

namespace moonds {
namespace cli {
namespace vendor {

// Path is a list of components, Content a list of tokens (theory: Path,
// Content); a file tree is the list of its files (theory: FS).
using Path = std::vector<std::string>;
using Content = std::vector<std::string>;
using File = std::pair<Path, Content>;
using FS = std::vector<File>;

// Result of one run (theory: Result): skipped (t.Skip), fatal with the tree
// left behind (log.Fatalf), or done with the new tree.
struct Result {
  enum Kind { kSkipped, kFatal, kDone };
  Kind kind = kSkipped;
  std::string msg;  // kFatal only
  FS fs;            // kFatal: the tree as it was left; kDone: the new tree
};

// The downloaded module cache: either an error or the module's files, by
// path inside the module (theory: Except String FS).
struct Download {
  bool ok = false;
  std::string err;
  FS cache;
  static Download Ok(FS c) { return Download{true, "", std::move(c)}; }
  static Download Fail(std::string e) { return Download{false, std::move(e), {}}; }
};

// Run is TestUpdateJSONSchema over the model (theory: run). Without
// update (the -update flag) it is skipped and the tree is not touched.
Result Run(bool update, const std::string& cwdBase, const Download& download, const FS& fs);

// The message log.Fatalf prints when run from anywhere but "internal".
inline constexpr const char* kWrongDirMsg = "This program must be run from the 'internal' directory.";

// under(d, p): p is inside top-level directory d.
bool Under(const std::string& d, const Path& p);
// os.RemoveAll(d) on the model: every file under d is gone, the rest is kept.
FS RemoveDir(const std::string& d, const FS& fs);

// copyDir(src, dest): every file at src/<rel> in cache, at dest/<rel> with
// the same content; nothing from outside src.
FS CopyDir(const Path& src, const std::string& dest, const FS& cache);

// isGo: the last component ends in ".go".
bool IsGo(const Path& p);
// bytes.ReplaceAll on tokens: every token equal to old becomes new.
Content ReplaceTok(const std::string& old, const std::string& neu, const Content& c);
// oldToNew: the import paths of x/tools and their adk-go replacements.
const std::vector<std::pair<std::string, std::string>>& OldToNew();
// rewrite: apply every pair of OldToNew.
Content Rewrite(const Content& c);
// rewriteDir(d): rewrite the .go files under d; returns the new tree and the
// number of files written (a file is written only if its content changes).
std::pair<FS, std::size_t> RewriteDir(const std::string& d, const FS& fs);
// bytes.ReplaceAll over raw file bytes (the on-disk counterpart of ReplaceTok).
std::string ReplaceAll(const std::string& s, const std::string& old, const std::string& neu);

// ---- the same procedure on disk ----
namespace disk {
// Fetches the module and returns its root directory in *root, or an error
// message (go mod download -json golang.org/x/tools@master).
using Downloader = std::function<std::string(std::filesystem::path* root)>;

struct Outcome {
  Result::Kind kind = Result::kSkipped;
  std::string msg;
  std::size_t writes = 0;  // files rewritten (kDone)
};

// Update runs the hook in directory cwd.
Outcome Update(bool update, const std::filesystem::path& cwd, const Downloader& download);
// CopyDir copies every regular file under src to dest/<rel> byte for byte.
std::string CopyDir(const std::filesystem::path& src, const std::filesystem::path& dest);
// RewriteImports rewrites the .go files under dir, writing a file only when
// its bytes change; *writes counts the files written.
std::string RewriteImports(const std::filesystem::path& dir, std::size_t* writes);
}  // namespace disk

}  // namespace vendor
}  // namespace cli
}  // namespace moonds
