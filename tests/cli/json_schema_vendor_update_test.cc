// Unit uc7d1330714, module JsonSchemaVendorUpdate (internal/gen_test.go):
// one group per sentence of its "Source semantics", each checking the model
// (theory: run, removeDir, copyDir, rewriteDir) and the same step on disk.
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <unistd.h>

#include "../sentences.h"
#include "moonds/cli/vendor_update.h"

using namespace moonds::cli::vendor;
namespace stdfs = std::filesystem;

namespace {

// A fresh directory under the system temp dir, removed at exit.
struct TempDir {
  stdfs::path root;
  explicit TempDir(const std::string& tag) {
    root = stdfs::temp_directory_path() / ("moonds-vendor-" + tag + "-" + std::to_string(::getpid()));
    stdfs::remove_all(root);
    stdfs::create_directories(root);
  }
  ~TempDir() {
    std::error_code ec;
    stdfs::remove_all(root, ec);
  }
};
[[maybe_unused]] void write(const stdfs::path& p, const std::string& s) {
  stdfs::create_directories(p.parent_path());
  std::ofstream(p, std::ios::binary) << s;
}
[[maybe_unused]] std::string read(const stdfs::path& p) {
  std::ifstream in(p, std::ios::binary);
  std::ostringstream ss;
  ss << in.rdbuf();
  return ss.str();
}
[[maybe_unused]] bool has(const FS& fs, const File& f) { return std::find(fs.begin(), fs.end(), f) != fs.end(); }

const FS kTree = {
    {{"jsonschema", "schema.go"}, {"package", "jsonschema"}},
    {{"util", "util.go"}, {"package", "util"}},
    {{"runner", "runner.go"}, {"package", "runner"}},
};

sentences::Register s1("Without -update the test is skipped and nothing changes.", [] {
  Result r = Run(false, "internal", Download::Ok({}), kTree);
  SCHECK(r.kind == Result::kSkipped);
  SCHECK(Run(false, "elsewhere", Download::Fail("x"), kTree).kind == Result::kSkipped);

  TempDir t("skip");
  stdfs::path cwd = t.root / "internal";
  write(cwd / "jsonschema" / "schema.go", "old");
  bool called = false;
  disk::Outcome o = disk::Update(false, cwd, [&](stdfs::path*) { called = true; return std::string(); });
  SCHECK(o.kind == Result::kSkipped);
  SCHECK(!called);
  SCHECK(read(cwd / "jsonschema" / "schema.go") == "old");
});

sentences::Register s2("It must run with working directory basename \"internal\", else it aborts.", [] {
  Result r = Run(true, "cmd", Download::Ok({}), kTree);
  SCHECK(r.kind == Result::kFatal);
  SCHECK(r.msg == "This program must be run from the 'internal' directory.");
  SCHECK(r.fs == kTree);  // aborted before touching files

  TempDir t("cwd");
  stdfs::path cwd = t.root / "cmd";
  write(cwd / "jsonschema" / "schema.go", "old");
  bool called = false;
  disk::Outcome o = disk::Update(true, cwd, [&](stdfs::path*) { called = true; return std::string(); });
  SCHECK(o.kind == Result::kFatal);
  SCHECK(o.msg == kWrongDirMsg);
  SCHECK(!called);
  SCHECK(stdfs::exists(cwd / "jsonschema" / "schema.go"));
});

sentences::Register s3("It removes jsonschema and util first; a later failure aborts with them already gone.", [] {
  FS left = RemoveDir("util", RemoveDir("jsonschema", kTree));
  for (const File& f : left) SCHECK(!Under("jsonschema", f.first) && !Under("util", f.first));
  SCHECK(has(left, kTree[2]));  // everything outside is kept
  Result r = Run(true, "internal", Download::Fail("download failed"), kTree);
  SCHECK(r.kind == Result::kFatal);
  SCHECK(r.msg == "download failed");
  SCHECK(r.fs == left);

  TempDir t("remove");
  stdfs::path cwd = t.root / "internal";
  write(cwd / "jsonschema" / "schema.go", "old");
  write(cwd / "util" / "util.go", "old");
  write(cwd / "runner" / "runner.go", "keep");
  disk::Outcome o = disk::Update(true, cwd, [](stdfs::path*) { return std::string("download failed"); });
  SCHECK(o.kind == Result::kFatal);
  SCHECK(o.msg == "download failed");
  SCHECK(!stdfs::exists(cwd / "jsonschema"));
  SCHECK(!stdfs::exists(cwd / "util"));
  SCHECK(read(cwd / "runner" / "runner.go") == "keep");
});

sentences::Register s4("copyDir(src, dest) reproduces every file under src at dest/<rel>, nothing from outside src.", [] {
  const FS cache = {
      {{"internal", "mcp", "jsonschema", "a.go"}, {"A"}},
      {{"internal", "mcp", "jsonschema", "testdata", "b.json"}, {"B"}},
      {{"internal", "mcp", "other.go"}, {"X"}},
  };
  FS out = CopyDir({"internal", "mcp", "jsonschema"}, "jsonschema", cache);
  SCHECK(out.size() == 2);
  SCHECK(has(out, {{"jsonschema", "a.go"}, {"A"}}));
  SCHECK(has(out, {{"jsonschema", "testdata", "b.json"}, {"B"}}));
  Result r = Run(true, "internal", Download::Ok(cache), kTree);
  SCHECK(r.kind == Result::kDone);
  SCHECK(has(r.fs, {{"jsonschema", "testdata", "b.json"}, {"B"}}));
  SCHECK(!has(r.fs, kTree[0]));  // the old copy is replaced

  TempDir t("copy");
  stdfs::path mod = t.root / "mod";
  write(mod / "internal" / "mcp" / "jsonschema" / "a.go", std::string("A\0bytes", 7));
  write(mod / "internal" / "mcp" / "jsonschema" / "testdata" / "b.json", "{}");
  write(mod / "internal" / "mcp" / "internal" / "util" / "util.go", "U");
  write(mod / "internal" / "mcp" / "other.go", "X");
  stdfs::path cwd = t.root / "internal";
  write(cwd / "jsonschema" / "stale.go", "stale");
  disk::Outcome o = disk::Update(true, cwd, [&](stdfs::path* root) { *root = mod; return std::string(); });
  SCHECK(o.kind == Result::kDone);
  SCHECK(read(cwd / "jsonschema" / "a.go") == std::string("A\0bytes", 7));
  SCHECK(read(cwd / "jsonschema" / "testdata" / "b.json") == "{}");
  SCHECK(read(cwd / "util" / "util.go") == "U");
  SCHECK(!stdfs::exists(cwd / "jsonschema" / "stale.go"));
  SCHECK(!stdfs::exists(cwd / "jsonschema" / "other.go"));
  SCHECK(!stdfs::exists(cwd / "other.go"));
});

sentences::Register s5("Import rewriting touches only .go files in the two dirs, replaces every occurrence, writes only on change; order irrelevant.", [] {
  const std::string oldJ = "golang.org/x/tools/internal/mcp/jsonschema";
  const std::string newJ = "github.com/google/adk-go/internal/jsonschema";
  const std::string oldU = "golang.org/x/tools/internal/mcp/internal/util";
  const std::string newU = "github.com/google/adk-go/internal/util";
  // the table
  SCHECK(OldToNew().size() == 2);
  SCHECK(OldToNew()[0] == std::make_pair(oldJ, newJ));
  SCHECK(OldToNew()[1] == std::make_pair(oldU, newU));
  // every occurrence goes; other tokens stay; idempotent
  Content c = {oldJ, "x", oldJ, oldU};
  Content once = Rewrite(c);
  SCHECK(std::count(once.begin(), once.end(), oldJ) == 0 && std::count(once.begin(), once.end(), oldU) == 0);
  SCHECK(once == (Content{newJ, "x", newJ, newU}));
  SCHECK(ReplaceTok(oldJ, newJ, ReplaceTok(oldJ, newJ, c)) == ReplaceTok(oldJ, newJ, c));
  // the order of the two replacements does not matter
  SCHECK(ReplaceTok(oldU, newU, ReplaceTok(oldJ, newJ, c)) == ReplaceTok(oldJ, newJ, ReplaceTok(oldU, newU, c)));
  // only .go files under the directory; a file is written only if it changed
  FS fs = {
      {{"jsonschema", "a.go"}, {oldJ}},
      {{"jsonschema", "b.go"}, {"clean"}},
      {{"jsonschema", "c.json"}, {oldJ}},
      {{"runner", "d.go"}, {oldJ}},
  };
  auto [next, writes] = RewriteDir("jsonschema", fs);
  SCHECK(writes == 1);
  SCHECK(next.size() == fs.size());
  SCHECK(next[0].second == Content{newJ});
  SCHECK(next[1] == fs[1] && next[2] == fs[2] && next[3] == fs[3]);
  SCHECK(IsGo({"x", "a.go"}) && !IsGo({"x", "a.gox"}) && !IsGo({}));
  // bytes.ReplaceAll
  SCHECK(ReplaceAll("import \"" + oldU + "\"; \"" + oldU + "\"", oldU, newU) ==
         "import \"" + newU + "\"; \"" + newU + "\"");

  TempDir t("rewrite");
  stdfs::path mod = t.root / "mod";
  write(mod / "internal" / "mcp" / "jsonschema" / "a.go", "import \"" + oldU + "\"\nimport \"" + oldJ + "\"\n");
  write(mod / "internal" / "mcp" / "jsonschema" / "b.txt", oldJ);
  write(mod / "internal" / "mcp" / "jsonschema" / "c.go", "package jsonschema\n");
  write(mod / "internal" / "mcp" / "internal" / "util" / "util.go", "package util\n");
  stdfs::path cwd = t.root / "internal";
  write(cwd / "runner" / "r.go", oldJ);
  disk::Outcome o = disk::Update(true, cwd, [&](stdfs::path* root) { *root = mod; return std::string(); });
  SCHECK(o.kind == Result::kDone);
  SCHECK(o.writes == 1);
  SCHECK(read(cwd / "jsonschema" / "a.go") == "import \"" + newU + "\"\nimport \"" + newJ + "\"\n");
  SCHECK(read(cwd / "jsonschema" / "b.txt") == oldJ);  // not a .go file
  SCHECK(read(cwd / "runner" / "r.go") == oldJ);        // outside the two dirs
  std::size_t again = 9;
  SCHECK(disk::RewriteImports(cwd / "jsonschema", &again).empty());
  SCHECK(again == 0);  // nothing changes the second time
});

}  // namespace

int main() {
  return sentences::run("json_schema_vendor_update_test",
                        0
                        + 1
                        + 1
                        + 1
                        + 1
                        + 1
  );
}
