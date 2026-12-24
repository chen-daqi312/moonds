// Port of internal/gen_test.go (theory module JsonSchemaVendorUpdate).
#include "moonds/cli/vendor_update.h"

#include <algorithm>
#include <fstream>
#include <sstream>
#include <system_error>

namespace moonds {
namespace cli {
namespace vendor {

bool Under(const std::string& d, const Path& p) { return !p.empty() && p.front() == d; }

FS RemoveDir(const std::string& d, const FS& fs) {
  FS out;
  for (const File& f : fs)
    if (!Under(d, f.first)) out.push_back(f);
  return out;
}

FS CopyDir(const Path& src, const std::string& dest, const FS& cache) {
  FS out;
  for (const File& f : cache) {
    const Path& p = f.first;
    if (p.size() < src.size() || !std::equal(src.begin(), src.end(), p.begin())) continue;
    Path to{dest};
    to.insert(to.end(), p.begin() + static_cast<std::ptrdiff_t>(src.size()), p.end());
    out.emplace_back(std::move(to), f.second);
  }
  return out;
}

bool IsGo(const Path& p) {
  if (p.empty()) return false;
  const std::string& n = p.back();
  return n.size() >= 3 && n.compare(n.size() - 3, 3, ".go") == 0;
}

Content ReplaceTok(const std::string& old, const std::string& neu, const Content& c) {
  Content out;
  out.reserve(c.size());
  for (const std::string& t : c) out.push_back(t == old ? neu : t);
  return out;
}

const std::vector<std::pair<std::string, std::string>>& OldToNew() {
  static const std::vector<std::pair<std::string, std::string>> table = {
      {"golang.org/x/tools/internal/mcp/jsonschema", "github.com/google/adk-go/internal/jsonschema"},
      {"golang.org/x/tools/internal/mcp/internal/util", "github.com/google/adk-go/internal/util"},
  };
  return table;
}

Content Rewrite(const Content& c) {
  Content acc = c;
  for (const auto& p : OldToNew()) acc = ReplaceTok(p.first, p.second, acc);
  return acc;
}

std::pair<FS, std::size_t> RewriteDir(const std::string& d, const FS& fs) {
  std::pair<FS, std::size_t> r;
  for (const File& f : fs) {
    if (Under(d, f.first) && IsGo(f.first)) {
      Content n = Rewrite(f.second);
      if (n != f.second) {
        r.first.emplace_back(f.first, std::move(n));
        ++r.second;
        continue;
      }
    }
    r.first.push_back(f);
  }
  return r;
}

std::string ReplaceAll(const std::string& s, const std::string& old, const std::string& neu) {
  if (old.empty()) return s;
  std::string out;
  std::size_t i = 0;
  for (std::size_t j; (j = s.find(old, i)) != std::string::npos; i = j + old.size()) {
    out.append(s, i, j - i);
    out += neu;
  }
  out.append(s, i, std::string::npos);
  return out;
}

Result Run(bool update, const std::string& cwdBase, const Download& download, const FS& fs) {
  if (!update) return Result{Result::kSkipped, "", {}};
  if (cwdBase != "internal") return Result{Result::kFatal, kWrongDirMsg, fs};
  // The old copies go first; whatever fails later leaves them gone.
  FS fs1 = RemoveDir("util", RemoveDir("jsonschema", fs));
  if (!download.ok) return Result{Result::kFatal, download.err, fs1};
  FS fs2 = fs1;
  for (const File& f : CopyDir({"internal", "mcp", "jsonschema"}, "jsonschema", download.cache)) fs2.push_back(f);
  for (const File& f : CopyDir({"internal", "mcp", "internal", "util"}, "util", download.cache)) fs2.push_back(f);
  fs2 = RewriteDir("util", RewriteDir("jsonschema", fs2).first).first;
  return Result{Result::kDone, "", fs2};
}

namespace disk {
namespace stdfs = std::filesystem;

std::string CopyDir(const stdfs::path& src, const stdfs::path& dest) {
  std::error_code ec;
  if (!stdfs::is_directory(src, ec)) return "copyDir: " + src.string() + " is not a directory";
  for (auto it = stdfs::recursive_directory_iterator(src, ec); !ec && it != stdfs::recursive_directory_iterator();
       it.increment(ec)) {
    stdfs::path rel = stdfs::relative(it->path(), src, ec);
    if (ec) break;
    stdfs::path to = dest / rel;
    if (it->is_directory(ec)) {
      stdfs::create_directories(to, ec);
    } else if (it->is_regular_file(ec)) {
      stdfs::create_directories(to.parent_path(), ec);
      if (!ec) stdfs::copy_file(it->path(), to, stdfs::copy_options::overwrite_existing, ec);
    }
    if (ec) break;
  }
  if (ec) return "copyDir " + src.string() + ": " + ec.message();
  return "";
}

namespace {
bool readFile(const stdfs::path& p, std::string* out) {
  std::ifstream in(p, std::ios::binary);
  if (!in) return false;
  std::ostringstream ss;
  ss << in.rdbuf();
  *out = ss.str();
  return true;
}
}  // namespace

std::string RewriteImports(const stdfs::path& dir, std::size_t* writes) {
  std::error_code ec;
  if (writes) *writes = 0;
  for (auto it = stdfs::recursive_directory_iterator(dir, ec); !ec && it != stdfs::recursive_directory_iterator();
       it.increment(ec)) {
    if (!it->is_regular_file(ec) || it->path().extension() != ".go") continue;
    std::string data;
    if (!readFile(it->path(), &data)) return "read " + it->path().string();
    std::string next = data;
    for (const auto& p : OldToNew()) next = ReplaceAll(next, p.first, p.second);
    if (next == data) continue;
    std::ofstream out(it->path(), std::ios::binary | std::ios::trunc);
    if (!(out << next)) return "write " + it->path().string();
    if (writes) ++*writes;
  }
  if (ec) return "walk " + dir.string() + ": " + ec.message();
  return "";
}

Outcome Update(bool update, const stdfs::path& cwd, const Downloader& download) {
  if (!update) return Outcome{Result::kSkipped, "", 0};
  if (cwd.filename() != "internal") return Outcome{Result::kFatal, kWrongDirMsg, 0};
  std::error_code ec;
  for (const char* d : {"jsonschema", "util"}) {
    stdfs::remove_all(cwd / d, ec);
    if (ec) return Outcome{Result::kFatal, "remove " + std::string(d) + ": " + ec.message(), 0};
  }
  stdfs::path root;
  if (std::string e = download(&root); !e.empty()) return Outcome{Result::kFatal, e, 0};
  if (std::string e = CopyDir(root / "internal" / "mcp" / "jsonschema", cwd / "jsonschema"); !e.empty())
    return Outcome{Result::kFatal, e, 0};
  if (std::string e = CopyDir(root / "internal" / "mcp" / "internal" / "util", cwd / "util"); !e.empty())
    return Outcome{Result::kFatal, e, 0};
  std::size_t writes = 0;
  for (const char* d : {"jsonschema", "util"}) {
    std::size_t n = 0;
    if (std::string e = RewriteImports(cwd / d, &n); !e.empty()) return Outcome{Result::kFatal, e, writes};
    writes += n;
  }
  return Outcome{Result::kDone, "", writes};
}

}  // namespace disk

}  // namespace vendor
}  // namespace cli
}  // namespace moonds
