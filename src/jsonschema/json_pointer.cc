// Port of internal/jsonschema/json_pointer.go.
#include "moonds/jsonschema/json_pointer.h"

#include <cstdint>
#include <utility>

namespace moonds {
namespace jsonschema {

// ---- port: escapeJSONPointerSegment ----
std::string escapeJSONPointerSegment(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (char c : s) {
    if (c == '~') out += "~0";
    else if (c == '/') out += "~1";
    else out.push_back(c);
  }
  return out;
}

// ---- port: unescapeJSONPointerSegment ----
std::string unescapeJSONPointerSegment(const std::string& s) {
  std::string out;
  out.reserve(s.size());
  for (size_t i = 0; i < s.size(); ++i) {
    if (s[i] == '~' && i + 1 < s.size() && (s[i + 1] == '0' || s[i + 1] == '1')) {
      out.push_back(s[i + 1] == '0' ? '~' : '/');
      ++i;
    } else {
      out.push_back(s[i]);
    }
  }
  return out;
}

// ---- port: parseJSONPointer ----
Error parseJSONPointer(const std::string& ptr, std::vector<std::string>* segs) {
  segs->clear();
  if (ptr.empty()) return Error();
  if (ptr[0] != '/') return Error("JSON pointer " + ptr + " does not begin with '/'");
  size_t i = 1;
  for (;;) {
    size_t j = ptr.find('/', i);
    std::string seg = ptr.substr(i, j == std::string::npos ? std::string::npos : j - i);
    if (seg.find('~') != std::string::npos) seg = unescapeJSONPointerSegment(seg);
    segs->push_back(std::move(seg));
    if (j == std::string::npos) break;
    i = j + 1;
  }
  return Error();
}

// ---- port: array-segment checks of dereferenceJSONPointer ----
Error arrayIndex(const std::string& seg, size_t n, size_t* out) {
  if (seg == "-") return Error("JSON pointer segment \"-\" (past the end) is not supported");
  if (seg.size() > 1 && seg[0] == '0') return Error("JSON pointer segment \"" + seg + "\" has leading zeroes");
  if (seg.empty()) return Error("JSON pointer segment \"\" is not an integer");
  uint64_t v = 0;
  for (char c : seg) {
    if (c < '0' || c > '9') return Error("JSON pointer segment \"" + seg + "\" is not an integer");
    if (v > (UINT64_MAX - 9) / 10) return Error("JSON pointer segment \"" + seg + "\" is out of bounds");
    v = v * 10 + static_cast<uint64_t>(c - '0');
  }
  if (v >= n) return Error("JSON pointer segment \"" + seg + "\" is out of bounds (length " + std::to_string(n) + ")");
  *out = static_cast<size_t>(v);
  return Error();
}

}  // namespace jsonschema
}  // namespace moonds
