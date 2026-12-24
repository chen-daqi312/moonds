// Port of internal/jsonschema/json_pointer.go.
#include "moonds/jsonschema/json_pointer.h"

#include "moonds/jsonschema/schema.h"

#include <cstdint>
#include <utility>

namespace moonds {
namespace jsonschema {

// ---- port: jsonPointerEscaper / jsonPointerUnescaper ----
std::string pointerReplacer::Replace(const std::string& s) const {
  std::string out;
  out.reserve(s.size());
  size_t i = 0;
  while (i < s.size()) {
    bool hit = false;
    for (const auto& p : pairs_) {
      if (!p.first.empty() && s.compare(i, p.first.size(), p.first) == 0) {
        out += p.second;
        i += p.first.size();
        hit = true;
        break;
      }
    }
    if (!hit) out.push_back(s[i++]);
  }
  return out;
}

const pointerReplacer jsonPointerEscaper({{"~", "~0"}, {"/", "~1"}});
const pointerReplacer jsonPointerUnescaper({{"~0", "~"}, {"~1", "/"}});

// ---- port: escapeJSONPointerSegment ----
std::string escapeJSONPointerSegment(const std::string& s) { return jsonPointerEscaper.Replace(s); }

// ---- port: unescapeJSONPointerSegment ----
std::string unescapeJSONPointerSegment(const std::string& s) { return jsonPointerUnescaper.Replace(s); }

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
  // strconv.Atoi: an optional '+' or '-' sign, then at least one decimal digit.
  size_t i = 0;
  bool neg = false;
  if (!seg.empty() && (seg[0] == '+' || seg[0] == '-')) {
    neg = seg[0] == '-';
    i = 1;
  }
  if (i == seg.size()) return Error("JSON pointer segment \"" + seg + "\" is not an integer");
  uint64_t v = 0;
  for (; i < seg.size(); ++i) {
    char c = seg[i];
    if (c < '0' || c > '9') return Error("JSON pointer segment \"" + seg + "\" is not an integer");
    if (v > (UINT64_MAX - 9) / 10) return Error("JSON pointer segment \"" + seg + "\" is out of bounds");
    v = v * 10 + static_cast<uint64_t>(c - '0');
  }
  if (neg && v != 0) return Error("JSON pointer segment \"" + seg + "\" is negative");
  if (v >= n) return Error("JSON pointer segment \"" + seg + "\" is out of bounds (length " + std::to_string(n) + ")");
  *out = static_cast<size_t>(v);
  return Error();
}

// ---- port: lookupSchemaField ----
schemaFieldRef lookupSchemaField(const std::string& name) {
  schemaFieldRef r;
  // "type" is encoded from Type or Types and is not in schemaFieldMap.
  if (name == "type") {
    r.kind = schemaFieldKind::scalar;
    return r;
  }
  auto it = schemaFieldMap.find(name);
  if (it == schemaFieldMap.end()) return r;
  r.info = it->second;
  if (r.info->type == &schemaType) r.kind = schemaFieldKind::schema;
  else if (r.info->type == &schemaSliceType) r.kind = schemaFieldKind::slice;
  else if (r.info->type == &schemaMapType) r.kind = schemaFieldKind::map;
  else r.kind = schemaFieldKind::scalar;
  return r;
}

// ---- port: lookupSchemaField, the "type" case ----
schemaTypeField lookupSchemaTypeField(const Schema& s) {
  schemaTypeField f;
  if (!s.Type.empty()) {
    f.single = true;
    f.type = &s.Type;
  } else {
    f.types = &s.Types;
  }
  return f;
}

}  // namespace jsonschema
}  // namespace moonds
