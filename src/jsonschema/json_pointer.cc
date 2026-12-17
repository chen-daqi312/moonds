// Port of internal/jsonschema/json_pointer.go.
#include "moonds/jsonschema/json_pointer.h"

#include <cctype>
#include <cstddef>
#include <functional>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "moonds/jsonschema/schema.h"

namespace moonds {
namespace jsonschema {

// ---- port: Replacer::Replace ----
// Apply replacement rules left-to-right, non-overlapping, in declaration
// order — the same semantics as Go's strings.NewReplacer.
std::string Replacer::Replace(const std::string& s) const {
  std::string out;
  out.reserve(s.size() * 2);
  for (size_t i = 0; i < s.size(); ) {
    bool matched = false;
    for (const auto& rule : rules) {
      const std::string& from = rule.first;
      if (from.empty()) continue;
      if (s.compare(i, from.size(), from) == 0) {
        out += rule.second;
        i += from.size();
        matched = true;
        break;
      }
    }
    if (!matched) out += s[i++];
  }
  return out;
}

// ---- port: jsonPointerEscaper ----
const Replacer jsonPointerEscaper{{{ "~", "~0" }, { "/", "~1" }}};

// ---- port: jsonPointerUnescaper ----
const Replacer jsonPointerUnescaper{{{ "~1", "/" }, { "~0", "~" }}};

// ---- port: escapeJSONPointerSegment ----
// Replaces '~' with "~0" and '/' with "~1" so the result is safe as a
// pointer segment; ~ must be replaced first (RFC 6901 §3).
std::string escapeJSONPointerSegment(const std::string& s) {
  return jsonPointerEscaper.Replace(s);
}

// ---- port: unescapeJSONPointerSegment ----
// Reverses escapeJSONPointerSegment: "~1"→'/', "~0"→'~'.
// The replacer processes "~1" before "~0" so "~01" → '~' + '1' (not '/').
std::string unescapeJSONPointerSegment(const std::string& s) {
  return jsonPointerUnescaper.Replace(s);
}

// ---- port: parseJSONPointer ----
// parseJSONPointer splits ptr on '/' and unescapes every segment.
// "" → [] (root); "/a/b" → ["a","b"]; "/" → [""] (one empty segment).
// A non-empty pointer that does not start with '/' is an error.
Error parseJSONPointer(const std::string& ptr,
                       std::vector<std::string>* out) {
  out->clear();
  if (ptr.empty()) return Error();
  if (ptr[0] != '/') {
    return Error("JSON Pointer does not begin with '/'");
  }
  // Split ptr[1:] on every '/' (no coalescing — trailing '/' → final "").
  size_t pos = 1;
  while (pos <= ptr.size()) {
    size_t slash = ptr.find('/', pos);
    std::string seg;
    if (slash == std::string::npos) {
      seg = ptr.substr(pos);
      pos = ptr.size() + 1;
    } else {
      seg = ptr.substr(pos, slash - pos);
      pos = slash + 1;
    }
    // Unescape only when '~' is present (matches Go's strings.Contains check).
    if (seg.find('~') != std::string::npos)
      seg = unescapeJSONPointerSegment(seg);
    out->push_back(std::move(seg));
  }
  return Error();
}

// ---- port: lookupSchemaField ----
// lookupSchemaField looks up a single-schema field of *s by JSON keyword.
// It is the C++ equivalent of reflect-based field access in Go: given a
// Schema value and a segment name, return the Schema* it holds.
// Only fields whose type is SchemaPtr are supported here; for vector/map
// fields dereferenceJSONPointer uses the internal navStep helper below.
Error lookupSchemaField(const Schema* s, const std::string& segment,
                        const Schema** out) {
  // Map JSON keywords → accessor for single-schema (SchemaPtr) fields.
  static const std::map<std::string,
                        std::function<const Schema*(const Schema*)>>
      singles{
          {"items", [](const Schema* s) { return s->Items.get(); }},
          {"additionalItems",
           [](const Schema* s) { return s->AdditionalItems.get(); }},
          {"contains", [](const Schema* s) { return s->Contains.get(); }},
          {"unevaluatedItems",
           [](const Schema* s) { return s->UnevaluatedItems.get(); }},
          {"additionalProperties",
           [](const Schema* s) { return s->AdditionalProperties.get(); }},
          {"propertyNames",
           [](const Schema* s) { return s->PropertyNames.get(); }},
          {"unevaluatedProperties",
           [](const Schema* s) { return s->UnevaluatedProperties.get(); }},
          {"not", [](const Schema* s) { return s->Not.get(); }},
          {"if", [](const Schema* s) { return s->If.get(); }},
          {"then", [](const Schema* s) { return s->Then.get(); }},
          {"else", [](const Schema* s) { return s->Else.get(); }},
          {"contentSchema",
           [](const Schema* s) { return s->ContentSchema.get(); }},
      };
  auto it = singles.find(segment);
  if (it == singles.end())
    return Error("not a single-schema field: " + segment);
  const Schema* child = it->second(s);
  if (!child) return Error("nil schema pointer for field: " + segment);
  *out = child;
  return Error();
}

// ---- port: dereferenceJSONPointer ----
// Internal navigation result: one of a Schema*, a slice of SchemaPtr,
// or a map from string to SchemaPtr — mirroring Go reflect.Value kinds.
namespace {
struct NavResult {
  enum class Kind { Schema, Slice, SMap };
  Kind kind = Kind::Schema;
  const Schema* schema = nullptr;
  const std::vector<SchemaPtr>* slice = nullptr;
  const std::map<std::string, SchemaPtr>* smap = nullptr;
};

// Look up 'seg' in a Schema and return the navigation result.
// Covers all schema-field types (single, slice, map).
static Error lookupNav(const Schema* s, const std::string& seg,
                       NavResult* out) {
  // Single-schema fields (SchemaPtr).
  static const std::map<std::string,
                        std::function<const Schema*(const Schema*)>>
      singles{
          {"items", [](const Schema* s) { return s->Items.get(); }},
          {"additionalItems",
           [](const Schema* s) { return s->AdditionalItems.get(); }},
          {"contains", [](const Schema* s) { return s->Contains.get(); }},
          {"unevaluatedItems",
           [](const Schema* s) { return s->UnevaluatedItems.get(); }},
          {"additionalProperties",
           [](const Schema* s) { return s->AdditionalProperties.get(); }},
          {"propertyNames",
           [](const Schema* s) { return s->PropertyNames.get(); }},
          {"unevaluatedProperties",
           [](const Schema* s) { return s->UnevaluatedProperties.get(); }},
          {"not", [](const Schema* s) { return s->Not.get(); }},
          {"if", [](const Schema* s) { return s->If.get(); }},
          {"then", [](const Schema* s) { return s->Then.get(); }},
          {"else", [](const Schema* s) { return s->Else.get(); }},
          {"contentSchema",
           [](const Schema* s) { return s->ContentSchema.get(); }},
      };
  // Slice-of-SchemaPtr fields.
  static const std::map<
      std::string,
      std::function<const std::vector<SchemaPtr>*(const Schema*)>>
      slices{
          {"prefixItems",
           [](const Schema* s) { return &s->PrefixItems; }},
          {"allOf", [](const Schema* s) { return &s->AllOf; }},
          {"anyOf", [](const Schema* s) { return &s->AnyOf; }},
          {"oneOf", [](const Schema* s) { return &s->OneOf; }},
      };
  // Map-of-SchemaPtr fields.
  static const std::map<
      std::string,
      std::function<const std::map<std::string, SchemaPtr>*(const Schema*)>>
      smaps{
          {"$defs", [](const Schema* s) { return &s->Defs; }},
          {"defs", [](const Schema* s) { return &s->Defs; }},
          {"definitions",
           [](const Schema* s) { return &s->Definitions; }},
          {"properties",
           [](const Schema* s) { return &s->Properties; }},
          {"patternProperties",
           [](const Schema* s) { return &s->PatternProperties; }},
          {"dependentSchemas",
           [](const Schema* s) { return &s->DependentSchemas; }},
      };

  {
    auto it = singles.find(seg);
    if (it != singles.end()) {
      const Schema* child = it->second(s);
      if (!child)
        return Error("nil schema pointer for field '" + seg + "'");
      *out = NavResult{NavResult::Kind::Schema, child, nullptr, nullptr};
      return Error();
    }
  }
  {
    auto it = slices.find(seg);
    if (it != slices.end()) {
      *out = NavResult{NavResult::Kind::Slice, nullptr, it->second(s),
                       nullptr};
      return Error();
    }
  }
  {
    auto it = smaps.find(seg);
    if (it != smaps.end()) {
      *out = NavResult{NavResult::Kind::SMap, nullptr, nullptr,
                       it->second(s)};
      return Error();
    }
  }
  return Error("unknown schema field: '" + seg + "'");
}

// Advance one step in the navigation tree.
static Error navStep(const NavResult& cur, const std::string& seg,
                     NavResult* out) {
  switch (cur.kind) {
    case NavResult::Kind::Schema:
      if (!cur.schema)
        return Error("nil schema at segment '" + seg + "'");
      return lookupNav(cur.schema, seg, out);

    case NavResult::Kind::Slice: {
      // Segment must be a non-negative integer with no leading zero,
      // not "-", and within bounds — matching Go's array-index checks.
      if (seg.empty() || seg == "-")
        return Error("invalid array index: '" + seg + "'");
      for (char c : seg)
        if (c < '0' || c > '9')
          return Error("non-integer array index: '" + seg + "'");
      if (seg.size() > 1 && seg[0] == '0')
        return Error("array index with leading zero: '" + seg + "'");
      // "must parse as an integer": accumulate without overflow so a huge
      // digit string is an error, never an uncaught std::out_of_range.
      size_t idx = 0;
      const size_t lim = cur.slice ? cur.slice->size() : 0;
      bool tooBig = false;
      for (char c : seg) {
        idx = idx * 10 + static_cast<size_t>(c - '0');
        if (idx >= lim) { tooBig = true; break; }
      }
      if (!cur.slice || tooBig || idx >= lim)
        return Error("array index out of bounds: " + seg);
      const Schema* s = (*cur.slice)[idx].get();
      if (!s) return Error("nil schema at index " + seg);
      *out = NavResult{NavResult::Kind::Schema, s, nullptr, nullptr};
      return Error();
    }

    case NavResult::Kind::SMap: {
      if (!cur.smap) return Error("nil map at segment '" + seg + "'");
      auto it = cur.smap->find(seg);
      if (it == cur.smap->end())
        return Error("map key not found: '" + seg + "'");
      const Schema* s = it->second.get();
      if (!s) return Error("nil schema at key '" + seg + "'");
      *out = NavResult{NavResult::Kind::Schema, s, nullptr, nullptr};
      return Error();
    }
  }
  return Error("internal: unknown NavResult::Kind");
}
}  // namespace

// dereferenceJSONPointer walks the schema tree at *root following the
// JSON Pointer ptr and writes the reached schema to *out.
Error dereferenceJSONPointer(const Schema* root, const std::string& ptr,
                             const Schema** out) {
  std::vector<std::string> segs;
  if (Error e = parseJSONPointer(ptr, &segs)) return e;

  if (segs.empty()) {
    // Root pointer "": the root schema itself.
    *out = root;
    return Error();
  }

  NavResult cur{NavResult::Kind::Schema, root, nullptr, nullptr};
  for (const std::string& seg : segs) {
    NavResult next;
    if (Error e = navStep(cur, seg, &next)) return e;
    cur = next;
  }
  // Final result must be a Schema node.
  if (cur.kind != NavResult::Kind::Schema)
    return Error("JSON Pointer does not resolve to a schema");
  if (!cur.schema) return Error("JSON Pointer resolved to nil schema");
  *out = cur.schema;
  return Error();
}

}  // namespace jsonschema
}  // namespace moonds

