// Port of internal/jsonschema/json_pointer.go: RFC 6901 JSON Pointer
// escaping/unescaping, pointer parsing, and schema-tree dereferencing.
#pragma once
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

struct Schema;  // forward declaration (full type in schema.h)
using SchemaPtr = std::shared_ptr<Schema>;

// ---- port: jsonPointerEscaper / jsonPointerUnescaper ----
// C++ equivalent of Go's strings.Replacer: applies replacement pairs
// left-to-right, non-overlapping, in declaration order.
struct Replacer {
  std::vector<std::pair<std::string, std::string>> rules;
  std::string Replace(const std::string& s) const;
};

// ---- port: jsonPointerEscaper ----
// strings.NewReplacer("~","~0","/","~1"): escapes ~ and / for use in a
// JSON Pointer segment (RFC 6901 §3).
extern const Replacer jsonPointerEscaper;

// ---- port: jsonPointerUnescaper ----
// strings.NewReplacer("~1","/","~0","~"): reverses escapeJSONPointerSegment.
// Note: "~1" is replaced before "~0" to match Go's left-to-right order.
extern const Replacer jsonPointerUnescaper;

// ---- port: escapeJSONPointerSegment ----
// escapeJSONPointerSegment replaces every '~' with "~0" and every '/'
// with "~1" so the result is safe as a JSON Pointer path segment.
std::string escapeJSONPointerSegment(const std::string& s);

// ---- port: unescapeJSONPointerSegment ----
// unescapeJSONPointerSegment is the inverse of escapeJSONPointerSegment:
// "~1" → '/', "~0" → '~', left-to-right, non-overlapping.
std::string unescapeJSONPointerSegment(const std::string& s);

// ---- port: parseJSONPointer ----
// parseJSONPointer splits ptr into its unescaped segments and writes
// them to *out. The empty string is the root (zero segments). Every
// non-empty pointer must start with '/'; trailing '/' yields a final
// empty segment. Returns an error on malformed input.
Error parseJSONPointer(const std::string& ptr, std::vector<std::string>* out);

// ---- port: lookupSchemaField ----
// lookupSchemaField looks up the Schema* held by field 'segment' (a JSON
// keyword) of *s. Only single-schema fields are supported by this entry
// point (Items, Not, If, etc.); returns an error for slice/map fields
// or unknown keywords. Used by dereferenceJSONPointer for leaf steps.
Error lookupSchemaField(const Schema* s, const std::string& segment,
                        const Schema** out);

// ---- port: dereferenceJSONPointer ----
// dereferenceJSONPointer walks the schema tree rooted at *root following
// the JSON Pointer ptr and sets *out to the Schema it reaches.
// Navigates: schema fields (by JSON keyword), slice fields (by integer
// index), and map fields (by key). Returns an error on unknown fields,
// out-of-bounds indices, nil pointers, or when the final value is not
// a schema.
Error dereferenceJSONPointer(const Schema* root, const std::string& ptr,
                             const Schema** out);

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds

