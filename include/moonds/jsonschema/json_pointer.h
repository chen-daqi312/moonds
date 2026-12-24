// Port of internal/jsonschema/json_pointer.go: RFC 6901 JSON Pointers as used
// by the resolver — segment escaping, parsing, array-index checks and
// dereferencing a pointer inside a schema tree.
#pragma once
#include <string>
#include <utility>
#include <vector>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

// ---- port: jsonPointerEscaper / jsonPointerUnescaper ----
// Go's strings.Replacer: an ordered list of (old, new) pairs. Replace scans s
// left to right; at each position the first pair whose old string matches is
// applied and scanning resumes after it (matches never overlap); a position
// where no pair matches copies one byte.
class pointerReplacer {
 public:
  explicit pointerReplacer(std::vector<std::pair<std::string, std::string>> pairs)
      : pairs_(std::move(pairs)) {}
  std::string Replace(const std::string& s) const;

 private:
  std::vector<std::pair<std::string, std::string>> pairs_;
};

// "~" -> "~0", "/" -> "~1".
extern const pointerReplacer jsonPointerEscaper;
// "~0" -> "~", "~1" -> "/".
extern const pointerReplacer jsonPointerUnescaper;

// ---- port: escapeJSONPointerSegment ----
// Replaces "~" by "~0" and "/" by "~1"; the result never contains "/".
std::string escapeJSONPointerSegment(const std::string& s);

// ---- port: unescapeJSONPointerSegment ----
// Left to right, non-overlapping: "~0" -> "~", "~1" -> "/"; any other "~" is
// kept. unescape(escape(s)) == s for every s.
std::string unescapeJSONPointerSegment(const std::string& s);

// ---- port: parseJSONPointer ----
// parseJSONPointer splits ptr into unescaped segments. "" is the root (no
// segments); any other pointer must start with "/". Segments are split on
// every "/" without coalescing, so a trailing "/" yields a final empty
// segment; segments are unescaped only when they contain "~".
Error parseJSONPointer(const std::string& ptr, std::vector<std::string>* segs);

// ---- port: array-segment checks of dereferenceJSONPointer ----
// arrayIndex converts seg to an index into an array of length n. The segment
// must not be "-", must not have leading zeroes, must be a decimal integer,
// and must be in bounds.
Error arrayIndex(const std::string& seg, size_t n, size_t* out);

struct Schema;
struct structFieldInfo;

// ---- port: lookupSchemaField ----
// What a Schema field named by its JSON keyword holds, as a walk sees it.
enum class schemaFieldKind {
  none,    // no field with that JSON name
  scalar,  // a field that holds no subschemas ("type" names Type or Types)
  schema,  // a single *Schema
  slice,   // []*Schema
  map,     // map[string]*Schema
};
struct schemaFieldRef {
  schemaFieldKind kind = schemaFieldKind::none;
  const structFieldInfo* info = nullptr;  // null for none and for "type"
};
// lookupSchemaField returns the field of a Schema with JSON name name.
// "type" is always found and never holds a schema.
schemaFieldRef lookupSchemaField(const std::string& name);

// The value lookupSchemaField(v, "type") yields in the Go source: the JSON name
// "type" is encoded from two fields, so it refers to Type when Type is non-zero
// and to Types otherwise. Exactly one of the two members is meaningful.
struct schemaTypeField {
  bool single = false;                          // true: Type; false: Types
  const std::string* type = nullptr;            // set when single
  const std::vector<std::string>* types = nullptr;  // set when !single
};
schemaTypeField lookupSchemaTypeField(const Schema& s);

// ---- port: dereferenceJSONPointer ----
// dereferenceJSONPointer follows ptr (already percent-decoded) from s through
// schema fields, slice items and map keys, storing the schema it names in
// *out. It fails on unknown fields, missing keys, nil references, and when
// the final value is not a schema. Defined in resolve.cc next to the schema
// field table it walks.
Error dereferenceJSONPointer(const Schema* s, const std::string& ptr, const Schema** out);

}  // namespace jsonschema
}  // namespace moonds
