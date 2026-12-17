// Port of internal/jsonschema/json_pointer.go: RFC 6901 JSON Pointers as used
// by the resolver — segment escaping, parsing, array-index checks and
// dereferencing a pointer inside a schema tree.
#pragma once
#include <string>
#include <vector>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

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

// ---- port: dereferenceJSONPointer ----
// dereferenceJSONPointer follows ptr (already percent-decoded) from s through
// schema fields, slice items and map keys, storing the schema it names in
// *out. It fails on unknown fields, missing keys, nil references, and when
// the final value is not a schema. Defined in resolve.cc next to the schema
// field table it walks.
Error dereferenceJSONPointer(const Schema* s, const std::string& ptr, const Schema** out);

}  // namespace jsonschema
}  // namespace moonds
