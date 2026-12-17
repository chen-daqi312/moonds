// Port of internal/jsonschema/util.go: deep JSON equality, hashing,
// type classification, numeric extraction, and assertion helpers.
#pragma once
#include <cstdint>
#include <string>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

// ---- port: Equal ----
// Equal reports deep JSON equality: objects compare as unordered member
// sets, numbers compare by value (1 == 1.0). Declared in json.h and
// implemented in json.cc; re-exported here as the util.go port entry.
// (The function signature is: bool Equal(const Value& a, const Value& b).)

// ---- port: equalValue ----
// equalValue is the recursive helper for Equal, comparing two JSON values
// of the same kind. Object equality is order-insensitive.
bool equalValue(const Value& a, const Value& b);

// ---- port: hashValue ----
// hashValue returns a 64-bit FNV-1a hash of v that is consistent with
// equalValue: values that compare equal produce the same hash, and
// object member order does not affect the result.
uint64_t hashValue(const Value& v);

// ---- port: jsonNumber ----
// jsonNumber extracts the numeric value of v. Returns true and sets *out
// when v is a JSON number; returns false for any other kind.
bool jsonNumber(const Value& v, double* out);

// ---- port: jsonType ----
// jsonType returns the JSON Schema type name of v: "null", "boolean",
// "integer" (number with no fractional part), "number", "string",
// "array", or "object". Matches Go's jsonType used in validate.go.
std::string jsonType(const Value& v);

// ---- port: assert ----
// assert panics (throws std::runtime_error) when e carries an error
// message, mirroring Go's idiom of asserting that an infallible
// operation did not fail.
void assert(const Error& e);

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds

