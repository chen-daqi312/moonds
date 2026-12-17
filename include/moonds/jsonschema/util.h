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

// ---- port: jsonNumber (big.Rat form) ----
// jsonRat is a JSON number as a normalised rational. Every finite double is
// (-1)^neg * num * 2^exp2 exactly; normalised means num is odd (or num == 0
// with neg == false and exp2 == 0), so equal numbers have equal jsonRats and
// (neg, num, exp2) is in bijection with (sign, |numerator|, denominator) of
// the reduced fraction (the denominator is 2^-exp2 when exp2 < 0, else 1).
struct jsonRat {
  bool neg = false;
  uint64_t num = 0;
  int32_t exp2 = 0;
  bool operator==(const jsonRat& o) const {
    return neg == o.neg && num == o.num && exp2 == o.exp2;
  }
};
// Sets *out to the normalised rational of v; false when v is not a number.
bool jsonNumber(const Value& v, jsonRat* out);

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
// assert panics (throws std::logic_error) exactly when cond is false.
void assert(bool cond, const std::string& msg = "assertion failed");

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds

