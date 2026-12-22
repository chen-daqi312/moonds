// Port of internal/jsonschema/util.go: JSON-value semantics shared by
// validation — equality in the JSON Schema sense, the JSON type of a value,
// normalised numbers, a hash that agrees with equality, and assert.
#pragma once
#include <string>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

// Rat is a normalised rational (Go's *big.Rat after normalisation): the value
// is sign * num / den with num and den in lowest terms, den >= 1, both as
// decimal digit strings without leading zeroes. Zero is {0, "0", "1"}.
struct Rat {
  int sign = 0;  // -1, 0 or +1
  std::string num = "0";
  std::string den = "1";
  bool operator==(const Rat& o) const { return sign == o.sign && num == o.num && den == o.den; }
  bool operator!=(const Rat& o) const { return !(*this == o); }
  // isInteger is big.Rat.IsInt (theory: isInt): the fractional part is zero,
  // so 1.0 normalises to 1/1 and is an integer.
  bool isInteger() const { return den == "1"; }
};

// ---- port: equalValue ----
// equalValue is deep equality, except that any two numbers are compared by
// mathematical value (1 equals 1.0); values of different kinds are unequal
// (null != 0, "0" != 0); objects are equal when they have the same size and
// every key of one maps to an equal value in the other, in any order.
bool equalValue(const Value& x, const Value& y);

// ---- port: Equal ----
// Equal is the public spelling of equalValue.
bool Equal(const Value& x, const Value& y);

// ---- port: jsonType ----
// jsonType returns the JSON type of v: "null" for a null (Go: invalid)
// value, "integer" for integers and integral floats, "number" for other
// numbers, and "boolean", "string", "array" or "object" otherwise. The bool
// result is Go's ok; every Value has a JSON type, so it is always true.
std::string jsonType(const Value& v, bool* ok = nullptr);

// ---- port: jsonNumber ----
// jsonNumber converts a numeric value to its normalised rational. ok is false
// (and the result zero) when v is not a number.
Rat jsonNumber(const Value& v, bool* ok = nullptr);

// ---- port: hashValue ----
// hashValue appends to h a byte sequence for v that is the same for any two
// values that are Equal: numbers are written as (sign, |numerator|,
// denominator) of their normalised rational, and object keys are written in
// sorted order. Strings and containers are length-prefixed so that distinct
// values do not run together.
void hashValue(std::string* h, const Value& v);

// ---- port: assert ----
// assert panics (throws std::logic_error carrying msg) exactly when cond is
// false.
#ifdef assert
#undef assert
#endif
void assert(bool cond, const std::string& msg);

}  // namespace jsonschema
}  // namespace moonds
