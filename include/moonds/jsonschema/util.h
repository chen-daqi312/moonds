// Port of internal/jsonschema/util.go: JSON-value semantics shared by
// validation — equality in the JSON Schema sense, the JSON type of a value,
// normalised numbers, a hash that agrees with equality, and assert.
#pragma once
#include <string>

#include "moonds/jsonschema/go_value.h"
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


// ---- Go-value forms (theory JsonValueEquality: JVal) ----
// The Go functions take `any`; these overloads give them the Go kinds that a
// parsed Value cannot carry (see go_value.h).

// equalValue on Go values: reflect.DeepEqual except that numbers compare by
// mathematical value. An invalid (nil) value equals only another invalid
// value; values of different kinds are unequal; a nil slice (map) differs
// from an empty one; slices compare element-wise, maps key-wise, and structs
// must have the same type and compare their exported fields only.
bool equalValue(const GoValue& x, const GoValue& y);
bool Equal(const GoValue& x, const GoValue& y);

// jsonNumber on Go values: succeeds (ok = true) for ints, uints, finite
// floats and json.Numbers that parse; the result is the normalised rational.
Rat jsonNumber(const GoValue& v, bool* ok = nullptr);

// hashValue on Go values (theory hashV): writes Equal values identically —
// numbers as their normalised rational (an unparseable json.Number as its
// text, like a string), arrays and maps with a length prefix, maps in sorted
// key order (each key then its value), and structs as the values of their
// exported fields only. An invalid value writes byte 0, a bool byte 0 or 1.
//
// Kinds that are not JSON (theory equalOther / hashOther; a Go panic is a
// std::logic_error): equalValue compares two functions only when both are nil
// and of the same type — functions of different types are unequal, any other
// pair of functions panics ("cannot compare functions") — and panics
// ("unsupported kind") on two values of any other non-JSON kind; a non-JSON
// value and a JSON value are of different kinds, so unequal. hashValue panics
// on functions and channels ("unsupported kind") and on maps with non-string
// keys ("map with non-string key"), and writes a complex number as its real
// then its imaginary part.
void hashValue(std::string* h, const GoValue& v);

// jsonType on Go values: nil -> "null"; ints, uints and integral floats ->
// "integer"; other floats -> "number"; bool/string -> "boolean"/"string" (a
// json.Number has Go string kind, so "string"); slices and arrays (nil ones
// too) -> "array"; maps and structs -> "object". Functions, channels and
// complex numbers have no JSON type: "" with ok = false.
std::string jsonType(const GoValue& v, bool* ok = nullptr);

}  // namespace jsonschema
}  // namespace moonds
