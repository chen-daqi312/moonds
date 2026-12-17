// Port of internal/jsonschema/util.go.
#include "moonds/jsonschema/util.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <stdexcept>
#include <string>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

// ---- port: equalValue ----
// equalValue is the recursive per-kind comparison used by Equal.
// Objects are compared as unordered member sets; numbers by numeric value.
bool equalValue(const Value& a, const Value& b) {
  if (a.kind() != b.kind()) {
    // integers and numbers can compare equal (1 == 1.0 is handled in
    // the caller Equal() which is kind-aware; equalValue is kind-strict).
    return false;
  }
  switch (a.kind()) {
    case Value::Kind::Null:
      return true;
    case Value::Kind::Bool:
      return a.as_bool() == b.as_bool();
    case Value::Kind::Number:
      return a.as_number() == b.as_number();
    case Value::Kind::String:
      return a.as_string() == b.as_string();
    case Value::Kind::Array: {
      const auto& ax = a.as_array();
      const auto& bx = b.as_array();
      if (ax.size() != bx.size()) return false;
      for (size_t i = 0; i < ax.size(); ++i)
        if (!equalValue(ax[i], bx[i])) return false;
      return true;
    }
    case Value::Kind::Object: {
      const auto& ao = a.as_object();
      if (ao.size() != b.as_object().size()) return false;
      for (const auto& kv : ao) {
        const Value* p = b.find(kv.first);
        if (!p || !equalValue(kv.second, *p)) return false;
      }
      return true;
    }
  }
  return false;
}

// ---- port: hashValue ----
// hashValue computes a 64-bit FNV-1a hash of v consistent with equalValue:
// equal values hash equally, and object ordering is normalized.
// Numbers hash their double bit pattern; strings hash UTF-8 bytes.
uint64_t hashValue(const Value& v) {
  static constexpr uint64_t kOffset = 14695981039346656037ULL;
  static constexpr uint64_t kPrime = 1099511628211ULL;
  auto fnv_byte = [](uint64_t h, uint8_t b) -> uint64_t {
    return (h ^ b) * kPrime;
  };
  auto fnv_str = [&](uint64_t h, const std::string& s) -> uint64_t {
    for (unsigned char c : s) h = fnv_byte(h, c);
    return h;
  };

  uint64_t h = kOffset;
  switch (v.kind()) {
    case Value::Kind::Null:
      return fnv_byte(h, 0);
    case Value::Kind::Bool:
      return fnv_byte(h, v.as_bool() ? 1 : 2);
    case Value::Kind::Number: {
      // Hash the double bit pattern for numeric consistency.
      double n = v.as_number();
      uint64_t bits;
      static_assert(sizeof n == sizeof bits, "double size mismatch");
      __builtin_memcpy(&bits, &n, sizeof bits);
      h = fnv_byte(h, 3);
      for (int i = 0; i < 8; ++i) h = fnv_byte(h, (bits >> (i * 8)) & 0xFF);
      return h;
    }
    case Value::Kind::String:
      h = fnv_byte(h, 4);
      return fnv_str(h, v.as_string());
    case Value::Kind::Array:
      h = fnv_byte(h, 5);
      for (const auto& e : v.as_array()) h ^= hashValue(e);
      return h;
    case Value::Kind::Object: {
      // XOR member hashes so order does not matter (equalValue is order-
      // insensitive for objects).
      h = fnv_byte(h, 6);
      uint64_t obj_hash = 0;
      for (const auto& kv : v.as_object()) {
        uint64_t kh = fnv_str(kOffset, kv.first);
        obj_hash ^= (kh * kPrime) ^ hashValue(kv.second);
      }
      return h ^ obj_hash;
    }
  }
  return h;
}

// ---- port: jsonNumber ----
// jsonNumber extracts the numeric value of v.
// Returns true when v is a JSON number and sets *out; false otherwise.
bool jsonNumber(const Value& v, double* out) {
  if (!v.is_number()) return false;
  *out = v.as_number();
  return true;
}

// ---- port: jsonType ----
// jsonType returns the JSON Schema type string for v. Numbers that are
// integers (no fractional part) report "integer"; others report "number".
std::string jsonType(const Value& v) {
  switch (v.kind()) {
    case Value::Kind::Null:   return "null";
    case Value::Kind::Bool:   return "boolean";
    case Value::Kind::Number: return v.is_integer() ? "integer" : "number";
    case Value::Kind::String: return "string";
    case Value::Kind::Array:  return "array";
    case Value::Kind::Object: return "object";
  }
  return "";
}

// ---- port: assert ----
// assert panics (throws std::runtime_error) when e is non-nil, matching
// Go's idiom of calling panic(err) on infallible operations.
void assert(const Error& e) {
  if (e) throw std::runtime_error("jsonschema assert: " + e.message);
}

}  // namespace jsonschema
}  // namespace moonds

