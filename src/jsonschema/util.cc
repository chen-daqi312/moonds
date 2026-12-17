// Port of internal/jsonschema/util.go.
#include "moonds/jsonschema/util.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

namespace {

jsonRat toRat(double d) {
  jsonRat r;
  if (d == 0) return r;  // +0 and -0 are both the rational 0
  r.neg = d < 0;
  int e = 0;
  double m = std::frexp(std::fabs(d), &e);          // m in [0.5, 1)
  uint64_t mant = static_cast<uint64_t>(std::ldexp(m, 53));  // exact
  e -= 53;
  while ((mant & 1) == 0) { mant >>= 1; ++e; }
  r.num = mant;
  r.exp2 = e;
  return r;
}

// The byte sink hashValue writes to: FNV-1a over the sequence of bytes.
struct hashWriter {
  uint64_t h = 14695981039346656037ULL;
  void writeByte(uint8_t b) { h = (h ^ b) * 1099511628211ULL; }
  void writeUint(uint64_t u) { for (int i = 0; i < 8; ++i) writeByte((u >> (8 * i)) & 0xFF); }
  void writeString(const std::string& s) {
    writeUint(s.size());
    for (unsigned char c : s) writeByte(c);
  }
};

void writeValue(hashWriter& w, const Value& v) {
  switch (v.kind()) {
    case Value::Kind::Null: w.writeByte('n'); return;
    case Value::Kind::Bool: w.writeByte(v.as_bool() ? 't' : 'f'); return;
    case Value::Kind::Number: {
      // (sign, |numerator|, denominator) of the normalised rational.
      jsonRat r = toRat(v.as_number());
      w.writeByte('#');
      w.writeByte(r.neg ? '-' : '+');
      w.writeUint(r.num);
      w.writeUint(static_cast<uint64_t>(static_cast<int64_t>(r.exp2)));
      return;
    }
    case Value::Kind::String: w.writeByte('s'); w.writeString(v.as_string()); return;
    case Value::Kind::Array:
      w.writeByte('[');
      w.writeUint(v.as_array().size());
      for (const auto& e : v.as_array()) writeValue(w, e);
      return;
    case Value::Kind::Object: {
      // Map keys are written in sorted order so member order does not matter.
      std::vector<const std::pair<std::string, Value>*> kvs;
      for (const auto& kv : v.as_object()) kvs.push_back(&kv);
      std::sort(kvs.begin(), kvs.end(),
                [](auto* a, auto* b) { return a->first < b->first; });
      w.writeByte('{');
      w.writeUint(kvs.size());
      for (auto* kv : kvs) { w.writeString(kv->first); writeValue(w, kv->second); }
      return;
    }
  }
}

}  // namespace

// ---- port: equalValue ----
// equalValue is DeepEqual except that numbers compare as rationals (1 == 1.0,
// 0 == -0); values of different kinds are unequal (null != 0, "0" != 0); objects
// are equal when they have the same size and every key of one maps to an
// equal value in the other, regardless of order. (This Value model has no
// nil-vs-empty container distinction: a parsed JSON container is never nil.)
bool equalValue(const Value& a, const Value& b) {
  if (a.kind() != b.kind()) return false;
  switch (a.kind()) {
    case Value::Kind::Null:
      return true;
    case Value::Kind::Bool:
      return a.as_bool() == b.as_bool();
    case Value::Kind::Number:
      return toRat(a.as_number()) == toRat(b.as_number());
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
// hashValue writes the same byte sequence for values that are Equal and
// returns its FNV-1a hash (used for uniqueItems).
uint64_t hashValue(const Value& v) {
  hashWriter w;
  writeValue(w, v);
  return w.h;
}

// ---- port: jsonNumber ----
bool jsonNumber(const Value& v, double* out) {
  if (!v.is_number()) return false;
  *out = v.as_number();
  return true;
}

bool jsonNumber(const Value& v, jsonRat* out) {
  if (!v.is_number()) return false;
  *out = toRat(v.as_number());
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

void assert(bool cond, const std::string& msg) {
  if (!cond) throw std::logic_error("jsonschema assert: " + msg);
}

}  // namespace jsonschema
}  // namespace moonds

