// Port of internal/jsonschema/util.go.
#include "moonds/jsonschema/util.h"

#include <cmath>
#include <stdexcept>
#include <cstdint>
#include <algorithm>
#include <vector>

namespace moonds {
namespace jsonschema {

namespace {

// Little-endian base-1e9 natural number, enough for the exact value of any
// finite double (at most 2^1024).
struct Nat {
  std::vector<uint32_t> d;
  explicit Nat(uint64_t v) {
    do { d.push_back(static_cast<uint32_t>(v % 1000000000u)); v /= 1000000000u; } while (v);
  }
  void shl(int n) {  // *= 2^n
    for (; n > 0; --n) {
      uint32_t carry = 0;
      for (auto& x : d) {
        uint64_t t = uint64_t(x) * 2 + carry;
        x = static_cast<uint32_t>(t % 1000000000u);
        carry = static_cast<uint32_t>(t / 1000000000u);
      }
      if (carry) d.push_back(carry);
    }
  }
  std::string str() const {
    std::string out = std::to_string(d.back());
    for (size_t i = d.size() - 1; i-- > 0;) {
      std::string part = std::to_string(d[i]);
      out += std::string(9 - part.size(), '0') + part;
    }
    return out;
  }
};

void writeUint(std::string* h, uint64_t u) {
  for (int i = 0; i < 8; ++i) h->push_back(static_cast<char>((u >> (8 * i)) & 0xff));
}

void writeString(std::string* h, const std::string& s) {
  writeUint(h, s.size());
  h->append(s);
}

}  // namespace

// ---- port: Equal ----
// Equal reports whether two JSON values are equal in the JSON Schema sense.
bool Equal(const Value& x, const Value& y) { return equalValue(x, y); }

// ---- port: equalValue ----
bool equalValue(const Value& x, const Value& y) {
  if (x.kind() != y.kind()) return false;
  switch (x.kind()) {
    case Value::Kind::Null:
      return true;
    case Value::Kind::Bool:
      return x.as_bool() == y.as_bool();
    case Value::Kind::Number:
      // Both are binary floating point, which are exact rationals: comparing
      // them with == is comparing n1/d1 with n2/d2.
      return x.as_number() == y.as_number();
    case Value::Kind::String:
      return x.as_string() == y.as_string();
    case Value::Kind::Array: {
      const auto& xs = x.as_array();
      const auto& ys = y.as_array();
      if (xs.size() != ys.size()) return false;
      for (size_t i = 0; i < xs.size(); ++i)
        if (!equalValue(xs[i], ys[i])) return false;
      return true;
    }
    case Value::Kind::Object: {
      const auto& xs = x.as_object();
      if (xs.size() != y.as_object().size()) return false;
      // For each key of x, y has the key and the values are equal.
      for (const auto& kv : xs) {
        const Value* w = y.find(kv.first);
        if (w == nullptr || !equalValue(kv.second, *w)) return false;
      }
      return true;
    }
  }
  return false;
}

// ---- port: jsonType ----
std::string jsonType(const Value& v, bool* ok) {
  if (ok) *ok = true;
  switch (v.kind()) {
    case Value::Kind::Null: return "null";
    case Value::Kind::Bool: return "boolean";
    case Value::Kind::Number: return v.is_integer() ? "integer" : "number";
    case Value::Kind::String: return "string";
    case Value::Kind::Array: return "array";
    case Value::Kind::Object: return "object";
  }
  if (ok) *ok = false;
  return "";
}

// TypeName is the public spelling of jsonType.
std::string TypeName(const Value& v) { return jsonType(v); }

// ---- port: jsonNumber ----
Rat jsonNumber(const Value& v, bool* ok) {
  if (ok) *ok = v.is_number();
  Rat r;
  if (!v.is_number()) return r;
  double x = v.as_number();
  if (x == 0 || !std::isfinite(x)) return r;  // JSON has no Inf/NaN; -0 is 0
  r.sign = x < 0 ? -1 : 1;
  int e = 0;
  double f = std::frexp(std::fabs(x), &e);  // |x| = f * 2^e, f in [0.5, 1)
  uint64_t m = static_cast<uint64_t>(std::ldexp(f, 64 - 11));  // exact 53-bit mantissa
  e -= 64 - 11;
  while ((m & 1) == 0) { m >>= 1; ++e; }  // odd mantissa: num/den in lowest terms
  Nat num(m), den(1);
  if (e >= 0) num.shl(e);
  else den.shl(-e);
  r.num = num.str();
  r.den = den.str();
  return r;
}

// ---- port: hashValue ----
void hashValue(std::string* h, const Value& v) {
  switch (v.kind()) {
    case Value::Kind::Null:
      h->push_back('n');
      return;
    case Value::Kind::Bool:
      h->push_back('b');
      h->push_back(v.as_bool() ? 1 : 0);
      return;
    case Value::Kind::Number: {
      Rat r = jsonNumber(v);
      h->push_back('#');
      h->push_back(static_cast<char>(r.sign + 1));
      writeString(h, r.num);
      writeString(h, r.den);
      return;
    }
    case Value::Kind::String:
      h->push_back('s');
      writeString(h, v.as_string());
      return;
    case Value::Kind::Array:
      h->push_back('[');
      writeUint(h, v.as_array().size());
      for (const auto& e : v.as_array()) hashValue(h, e);
      return;
    case Value::Kind::Object: {
      std::vector<const std::pair<std::string, Value>*> kvs;
      for (const auto& kv : v.as_object()) kvs.push_back(&kv);
      std::sort(kvs.begin(), kvs.end(), [](auto* a, auto* b) { return a->first < b->first; });
      h->push_back('{');
      writeUint(h, kvs.size());
      for (auto* kv : kvs) {
        writeString(h, kv->first);
        hashValue(h, kv->second);
      }
      return;
    }
  }
}

// ---- port: assert ----
void assert(bool cond, const std::string& msg) {
  if (!cond) throw std::logic_error("assertion failed: " + msg);
}

}  // namespace jsonschema
}  // namespace moonds
