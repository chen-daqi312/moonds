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
  void mulSmall(uint32_t m) {  // *= m, m < 1e9
    uint64_t carry = 0;
    for (auto& x : d) {
      uint64_t t = uint64_t(x) * m + carry;
      x = static_cast<uint32_t>(t % 1000000000u);
      carry = t / 1000000000u;
    }
    while (carry) { d.push_back(static_cast<uint32_t>(carry % 1000000000u)); carry /= 1000000000u; }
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

// ratFromDouble is big.Rat.SetFloat64 for a finite x: the exact value of the
// binary float, in lowest terms. Non-finite x gives zero (callers check).
Rat ratFromDouble(double x) {
  Rat r;
  if (x == 0 || !std::isfinite(x)) return r;  // -0 is 0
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

// divSmall divides the decimal digit string s (no leading zeroes) by m when m
// divides it exactly; returns false (s unchanged) otherwise.
bool divSmallExact(std::string* s, unsigned m) {
  std::string q;
  unsigned rem = 0;
  for (char c : *s) {
    rem = rem * 10 + unsigned(c - '0');
    unsigned digit = rem / m;
    rem %= m;
    if (!q.empty() || digit) q.push_back(char('0' + digit));
  }
  if (rem != 0) return false;
  *s = q.empty() ? "0" : q;
  return true;
}

// ratFromDecimal is big.Rat.SetString on the decimal text of a json.Number:
// [+-] digits [. digits] [(e|E) [+-] digits], or [+-] . digits …, with at
// least one mantissa digit. As in Go, an exponent whose magnitude exceeds 1e6
// does not parse ("avoid excessively large exponents") — so json.Number
// ("1e9999999") is not a number — except that a zero mantissa is always 0.
bool ratFromDecimal(const std::string& t, Rat* out) {
  size_t i = 0, n = t.size();
  int sign = 1;
  if (i < n && (t[i] == '+' || t[i] == '-')) sign = t[i++] == '-' ? -1 : 1;
  std::string mant;
  int64_t fracDigits = 0;
  bool anyDigit = false, dot = false;
  for (; i < n; ++i) {
    char c = t[i];
    if (c >= '0' && c <= '9') {
      anyDigit = true;
      if (dot) ++fracDigits;
      if (!mant.empty() || c != '0') mant.push_back(c);
      else if (dot) continue;  // leading zero after the point: counted in fracDigits
    } else if (c == '.' && !dot) {
      dot = true;
    } else {
      break;
    }
  }
  if (!anyDigit) return false;
  int64_t exp = 0;
  if (i < n && (t[i] == 'e' || t[i] == 'E')) {
    ++i;
    int esign = 1;
    if (i < n && (t[i] == '+' || t[i] == '-')) esign = t[i++] == '-' ? -1 : 1;
    if (i >= n) return false;
    for (; i < n; ++i) {
      if (t[i] < '0' || t[i] > '9') return false;
      if (exp < 1000000000) exp = exp * 10 + (t[i] - '0');
    }
    exp *= esign;
  }
  if (i != n) return false;
  Rat r;
  if (mant.empty()) { *out = r; return true; }  // zero, whatever the exponent
  int64_t e10 = exp - fracDigits;
  if (e10 > 1000000 || e10 < -1000000) return false;
  r.sign = sign;
  if (e10 >= 0) {
    r.num = mant + std::string(static_cast<size_t>(e10), '0');
    *out = r;
    return true;
  }
  // mant / (2^k 5^k): cancel the 2s and 5s the numerator holds.
  int64_t k = -e10, k2 = k, k5 = k;
  while (k2 > 0 && divSmallExact(&mant, 2)) --k2;
  while (k5 > 0 && divSmallExact(&mant, 5)) --k5;
  int64_t common = std::min(k2, k5);
  Nat rest(1);
  for (int64_t j = common; j < k2; ++j) rest.mulSmall(2);
  for (int64_t j = common; j < k5; ++j) rest.mulSmall(5);
  r.num = mant;
  r.den = rest.str() + std::string(static_cast<size_t>(common), '0');
  *out = r;
  return true;
}

// ratFromMagnitude is sign * u / 1.
Rat ratFromMagnitude(int sign, uint64_t u) {
  Rat r;
  if (u == 0) return r;
  r.sign = sign;
  r.num = std::to_string(u);
  return r;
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
  if (!v.is_number()) return Rat();
  return ratFromDouble(v.as_number());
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


// ---- Go-value forms (theory JsonValueEquality) ----

namespace {

bool isNumberKind(GoValue::Kind k) {
  return k == GoValue::Kind::Int || k == GoValue::Kind::Uint || k == GoValue::Kind::Float ||
         k == GoValue::Kind::JsonNumber;
}

bool isOtherKind(GoValue::Kind k) {
  return k == GoValue::Kind::Func || k == GoValue::Kind::Chan || k == GoValue::Kind::Complex ||
         k == GoValue::Kind::MapNonStringKey;
}

// equalOther (theory): equalValue on two values of non-JSON kinds.
bool equalOther(const GoValue& x, const GoValue& y) {
  if (x.kind() == GoValue::Kind::Func && y.kind() == GoValue::Kind::Func) {
    if (x.funcType() != y.funcType()) return false;
    if (x.isNil() && y.isNil()) return true;
    throw std::logic_error("cannot compare functions");
  }
  throw std::logic_error("unsupported kind");
}

bool isArrayKind(GoValue::Kind k) { return k == GoValue::Kind::Slice || k == GoValue::Kind::Array; }

// strText (theory): the text of a value of Go string kind — a string, or a
// json.Number that does not parse as a number.
bool strText(const GoValue& v, std::string* out) {
  if (v.kind() == GoValue::Kind::String) { *out = v.text(); return true; }
  if (v.kind() == GoValue::Kind::JsonNumber) {
    bool ok = false;
    jsonNumber(v, &ok);
    if (!ok) { *out = v.text(); return true; }
  }
  return false;
}

// equalFields (theory equalO): key-wise; for a struct only exported fields.
bool equalFields(const GoValue& x, const GoValue& y, bool exportedOnly) {
  std::vector<size_t> xi, yi;
  for (size_t i = 0; i < x.keys().size(); ++i)
    if (!exportedOnly || GoValue::isExported(x.keys()[i])) xi.push_back(i);
  for (size_t i = 0; i < y.keys().size(); ++i)
    if (!exportedOnly || GoValue::isExported(y.keys()[i])) yi.push_back(i);
  if (xi.size() != yi.size()) return false;
  for (size_t n = 0; n < xi.size(); ++n) {
    if (x.keys()[xi[n]] != y.keys()[yi[n]]) return false;
    if (!equalValue(x.elems()[xi[n]], y.elems()[yi[n]])) return false;
  }
  return true;
}

}  // namespace

Rat jsonNumber(const GoValue& v, bool* ok) {
  bool good = false;
  Rat r;
  switch (v.kind()) {
    case GoValue::Kind::Int: {
      int64_t i = v.intValue();
      uint64_t mag = i < 0 ? uint64_t(0) - static_cast<uint64_t>(i) : static_cast<uint64_t>(i);
      r = ratFromMagnitude(i < 0 ? -1 : 1, mag);
      good = true;
      break;
    }
    case GoValue::Kind::Uint:
      r = ratFromMagnitude(1, v.uintValue());
      good = true;
      break;
    case GoValue::Kind::JsonNumber:
      // A json.Number that does not parse is a Go string (see strText).
      good = ratFromDecimal(v.text(), &r);
      break;
    case GoValue::Kind::Float:
      // big.Rat.SetFloat64 fails on Inf and NaN.
      good = std::isfinite(v.floatValue());
      if (good) r = ratFromDouble(v.floatValue());
      break;
    default:
      break;
  }
  if (ok) *ok = good;
  return good ? r : Rat();
}

bool Equal(const GoValue& x, const GoValue& y) { return equalValue(x, y); }

std::string jsonType(const GoValue& v, bool* ok) {
  using K = GoValue::Kind;
  if (ok) *ok = true;
  switch (v.kind()) {
    case K::Invalid: return "null";
    case K::Int:
    case K::Uint: return "integer";
    case K::Float: {
      double f = v.floatValue();
      return std::trunc(f) == f ? "integer" : "number";  // as math.Trunc(f) == f
    }
    case K::JsonNumber:
    case K::String: return "string";
    case K::Bool: return "boolean";
    case K::Slice:
    case K::Array: return "array";
    case K::Map:
    case K::MapNonStringKey:
    case K::Struct: return "object";
    case K::Func:
    case K::Chan:
    case K::Complex: break;
  }
  if (ok) *ok = false;
  return "";
}

namespace {
// The tokens of the theory's Tok, each tagged so that their bytes cannot run
// together: num r, byte b, str s (length-prefixed), len n.
void tokNum(std::string* h, const Rat& r) {
  h->push_back('#');
  h->push_back(static_cast<char>(r.sign + 1));
  writeString(h, r.num);
  writeString(h, r.den);
}
void tokByte(std::string* h, unsigned char b) { h->push_back('B'); h->push_back(static_cast<char>(b)); }
void tokStr(std::string* h, const std::string& s) { h->push_back('s'); writeString(h, s); }
void tokLen(std::string* h, uint64_t n) { h->push_back('L'); writeUint(h, n); }
}  // namespace

void hashValue(std::string* h, const GoValue& v) {
  using K = GoValue::Kind;
  switch (v.kind()) {
    case K::Invalid:
      tokByte(h, 0);
      return;
    case K::Bool:
      tokByte(h, v.boolValue() ? 1 : 0);
      return;
    case K::Int:
    case K::Uint:
    case K::Float:
    case K::JsonNumber: {
      bool ok = false;
      Rat r = jsonNumber(v, &ok);
      if (ok) tokNum(h, r);
      else if (v.kind() == K::JsonNumber) tokStr(h, v.text());  // a Go string
      return;  // a non-finite float writes nothing
    }
    case K::String:
      tokStr(h, v.text());
      return;
    case K::Slice:
    case K::Array:
      tokLen(h, v.elems().size());
      for (const auto& e : v.elems()) hashValue(h, e);
      return;
    case K::Map:
      tokLen(h, v.elems().size());
      for (size_t i = 0; i < v.elems().size(); ++i) {  // keys are kept sorted
        tokStr(h, v.keys()[i]);
        hashValue(h, v.elems()[i]);
      }
      return;
    case K::Struct:
      for (size_t i = 0; i < v.elems().size(); ++i)
        if (GoValue::isExported(v.keys()[i])) hashValue(h, v.elems()[i]);
      return;
    // hashOther (theory): the kinds that are not JSON.
    case K::Complex:
      tokNum(h, ratFromDouble(v.floatValue()));
      tokNum(h, ratFromDouble(v.imagValue()));
      return;
    case K::Func:
    case K::Chan:
      throw std::logic_error("unsupported kind");
    case K::MapNonStringKey:
      throw std::logic_error("map with non-string key");
  }
}

bool equalValue(const GoValue& x, const GoValue& y) {
  using K = GoValue::Kind;
  // An invalid (nil interface) value is equal exactly to another invalid one.
  if (x.kind() == K::Invalid || y.kind() == K::Invalid) return x.kind() == y.kind();
  // Kinds that are not JSON: functions, channels, complex numbers, maps with
  // non-string keys.
  if (isOtherKind(x.kind()) && isOtherKind(y.kind())) return equalOther(x, y);
  if (isOtherKind(x.kind()) || isOtherKind(y.kind())) return false;
  // A nil slice differs from an empty one; slices compare element-wise.
  if (isArrayKind(x.kind()) && isArrayKind(y.kind())) {
    if (x.kind() != y.kind() || x.isNil() != y.isNil()) return false;
    if (x.elems().size() != y.elems().size()) return false;
    for (size_t i = 0; i < x.elems().size(); ++i)
      if (!equalValue(x.elems()[i], y.elems()[i])) return false;
    return true;
  }
  // A nil map differs from an empty one; maps compare key-wise.
  if (x.kind() == K::Map && y.kind() == K::Map)
    return x.isNil() == y.isNil() && equalFields(x, y, false);
  // Structs must have the same type and compare their exported fields.
  if (x.kind() == K::Struct && y.kind() == K::Struct)
    return x.text() == y.text() && equalFields(x, y, true);
  if (x.kind() == K::Bool && y.kind() == K::Bool) return x.boolValue() == y.boolValue();
  // Numbers compare by mathematical value, whatever their Go kinds.
  bool okx = false, oky = false;
  Rat a = isNumberKind(x.kind()) ? jsonNumber(x, &okx) : Rat();
  Rat b = isNumberKind(y.kind()) ? jsonNumber(y, &oky) : Rat();
  if (okx && oky) return a == b;
  // Values of Go string kind compare by text.
  std::string s, t;
  if (strText(x, &s) && strText(y, &t)) return s == t;
  // Values of different kinds are unequal.
  return false;
}

}  // namespace jsonschema
}  // namespace moonds
