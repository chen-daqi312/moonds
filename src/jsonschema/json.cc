#include "moonds/jsonschema/json.h"

#include <cmath>
#include <cstdio>
#include <cstdlib>

namespace moonds {
namespace jsonschema {

bool Value::is_integer() const {
  return kind_ == Kind::Number && std::isfinite(n_) && std::floor(n_) == n_;
}

const Value* Value::find(const std::string& key) const {
  for (auto& kv : o_) if (kv.first == key) return &kv.second;
  return nullptr;
}
Value* Value::find(const std::string& key) {
  for (auto& kv : o_) if (kv.first == key) return &kv.second;
  return nullptr;
}
void Value::set(const std::string& key, Value v) {
  if (kind_ != Kind::Object) { *this = Value(Object{}); }
  if (Value* p = find(key)) { *p = std::move(v); return; }
  o_.emplace_back(key, std::move(v));
}
bool Value::erase(const std::string& key) {
  for (auto it = o_.begin(); it != o_.end(); ++it)
    if (it->first == key) { o_.erase(it); return true; }
  return false;
}

static void dumpString(const std::string& s, std::string* out) {
  out->push_back('"');
  for (unsigned char c : s) {
    switch (c) {
      case '"': *out += "\\\""; break;
      case '\\': *out += "\\\\"; break;
      case '\n': *out += "\\n"; break;
      case '\r': *out += "\\r"; break;
      case '\t': *out += "\\t"; break;
      case '\b': *out += "\\b"; break;
      case '\f': *out += "\\f"; break;
      default:
        if (c < 0x20) {
          char buf[8];
          std::snprintf(buf, sizeof buf, "\\u%04x", c);
          *out += buf;
        } else {
          out->push_back(static_cast<char>(c));
        }
    }
  }
  out->push_back('"');
}

static void dumpTo(const Value& v, std::string* out) {
  switch (v.kind()) {
    case Value::Kind::Null: *out += "null"; break;
    case Value::Kind::Bool: *out += v.as_bool() ? "true" : "false"; break;
    case Value::Kind::Number: {
      double n = v.as_number();
      char buf[32];
      if (v.is_integer() && std::fabs(n) < 1e15) {
        std::snprintf(buf, sizeof buf, "%lld", static_cast<long long>(n));
      } else {
        std::snprintf(buf, sizeof buf, "%.17g", n);
      }
      *out += buf;
      break;
    }
    case Value::Kind::String: dumpString(v.as_string(), out); break;
    case Value::Kind::Array: {
      out->push_back('[');
      bool first = true;
      for (auto& e : v.as_array()) {
        if (!first) out->push_back(',');
        first = false;
        dumpTo(e, out);
      }
      out->push_back(']');
      break;
    }
    case Value::Kind::Object: {
      out->push_back('{');
      bool first = true;
      for (auto& kv : v.as_object()) {
        if (!first) out->push_back(',');
        first = false;
        dumpString(kv.first, out);
        out->push_back(':');
        dumpTo(kv.second, out);
      }
      out->push_back('}');
      break;
    }
  }
}

std::string Value::dump() const {
  std::string out;
  dumpTo(*this, &out);
  return out;
}

namespace {
struct Parser {
  const std::string& t;
  size_t i = 0;
  std::string err;
  explicit Parser(const std::string& s) : t(s) {}

  void ws() { while (i < t.size() && (t[i] == ' ' || t[i] == '\n' || t[i] == '\r' || t[i] == '\t')) ++i; }
  bool fail(const std::string& m) {
    if (err.empty()) err = "json: " + m + " at offset " + std::to_string(i);
    return false;
  }
  static void putUTF8(uint32_t cp, std::string* s) {
    if (cp < 0x80) s->push_back(static_cast<char>(cp));
    else if (cp < 0x800) { s->push_back(static_cast<char>(0xC0 | (cp >> 6))); s->push_back(static_cast<char>(0x80 | (cp & 0x3F))); }
    else if (cp < 0x10000) { s->push_back(static_cast<char>(0xE0 | (cp >> 12))); s->push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F))); s->push_back(static_cast<char>(0x80 | (cp & 0x3F))); }
    else { s->push_back(static_cast<char>(0xF0 | (cp >> 18))); s->push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3F))); s->push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F))); s->push_back(static_cast<char>(0x80 | (cp & 0x3F))); }
  }
  bool hex4(uint32_t* out) {
    if (i + 4 > t.size()) return fail("short \\u escape");
    uint32_t v = 0;
    for (int k = 0; k < 4; ++k) {
      char c = t[i++];
      v <<= 4;
      if (c >= '0' && c <= '9') v |= c - '0';
      else if (c >= 'a' && c <= 'f') v |= c - 'a' + 10;
      else if (c >= 'A' && c <= 'F') v |= c - 'A' + 10;
      else return fail("bad \\u escape");
    }
    *out = v;
    return true;
  }
  bool str(std::string* s) {
    if (t[i] != '"') return fail("expected string");
    ++i;
    while (i < t.size()) {
      char c = t[i++];
      if (c == '"') return true;
      if (c == '\\') {
        if (i >= t.size()) break;
        char e = t[i++];
        switch (e) {
          case '"': s->push_back('"'); break;
          case '\\': s->push_back('\\'); break;
          case '/': s->push_back('/'); break;
          case 'b': s->push_back('\b'); break;
          case 'f': s->push_back('\f'); break;
          case 'n': s->push_back('\n'); break;
          case 'r': s->push_back('\r'); break;
          case 't': s->push_back('\t'); break;
          case 'u': {
            uint32_t cp = 0;
            if (!hex4(&cp)) return false;
            if (cp >= 0xD800 && cp < 0xDC00 && i + 1 < t.size() && t[i] == '\\' && t[i + 1] == 'u') {
              i += 2;
              uint32_t lo = 0;
              if (!hex4(&lo)) return false;
              cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
            }
            putUTF8(cp, s);
            break;
          }
          default: return fail("bad escape");
        }
      } else {
        s->push_back(c);
      }
    }
    return fail("unterminated string");
  }
  bool value(Value* out, int depth) {
    if (depth > 1000) return fail("nesting too deep");
    ws();
    if (i >= t.size()) return fail("unexpected end");
    char c = t[i];
    if (c == '{') {
      ++i;
      Value o = Value::object();
      ws();
      if (i < t.size() && t[i] == '}') { ++i; *out = std::move(o); return true; }
      for (;;) {
        ws();
        std::string k;
        if (i >= t.size() || !str(&k)) return fail("expected key");
        ws();
        if (i >= t.size() || t[i] != ':') return fail("expected ':'");
        ++i;
        Value v;
        if (!value(&v, depth + 1)) return false;
        o.set(k, std::move(v));
        ws();
        if (i < t.size() && t[i] == ',') { ++i; continue; }
        if (i < t.size() && t[i] == '}') { ++i; break; }
        return fail("expected ',' or '}'");
      }
      *out = std::move(o);
      return true;
    }
    if (c == '[') {
      ++i;
      Value::Array a;
      ws();
      if (i < t.size() && t[i] == ']') { ++i; *out = Value(std::move(a)); return true; }
      for (;;) {
        Value v;
        if (!value(&v, depth + 1)) return false;
        a.push_back(std::move(v));
        ws();
        if (i < t.size() && t[i] == ',') { ++i; continue; }
        if (i < t.size() && t[i] == ']') { ++i; break; }
        return fail("expected ',' or ']'");
      }
      *out = Value(std::move(a));
      return true;
    }
    if (c == '"') {
      std::string s;
      if (!str(&s)) return false;
      *out = Value(std::move(s));
      return true;
    }
    if (t.compare(i, 4, "true") == 0) { i += 4; *out = Value(true); return true; }
    if (t.compare(i, 5, "false") == 0) { i += 5; *out = Value(false); return true; }
    if (t.compare(i, 4, "null") == 0) { i += 4; *out = Value(); return true; }
    if (c == '-' || (c >= '0' && c <= '9')) {
      size_t start = i;
      if (t[i] == '-') ++i;
      while (i < t.size() && ((t[i] >= '0' && t[i] <= '9') || t[i] == '.' || t[i] == 'e' || t[i] == 'E' || t[i] == '+' || t[i] == '-')) ++i;
      std::string num = t.substr(start, i - start);
      char* end = nullptr;
      double d = std::strtod(num.c_str(), &end);
      if (end != num.c_str() + num.size()) return fail("bad number");
      *out = Value(d);
      return true;
    }
    return fail("unexpected character");
  }
};
}  // namespace

Error Parse(const std::string& text, Value* out) {
  Parser p(text);
  Value v;
  if (!p.value(&v, 0)) return Error(p.err);
  p.ws();
  if (p.i != text.size()) { p.fail("trailing data"); return Error(p.err); }
  *out = std::move(v);
  return Error();
}

Value MustParse(const std::string& text) {
  Value v;
  if (Error e = Parse(text, &v)) throw std::invalid_argument(e.message);
  return v;
}

bool Equal(const Value& a, const Value& b) {
  if (a.kind() != b.kind()) return false;
  switch (a.kind()) {
    case Value::Kind::Null: return true;
    case Value::Kind::Bool: return a.as_bool() == b.as_bool();
    case Value::Kind::Number: return a.as_number() == b.as_number();
    case Value::Kind::String: return a.as_string() == b.as_string();
    case Value::Kind::Array: {
      auto& x = a.as_array();
      auto& y = b.as_array();
      if (x.size() != y.size()) return false;
      for (size_t i = 0; i < x.size(); ++i) if (!Equal(x[i], y[i])) return false;
      return true;
    }
    case Value::Kind::Object: {
      auto& x = a.as_object();
      if (x.size() != b.as_object().size()) return false;
      for (auto& kv : x) {
        const Value* o = b.find(kv.first);
        if (!o || !Equal(kv.second, *o)) return false;
      }
      return true;
    }
  }
  return false;
}

std::string TypeName(const Value& v) {
  switch (v.kind()) {
    case Value::Kind::Null: return "null";
    case Value::Kind::Bool: return "boolean";
    case Value::Kind::Number: return v.is_integer() ? "integer" : "number";
    case Value::Kind::String: return "string";
    case Value::Kind::Array: return "array";
    case Value::Kind::Object: return "object";
  }
  return "";
}

}  // namespace jsonschema
}  // namespace moonds
