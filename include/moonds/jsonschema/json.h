// Dynamic JSON value used as the instance and keyword-value representation of
// the jsonschema port (Go's `any` holding json.Unmarshal output).
#pragma once
#include <cstdint>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace moonds {
namespace jsonschema {

// Error is Go's `error`: empty message means nil.
struct Error {
  std::string message;
  Error() = default;
  explicit Error(std::string m) : message(std::move(m)) {}
  explicit operator bool() const { return !message.empty(); }
};

class Value {
 public:
  enum class Kind { Null, Bool, Number, String, Array, Object };
  using Array = std::vector<Value>;
  using Object = std::vector<std::pair<std::string, Value>>;  // insertion order

  Value() = default;
  Value(std::nullptr_t) {}
  Value(bool b) : kind_(Kind::Bool), b_(b) {}
  Value(int v) : kind_(Kind::Number), n_(v) {}
  Value(int64_t v) : kind_(Kind::Number), n_(static_cast<double>(v)) {}
  Value(double v) : kind_(Kind::Number), n_(v) {}
  Value(const char* s) : kind_(Kind::String), s_(s) {}
  Value(std::string s) : kind_(Kind::String), s_(std::move(s)) {}
  Value(Array a) : kind_(Kind::Array), a_(std::move(a)) {}
  Value(Object o) : kind_(Kind::Object), o_(std::move(o)) {}

  static Value object() { return Value(Object{}); }
  static Value array() { return Value(Array{}); }

  Kind kind() const { return kind_; }
  bool is_null() const { return kind_ == Kind::Null; }
  bool is_bool() const { return kind_ == Kind::Bool; }
  bool is_number() const { return kind_ == Kind::Number; }
  bool is_integer() const;  // a number with no fractional part
  bool is_string() const { return kind_ == Kind::String; }
  bool is_array() const { return kind_ == Kind::Array; }
  bool is_object() const { return kind_ == Kind::Object; }

  bool as_bool() const { return b_; }
  double as_number() const { return n_; }
  const std::string& as_string() const { return s_; }
  const Array& as_array() const { return a_; }
  Array& as_array() { return a_; }
  const Object& as_object() const { return o_; }
  Object& as_object() { return o_; }

  // Object access. find returns nullptr when absent.
  const Value* find(const std::string& key) const;
  Value* find(const std::string& key);
  void set(const std::string& key, Value v);  // replaces or appends
  bool erase(const std::string& key);

  std::string dump() const;  // compact JSON text

 private:
  Kind kind_ = Kind::Null;
  bool b_ = false;
  double n_ = 0;
  std::string s_;
  Array a_;
  Object o_;
};

// Parse JSON text. Returns an Error on malformed input.
Error Parse(const std::string& text, Value* out);
// Parse or throw std::invalid_argument (for literals in tests).
Value MustParse(const std::string& text);

// Deep JSON equality: objects compare as unordered sets of members, numbers by
// numeric value (1 == 1.0), as JSON Schema's enum/const/uniqueItems require.
bool Equal(const Value& a, const Value& b);

// JSON type name of v; numbers with an integral value report "integer".
std::string TypeName(const Value& v);

}  // namespace jsonschema
}  // namespace moonds
