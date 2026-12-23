// Constructors of the GoValue model of Go reflect values (see go_value.h).
#include "moonds/jsonschema/go_value.h"

#include <algorithm>

namespace moonds {
namespace jsonschema {

GoValue GoValue::Bool(bool b) {
  GoValue v;
  v.kind_ = Kind::Bool;
  v.b_ = b;
  return v;
}

GoValue GoValue::Int(int64_t i) {
  GoValue v;
  v.kind_ = Kind::Int;
  v.i_ = i;
  return v;
}

GoValue GoValue::Uint(uint64_t u) {
  GoValue v;
  v.kind_ = Kind::Uint;
  v.u_ = u;
  return v;
}

GoValue GoValue::Float(double f) {
  GoValue v;
  v.kind_ = Kind::Float;
  v.f_ = f;
  return v;
}

GoValue GoValue::JsonNumber(std::string text) {
  GoValue v;
  v.kind_ = Kind::JsonNumber;
  v.s_ = std::move(text);
  return v;
}

GoValue GoValue::String(std::string s) {
  GoValue v;
  v.kind_ = Kind::String;
  v.s_ = std::move(s);
  return v;
}

GoValue GoValue::Slice(std::vector<GoValue> elems) {
  GoValue v;
  v.kind_ = Kind::Slice;
  v.elems_ = std::move(elems);
  return v;
}

GoValue GoValue::NilSlice() {
  GoValue v;
  v.kind_ = Kind::Slice;
  v.nil_ = true;
  return v;
}

GoValue GoValue::Array(std::vector<GoValue> elems) {
  GoValue v;
  v.kind_ = Kind::Array;
  v.elems_ = std::move(elems);
  return v;
}

GoValue GoValue::Map(std::vector<Entry> entries) {
  // Last value wins for a repeated key (as in a Go map literal built in order).
  std::stable_sort(entries.begin(), entries.end(),
                   [](const Entry& a, const Entry& b) { return a.first < b.first; });
  GoValue v;
  v.kind_ = Kind::Map;
  for (size_t i = 0; i < entries.size(); ++i) {
    if (i + 1 < entries.size() && entries[i + 1].first == entries[i].first) continue;
    v.keys_.push_back(std::move(entries[i].first));
    v.elems_.push_back(std::move(entries[i].second));
  }
  return v;
}

GoValue GoValue::NilMap() {
  GoValue v;
  v.kind_ = Kind::Map;
  v.nil_ = true;
  return v;
}

GoValue GoValue::Struct(std::string typeName, std::vector<Entry> fields) {
  GoValue v;
  v.kind_ = Kind::Struct;
  v.s_ = std::move(typeName);
  for (auto& f : fields) {
    v.keys_.push_back(std::move(f.first));
    v.elems_.push_back(std::move(f.second));
  }
  return v;
}

GoValue GoValue::Func(uint64_t typeId, bool isNil) {
  GoValue v;
  v.kind_ = Kind::Func;
  v.u_ = typeId;
  v.nil_ = isNil;
  return v;
}

GoValue GoValue::Chan() {
  GoValue v;
  v.kind_ = Kind::Chan;
  return v;
}

GoValue GoValue::Complex(double re, double im) {
  GoValue v;
  v.kind_ = Kind::Complex;
  v.f_ = re;
  v.im_ = im;
  return v;
}

GoValue GoValue::MapNonStringKey() {
  GoValue v;
  v.kind_ = Kind::MapNonStringKey;
  return v;
}

bool GoValue::isExported(const std::string& name) {
  return !name.empty() && name[0] >= 'A' && name[0] <= 'Z';
}

}  // namespace jsonschema
}  // namespace moonds

