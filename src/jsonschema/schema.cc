// Port of internal/jsonschema/schema.go.
#include "moonds/jsonschema/schema.h"
#include "moonds/jsonschema/json_pointer.h"

#include <algorithm>
#include <cmath>

namespace moonds {
namespace jsonschema {

// Value conversions for each Schema field type, used by schemaFieldInfos.
namespace {

Value toValue(const std::string& s, Error*) { return Value(s); }
Value toValue(bool b, Error*) { return Value(b); }
Value toValue(const std::optional<double>& d, Error*) { return Value(*d); }
Value toValue(const std::optional<int64_t>& d, Error*) { return Value(*d); }
Value toValue(const std::optional<Value>& v, Error*) { return *v; }
Value toValue(const std::vector<Value>& v, Error*) { return Value(Value::Array(v)); }
Value toValue(const std::vector<std::string>& v, Error*) {
  Value::Array a;
  for (auto& s : v) a.emplace_back(s);
  return Value(std::move(a));
}
Value toValue(const std::map<std::string, bool>& m, Error*) {
  Value o = Value::object();
  for (auto& kv : m) o.set(kv.first, Value(kv.second));
  return o;
}
Value toValue(const std::map<std::string, std::vector<std::string>>& m, Error* e) {
  Value o = Value::object();
  for (auto& kv : m) o.set(kv.first, toValue(kv.second, e));
  return o;
}
Value toValue(const SchemaPtr& s, Error* e) {
  Value v;
  if (Error err = s->MarshalJSON(&v)) *e = err;
  return v;
}
Value toValue(const std::vector<SchemaPtr>& v, Error* e) {
  Value::Array a;
  for (auto& s : v) a.push_back(toValue(s, e));
  return Value(std::move(a));
}
Value toValue(const std::map<std::string, SchemaPtr>& m, Error* e) {
  Value o = Value::object();
  for (auto& kv : m) o.set(kv.first, toValue(kv.second, e));
  return o;
}

bool isEmpty(const std::string& s) { return s.empty(); }
bool isEmpty(bool b) { return !b; }
template <typename T> bool isEmpty(const std::optional<T>& o) { return !o.has_value(); }
template <typename T> bool isEmpty(const std::vector<T>& v) { return v.empty(); }
template <typename K, typename V> bool isEmpty(const std::map<K, V>& m) { return m.empty(); }
bool isEmpty(const SchemaPtr& s) { return s == nullptr; }

Error typeErr(const std::string& want, const Value& got) {
  return Error("jsonschema: want " + want + ", got " + TypeName(got));
}

Error fromValue(const Value& v, std::string* out) {
  if (!v.is_string()) return typeErr("string", v);
  *out = v.as_string();
  return Error();
}
Error fromValue(const Value& v, bool* out) {
  if (!v.is_bool()) return typeErr("boolean", v);
  *out = v.as_bool();
  return Error();
}
Error fromValue(const Value& v, std::optional<double>* out) {
  if (!v.is_number()) return typeErr("number", v);
  *out = v.as_number();
  return Error();
}
Error fromValue(const Value& v, std::optional<int64_t>* out) {
  integer i;
  if (Error e = i.UnmarshalJSON(v)) return e;
  *out = i.v;
  return Error();
}
Error fromValue(const Value& v, std::optional<Value>* out) {
  *out = v;
  return Error();
}
Error fromValue(const Value& v, std::vector<Value>* out) {
  if (!v.is_array()) return typeErr("array", v);
  *out = v.as_array();
  return Error();
}
Error fromValue(const Value& v, std::vector<std::string>* out) {
  if (!v.is_array()) return typeErr("array", v);
  out->clear();
  for (auto& e : v.as_array()) {
    std::string s;
    if (Error err = fromValue(e, &s)) return err;
    out->push_back(s);
  }
  return Error();
}
Error fromValue(const Value& v, std::map<std::string, bool>* out) {
  if (!v.is_object()) return typeErr("object", v);
  out->clear();
  for (auto& kv : v.as_object()) {
    bool b = false;
    if (Error err = fromValue(kv.second, &b)) return err;
    (*out)[kv.first] = b;
  }
  return Error();
}
Error fromValue(const Value& v, std::map<std::string, std::vector<std::string>>* out) {
  if (!v.is_object()) return typeErr("object", v);
  out->clear();
  for (auto& kv : v.as_object()) {
    std::vector<std::string> s;
    if (Error err = fromValue(kv.second, &s)) return err;
    (*out)[kv.first] = s;
  }
  return Error();
}
Error fromValue(const Value& v, SchemaPtr* out) {
  auto s = std::make_shared<Schema>();
  if (Error err = s->UnmarshalJSON(v)) return err;
  *out = s;
  return Error();
}
Error fromValue(const Value& v, std::vector<SchemaPtr>* out) {
  if (!v.is_array()) return typeErr("array", v);
  out->clear();
  for (auto& e : v.as_array()) {
    SchemaPtr s;
    if (Error err = fromValue(e, &s)) return err;
    out->push_back(s);
  }
  return Error();
}
Error fromValue(const Value& v, std::map<std::string, SchemaPtr>* out) {
  if (!v.is_object()) return typeErr("object", v);
  out->clear();
  for (auto& kv : v.as_object()) {
    SchemaPtr s;
    if (Error err = fromValue(kv.second, &s)) return err;
    (*out)[kv.first] = s;
  }
  return Error();
}

template <typename T> bool visitChildren(const T&, const std::function<bool(Schema*)>&) { return true; }
bool visitChildren(const SchemaPtr& s, const std::function<bool(Schema*)>& f) {
  return !s || f(s.get());
}
bool visitChildren(const std::vector<SchemaPtr>& v, const std::function<bool(Schema*)>& f) {
  for (auto& s : v) if (s && !f(s.get())) return false;
  return true;
}
bool visitChildren(const std::map<std::string, SchemaPtr>& m, const std::function<bool(Schema*)>& f) {
  for (auto& kv : m) if (kv.second && !f(kv.second.get())) return false;
  return true;
}

using NamedFn = std::function<bool(Schema*, const std::string&)>;
template <typename T> bool visitNamedChildren(const T&, const std::string&, const NamedFn&) { return true; }
bool visitNamedChildren(const SchemaPtr& s, const std::string& kw, const NamedFn& f) {
  return !s || f(s.get(), "/" + kw);
}
bool visitNamedChildren(const std::vector<SchemaPtr>& v, const std::string& kw, const NamedFn& f) {
  for (size_t i = 0; i < v.size(); ++i)
    if (v[i] && !f(v[i].get(), "/" + kw + "/" + std::to_string(i))) return false;
  return true;
}
bool visitNamedChildren(const std::map<std::string, SchemaPtr>& m, const std::string& kw,
                        const NamedFn& f) {
  // std::map iterates in sorted key order.
  for (auto& kv : m)
    if (kv.second && !f(kv.second.get(), "/" + kw + "/" + escapeJSONPointerSegment(kv.first)))
      return false;
  return true;
}

template <typename T>
structFieldInfo field(const char* name, const char* jsonName, T Schema::*mp) {
  structFieldInfo fi;
  fi.name = name;
  fi.jsonName = jsonName;
  fi.type = &typeid(T);
  fi.empty = [mp](const Schema& s) { return isEmpty(s.*mp); };
  fi.get = [mp](const Schema& s, Error* e) { return toValue(s.*mp, e); };
  fi.set = [mp](Schema& s, const Value& v) { return fromValue(v, &(s.*mp)); };
  fi.visit = [mp](const Schema& s, const std::function<bool(Schema*)>& f) {
    return visitChildren(s.*mp, f);
  };
  std::string kw = jsonName;
  fi.visitNamed = [mp, kw](const Schema& s, const NamedFn& f) {
    return visitNamedChildren(s.*mp, kw, f);
  };
  return fi;
}

}  // namespace

// ---- port: falseSchema ----
SchemaPtr falseSchema() {
  auto s = std::make_shared<Schema>();
  s->Not = std::make_shared<Schema>();
  return s;
}

// ---- port: Schema::String ----
// String returns a short description of the schema for error messages.
std::string Schema::String() const {
  // 1. a non-empty URI (the resolved one, else the literal $id)
  if (!uri_.empty()) return uri_;
  if (!ID.empty()) return ID;
  // 2. an anchor, static before dynamic, qualified by the base URI
  const std::string& a = !Anchor.empty() ? Anchor : DynamicAnchor;
  if (!a.empty()) {
    if (!base_uri_.empty()) return "\"" + base_uri_ + "\", anchor " + a;
    return "anchor " + a;
  }
  // 3. the JSON-pointer path
  if (!path_.empty()) return path_;
  return "<anonymous schema>";
}

// ---- port: Schema::ResolvedRef ----
const Schema* Schema::ResolvedRef() const { return resolved_ref_; }

// ---- port: Schema::basicChecks ----
// basicChecks reports keyword combinations no schema may contain.
Error Schema::basicChecks() const {
  if (!Type.empty() && !Types.empty())
    return Error("both Type and Types are set; at most one should be");
  if (!Defs.empty() && !Definitions.empty())
    return Error("both Defs and Definitions are set; at most one should be");
  return Error();
}

// IsRequired reports whether prop is listed in Required.
bool Schema::IsRequired(const std::string& prop) const {
  return std::find(Required.begin(), Required.end(), prop) != Required.end();
}

// ---- port: integer::UnmarshalJSON ----
Error integer::UnmarshalJSON(const Value& data) {
  if (!data.is_number()) return Error("jsonschema: " + data.dump() + " is not a number");
  double f = data.as_number();
  // An integral float such as 1.0 is accepted; 1.5 is not.
  if (!data.is_integer()) return Error("jsonschema: " + data.dump() + " is not an integer value");
  // Outside int64: the value cannot be held by any Go int.
  if (!(f >= -9223372036854775808.0 && f < 9223372036854775808.0))
    return Error("jsonschema: " + data.dump() + " cannot be unmarshaled into an int");
  if (f > 2147483647.0 || f < -2147483648.0)
    return Error("jsonschema: " + data.dump() + " integer is out of range");
  v = static_cast<int64_t>(f);
  return Error();
}

// ---- port: schemaType ----
const std::type_info& schemaType = typeid(SchemaPtr);
// ---- port: schemaSliceType ----
const std::type_info& schemaSliceType = typeid(std::vector<SchemaPtr>);
// ---- port: schemaMapType ----
const std::type_info& schemaMapType = typeid(std::map<std::string, SchemaPtr>);

// ---- port: schemaFieldInfos ----
const std::vector<structFieldInfo> schemaFieldInfos = {
    field("ID", "$id", &Schema::ID),
    field("Schema", "$schema", &Schema::Schema_),
    field("Ref", "$ref", &Schema::Ref),
    field("Comment", "$comment", &Schema::Comment),
    field("Defs", "$defs", &Schema::Defs),
    field("Definitions", "definitions", &Schema::Definitions),
    field("Anchor", "$anchor", &Schema::Anchor),
    field("DynamicAnchor", "$dynamicAnchor", &Schema::DynamicAnchor),
    field("DynamicRef", "$dynamicRef", &Schema::DynamicRef),
    field("Vocabulary", "$vocabulary", &Schema::Vocabulary),
    field("Title", "title", &Schema::Title),
    field("Description", "description", &Schema::Description),
    field("Default", "default", &Schema::Default),
    field("Deprecated", "deprecated", &Schema::Deprecated),
    field("ReadOnly", "readOnly", &Schema::ReadOnly),
    field("WriteOnly", "writeOnly", &Schema::WriteOnly),
    field("Examples", "examples", &Schema::Examples),
    field("Enum", "enum", &Schema::Enum),
    field("Const", "const", &Schema::Const),
    field("MultipleOf", "multipleOf", &Schema::MultipleOf),
    field("Minimum", "minimum", &Schema::Minimum),
    field("Maximum", "maximum", &Schema::Maximum),
    field("ExclusiveMinimum", "exclusiveMinimum", &Schema::ExclusiveMinimum),
    field("ExclusiveMaximum", "exclusiveMaximum", &Schema::ExclusiveMaximum),
    field("MinLength", "minLength", &Schema::MinLength),
    field("MaxLength", "maxLength", &Schema::MaxLength),
    field("Pattern", "pattern", &Schema::Pattern),
    field("PrefixItems", "prefixItems", &Schema::PrefixItems),
    field("Items", "items", &Schema::Items),
    field("MinItems", "minItems", &Schema::MinItems),
    field("MaxItems", "maxItems", &Schema::MaxItems),
    field("AdditionalItems", "additionalItems", &Schema::AdditionalItems),
    field("UniqueItems", "uniqueItems", &Schema::UniqueItems),
    field("Contains", "contains", &Schema::Contains),
    field("MinContains", "minContains", &Schema::MinContains),
    field("MaxContains", "maxContains", &Schema::MaxContains),
    field("UnevaluatedItems", "unevaluatedItems", &Schema::UnevaluatedItems),
    field("MinProperties", "minProperties", &Schema::MinProperties),
    field("MaxProperties", "maxProperties", &Schema::MaxProperties),
    field("Required", "required", &Schema::Required),
    field("DependentRequired", "dependentRequired", &Schema::DependentRequired),
    field("Properties", "properties", &Schema::Properties),
    field("PatternProperties", "patternProperties", &Schema::PatternProperties),
    field("AdditionalProperties", "additionalProperties", &Schema::AdditionalProperties),
    field("PropertyNames", "propertyNames", &Schema::PropertyNames),
    field("UnevaluatedProperties", "unevaluatedProperties", &Schema::UnevaluatedProperties),
    field("AllOf", "allOf", &Schema::AllOf),
    field("AnyOf", "anyOf", &Schema::AnyOf),
    field("OneOf", "oneOf", &Schema::OneOf),
    field("Not", "not", &Schema::Not),
    field("If", "if", &Schema::If),
    field("Then", "then", &Schema::Then),
    field("Else", "else", &Schema::Else),
    field("DependentSchemas", "dependentSchemas", &Schema::DependentSchemas),
    field("ContentEncoding", "contentEncoding", &Schema::ContentEncoding),
    field("ContentMediaType", "contentMediaType", &Schema::ContentMediaType),
    field("ContentSchema", "contentSchema", &Schema::ContentSchema),
    field("Format", "format", &Schema::Format),
};

// ---- port: schemaFieldMap ----
const std::map<std::string, const structFieldInfo*> schemaFieldMap = [] {
  std::map<std::string, const structFieldInfo*> m;
  for (auto& fi : schemaFieldInfos) m[fi.jsonName] = &fi;
  return m;
}();

namespace {
// Subschema-valued fields, sorted by JSON name (the order everyChild visits).
const std::vector<const structFieldInfo*>& childFieldsByJSONName() {
  static const std::vector<const structFieldInfo*> v = [] {
    std::vector<const structFieldInfo*> out;
    for (auto& fi : schemaFieldInfos)
      if (fi.type == &schemaType || fi.type == &schemaSliceType || fi.type == &schemaMapType)
        out.push_back(&fi);
    std::sort(out.begin(), out.end(),
              [](auto* x, auto* y) { return x->jsonName < y->jsonName; });
    return out;
  }();
  return v;
}
}  // namespace

// ---- port: Schema::everyChild ----
// everyChild calls f on each immediate subschema -- fields in JSON-name order,
// map children in sorted key order -- stopping and returning false as soon as
// f does.
bool Schema::everyChild(const std::function<bool(Schema*)>& f) const {
  for (auto* fi : childFieldsByJSONName())
    if (!fi->visit(*this, f)) return false;
  return true;
}

bool Schema::everyChildPath(const std::function<bool(Schema*, const std::string&)>& f) const {
  for (auto* fi : childFieldsByJSONName())
    if (!fi->visitNamed(*this, f)) return false;
  return true;
}

// ---- port: Schema::children ----
// children returns the immediate subschemas of s.
std::vector<Schema*> Schema::children() const {
  std::vector<Schema*> out;
  everyChild([&](Schema* c) { out.push_back(c); return true; });
  return out;
}

// ---- port: Schema::every ----
// every calls f on s and all its descendants in pre-order, stopping and
// returning false as soon as f does.
bool Schema::every(const std::function<bool(const Schema*)>& f) const {
  if (!f(this)) return false;
  return everyChild([&](Schema* c) { return c->every(f); });
}

// ---- port: Schema::all ----
// all returns s and all its descendants, in pre-order.
std::vector<const Schema*> Schema::all() const {
  std::vector<const Schema*> out;
  every([&](const Schema* s) { out.push_back(s); return true; });
  return out;
}

// ---- port: schemaWithoutMethods ----
void schemaWithoutMethods::marshal(Value* obj) const {
  Error ignored;
  for (auto& fi : schemaFieldInfos) {
    if (fi.empty(*s)) continue;
    obj->set(fi.jsonName, fi.get(*s, &ignored));
  }
}

Error schemaWithoutMethods::unmarshal(const Value& obj) const {
  for (auto& kv : obj.as_object()) {
    auto it = schemaFieldMap.find(kv.first);
    if (it == schemaFieldMap.end()) continue;  // "type" and unknown keywords
    if (Error e = it->second->set(*s, kv.second))
      return Error(e.message + " (keyword \"" + kv.first + "\")");
  }
  return Error();
}

// ---- port: Schema::MarshalJSON ----
// MarshalJSON encodes s. The empty schema encodes as true and falseSchema() as
// false; "type" is Type when set, else Types; Extra keywords are merged in.
Error Schema::MarshalJSON(Value* out) const {
  if (Error e = basicChecks()) return e;
  bool hasField = false;
  for (auto& fi : schemaFieldInfos)
    if (!fi.empty(*this)) { hasField = true; break; }
  if (!hasField && Type.empty() && Types.empty() && Extra.empty()) {
    *out = Value(true);
    return Error();
  }
  // Exactly {"not": {}} is the false schema.
  int nset = 0;
  for (auto& fi : schemaFieldInfos) if (!fi.empty(*this)) ++nset;
  if (nset == 1 && Not && Type.empty() && Types.empty() && Extra.empty()) {
    Value notv;
    if (!Not->MarshalJSON(&notv) && notv.is_bool() && notv.as_bool()) {
      *out = Value(false);
      return Error();
    }
  }
  Value obj = Value::object();
  if (!Type.empty()) {
    obj.set("type", Value(Type));
  } else if (!Types.empty()) {
    Value::Array a;
    for (auto& t : Types) a.emplace_back(t);
    obj.set("type", Value(std::move(a)));
  }
  Error childErr;
  for (auto& fi : schemaFieldInfos) {
    if (fi.empty(*this)) continue;
    obj.set(fi.jsonName, fi.get(*this, &childErr));
    if (childErr) return childErr;
  }
  for (auto& kv : Extra)
    if (!obj.find(kv.first)) obj.set(kv.first, kv.second);
  *out = std::move(obj);
  return Error();
}

// ---- port: Schema::UnmarshalJSON ----
// UnmarshalJSON decodes a schema: true is the empty schema, false is
// falseSchema(); "type" may be a string or an array of strings; integer
// keywords accept integral numbers like 1.0; unknown keywords go to Extra.
Error Schema::UnmarshalJSON(const Value& data) {
  if (data.is_bool()) {
    if (data.as_bool()) *this = Schema{};
    else *this = *falseSchema();
    return Error();
  }
  if (!data.is_object())
    return Error("jsonschema: schema must be an object or boolean, got " + TypeName(data));
  *this = Schema{};
  if (const Value* t = data.find("type")) {
    if (t->is_string()) {
      Type = t->as_string();
    } else if (t->is_array()) {
      for (auto& e : t->as_array()) {
        if (!e.is_string()) return Error("jsonschema: \"type\" array must hold strings");
        Types.push_back(e.as_string());
      }
    } else {
      return Error("jsonschema: \"type\" must be a string or an array of strings");
    }
  }
  if (Error e = schemaWithoutMethods{this}.unmarshal(data)) return e;
  for (auto& kv : data.as_object())
    if (kv.first != "type" && !schemaFieldMap.count(kv.first)) Extra[kv.first] = kv.second;
  return Error();
}

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds
