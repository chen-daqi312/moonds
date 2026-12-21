// Tests for unit u3ce9aa2bb5, module JsonSchemaCore
// (internal/jsonschema/schema.go): basicChecks, MarshalJSON/UnmarshalJSON,
// boolean schemas, integer, Ptr, String, the subschema traversal and
// schemaFieldInfos. One Register group per sentence of the module.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <memory>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/resolve.h"
#include "moonds/jsonschema/schema.h"
#include "moonds/jsonschema/validate.h"

using namespace moonds::jsonschema;

static std::vector<std::pair<std::string, std::function<void()>>>& registry() {
  static std::vector<std::pair<std::string, std::function<void()>>> r;
  return r;
}
struct Register {
  Register(std::string name, std::function<void()> f) { registry().emplace_back(std::move(name), std::move(f)); }
};

static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) { std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str()); std::exit(1); }
  return s;
}
static bool unmarshalFails(const std::string& text) {
  Schema s;
  return static_cast<bool>(s.UnmarshalJSON(MustParse(text)));
}
// accepts resolves a fresh copy of s (a schema is resolved at most once).
static bool accepts(const SchemaPtr& s, const Value& v) {
  Value enc;
  if (s->MarshalJSON(&enc)) return false;
  auto c = std::make_shared<Schema>();
  if (c->UnmarshalJSON(enc)) return false;
  std::unique_ptr<Resolved> r;
  if (Resolve(c, ResolveOptions{}, &r)) return false;
  return !r->Validate(v);
}
static bool isEmptySchema(const Schema& s) {
  Value v;
  if (s.MarshalJSON(&v)) return false;
  return v.is_object() && v.dump() == "{}";
}
static Error integerOf(const std::string& text, int64_t* out) {
  integer i;
  Error e = i.UnmarshalJSON(MustParse(text));
  *out = i.v;
  return e;
}
static std::vector<Value> samples() {
  return {Value(nullptr), Value(true), Value(0), Value(2.5), Value("s"), MustParse("[1]"), MustParse("{\"a\":1}")};
}

// § basicChecks
static Register c01("`basicChecks` succeeds exactly when neither exclusive pair is doubly set.", [] {
  for (int m = 0; m < 16; ++m) {
    Schema s;
    if (m & 1) s.Type = "string";
    if (m & 2) s.Types = {"null", "string"};
    if (m & 4) s.Defs["a"] = std::make_shared<Schema>();
    if (m & 8) s.Definitions["a"] = std::make_shared<Schema>();
    bool bad = ((m & 3) == 3) || ((m & 12) == 12);
    CHECK(static_cast<bool>(s.basicChecks()) == bad);
  }
});
static Register c02("Setting both `Type` and `Types` is rejected.", [] {
  Schema s; s.Type = "x"; s.Types = {"y"};
  CHECK(static_cast<bool>(s.basicChecks()));
});
static Register c03("Setting both `$defs` and `definitions` is rejected.", [] {
  Schema s; s.Defs["a"] = std::make_shared<Schema>(); s.Definitions["b"] = std::make_shared<Schema>();
  CHECK(static_cast<bool>(s.basicChecks()));
});

// § MarshalJSON
static Register c04("`MarshalJSON` fails exactly when `basicChecks` fails.", [] {
  for (int m = 0; m < 16; ++m) {
    Schema s;
    if (m & 1) s.Type = "string";
    if (m & 2) s.Types = {"string"};
    if (m & 4) s.Defs["a"] = std::make_shared<Schema>();
    if (m & 8) s.Definitions["a"] = std::make_shared<Schema>();
    Value v;
    CHECK(static_cast<bool>(s.MarshalJSON(&v)) == static_cast<bool>(s.basicChecks()));
  }
});
static Register c05("A single `Type` is marshalled as a JSON string.", [] {
  Schema s; s.Type = "integer"; Value v;
  CHECK(!s.MarshalJSON(&v));
  Value* t = v.find("type");
  CHECK(t && t->is_string() && t->as_string() == "integer");
});
static Register c06("`Types` is marshalled as a JSON array.", [] {
  Schema s; s.Types = {"null", "integer"}; Value v;
  CHECK(!s.MarshalJSON(&v));
  Value* t = v.find("type");
  CHECK(t && t->is_array() && t->dump() == R"(["null","integer"])");
});
static Register c07("With neither set, `type` is omitted.", [] {
  Schema s; s.Title = "t"; Value v;
  CHECK(!s.MarshalJSON(&v));
  CHECK(v.find("type") == nullptr);
});

// § boolean schemas
static Register c08("`true` unmarshals to the empty schema.", [] {
  CHECK(isEmptySchema(*parse("true")));
});
static Register c09("`false` unmarshals to `falseSchema`.", [] {
  auto s = parse("false");
  CHECK(s->Not && isEmptySchema(*s->Not));
  Value a, b;
  CHECK(!s->MarshalJSON(&a) && !falseSchema()->MarshalJSON(&b) && a.dump() == b.dump());
});
static Register c10("The empty schema validates every instance.", [] {
  for (const auto& v : samples()) CHECK(accepts(std::make_shared<Schema>(), v));
});
static Register c11("`falseSchema` fails to validate any value.", [] {
  for (const auto& v : samples()) CHECK(!accepts(falseSchema(), v));
});
static Register c12("A boolean schema accepts exactly when the boolean is `true`.", [] {
  for (bool b : {true, false})
    for (const auto& v : samples()) CHECK(accepts(parse(b ? "true" : "false"), v) == b);
});

// § type
static Register c13("A JSON string for `type` sets `Type`.", [] {
  auto s = parse(R"({"type":"number"})");
  CHECK(s->Type == "number" && s->Types.empty());
});
static Register c14("A JSON array for `type` sets `Types`.", [] {
  auto s = parse(R"({"type":["string","null"]})");
  CHECK(s->Type.empty() && (s->Types == std::vector<std::string>{"string", "null"}));
});
static Register c15("Any other JSON value for `type` is an error.", [] {
  CHECK(unmarshalFails(R"({"type":1})"));
  CHECK(unmarshalFails(R"({"type":true})"));
  CHECK(unmarshalFails(R"({"type":{}})"));
  CHECK(unmarshalFails(R"({"type":null})"));
});
static Register c16("An absent `type` sets neither field.", [] {
  auto s = parse(R"({"title":"x"})");
  CHECK(s->Type.empty() && s->Types.empty());
});

// § const
static Register c17("An absent `const` leaves `Const` nil.", [] {
  CHECK(!parse("{}")->Const.has_value());
});
static Register c18("An explicit `const: null` gives a non-nil pointer to null, unlike an absent `const`.", [] {
  auto s = parse(R"({"const":null})");
  CHECK(s->Const.has_value() && s->Const->is_null());
});
static Register c19("Absent and explicit-null `const` are distinguished.", [] {
  auto absent = parse("{}"), null = parse(R"({"const":null})");
  CHECK(absent->Const.has_value() != null->Const.has_value());
  CHECK(accepts(absent, Value(1)) && !accepts(null, Value(1)) && accepts(null, Value(nullptr)));
  Value a, b;
  CHECK(!absent->MarshalJSON(&a) && !null->MarshalJSON(&b));
  CHECK(a.find("const") == nullptr && b.find("const") && b.find("const")->is_null());
});

// § integer
static Register c20("Every accepted integer keyword value is within the int32 range.", [] {
  for (const char* t : {"0", "1", "-1", "2147483647", "-2147483648", "2147483648", "-2147483649", "1e10", "7.0"}) {
    int64_t v = 0;
    if (!integerOf(t, &v)) CHECK(v >= -2147483648LL && v <= 2147483647LL);
  }
});
static Register c21("A decimal number with zero fraction such as `3.0` is accepted as `3`.", [] {
  int64_t v = 0;
  CHECK(!integerOf("3.0", &v) && v == 3);
  CHECK(parse(R"({"minLength":3.0})")->MinLength == Ptr<int64_t>(3));
});
static Register c22("A number with a non-zero fraction such as `3.5` is rejected.", [] {
  int64_t v = 0;
  CHECK(static_cast<bool>(integerOf("3.5", &v)));
  CHECK(unmarshalFails(R"({"minLength":3.5})"));
});
static Register c23("`2^31` is out of range on every platform.", [] {
  int64_t v = 0;
  CHECK(static_cast<bool>(integerOf("2147483648", &v)));
  CHECK(unmarshalFails(R"({"maxItems":2147483648})"));
});
static Register c24("The smallest int32 is accepted.", [] {
  int64_t v = 0;
  CHECK(!integerOf("-2147483648", &v) && v == -2147483648LL);
});
static Register c25("An in-range integer without decimal point is accepted unchanged.", [] {
  for (int64_t n : {int64_t(0), int64_t(5), int64_t(-7), int64_t(2147483647)}) {
    int64_t v = -1;
    CHECK(!integerOf(std::to_string(n), &v) && v == n);
  }
});

// § Ptr
static Register c26("Dereferencing `Ptr x` gives `x`.", [] {
  CHECK(*Ptr<int64_t>(42) == 42);
  CHECK(*Ptr<std::string>("s") == "s");
});
static Register c27("`Ptr x` is never nil.", [] {
  CHECK(Ptr<int64_t>(0).has_value());
  CHECK(Ptr<double>(0.0).has_value());
});

// § String
static Register c28("A schema with a non-empty URI is described by its URI.", [] {
  auto s = parse(R"({"$id":"https://e.com/a","$anchor":"x","properties":{"p":{"$id":"b.json"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!Resolve(s, ResolveOptions{}, &r));
  CHECK(s->String() == "https://e.com/a");
  CHECK(s->Properties["p"]->String() == "https://e.com/b.json");
});
static Register c29("Without a URI, an anchor is described relative to the base URI.", [] {
  auto s = parse(R"({"$id":"https://e.com/a","$defs":{"d":{"$anchor":"foo"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!Resolve(s, ResolveOptions{}, &r));
  CHECK(s->Defs["d"]->String() == "https://e.com/a, anchor foo");
});
static Register c30("`$anchor` takes precedence over `$dynamicAnchor` (`cmp.Or`).", [] {
  Schema both; both.Anchor = "st"; both.DynamicAnchor = "dy";
  CHECK(both.String() == ", anchor st");
  Schema dyn; dyn.DynamicAnchor = "dy";
  CHECK(dyn.String() == ", anchor dy");
});
static Register c31("Without URI or anchors, the JSON Pointer path describes the schema.", [] {
  auto s = parse(R"({"properties":{"a/b":{"items":{}}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!Resolve(s, ResolveOptions{}, &r));
  CHECK(s->Properties["a/b"]->Items->String() == "/properties/a~1b/items");
});
static Register c32("A schema with nothing to identify it is anonymous.", [] {
  CHECK(Schema{}.String() == "<anonymous schema>");
});

// § Subschema traversal
static SchemaPtr tree() {
  return parse(R"({"properties":{"b":{"not":{}},"a":{}},"allOf":[{"items":{}},{}],"$defs":{"z":{}}})");
}
static Register c33("`every f` is exactly \"`f` holds on every schema of the preorder `all`\".", [] {
  auto s = tree();
  auto all = s->all();
  for (size_t k = 0; k <= all.size(); ++k) {
    // f fails exactly on the k-th node of the preorder (none when k == size).
    const Schema* bad = k < all.size() ? all[k] : nullptr;
    auto f = [&](const Schema* x) { return x != bad; };
    CHECK(s->every(f) == std::all_of(all.begin(), all.end(), f));
  }
});
static Register c34("The forest version of `every_eq_all`.", [] {
  auto s = tree();
  for (Schema* c : s->children()) {
    auto f = [](const Schema* x) { return x->Not == nullptr; };
    auto all = c->all();
    CHECK(c->every(f) == std::all_of(all.begin(), all.end(), f));
  }
});
static Register c35("The schema itself is the first schema visited.", [] {
  auto s = tree();
  CHECK(!s->all().empty() && s->all().front() == s.get());
  const Schema* first = nullptr;
  s->every([&](const Schema* x) { if (!first) first = x; return true; });
  CHECK(first == s.get());
});
static Register c36("If `f` fails on the root, `every` fails without looking further.", [] {
  auto s = tree();
  int calls = 0;
  CHECK(!s->every([&](const Schema*) { ++calls; return false; }));
  CHECK(calls == 1);
});
static Register c37("If `every f` holds, `f` holds on the root.", [] {
  auto s = tree();
  auto f = [](const Schema* x) { return x->Type.empty(); };
  CHECK(s->every(f) && f(s.get()));
});
static Register c38("Every immediate child appears in the preorder of its forest.", [] {
  auto s = tree();
  auto all = s->all();
  for (Schema* c : s->children()) CHECK(std::find(all.begin(), all.end(), c) != all.end());
});
static Register c39("The preorder of an immediate child is part of the preorder of its forest.", [] {
  auto s = tree();
  auto all = s->all();
  for (Schema* c : s->children()) {
    auto sub = c->all();
    auto it = std::search(all.begin(), all.end(), sub.begin(), sub.end());
    CHECK(it != all.end());
  }
});
static Register c40("If `every f` holds, it holds for each immediate child (`everyChild` recursion).", [] {
  auto s = tree();
  auto f = [](const Schema* x) { return x->Type.empty(); };
  CHECK(s->every(f));
  CHECK(s->everyChild([&](Schema* c) { return c->every(f); }));
});
static Register c41("`everyChild` holds for a leaf schema with no subschemas.", [] {
  Schema leaf; leaf.Type = "string";
  CHECK(leaf.everyChild([](Schema*) { return false; }));
  CHECK(leaf.children().empty());
});

// § schemaFieldInfos
static const std::vector<std::string> kDeclared = {
  "$id", "$schema", "$ref", "$comment", "$defs", "definitions", "$anchor", "$dynamicAnchor",
  "$dynamicRef", "$vocabulary", "title", "description", "default", "deprecated", "readOnly",
  "writeOnly", "examples", "enum", "const", "multipleOf", "minimum", "maximum",
  "exclusiveMinimum", "exclusiveMaximum", "minLength", "maxLength", "pattern", "prefixItems",
  "items", "minItems", "maxItems", "additionalItems", "uniqueItems", "contains", "minContains",
  "maxContains", "unevaluatedItems", "minProperties", "maxProperties", "required",
  "dependentRequired", "properties", "patternProperties", "additionalProperties",
  "propertyNames", "unevaluatedProperties", "allOf", "anyOf", "oneOf", "not", "if", "then",
  "else", "dependentSchemas", "contentEncoding", "contentMediaType", "contentSchema", "format"};
static const std::vector<std::string> kChildFields = {
  "$defs", "additionalItems", "additionalProperties", "allOf", "anyOf", "contains",
  "contentSchema", "definitions", "dependentSchemas", "else", "if", "items", "not", "oneOf",
  "patternProperties", "prefixItems", "properties", "propertyNames", "then",
  "unevaluatedItems", "unevaluatedProperties"};
static std::vector<std::string> infoNames() {
  std::vector<std::string> v;
  for (const auto& f : schemaFieldInfos) v.push_back(f.jsonName);
  return v;
}
static Register c42("`schemaFieldInfos` is sorted strictly by JSON name.", [] {
  auto v = infoNames();
  for (size_t i = 1; i < v.size(); ++i) CHECK(v[i - 1] < v[i]);
});
static Register c43("`schemaFieldInfos` contains exactly the declared JSON-visible fields.", [] {
  auto v = infoNames();
  auto d = kDeclared;
  std::sort(d.begin(), d.end());
  CHECK(v == d);
});
static Register c44("There are 58 JSON-visible `Schema` fields.", [] {
  CHECK(schemaFieldInfos.size() == 58);
  CHECK(kDeclared.size() == 58);
});
static Register c45("JSON names are unique, so `schemaFieldMap` is well defined.", [] {
  auto v = infoNames();
  CHECK(std::set<std::string>(v.begin(), v.end()).size() == v.size());
  CHECK(schemaFieldMap.size() == schemaFieldInfos.size());
});
static Register c46("`type` is not a JSON-visible field name, so it needs special handling in pointers.", [] {
  auto v = infoNames();
  CHECK(std::find(v.begin(), v.end(), "type") == v.end());
});
static Register c47("The children are visited in sorted field order.", [] {
  // One child per subschema field, each tagged with its field's JSON name.
  Schema s;
  Value obj = Value::object();
  for (const auto& n : kChildFields) {
    std::string tag = R"({"title":")" + n + R"("})";
    if (n == "$defs" || n == "definitions" || n == "properties" || n == "patternProperties" ||
        n == "dependentSchemas")
      obj.set(n, MustParse(R"({"k":)" + tag + "}"));
    else if (n == "allOf" || n == "anyOf" || n == "oneOf" || n == "prefixItems")
      obj.set(n, MustParse("[" + tag + "]"));
    else
      obj.set(n, MustParse(tag));
  }
  obj.erase("definitions");  // $defs and definitions are exclusive
  CHECK(!s.UnmarshalJSON(obj));
  std::vector<std::string> seen;
  s.everyChild([&](Schema* c) { seen.push_back(c->Title); return true; });
  std::vector<std::string> want;
  for (const auto& n : kChildFields) if (n != "definitions") want.push_back(n);
  CHECK(seen == want);
});
static Register c48("Every subschema-holding field is one of the JSON-visible fields.", [] {
  for (const auto& n : kChildFields) {
    auto it = schemaFieldMap.find(n);
    CHECK(it != schemaFieldMap.end() && it->second->visit != nullptr);
  }
  size_t holders = 0;
  for (const auto& f : schemaFieldInfos)
    if (f.type == &schemaType || f.type == &schemaSliceType || f.type == &schemaMapType) ++holders;
  CHECK(holders == kChildFields.size());
});
static Register c49("Every JSON-visible field can be found by its JSON name.", [] {
  for (const auto& n : kDeclared) {
    auto it = schemaFieldMap.find(n);
    CHECK(it != schemaFieldMap.end() && it->second->jsonName == n);
  }
});
static Register c50("Looking up `type` in the field map finds nothing.", [] {
  CHECK(schemaFieldMap.find("type") == schemaFieldMap.end());
});

int main() {
  for (auto& [name, f] : registry()) {
    int before = g_failures;
    f();
    if (g_failures != before) std::fprintf(stderr, "group failed: %s\n", name.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_json_schema_core_test");
}

