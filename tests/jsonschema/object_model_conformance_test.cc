// Tests for unit u59cd9fe6fa, module SchemaObjectModelConformance (internal/jsonschema/schema_test.go):
// one Register group per sentence of the module's "Source semantics", each
// added by the commit that implements that sentence.
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/resolve.h"
#include "moonds/jsonschema/util.h"
#include "moonds/jsonschema/validate.h"

using namespace moonds::jsonschema;

static std::vector<std::pair<std::string, std::function<void()>>>& registry() {
  static std::vector<std::pair<std::string, std::function<void()>>> r;
  return r;
}
struct Register {
  Register(std::string name, std::function<void()> f) { registry().emplace_back(std::move(name), std::move(f)); }
};

[[maybe_unused]] static bool has(const Error& e, const std::string& sub) {
  if (!e) return false;
  if (e.message.find(sub) != std::string::npos) return true;
  std::fprintf(stderr, "error \"%s\" does not contain \"%s\"\n", e.message.c_str(), sub.c_str());
  return false;
}
[[maybe_unused]] static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) { std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str()); std::exit(1); }
  return s;
}
[[maybe_unused]] static std::unique_ptr<Resolved> resolveOK(SchemaPtr s, const ResolveOptions& o = {}) {
  std::unique_ptr<Resolved> r;
  Error e = Resolve(std::move(s), o, &r);
  if (e) { std::fprintf(stderr, "resolve: %s\n", e.message.c_str()); std::exit(1); }
  return r;
}
[[maybe_unused]] static Error resolveErr(SchemaPtr s, const ResolveOptions& o = {}) {
  std::unique_ptr<Resolved> r;
  return Resolve(std::move(s), o, &r);
}
// V resolves schema and validates instance against it.
[[maybe_unused]] static Error V(const std::string& schema, const std::string& instance) {
  return resolveOK(parse(schema))->Validate(MustParse(instance));
}

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before) std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_object_model_conformance_test");
}

static std::string marshal(const Schema& s) {
  Value v;
  Error e = s.MarshalJSON(&v);
  return e ? "error: " + e.message : v.dump();
}
static std::string roundTrip(const std::string& json) { return marshal(*parse(json)); }

// TestUnmarshalErrors {"type":1}; TestGoRoundTrip Types {"null","number"};
// TestJSONRoundTrip {"type":""} -> {}: "type" reads a string as Type and an
// array as Types, anything else is an invalid value; an empty Type is no type.
static Register typeKeyword("type keyword", [] {
  Schema bad;
  CHECK(has(bad.UnmarshalJSON(MustParse(R"({"type":1})")), "invalid value for \"type\""));
  CHECK(has(bad.UnmarshalJSON(MustParse(R"({"type":{"a":1}})")), "invalid value for \"type\""));
  CHECK(has(bad.UnmarshalJSON(MustParse(R"({"type":null})")), "invalid value for \"type\""));

  Schema types;
  types.Types = {"null", "number"};
  CHECK(marshal(types) == R"({"type":["null","number"]})");
  Schema back;
  CHECK(!back.UnmarshalJSON(MustParse(marshal(types))));
  CHECK(back.Types == types.Types && back.Type.empty());
  CHECK(roundTrip(R"({"type":"string"})") == R"({"type":"string"})");
  CHECK(parse(R"({"type":"string"})")->Types.empty());

  CHECK(parse(R"({"type":""})")->Type.empty());
  CHECK(roundTrip(R"({"type":"","minimum":1})") == R"({"minimum":1})");
  // Marshaling inherits basicChecks: Type and Types together fail.
  Schema both;
  both.Type = "string";
  both.Types = {"null"};
  CHECK(marshal(both).rfind("error: ", 0) == 0);
});

// TestJSONRoundTrip true -> {} and false -> {"not":{}}: "A JSON boolean is a
// valid schema"; true is the empty schema, which validates everything, and
// false is the schema that validates nothing.
static Register booleans("boolean schemas", [] {
  auto t = parse("true");
  CHECK(roundTrip("true") == "{}");
  CHECK(t->Not == nullptr && t->children().empty());
  auto f = parse("false");
  CHECK(roundTrip("false") == R"({"not":{}})");
  CHECK(f->Not != nullptr && f->children().size() == 1);
  CHECK(marshal(*falseSchema()) == R"({"not":{}})");
  CHECK(marshal(Schema{}) == "{}");
  // Nested booleans are written back the same way.
  CHECK(roundTrip(R"({"allOf":[true,false],"items":false})") ==
        R"({"items":{"not":{}},"allOf":[{},{"not":{}}]})");
  // What they mean when validating.
  for (const char* inst : {"null", "1", "\"s\"", "[]", "{}"}) {
    CHECK(!resolveOK(parse("true"))->Validate(MustParse(inst)));
    CHECK(resolveOK(parse("false"))->Validate(MustParse(inst)));
  }
});

// TestGoRoundTrip / TestJSONRoundTrip {"const":null}: a JSON null const
// becomes a pointer to nil, not a nil pointer, so it round-trips; on the
// other pointer-valued keywords (unmarshalAnyPtr's "empty raw" case and
// integer's nullLit) null means absent.
static Register constNull("const null", [] {
  auto c = parse(R"({"const":null})");
  CHECK(c->Const.has_value() && c->Const->is_null());
  CHECK(roundTrip(R"({"const":null})") == R"({"const":null})");
  CHECK(!parse("{}")->Const.has_value());
  CHECK(roundTrip("{}") == "{}");
  Schema built;
  built.Const = Value(nullptr);
  CHECK(marshal(built) == R"({"const":null})");
  CHECK(roundTrip(R"({"const":{"a":null}})") == R"({"const":{"a":null}})");

  auto n = parse(R"({"type":"","enum":null,"minLength":null,"minimum":null})");
  CHECK(!n->Enum && !n->MinLength && !n->Minimum);
  CHECK(roundTrip(R"({"type":"","enum":null})") == "{}");
  // A present empty enum is non-nil but, like Go's omitempty, not written.
  CHECK(parse(R"({"enum":[]})")->Enum.has_value());
  CHECK(roundTrip(R"({"enum":[1,null]})") == R"({"enum":[1,null]})");
});

// TestUnmarshalErrors and the integer cases of TestJSONRoundTrip: "some floats
// are unmarshaled into ints" ({"minLength":1.0} reads as 1); 1.5 is "not an
// integer value" for all eight integer keywords; MaxInt32+1 is "out of range"
// ("Ensure behavior is the same on both 32-bit and 64-bit"); 9e99 "cannot be
// unmarshaled"; the string "1.5" is "not a number".
static Register integers("integer keywords", [] {
  auto one = parse(R"({"minLength":1.0})");
  CHECK(one->MinLength && *one->MinLength == 1);
  CHECK(roundTrip(R"({"minLength":1.0})") == R"({"minLength":1})");
  const char* keywords[] = {"minLength", "maxLength", "minItems", "maxItems",
                            "minContains", "maxContains", "minProperties", "maxProperties"};
  for (const char* k : keywords) {
    auto doc = [&](const std::string& v) { return MustParse(std::string("{\"") + k + "\":" + v + "}"); };
    Schema s;
    CHECK(has(s.UnmarshalJSON(doc("1.5")), "not an integer value"));
    CHECK(has(s.UnmarshalJSON(doc("2147483648")), "integer is out of range"));
    CHECK(has(s.UnmarshalJSON(doc("-2147483649")), "integer is out of range"));
    CHECK(has(s.UnmarshalJSON(doc("9e99")), "cannot be unmarshaled into an int"));
    CHECK(has(s.UnmarshalJSON(doc("\"1.5\"")), "not a number"));
    CHECK(has(s.UnmarshalJSON(doc("\"1\"")), "cannot be unmarshaled into an int"));
    CHECK(has(s.UnmarshalJSON(doc("true")), "cannot be unmarshaled into an int"));
    Schema ok;
    CHECK(!ok.UnmarshalJSON(doc("2147483647")));
    CHECK(!ok.UnmarshalJSON(doc("-2147483648")));
    CHECK(!ok.UnmarshalJSON(doc("1e3")));
  }
  CHECK(*parse(R"({"maxItems":2147483647})")->MaxItems == 2147483647);
  CHECK(*parse(R"({"minItems":-2147483648})")->MinItems == -2147483648LL);
  CHECK(*parse(R"({"maxContains":1e3})")->MaxContains == 1000);
});
