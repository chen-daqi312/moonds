// Tests for unit u0f3f17316c, module JsonSchemaProperties
// (internal/jsonschema/testdata/draft2020-12/properties.json against
// schema.go / validate.go): one Register group per sentence of the module's
// "Source semantics", each added by the commit that covers that sentence.
#include <cstdio>
#include <cstdlib>
#include <functional>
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
[[maybe_unused]] static bool ok(const std::string& schema, const std::string& inst) {
  Error e = resolveOK(parse(schema))->Validate(MustParse(inst));
  if (e) std::fprintf(stderr, "%s on %s: unexpected error %s\n", schema.c_str(), inst.c_str(), e.message.c_str());
  return !e;
}
[[maybe_unused]] static bool bad(const std::string& schema, const std::string& inst) {
  Error e = resolveOK(parse(schema))->Validate(MustParse(inst));
  if (!e) std::fprintf(stderr, "%s on %s: expected an error\n", schema.c_str(), inst.c_str());
  return static_cast<bool>(e);
}

// ---- groups ----

// Sentence 1: for each property key present in the schema, if that key is
// also present in the data object, the value must satisfy the corresponding
// schema; missing data properties pass silently; non-objects are ignored.
static Register s1("S1 properties validates present keys; missing keys pass; non-objects ignored", [] {
  const std::string g01 = R"({"properties":{"foo":{"type":"integer"},"bar":{"type":"string"}}})";
  CHECK(ok(g01,  R"({"foo":1,"bar":"baz"})"));  // both valid
  CHECK(bad(g01, R"({"foo":1,"bar":{}})"));      // bar is object not string
  CHECK(bad(g01, R"({"foo":[],"bar":{}})"));     // both invalid
  CHECK(ok(g01,  R"({"quux":[]})"));             // property not in schema: not validated
  CHECK(ok(g01,  R"([])"));                      // array ignored
  CHECK(ok(g01,  "12"));                         // number ignored
});

// Sentence 2: properties, patternProperties and additionalProperties are three
// independent conjuncts applied in turn; additionalProperties sees only the
// properties not covered by either properties keys or patternProperties matches.
static Register s2("S2 properties + patternProperties + additionalProperties are independent conjuncts", [] {
  const std::string g02 = R"({"properties":{"foo":{"type":"array","maxItems":3},"bar":{"type":"array"}},)"
                           R"("patternProperties":{"f.o":{"minItems":2}},)"
                           R"("additionalProperties":{"type":"integer"}})";
  CHECK(ok(g02,  R"({"foo":[1,2]})"));           // array <= 3 items; foo matches f.o (minItems>=2)
  CHECK(bad(g02, R"({"foo":[1,2,3,4]})"));       // 4 items > maxItems:3
  CHECK(bad(g02, R"({"foo":[]})"));              // 0 < minItems:2 (patternProperty)
  CHECK(ok(g02,  R"({"fxo":[1,2]})"));           // fxo matches f.o (minItems>=2); not additional
  CHECK(bad(g02, R"({"fxo":[]})"));              // fxo matches f.o, minItems:2 fails
  CHECK(ok(g02,  R"({"bar":[]})"));              // bar in properties; additional ignores it
  CHECK(ok(g02,  R"({"quux":3})"));              // quux is additional; integer ok
  CHECK(bad(g02, R"({"quux":"foo"})"));          // quux is additional; "foo" is not integer
});

// Sentence 3: boolean property schemas: true = accept all values; false =
// reject all values ({foo:true, bar:false}).
static Register s3("S3 boolean property schemas: true accepts all; false rejects all", [] {
  const std::string g03 = R"({"properties":{"foo":true,"bar":false}})";
  CHECK(ok(g03,  R"({})"));                  // no properties present: valid
  CHECK(ok(g03,  R"({"foo":1})"));           // foo's schema is true: valid
  CHECK(bad(g03, R"({"bar":2})"));           // bar's schema is false: invalid
  CHECK(bad(g03, R"({"foo":1,"bar":2})"));   // bar's schema fails: invalid
});

// Sentence 4: property names with special characters (newlines, backslashes,
// etc.) are treated literally, not as regex or escape sequences.
static Register s4("S4 property names with special characters treated literally", [] {
  const std::string g04 = R"({"properties":{"foo\nbar":{"type":"number"},"foo\"bar":{"type":"number"},"foo\\bar":{"type":"number"}}})";
  CHECK(ok(g04, "{\"foo\\nbar\":1,\"foo\\\"bar\":1,\"foo\\\\bar\":1}"));
  CHECK(bad(g04, "{\"foo\\nbar\":\"x\"}"));  // string is not number
});

// Sentence 5: null-valued instance properties are validated like any other
// value: {foo:null} satisfies {properties:{foo:{type:null}}}.
static Register s5("S5 null-valued instance properties are validated like any other value", [] {
  CHECK(ok( R"({"properties":{"foo":{"type":"null"}}})", R"({"foo":null})"));
  CHECK(bad(R"({"properties":{"foo":{"type":"null"}}})", R"({"foo":1})"));
  CHECK(ok( R"({"properties":{"foo":{"type":"null"}}})", R"({})"));
});

// Sentence 6: JavaScript special property names (__proto__, toString,
// constructor) must NOT be universally present: they are only validated when
// they appear as keys in the data object (not implicitly injected).
static Register s6("S6 JS special property names validated only when present in data", [] {
  const std::string g06 = R"({"properties":{"__proto__":{"type":"number"},"toString":{"properties":{"length":{"type":"string"}}},"constructor":{"type":"number"}}})";
  CHECK(ok(g06,  R"([])"));
  CHECK(ok(g06,  "12"));
  CHECK(ok(g06,  R"({})"));
  CHECK(bad(g06, R"({"__proto__":"foo"})"));
  CHECK(bad(g06, R"({"toString":{"length":37}})"));
  CHECK(bad(g06, R"({"constructor":{"length":37}})"));
  CHECK(ok(g06,  R"({"__proto__":12,"toString":{"length":"foo"},"constructor":37})"));
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_properties_test");
}
