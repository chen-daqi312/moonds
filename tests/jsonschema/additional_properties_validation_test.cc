// Tests for unit u9354b353b7, module AdditionalPropertiesValidation
// (internal/jsonschema/testdata/draft2020-12/additionalProperties.json against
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
[[maybe_unused]] static bool has(const Error& e, const std::string& sub) {
  if (!e) { std::fprintf(stderr, "expected an error containing \"%s\"\n", sub.c_str()); return false; }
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
// ok/bad: schema text validates / rejects instance text.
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

// Sentence 1: a member is additional iff its name is neither a key of the
// sibling "properties" nor matched by a sibling "patternProperties" regex;
// only additional members are validated against the subschema (g01, g02, g03,
// g07).
static Register s1("S1 additional = not a sibling property and not a sibling pattern match", [] {
  const std::string g01 = R"({"properties":{"foo":{},"bar":{}},"patternProperties":{"^v":{}},"additionalProperties":false})";
  CHECK(ok(g01, R"({"foo":1})"));                 // declared property is not additional
  CHECK(ok(g01, R"({"foo":1,"vroom":2})"));       // pattern match is not additional
  const std::string g02 = R"({"patternProperties":{"^á":{}},"additionalProperties":false})";
  CHECK(ok(g02, R"({"ármányos":2})"));            // non-ASCII pattern matches
  CHECK(bad(g02, R"({"élmény":2})"));             // non-ASCII name not matched: additional
  const std::string g03 = R"({"properties":{"foo":{},"bar":{}},"additionalProperties":{"type":"boolean"}})";
  CHECK(ok(g03, R"({"foo":1,"bar":2})"));         // declared members skip the subschema
  CHECK(ok(g03, R"({"foo":1,"bar":2,"quux":true})"));
  CHECK(ok(R"({"additionalProperties":{"type":"null"}})", R"({"foo":null})"));  // g07
  // Only the additional member is reported.
  CHECK(has(resolveOK(parse(g03))->Validate(MustParse(R"({"foo":1,"quux":12})")), "quux"));
});

// Sentence 2: additionalProperties:false forbids every additional member; with
// a schema value each additional member must satisfy it (g01, g03, g04).
static Register s2("S2 false forbids every additional member; a schema must hold for each", [] {
  const std::string g01 = R"({"properties":{"foo":{},"bar":{}},"patternProperties":{"^v":{}},"additionalProperties":false})";
  CHECK(bad(g01, R"({"foo":1,"bar":2,"quux":"boom"})"));
  CHECK(bad(R"({"additionalProperties":false})", R"({"a":null})"));
  CHECK(ok(R"({"additionalProperties":false})", R"({})"));
  const std::string g03 = R"({"properties":{"foo":{},"bar":{}},"additionalProperties":{"type":"boolean"}})";
  CHECK(bad(g03, R"({"foo":1,"bar":2,"quux":12})"));
  const std::string g04 = R"({"additionalProperties":{"type":"boolean"}})";
  CHECK(ok(g04, R"({"foo":true})"));
  CHECK(bad(g04, R"({"foo":1})"));
  CHECK(bad(g04, R"({"a":true,"b":true,"c":"x"})"));  // every member, not just the first
});

// Sentence 3: omitting the keyword behaves as the empty schema; non-object
// instances are ignored (g05, g01).
static Register s3("S3 omitted keyword = empty schema; non-objects ignored", [] {
  CHECK(ok(R"({"properties":{"foo":{},"bar":{}}})", R"({"foo":1,"bar":2,"quux":true})"));  // g05
  CHECK(ok(R"({"properties":{"foo":{},"bar":{}},"additionalProperties":{}})",
           R"({"foo":1,"bar":2,"quux":true})"));
  CHECK(ok(R"({"properties":{"foo":{},"bar":{}},"additionalProperties":true})",
           R"({"foo":1,"bar":2,"quux":true})"));
  const std::string g01 = R"({"properties":{"foo":{},"bar":{}},"patternProperties":{"^v":{}},"additionalProperties":false})";
  for (const char* inst : {"[1,2,3]", R"("foobarbaz")", "12", "null", "true", "1.5"}) CHECK(ok(g01, inst));
});

// Sentence 4: sibling applicators (allOf, dependentSchemas) never change which
// members are additional (core 10.2) (g06, g09).
static Register s4("S4 allOf / dependentSchemas do not change which members are additional", [] {
  CHECK(bad(R"({"allOf":[{"properties":{"foo":{}}}],"additionalProperties":{"type":"boolean"}})",
            R"({"foo":1,"bar":true})"));  // g06
  const std::string g09 =
      R"({"properties":{"foo2":{}},"dependentSchemas":{"foo":{},"foo2":{"properties":{"bar":{}}}},"additionalProperties":false})";
  CHECK(bad(g09, R"({"foo":""})"));
  CHECK(bad(g09, R"({"bar":""})"));
  CHECK(bad(g09, R"({"foo2":"","bar":""})"));
  CHECK(ok(g09, R"({"foo2":""})"));
});

// Sentence 5: propertyNames and additionalProperties are independent
// conjuncts (g08).
static Register s5("S5 propertyNames and additionalProperties are independent conjuncts", [] {
  const std::string g08 = R"({"propertyNames":{"maxLength":5},"additionalProperties":{"type":"number"}})";
  CHECK(ok(g08, R"({"apple":4})"));                       // both hold
  CHECK(bad(g08, R"({"fig":2,"pear":"available"})"));     // names ok, value fails
  CHECK(bad(g08, R"({"bananas":1})"));                    // value ok, name too long
  CHECK(bad(g08, R"({"bananas":"x"})"));                  // both fail
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_additional_properties_validation_test");
}
