// Tests for unit u29fe748f0c, module RequiredProperties
// (internal/jsonschema/testdata/draft2020-12/required.json against
// validate.go / annotations.go / util.go): one Register group per sentence of
// the module's "Source semantics", each added by the commit that covers it.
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

static const std::string kDraft = R"("$schema":"https://json-schema.org/draft/2020-12/schema")";
// g0: properties foo, bar; required [foo].
static const std::string g0 = "{" + kDraft + R"(,"properties":{"foo":{},"bar":{}},"required":["foo"]})";

// §1 A listed name that is absent makes an object invalid
// (g0_t0_present_required_property_is_valid, g0_t1_non_present_required_property_is_invalid).
static Register s1("required: absent listed name is invalid", [] {
  CHECK(ok(g0, R"({"foo":1})"));
  CHECK(bad(g0, R"({"bar":1})"));
  Error e = resolveOK(parse(g0))->Validate(MustParse(R"({"bar":1})"));
  CHECK(has(e, "required"));
  CHECK(has(e, "foo"));
});

// §2 `required` ignores arrays, strings and numbers
// (g0_t2_ignores_arrays, g0_t3_ignores_strings, g0_t4_ignores_other_non_objects).
static Register s2("required: non-objects are ignored", [] {
  CHECK(ok(g0, "[]"));
  CHECK(ok(g0, R"("")"));
  CHECK(ok(g0, "12"));
  // Even values that "contain" the name as text or element are not objects.
  CHECK(ok(g0, R"(["foo"])"));
  CHECK(ok(g0, R"("foo")"));
  CHECK(ok(g0, "true"));
  CHECK(ok(g0, "null"));
});

// §3 No property is required by default, and an empty list requires nothing
// (g1_t0_not_required_by_default, g2_t0_property_not_required).
static const std::string g1 = "{" + kDraft + R"(,"properties":{"foo":{}}})";
static const std::string g2 = "{" + kDraft + R"(,"properties":{"foo":{}},"required":[]})";
static Register s3("required: none by default, empty list requires nothing", [] {
  CHECK(ok(g1, "{}"));
  CHECK(ok(g2, "{}"));
  CHECK(ok(g2, R"({"other":1})"));
});

// §4 Names with escaped characters are compared exactly
// (g3_t0_object_with_all_properties_present_is_valid,
//  g3_t1_object_with_some_properties_missing_is_invalid).
static const std::string g3 = "{" + kDraft +
    R"(,"required":["foo\nbar","foo\"bar","foo\\bar","foo\rbar","foo\tbar","foo\fbar"]})";
static Register s4("required: escaped names compared exactly", [] {
  CHECK(ok(g3, R"({"foo\nbar":1,"foo\"bar":1,"foo\\bar":1,"foo\rbar":1,"foo\tbar":1,"foo\fbar":1})"));
  CHECK(bad(g3, R"({"foo\nbar":"1","foo\"bar":"1"})"));
  // The unescaped spelling is a different name.
  CHECK(bad(g3, R"({"foo\\nbar":1,"foo\"bar":1,"foo\\bar":1,"foo\rbar":1,"foo\tbar":1,"foo\fbar":1})"));
});

// §5 Names like __proto__ and toString are ordinary names, absent unless present
// (g4_t0..g4_t6).
static const std::string g4 = "{" + kDraft + R"(,"required":["__proto__","toString","constructor"]})";
static Register s5("required: JS object property names are ordinary names", [] {
  CHECK(ok(g4, "[]"));
  CHECK(ok(g4, "12"));
  CHECK(bad(g4, "{}"));
  CHECK(bad(g4, R"({"__proto__":"foo"})"));
  CHECK(bad(g4, R"({"toString":{"length":37}})"));
  CHECK(bad(g4, R"({"constructor":{"length":37}})"));
  CHECK(ok(g4, R"({"__proto__":12,"toString":{"length":"foo"},"constructor":37})"));
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_required_properties_test");
}
