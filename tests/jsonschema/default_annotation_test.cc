// Tests for unit ub06bc4f74e, module DefaultAnnotation
// (internal/jsonschema/testdata/draft2020-12/default.json against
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

// Sentence 1: "default" never influences validity: an invalid default value is
// harmless, and a missing property is not filled in with the default.
// state::validate reads no Schema::Default; Resolved::Validate takes the
// instance by const reference; default checking (ResolveOptions::
// ValidateDefaults) and filling (Resolved::ApplyDefaults) are separate,
// opt-in steps.
static Register s1("S1 default never influences validity and is not filled in", [] {
  const std::string g01 = R"({"properties":{"foo":{"type":"integer","default":[]}}})";
  CHECK(ok(g01, R"({"foo":13})"));
  CHECK(ok(g01, "{}"));                     // invalid-typed default is harmless
  const std::string g02 = R"({"properties":{"bar":{"type":"string","minLength":4,"default":"bad"}}})";
  CHECK(ok(g02, R"({"bar":"good"})"));
  CHECK(ok(g02, "{}"));                     // too-short default is harmless
  // Adding or removing "default" leaves the outcome unchanged.
  const char* insts[] = {"{}", R"({"alpha":1})", R"({"alpha":5})", R"({"alpha":"x"})", "3", "null"};
  for (const char* j : insts) {
    bool with = !resolveOK(parse(R"({"properties":{"alpha":{"maximum":3,"default":5}}})"))->Validate(MustParse(j));
    bool without = !resolveOK(parse(R"({"properties":{"alpha":{"maximum":3}}})"))->Validate(MustParse(j));
    CHECK(with == without);
  }
  CHECK(ok(R"({"type":"number","default":"not-a-number"})", "3"));
  // A default cannot satisfy "required": the missing member stays missing.
  CHECK(bad(R"({"required":["x"],"properties":{"x":{"default":1}}})", "{}"));
  // Validation leaves the instance as it was: nothing is substituted.
  auto r = resolveOK(parse(R"({"type":"object","properties":{"alpha":{"type":"number","maximum":3,"default":5}}})"));
  Value inst = MustParse("{}");
  CHECK(!r->Validate(inst));
  CHECK(inst.dump() == "{}");
  // Checking defaults is opt-in and separate from validating instances.
  ResolveOptions strict;
  strict.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(parse(g01), strict)));
});

// Sentence 2: explicitly present values are validated normally (e.g. against
// "maximum"), whatever the default says.
static Register s2("S2 explicitly present values are validated normally", [] {
  const std::string g03 = R"({"type":"object","properties":{"alpha":{"type":"number","maximum":3,"default":5}}})";
  CHECK(ok(g03, R"({"alpha":1})"));    // passes maximum
  CHECK(bad(g03, R"({"alpha":5})"));   // equal to the default, still fails maximum
  CHECK(has(resolveOK(parse(g03))->Validate(MustParse(R"({"alpha":5})")), "maximum"));
  CHECK(bad(g03, R"({"alpha":"5"})")); // type still checked
  CHECK(ok(g03, "{}"));                // missing: nothing to check
  const std::string g01 = R"({"properties":{"foo":{"type":"integer","default":[]}}})";
  CHECK(bad(g01, R"({"foo":[]})"));    // the default's own value, when present, is invalid
  CHECK(bad(g01, R"({"foo":1.5})"));
  const std::string g02 = R"({"properties":{"bar":{"type":"string","minLength":4,"default":"bad"}}})";
  CHECK(bad(g02, R"({"bar":"bad"})"));
  CHECK(ok(g02, R"({"bar":"good"})"));
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_default_annotation_test");
}
