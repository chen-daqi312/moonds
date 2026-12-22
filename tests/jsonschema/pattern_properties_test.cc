// Tests for unit u0f3f17316c, module JsonSchemaPatternProperties
// (internal/jsonschema/testdata/draft2020-12/patternProperties.json against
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

// Sentence 1: patternProperties maps regex patterns to schemas; for each
// object property whose key matches at least one pattern, the property value
// must satisfy the corresponding schema (patternProperties validates
// properties matching f.*o).
static Register s1("S1 patternProperties validates properties matching a regex pattern", [] {
  const std::string g01 = R"({"patternProperties":{"f.o":{"type":"integer"}}})";
  CHECK(ok(g01, R"({"foo":1})"));            // "foo" matches f.o, 1 is integer
  CHECK(ok(g01, R"({"foo":1,"foooooo":2})")); // both keys match, both integers
  CHECK(bad(g01, R"({"foo":"bar","fooooo":2})")); // "foo" matches but "bar" is not integer
  CHECK(bad(g01, R"({"foo":"bar","foooooo":"baz"})")); // both fail
  CHECK(ok(g01, R"(["foo"])"));              // array ignored
  CHECK(ok(g01, R"("foo")"));               // string ignored
  CHECK(ok(g01, "12"));                     // number ignored
});

// Sentence 2: multiple patterns can match the same key; each matching schema
// applies (a* and aaa*: "aaaa" must satisfy both integer-type and maximum:20).
static Register s2("S2 multiple simultaneous patternProperties — each matching schema applies", [] {
  const std::string g02 = R"({"patternProperties":{"a*":{"type":"integer"},"aaa*":{"maximum":20}}})";
  CHECK(ok(g02,  R"({"a":21})"));           // "a" matches a* (integer ok), not aaa* (1 'a')
  CHECK(ok(g02,  R"({"aaaa":18})"));        // matches both; integer ok, 18≤20
  CHECK(ok(g02,  R"({"a":21,"aaaa":18})")); // "a" and "aaaa" both pass
  CHECK(bad(g02, R"({"a":"bar"})"));        // "a" matches a*, "bar" is not integer
  CHECK(bad(g02, R"({"aaaa":31})"));        // "aaaa" matches aaa*, 31>20
  CHECK(bad(g02, R"({"aaa":"foo","aaaa":31})")); // "aaa" non-integer, "aaaa" exceeds 20
});

// Sentence 3: patterns are unanchored (a match anywhere in the key suffices)
// and case-sensitive ([0-9]{2,} requires 2+ consecutive digits; "X_" is
// uppercase — "a_x_3" with lowercase x does NOT match).
static Register s3("S3 patterns unanchored and case-sensitive", [] {
  const std::string g03 = R"({"patternProperties":{"[0-9]{2,}":{"type":"boolean"},"X_":{"type":"string"}}})";
  CHECK(ok(g03,  R"({"answer 1":"42"})"));  // "answer 1" has only 1 digit run; no match
  CHECK(bad(g03, R"({"a31b":null})"));      // "a31b" contains "31" (2 digits); must be boolean
  CHECK(ok(g03,  R"({"a_x_3":3})"));        // lowercase x; X_ not matched, single digit; no match
  CHECK(bad(g03, R"({"a_X_3":3})"));        // "a_X_3" contains "X_"; must be string, 3 is not
});

// Sentence 4: non-object instances are ignored by patternProperties
// (covered by s1 for arrays/strings/numbers; also objects with no matching key).
static Register s4("S4 non-object instances ignored; no matching key = vacuously valid", [] {
  const std::string g04 = R"({"patternProperties":{"f.o":{"type":"integer"}}})";
  for (const char* inst : {"[1,2,3]", R"("foobarbaz")", "12", "null", "true", "1.5"})
    CHECK(ok(g04, inst));
  CHECK(ok(g04, R"({"bar":1})")); // "bar" does not match f.o; vacuously valid
});

// Sentence 5: true as a property schema accepts any value; false rejects all
// (f.* → true accepts everything; b.* → false rejects everything).
static Register s5("S5 boolean schemas: true accepts all values; false rejects all", [] {
  const std::string g05 = R"({"patternProperties":{"f":{"type":"string"},"b":false}})";
  // "f" matches f (true schema variant: type string)
  CHECK(ok(g05,  R"({"foo":"x"})"));        // foo matches "f", value is string
  CHECK(bad(g05, R"({"bar":2})"));           // "bar" matches "b" → false → invalid
  CHECK(bad(g05, R"({"foo":1,"bar":2})"));   // bar fails
  CHECK(bad(g05, R"({"foobar":1})"));        // matches both "f" and "b"; b:false fails
  CHECK(ok(g05,  R"({})"));                  // no properties → vacuously valid
  // null-valued property: foobar ends with nothing special → check null against null schema
  const std::string gnull = R"({"patternProperties":{"bar":{"type":"null"}}})";
  CHECK(ok(gnull, R"({"foobar":null})"));    // "foobar" matches "bar"; null is null
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_pattern_properties_test");
}

