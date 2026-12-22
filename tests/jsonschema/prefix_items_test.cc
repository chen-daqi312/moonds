// Tests for unit u0f3f17316c, module JsonSchemaPrefixItems
// (internal/jsonschema/testdata/draft2020-12/prefixItems.json against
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

// Sentence 1: prefixItems [s0, s1, …] applies schema si to array element i
// (0-based); elements beyond the last schema are unconstrained; non-arrays are
// ignored; JS pseudo-arrays (plain objects) are not arrays so are ignored.
static Register s1("S1 prefixItems applies positional schemas; extra elements unconstrained; non-arrays ignored", [] {
  const std::string g01 = R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})";
  CHECK(ok(g01,  R"([1,"foo"])"));           // integer at 0, string at 1
  CHECK(bad(g01, R"(["foo",1])"));           // string at 0 is not integer
  CHECK(ok(g01,  R"([1])"));                 // only one element, only first schema applies
  CHECK(ok(g01,  R"([1,"foo",true])"));      // extra element beyond schemas is unconstrained
  CHECK(ok(g01,  R"([])"));                  // empty array: vacuously valid
  // JS pseudo-array: plain object ignored
  CHECK(ok(g01, R"({"0":"invalid","1":"valid","length":2})"));
  // non-array types ignored
  for (const char* inst : {"12", R"("foo")", "null", "true"}) CHECK(ok(g01, inst));
});

// Sentence 2: boolean schemas: true accepts any element value; false rejects
// all ([true, false] schema: first element always valid, second always invalid).
static Register s2("S2 boolean schemas in prefixItems: true accepts; false rejects", [] {
  const std::string g02 = R"({"prefixItems":[true,false]})";
  CHECK(ok(g02,  R"([1])"));                 // only first element → true applies → valid
  CHECK(bad(g02, R"([1,"foo"])"));            // second element → false rejects → invalid
  CHECK(ok(g02,  R"([])"));                  // no elements → vacuously valid
});

// Sentence 3: elements beyond the last prefixItem schema are unconstrained
// unless `items` restricts them (additional items allowed by default with one
// prefixItems schema).
static Register s3("S3 elements beyond the last prefixItem schema are unconstrained by default", [] {
  const std::string g03 = R"({"prefixItems":[{"type":"integer"}]})";
  // only first element validated (integer ok); rest unconstrained
  CHECK(ok(g03, R"([1,"foo",false])"));
  // first element fails
  CHECK(bad(g03, R"(["foo",1])"));
  // items:false after one prefixItems schema rejects additional elements
  const std::string g04 = R"({"prefixItems":[{"type":"integer"}],"items":false})";
  CHECK(ok(g04,  R"([1])"));
  CHECK(bad(g04, R"([1,"extra"])"));         // second element rejected by items:false
});

// Sentence 4: null instance elements are handled correctly (null at index 0
// satisfies {type:null}).
static Register s4("S4 null instance elements handled correctly", [] {
  const std::string g05 = R"({"prefixItems":[{"type":"null"}]})";
  CHECK(ok(g05,  R"([null])"));              // null at index 0 satisfies {type:null}
  CHECK(bad(g05, R"([1])"));                 // 1 is not null
  CHECK(ok(g05,  R"([])"));                  // no elements: vacuously valid
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_prefix_items_test");
}

