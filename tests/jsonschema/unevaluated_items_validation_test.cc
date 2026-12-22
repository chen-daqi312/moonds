// Tests for unit u21db8ae5b0, module UnevaluatedItemsValidation
// (internal/jsonschema/testdata/draft2020-12/unevaluatedItems.json against
// validate.go / annotations.go). unevaluated_items.json holds every group of
// the module (g0..g26) with one test per theorem gN_tK, named by the theorem.
// One Register group per sentence of the module's "Source semantics" runs the
// theorems that sentence cites; "every theorem" runs all 66; the general laws
// (ev_true, ev_false, resolve_fragment, resolve_empty, numEq_scaled) have a
// group each.
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <map>
#include <memory>
#include <sstream>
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

// Sentence 1: for an array, count the elements valid against the "contains"
// subschema; the instance is valid iff the count is >= minContains (default 1)
// and <= maxContains (if present). Implemented by the nContains loop and its
// three bound checks in state::validate (src/jsonschema/validate.cc).
// ---- the module's theorems gN_tK, loaded from unevaluated_items.json ----
struct Case {
  std::string group, description;
  const Value* schema;
  const Value* data;
  bool valid;
};
static const Value& suite() {
  static const Value v = [] {
    std::ifstream in(UNEVALUATED_ITEMS_TESTDATA);
    if (!in) { std::fprintf(stderr, "cannot open %s\n", UNEVALUATED_ITEMS_TESTDATA); std::exit(1); }
    std::stringstream ss;
    ss << in.rdbuf();
    return MustParse(ss.str());
  }();
  return v;
}
static const std::map<std::string, Case>& cases() {
  static const std::map<std::string, Case> m = [] {
    std::map<std::string, Case> out;
    for (auto& g : suite().as_array())
      for (auto& t : g.find("tests")->as_array())
        out[t.find("theorem")->as_string()] =
            Case{g.find("description")->as_string(), t.find("description")->as_string(), g.find("schema"),
                 t.find("data"), t.find("valid")->as_bool()};
    return out;
  }();
  return m;
}
// holds: theorem `name` (valid docs gN x = want) holds for Resolved::Validate.
static bool holds(const std::string& name) {
  auto it = cases().find(name);
  if (it == cases().end()) { std::fprintf(stderr, "no theorem %s in the suite\n", name.c_str()); return false; }
  const Case& c = it->second;
  auto s = std::make_shared<Schema>();
  if (Error e = s->UnmarshalJSON(*c.schema)) {
    std::fprintf(stderr, "%s: unmarshal: %s\n", name.c_str(), e.message.c_str());
    return false;
  }
  std::unique_ptr<Resolved> r;
  if (Error e = Resolve(s, ResolveOptions{}, &r)) {
    std::fprintf(stderr, "%s: resolve: %s\n", name.c_str(), e.message.c_str());
    return false;
  }
  Error e = r->Validate(*c.data);
  if (static_cast<bool>(e) == c.valid) {
    std::fprintf(stderr, "%s (%s: %s): want %s, got %s\n", name.c_str(), c.group.c_str(), c.description.c_str(),
                 c.valid ? "valid" : "invalid", e ? e.message.c_str() : "valid");
    return false;
  }
  return true;
}

// ---- Source semantics ----
static Register s01("With no other keyword every item is unevaluated.", [] {
  CHECK(holds("g1_t1_with_unevaluated_items"));
  CHECK(holds("g2_t2_with_invalid_unevaluated_items"));
});
static Register s02("`items` evaluates all items, so `unevaluatedItems` then does not apply.", [] {
  CHECK(holds("g3_t0_unevaluateditems_doesn_t_apply"));
  CHECK(holds("g6_t0_valid_under_items"));
});
static Register s03("`prefixItems` evaluates only the items it covers.", [] {
  CHECK(holds("g4_t1_with_unevaluated_items"));
});
static Register s04("Annotations from `allOf`, `anyOf`, `oneOf` and `if`/`then`/`else` subschemas that pass are counted.", [] {
  CHECK(holds("g7_t0_with_no_unevaluated_items"));
  CHECK(holds("g11_t2_when_two_schemas_match_and_has_no_unevaluated_items"));
  CHECK(holds("g12_t0_with_no_unevaluated_items"));
  CHECK(holds("g14_t0_when_if_matches_and_it_has_no_unevaluated_items"));
});
static Register s05("Annotations under `not` are always discarded.", [] {
  CHECK(holds("g13_t0_with_unevaluated_items"));
});
static Register s06("`$ref` and `$dynamicRef` targets contribute their annotations, whatever the keyword order.", [] {
  CHECK(holds("g16_t0_with_no_unevaluated_items"));
  CHECK(holds("g17_t0_with_no_unevaluated_items"));
  CHECK(holds("g18_t1_with_unevaluated_items"));
});
static Register s07("A sibling subschema cannot see a cousin's annotations.", [] {
  CHECK(holds("g19_t0_always_fails"));
});
static Register s08("An uncle schema evaluating the same location does not count.", [] {
  CHECK(holds("g20_t1_uncle_keyword_evaluation_is_not_significant"));
});
static Register s09("`contains` evaluates exactly the items that match it.", [] {
  CHECK(holds("g21_t0_second_item_is_evaluated_by_contains"));
  CHECK(holds("g21_t2_contains_passes_second_item_is_not_evaluated"));
  CHECK(holds("g22_t0_5_not_evaluated_passes_unevaluateditems"));
});
static Register s10("Instances that are not arrays are ignored.", [] {
  CHECK(holds("g24_t0_ignores_booleans"));
  CHECK(holds("g24_t3_ignores_objects"));
});
static Register s11("A passing `if` contributes its annotations even without `then` or `else`, and a failing one contributes none.", [] {
  CHECK(holds("g26_t0_valid_in_case_if_is_evaluated"));
  CHECK(holds("g26_t1_invalid_in_case_if_is_evaluated"));
});

// ---- every theorem of unevaluatedItems.json ----
static Register all("Every test sentence of unevaluatedItems.json is a theorem.", [] {
  CHECK(suite().as_array().size() == 27);
  CHECK(cases().size() == 66);
  for (auto& kv : cases()) CHECK(holds(kv.first));
});

// ---- general laws ----
static Register l1("The boolean schema `true` accepts every instance and records no annotations.", [] {
  for (const char* x : {"null", "1", "\"a\"", "[1,2]", "{\"a\":1}"}) CHECK(ok("true", x));
  // no annotations: a true allOf branch leaves every item unevaluated
  CHECK(bad(R"({"allOf":[true],"unevaluatedItems":false})", "[1]"));
});
static Register l2("The boolean schema `false` rejects every instance.", [] {
  for (const char* x : {"null", "1", "\"a\"", "[]", "{}"}) CHECK(bad("false", x));
});
static Register l3("A reference that starts with `#` keeps the base document and replaces the fragment.", [] {
  // "#/$defs/a" inside the embedded resource inner.json keeps inner.json as
  // its document: its $defs/a (two prefixItems), not the root's (one).
  const char* s = R"({"$id":"http://example.com/root.json","$defs":{"a":{"prefixItems":[true]}},)"
                  R"("allOf":[{"$id":"inner.json","$defs":{"a":{"prefixItems":[true,true]}},)"
                  R"("$ref":"#/$defs/a","unevaluatedItems":false}]})";
  CHECK(ok(s, "[1,2]"));
  CHECK(bad(s, "[1,2,3]"));
  // resolveL b ('#' :: r) = stripFrag b ++ '#' :: r
  CHECK(resolveURI("http://example.com/inner.json", "#/$defs/a") == "http://example.com/inner.json#/$defs/a");
  CHECK(resolveURI("http://example.com/inner.json#old", "#new") == "http://example.com/inner.json#new");
});
static Register l4("An empty reference denotes the base document itself.", [] {
  // resolveL b [] = stripFrag b (Go: url.ResolveReference with an empty URL).
  CHECK(resolveURI("http://example.com/tree.json", "") == "http://example.com/tree.json");
  CHECK(resolveURI("http://example.com/tree.json#/a", "") == "http://example.com/tree.json");
  CHECK(resolveURI("http://example.com/dir/x.json#frag", "") == "http://example.com/dir/x.json");
});
static Register l5("Decimal equality is by value: `1.0 = 1` and `1.00 = 1`.", [] {
  CHECK(Equal(MustParse("1.0"), MustParse("1")));
  CHECK(Equal(MustParse("1.00"), MustParse("1")));
  CHECK(ok(R"({"const":1,"unevaluatedItems":false})", "1.0"));
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_unevaluated_items_validation_test");
}
