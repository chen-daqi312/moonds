// Tests for UniqueItemsValidation.lean (uniqueItems.json, validate.go,
// annotations.go, util.go). unique_items.json holds every group gN of the
// module with every theorem gN_tK as a test, converted from the theory's J
// terms (a number `num m e` is written as the decimal m·10^-e, so 1.0 stays
// 1.0). One group per sentence of the module's "Source semantics" runs the
// theorems that sentence names; the last group runs all of them.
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

struct Case {
  std::string group, description;
  const Value* schema;
  const Value* data;
  bool valid;
};
static const Value& suite() {
  static const Value v = [] {
    std::ifstream in(UNIQUE_ITEMS_TESTDATA);
    if (!in) { std::fprintf(stderr, "cannot open %s\n", UNIQUE_ITEMS_TESTDATA); std::exit(1); }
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
static Value J(const char* s) { return MustParse(s); }

// ---- Source semantics ----
static Register s1("`uniqueItems: true` rejects arrays with two equal elements.", [] {
  CHECK(holds("g0_t1_non_unique_array_of_integers_is_invalid"));
  CHECK(holds("g0_t2_non_unique_array_of_more_than_two_integers_is_invalid"));
  CHECK(holds("g0_t0_unique_array_of_integers_is_valid"));
});
static Register s2("Numbers are equal when mathematically equal, so `1.0`, `1.00` and `1` repeat.", [] {
  CHECK(holds("g0_t3_numbers_are_unique_if_mathematically_unequal"));
  // numEq_scaled: 10·10^-1 = 1 and 100·10^-2 = 1.
  CHECK(Equal(J("1.0"), J("1")) && Equal(J("1.00"), J("1")));
  std::string a, b;
  hashValue(&a, J("1.00"));
  hashValue(&b, J("1"));
  CHECK(a == b);
});
static Register s3("`false` is not `0` and `true` is not `1`, also inside arrays and objects.", [] {
  CHECK(holds("g0_t4_false_is_not_equal_to_zero"));
  CHECK(holds("g0_t18_1_and_true_are_unique"));
  CHECK(holds("g0_t26_a_false_and_a_0_are_unique"));
  // bool_ne_num
  CHECK(!Equal(J("false"), J("0")) && !Equal(J("true"), J("1")));
});
static Register s4("Objects are equal regardless of member order.", [] {
  CHECK(holds("g0_t10_property_order_of_array_of_objects_is_ignored"));
  CHECK(holds("g0_t25_objects_are_non_unique_despite_key_order"));
  // obj_order_ignored
  CHECK(Equal(J(R"({"a":1,"b":2})"), J(R"({"b":2,"a":1})")));
});
static Register s5("Uniqueness applies to the whole array, beyond `prefixItems`.", [] {
  CHECK(holds("g1_t6_non_unique_array_extended_from_false_true_is_not_valid"));
  CHECK(holds("g1_t7_non_unique_array_extended_from_true_false_is_not_valid"));
});
static Register s6("`items: false` still rejects extra items even when unique.", [] {
  CHECK(holds("g2_t4_extra_items_are_invalid_even_if_unique"));
  CHECK(holds("g2_t0_false_true_from_items_array_is_valid"));
});
static Register s7("`uniqueItems: false` accepts duplicates.", [] {
  CHECK(holds("g3_t1_non_unique_array_of_integers_is_valid"));
  CHECK(holds("g4_t2_false_false_from_items_array_is_valid"));
  CHECK(holds("g3_t2_numbers_are_unique_if_mathematically_unequal"));
});
static Register sAll("Every theorem gN_tK of the module.", [] {
  CHECK(cases().size() == 69);
  for (const auto& c : cases()) CHECK(holds(c.first));
});

int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_unique_items_validation_test");
}
