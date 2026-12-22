// Tests for unit u9e20b02f0e, module TypeKeywordValidation
// (internal/jsonschema/testdata/draft2020-12/type.json against validate.go /
// util.go): one Register group per sentence of the module's "Source
// semantics", each added by the commit that implements it. Every test case of
// type.json (theorems g0_t0 .. g10_t4) appears in exactly one group.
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
static std::string ty(const std::string& t) { return "{" + kDraft + R"(,"type":)" + t + "}"; }
// g0..g6: one type name each; g7..g10: type lists.
static const std::string g0 = ty(R"("integer")");
static const std::string g1 = ty(R"("number")");
static const std::string g2 = ty(R"("string")");
static const std::string g3 = ty(R"("object")");
static const std::string g4 = ty(R"("array")");
static const std::string g5 = ty(R"("boolean")");
static const std::string g6 = ty(R"("null")");
static const std::string g7 = ty(R"(["integer","string"])");
static const std::string g8 = ty(R"(["string"])");
static const std::string g9 = ty(R"(["array","object"])");
static const std::string g10 = ty(R"(["array","object","null"])");

// §1 `integer` accepts numbers whose fractional part is zero, such as `1.0`
// (g0_t0_an_integer_is_an_integer, g0_t1_a_float_with_zero_fractional_part_is_an_integer,
// int_one_point_zero).
static Register s1("type: integer accepts a zero fractional part", [] {
  CHECK(ok(g0, "1"));
  CHECK(ok(g0, "1.0"));
  CHECK(ok(g0, "1.00"));
  CHECK(ok(g0, "-3.0"));
  CHECK(ok(g0, "0"));
  CHECK(jsonNumber(MustParse("1.0")).isInteger());
  CHECK(jsonNumber(MustParse("1.0")) == jsonNumber(MustParse("1")));
});

// §2 `integer` rejects `1.1` and every non-number (g0_t2_a_float_is_not_an_integer,
// g0_t3_a_string_is_not_an_integer, g0_t4_a_string_is_still_not_an_integer_even_if_it_looks_like_one,
// g0_t5 .. g0_t8: object, array, boolean, null).
static Register s2("type: integer rejects fractions and non-numbers", [] {
  CHECK(bad(g0, "1.1"));
  CHECK(bad(g0, "-0.5"));
  CHECK(bad(g0, R"("foo")"));
  CHECK(bad(g0, R"("1")"));
  CHECK(bad(g0, "{}"));
  CHECK(bad(g0, "[]"));
  CHECK(bad(g0, "true"));
  CHECK(bad(g0, "null"));
  CHECK(!jsonNumber(MustParse("1.1")).isInteger());
  Error e = resolveOK(parse(g0))->Validate(MustParse("1.1"));
  CHECK(has(e, "type"));
  CHECK(has(e, "integer"));
});

// §3 `number` accepts integers and decimals (g1_t0_an_integer_is_a_number,
// g1_t1_a_float_with_zero_fractional_part_is_a_number_and_an_integer, g1_t2_a_float_is_a_number,
// g1_t3, g1_t5 .. g1_t8: string, object, array, boolean, null are not numbers).
static Register s3("type: number accepts integers and decimals", [] {
  CHECK(ok(g1, "1"));
  CHECK(ok(g1, "1.0"));
  CHECK(ok(g1, "1.1"));
  CHECK(ok(g1, "-2.5e3"));
  CHECK(bad(g1, R"("foo")"));
  CHECK(bad(g1, "{}"));
  CHECK(bad(g1, "[]"));
  CHECK(bad(g1, "true"));
  CHECK(bad(g1, "null"));
});

// §4 Strings never match numeric types even when they look like numbers
// (g0_t4_a_string_is_still_not_an_integer_even_if_it_looks_like_one,
// g1_t4_a_string_is_still_not_a_number_even_if_it_looks_like_one, g2_t0 .. g2_t8).
static Register s4("type: numeric-looking strings stay strings", [] {
  CHECK(bad(g0, R"("1")"));
  CHECK(bad(g1, R"("1")"));
  CHECK(bad(g1, R"("1.5")"));
  CHECK(bad(g2, "1"));
  CHECK(bad(g2, "1.1"));
  CHECK(ok(g2, R"("foo")"));
  CHECK(ok(g2, R"("1")"));
  CHECK(ok(g2, R"("")"));
  CHECK(bad(g2, "{}"));
  CHECK(bad(g2, "[]"));
  CHECK(bad(g2, "true"));
  CHECK(bad(g2, "null"));
  Error e = resolveOK(parse(g1))->Validate(MustParse(R"("1")"));
  CHECK(has(e, "\"string\""));
});

// §5 `boolean` accepts only `true` and `false`, not `0` (g5_t0 .. g5_t9; the
// object and array groups g3, g4 are judged by the same kind comparison).
static Register s5("type: boolean accepts only true and false", [] {
  CHECK(ok(g5, "true"));
  CHECK(ok(g5, "false"));
  CHECK(bad(g5, "1"));
  CHECK(bad(g5, "0"));
  CHECK(bad(g5, "1.1"));
  CHECK(bad(g5, R"("foo")"));
  CHECK(bad(g5, R"("")"));
  CHECK(bad(g5, "{}"));
  CHECK(bad(g5, "[]"));
  CHECK(bad(g5, "null"));
  for (const char* x : {"1", "1.1", R"("foo")", "[]", "true", "null"}) CHECK(bad(g3, x));
  CHECK(ok(g3, "{}"));
  for (const char* x : {"1", "1.1", R"("foo")", "{}", "true", "null"}) CHECK(bad(g4, x));
  CHECK(ok(g4, "[]"));
});

// §6 `null` accepts only `null`, not `false`, `0` or the empty string
// (g6_t2_zero_is_not_null, g6_t4_an_empty_string_is_not_null, g6_t8_false_is_not_null,
// g6_t9_null_is_null, and g6_t0 .. g6_t9).
static Register s6("type: null accepts only null", [] {
  CHECK(ok(g6, "null"));
  CHECK(bad(g6, "false"));
  CHECK(bad(g6, "true"));
  CHECK(bad(g6, "0"));
  CHECK(bad(g6, "1"));
  CHECK(bad(g6, "1.1"));
  CHECK(bad(g6, R"("")"));
  CHECK(bad(g6, R"("foo")"));
  CHECK(bad(g6, "{}"));
  CHECK(bad(g6, "[]"));
});

// §7 A list of types accepts an instance matching any member (g7_t0_an_integer_is_valid,
// g7_t1_a_string_is_valid, g7_t2_a_float_is_invalid, g7_t3 .. g7_t6, g8_t0 .. g8_t1,
// g9_t0 .. g9_t4, g10_t0 .. g10_t4).
static Register s7("type: a list accepts any member", [] {
  CHECK(ok(g7, "1"));
  CHECK(ok(g7, "1.0"));
  CHECK(ok(g7, R"("foo")"));
  CHECK(bad(g7, "1.1"));
  CHECK(bad(g7, "{}"));
  CHECK(bad(g7, "[]"));
  CHECK(bad(g7, "true"));
  CHECK(bad(g7, "null"));
  CHECK(ok(g8, R"("foo")"));
  CHECK(bad(g8, "123"));
  CHECK(ok(g9, "[1,2,3]"));
  CHECK(ok(g9, R"({"foo":123})"));
  CHECK(bad(g9, "123"));
  CHECK(bad(g9, R"("foo")"));
  CHECK(bad(g9, "null"));
  CHECK(ok(g10, "[1,2,3]"));
  CHECK(ok(g10, R"({"foo":123})"));
  CHECK(ok(g10, "null"));
  CHECK(bad(g10, "123"));
  CHECK(bad(g10, R"("foo")"));
  Error e = resolveOK(parse(g7))->Validate(MustParse("1.1"));
  CHECK(has(e, R"(["integer","string"])"));
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_type_keyword_validation_test");
}
