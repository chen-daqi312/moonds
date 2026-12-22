// Tests for unit ub06bc4f74e, module ContainsArrayMatching
// (internal/jsonschema/testdata/draft2020-12/contains.json against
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

// Sentence 1: for an array, count the elements valid against the "contains"
// subschema; the instance is valid iff the count is >= minContains (default 1)
// and <= maxContains (if present). Implemented by the nContains loop and its
// three bound checks in state::validate (src/jsonschema/validate.cc).
static Register s1("S1 valid iff minContains (default 1) <= matching count <= maxContains", [] {
  const std::string g01 = R"({"contains":{"minimum":5}})";
  CHECK(ok(g01, "[3,4,5]"));      // one match meets the default minContains 1
  CHECK(ok(g01, "[3,4,6]"));
  CHECK(ok(g01, "[3,4,5,6]"));    // two matches, no maxContains
  CHECK(bad(g01, "[2,3,4]"));     // zero matches < 1
  const std::string g02 = R"({"contains":{"const":5}})";
  CHECK(ok(g02, "[3,4,5]"));
  CHECK(ok(g02, "[3,4,5,5]"));    // duplicates count separately
  CHECK(bad(g02, "[1,2,3,4]"));
  CHECK(ok(R"({"contains":{"type":"null"}})", "[null]"));  // g07: null elements count
  // explicit bounds: count must lie in [2, 3]
  const std::string mm = R"({"contains":{"const":1},"minContains":2,"maxContains":3})";
  CHECK(bad(mm, "[1]"));
  CHECK(ok(mm, "[1,1]"));
  CHECK(ok(mm, "[1,1,1]"));
  CHECK(ok(mm, "[1.0,1,2]"));     // 1.0 matches const 1 by value
  CHECK(bad(mm, "[1,1,1,1]"));
  CHECK(has(resolveOK(parse(mm))->Validate(MustParse("[1]")), "minContains"));
  CHECK(has(resolveOK(parse(mm))->Validate(MustParse("[1,1,1,1]")), "maxContains"));
  // minContains 0 lifts the default lower bound; maxContains still applies.
  CHECK(ok(R"({"contains":{"const":1},"minContains":0})", "[]"));
  CHECK(bad(R"({"contains":{"const":1},"minContains":0,"maxContains":1})", "[1,1]"));
  CHECK(bad(R"({"contains":{"const":1},"maxContains":1})", "[1,1]"));
  CHECK(ok(R"({"contains":{"const":1},"maxContains":1})", "[1,2]"));
  // without "contains" the bounds count nothing and constrain nothing.
  CHECK(ok(R"({"maxContains":1})", "[1,1]"));
  CHECK(ok(R"({"minContains":2})", "[1]"));
});

// Sentence 2: hence an empty array never satisfies "contains", and
// "contains": false rejects every array. Zero matches fail the default
// minContains 1 (the nContains == 0 check in state::validate).
static Register s2("S2 empty array never satisfies contains; contains:false rejects every array", [] {
  CHECK(bad(R"({"contains":{"minimum":5}})", "[]"));  // g01: empty array is invalid
  CHECK(bad(R"({"contains":true})", "[]"));            // g03: not even the true schema
  CHECK(ok(R"({"contains":true})", R"(["foo"])"));     // g03: any non-empty array
  const std::string g04 = R"({"contains":false})";
  CHECK(bad(g04, R"(["foo"])"));                       // g04: any non-empty array is invalid
  CHECK(bad(g04, "[]"));                               // g04: empty array is invalid
  CHECK(bad(g04, "[1,null,{},[]]"));
  CHECK(has(resolveOK(parse(g04))->Validate(MustParse("[1]")), "contains"));
});

// Sentence 3: non-array instances are ignored. The array keywords are
// evaluated only under instance.is_array() in state::validate.
static Register s3("S3 non-array instances are ignored by contains", [] {
  const char* nonArrays[] = {"{}", R"({"a":[1]})", "null", "true", "5", "6.5", R"("contains does not apply")"};
  for (const char* j : nonArrays) {
    CHECK(ok(R"({"contains":{"minimum":5}})", j));     // g01: not array is valid
    CHECK(ok(R"({"contains":false})", j));             // g04: non-arrays are valid
    CHECK(ok(R"({"contains":{"const":1},"minContains":3})", j));
  }
});

// Sentence 4: "items" and "contains" are independent conjuncts; "if": false
// inside "contains" routes to "else". state::validate checks items and
// contains in turn, and the if/then/else branch picks Else when If fails.
static Register s4("S4 items and contains are independent conjuncts; if:false in contains routes to else", [] {
  const std::string g05 = R"({"items":{"multipleOf":2},"contains":{"multipleOf":3}})";
  CHECK(bad(g05, "[2,4,8]"));   // matches items, does not match contains
  CHECK(bad(g05, "[3,6,9]"));   // matches contains, does not match items
  CHECK(ok(g05, "[6,12]"));     // matches both
  CHECK(bad(g05, "[1,5]"));     // matches neither
  const std::string g06 = R"({"contains":{"if":false,"else":true}})";
  CHECK(ok(g06, R"(["foo"])"));  // if fails -> else (true) -> element counts
  CHECK(bad(g06, "[]"));         // still needs one element
  // else decides the element: if:false with else:false counts nothing.
  CHECK(bad(R"({"contains":{"if":false,"else":false}})", R"(["foo"])"));
  CHECK(ok(R"({"contains":{"if":false,"then":false,"else":{"type":"string"}}})", R"([1,"x"])"));
});

// Sentence 2: hence an empty array never satisfies "contains", and
// "contains": false rejects every array. Zero matches fail the default
// minContains 1 (the nContains == 0 check in state::validate).
static Register s2("S2 empty array never satisfies contains; contains:false rejects every array", [] {
  CHECK(bad(R"({"contains":{"minimum":5}})", "[]"));  // g01: empty array is invalid
  CHECK(bad(R"({"contains":true})", "[]"));            // g03: not even the true schema
  CHECK(ok(R"({"contains":true})", R"(["foo"])"));     // g03: any non-empty array
  const std::string g04 = R"({"contains":false})";
  CHECK(bad(g04, R"(["foo"])"));                       // g04: any non-empty array is invalid
  CHECK(bad(g04, "[]"));                               // g04: empty array is invalid
  CHECK(bad(g04, "[1,null,{},[]]"));
  CHECK(has(resolveOK(parse(g04))->Validate(MustParse("[1]")), "contains"));
});

// Sentence 3: non-array instances are ignored. The array keywords are
// evaluated only under instance.is_array() in state::validate.
static Register s3("S3 non-array instances are ignored by contains", [] {
  const char* nonArrays[] = {"{}", R"({"a":[1]})", "null", "true", "5", "6.5", R"("contains does not apply")"};
  for (const char* j : nonArrays) {
    CHECK(ok(R"({"contains":{"minimum":5}})", j));     // g01: not array is valid
    CHECK(ok(R"({"contains":false})", j));             // g04: non-arrays are valid
    CHECK(ok(R"({"contains":{"const":1},"minContains":3})", j));
  }
});

// Sentence 4: "items" and "contains" are independent conjuncts; "if": false
// inside "contains" routes to "else". state::validate checks items and
// contains in turn, and the if/then/else branch picks Else when If fails.
static Register s4("S4 items and contains are independent conjuncts; if:false in contains routes to else", [] {
  const std::string g05 = R"({"items":{"multipleOf":2},"contains":{"multipleOf":3}})";
  CHECK(bad(g05, "[2,4,8]"));   // matches items, does not match contains
  CHECK(bad(g05, "[3,6,9]"));   // matches contains, does not match items
  CHECK(ok(g05, "[6,12]"));     // matches both
  CHECK(bad(g05, "[1,5]"));     // matches neither
  const std::string g06 = R"({"contains":{"if":false,"else":true}})";
  CHECK(ok(g06, R"(["foo"])"));  // if fails -> else (true) -> element counts
  CHECK(bad(g06, "[]"));         // still needs one element
  // else decides the element: if:false with else:false counts nothing.
  CHECK(bad(R"({"contains":{"if":false,"else":false}})", R"(["foo"])"));
  CHECK(ok(R"({"contains":{"if":false,"then":false,"else":{"type":"string"}}})", R"([1,"x"])"));
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_contains_array_matching_test");
}
