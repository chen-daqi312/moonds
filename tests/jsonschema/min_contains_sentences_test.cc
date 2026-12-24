// Unit u6fdaef6a5b, module JsonSchemaMinContains (testdata/draft2020-12/minContains.json):
// one group per "Source semantics" sentence.
#include "sentence.h"

using namespace sentence;

// Sentence 1: `minContains` without `contains` is ignored.
// Code: the schema->Contains gate in state::validate.
static Register s01("minContains without contains is a no-op.", [] {
  const char* s = R"({"minContains":1})";
  CHECK(valid(s, "[]"));
  CHECK(valid(s, "[2]"));
  CHECK(valid(R"({"minContains":5})", "[1]"));
});

// Sentence 2: with `contains` S and `minContains` N, the array needs >= N matches of S.
// Code: checkMinContains.
static Register s02("contains+minContains N: at least N matching elements.", [] {
  const char* s = R"({"contains":{"const":1},"minContains":2})";
  CHECK(!valid(s, "[]"));
  CHECK(!valid(s, "[1]"));
  CHECK(!valid(s, "[1,2]"));
  CHECK(valid(s, "[1,1]"));
  CHECK(valid(s, "[1,1,1,2]"));
});

// Sentence 3: `minContains 0` with `contains`: zero matches suffice.
// Code: checkMinContains.
static Register s03("minContains 0 makes contains always pass.", [] {
  const char* s = R"({"contains":{"const":1},"minContains":0})";
  CHECK(valid(s, "[]"));
  CHECK(valid(s, "[2]"));
  CHECK(valid(s, "[1]"));
  CHECK(valid(R"({"contains":false,"minContains":0})", "[1,2]"));
});

// Sentence 4: `minContains 0` with `maxContains`: only the upper bound applies.
// Code: checkMaxContains.
static Register s04("minContains 0 with maxContains: only the upper bound applies.", [] {
  const char* s = R"({"contains":{"const":1},"minContains":0,"maxContains":1})";
  CHECK(valid(s, "[]"));
  CHECK(valid(s, "[1]"));
  CHECK(!valid(s, "[1,1]"));
});

// Sentence 5: minContains > maxContains: no array can satisfy both.
// Code: checkMinContains + checkMaxContains.
static Register s05("minContains > maxContains is unsatisfiable.", [] {
  const char* s = R"({"contains":{"const":1},"minContains":3,"maxContains":2})";
  for (const char* inst : {"[]", "[1]", "[1,1]", "[1,1,1]", "[1,1,1,1]"}) CHECK(!valid(s, inst));
});

// Sentence 6: decimal `minContains` values are treated as their integer floor.
// Code: integer::UnmarshalJSON (schema.cc).
static Register s06("minContains 2.0 behaves as 2.", [] {
  const char* s = R"({"contains":{"const":1},"minContains":2.0})";
  CHECK(!valid(s, "[1]"));
  CHECK(valid(s, "[1,1]"));
});

int main() { return run("jsonschema_min_contains_sentences_test"); }
