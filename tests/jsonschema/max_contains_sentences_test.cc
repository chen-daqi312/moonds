// Unit u6fdaef6a5b, module JsonSchemaMaxContains (testdata/draft2020-12/maxContains.json):
// one group per "Source semantics" sentence.
#include "sentence.h"

using namespace sentence;

// Sentence 1: `maxContains` without `contains` is ignored.
// Code: the schema->Contains gate in state::validate.
static Register s01("maxContains without contains is a no-op.", [] {
  const char* s = R"({"maxContains":1})";
  CHECK(valid(s, "[1]"));
  CHECK(valid(s, "[1,2]"));
  CHECK(valid(s, "[]"));
  CHECK(valid(R"({"maxContains":0})", "[1,1,1]"));
});

// Sentence 2: with `contains` S and `maxContains` N, the array needs at least 1
// (or minContains) match of S and at most N matches.
// Code: checkMinContains + checkMaxContains.
static Register s02("contains+maxContains: at least one (or minContains) and at most N matches.", [] {
  const char* s = R"({"contains":{"const":1},"maxContains":1})";
  CHECK(!valid(s, "[]"));     // zero matches: contains fails
  CHECK(!valid(s, "[2]"));
  CHECK(valid(s, "[1]"));
  CHECK(valid(s, "[1,2]"));   // non-matching items are not counted
  CHECK(!valid(s, "[1,1]"));  // two matches > 1
  const char* m = R"({"contains":{"const":1},"minContains":0,"maxContains":1})";
  CHECK(valid(m, "[]"));      // minContains 0 replaces the default 1
  CHECK(!valid(m, "[1,1]"));
});

// Sentence 3: `maxContains` with a decimal value is treated as its integer part.
// Code: integer::UnmarshalJSON (schema.cc).
static Register s03("maxContains 1.0 behaves as 1.", [] {
  const char* s = R"({"contains":{"const":1},"maxContains":1.0})";
  CHECK(valid(s, "[1]"));
  CHECK(!valid(s, "[1,1]"));
});

// Sentence 4: when both `minContains` and `maxContains` are given, both bounds apply.
// Code: checkMinContains + checkMaxContains.
static Register s04("minContains and maxContains together bound the match count.", [] {
  const char* s = R"({"contains":{"const":1},"minContains":1,"maxContains":3})";
  CHECK(!valid(s, "[]"));
  CHECK(valid(s, "[1,1]"));
  CHECK(valid(s, "[1,1,1]"));
  CHECK(!valid(s, "[1,1,1,1]"));
  const char* two = R"({"contains":{"const":1},"minContains":2,"maxContains":3})";
  CHECK(!valid(two, "[1,2]"));
  CHECK(valid(two, "[1,1,2]"));
});

int main() { return run("jsonschema_max_contains_sentences_test"); }
