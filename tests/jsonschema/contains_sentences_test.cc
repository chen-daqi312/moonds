// Unit u6fdaef6a5b, module ContainsArrayMatching (testdata/draft2020-12/contains.json):
// one group per "Source semantics" sentence.
#include "sentence.h"

using namespace sentence;

// Sentence 1: valid iff the count of elements matching `contains` is >= minContains
// (default 1) and <= maxContains (if present).
// Code: countContains + checkMinContains + checkMaxContains.
static Register s01("contains: match count within [minContains default 1, maxContains].", [] {
  const char* s = R"({"contains":{"minimum":5}})";
  CHECK(valid(s, "[3,4,5]"));
  CHECK(valid(s, "[3,4,6]"));
  CHECK(valid(s, "[5,6,7,8]"));
  CHECK(!valid(s, "[2,3,4]"));
  const char* b = R"({"contains":{"minimum":5},"minContains":2,"maxContains":2})";
  CHECK(!valid(b, "[5]"));
  CHECK(valid(b, "[5,6,1]"));
  CHECK(!valid(b, "[5,6,7]"));
});

// Sentence 2: an empty array never satisfies `contains`; `contains: false` rejects every array.
// Code: checkMinContains.
static Register s02("Empty array fails contains; contains:false rejects every array.", [] {
  CHECK(!valid(R"({"contains":{"minimum":5}})", "[]"));
  CHECK(!valid(R"({"contains":true})", "[]"));
  CHECK(valid(R"({"contains":true})", R"(["foo"])"));
  CHECK(!valid(R"({"contains":false})", "[]"));
  CHECK(!valid(R"({"contains":false})", R"(["foo"])"));
  CHECK(!valid(R"({"contains":false})", "[1,2,3]"));
});

// Sentence 3: non-array instances are ignored.
// Code: the is_array gate in state::validate (validate.cc).
static Register s03("contains ignores non-arrays.", [] {
  for (const char* s : {R"({"contains":{"minimum":5}})", R"({"contains":false})"})
    for (const char* inst : {"{}", R"({"a":5})", "12", R"("contains")", "null", "true"})
      CHECK(valid(s, inst));
});

// Sentence 4: `items` and `contains` are independent conjuncts; `if: false`
// inside `contains` routes to `else`.
// Code: countContains.
static Register s04("items and contains are independent; if:false in contains routes to else.", [] {
  const char* s = R"({"items":{"multipleOf":2},"contains":{"multipleOf":3}})";
  CHECK(valid(s, "[2,4,6]"));    // both hold
  CHECK(!valid(s, "[2,4,8]"));   // items holds, contains fails
  CHECK(!valid(s, "[3,6,9]"));   // contains holds, items fails
  CHECK(!valid(s, "[1,5]"));     // both fail
  const char* f = R"({"contains":{"if":false,"else":true}})";
  CHECK(valid(f, R"(["foo"])"));
  CHECK(!valid(f, "[]"));
  const char* g = R"({"contains":{"if":false,"then":true,"else":{"const":7}}})";
  CHECK(valid(g, "[1,7]"));
  CHECK(!valid(g, "[1,2]"));
});

int main() { return run("jsonschema_contains_sentences_test"); }
