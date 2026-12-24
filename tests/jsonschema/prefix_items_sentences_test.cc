// Unit u6fdaef6a5b, module JsonSchemaPrefixItems (testdata/draft2020-12/prefixItems.json):
// one group per "Source semantics" sentence.
#include "sentence.h"

using namespace sentence;

// Sentence 1: `prefixItems [s0, s1, …]` applies schema si to array element i (0-based).
// Code: validatePrefixItems.
static Register s01("prefixItems applies schema i to element i.", [] {
  const char* s = R"({"prefixItems":[{"type":"integer"},{"type":"string"},{"type":"boolean"}]})";
  CHECK(valid(s, R"([1,"foo",true])"));
  CHECK(!valid(s, R"(["foo",1,true])"));  // element 0 fails s0
  CHECK(!valid(s, R"([1,2,true])"));      // element 1 fails s1
  CHECK(!valid(s, R"([1,"foo","x"])"));   // element 2 fails s2
  CHECK(valid(s, R"([1,"foo"])"));        // incomplete array is fine
});

// Sentence 2: elements beyond the last prefixItem schema are unconstrained unless `items` restricts them.
// Code: validatePrefixItems + validateItems.
static Register s02("Elements past prefixItems are free unless items restricts them.", [] {
  const char* free = R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})";
  CHECK(valid(free, R"([1,"foo",true,null,{}])"));
  const char* restricted = R"({"prefixItems":[{"type":"integer"},{"type":"string"}],"items":{"type":"null"}})";
  CHECK(valid(restricted, R"([1,"foo",null])"));
  CHECK(!valid(restricted, R"([1,"foo",true])"));
});

// Sentence 3: non-arrays are ignored.
// Code: the is_array gate in state::validate (validate.cc).
static Register s03("prefixItems ignores non-arrays.", [] {
  const char* s = R"({"prefixItems":[{"type":"integer"},false]})";
  for (const char* inst : {R"("foo")", "1", "1.5", "null", "true", "{}"}) CHECK(valid(s, inst));
});

// Sentence 4: boolean schemas: `true` accepts any element value; `false` rejects all.
// Code: validatePrefixItems.
static Register s04("Boolean prefixItems: true accepts any element, false rejects any.", [] {
  const char* s = R"({"prefixItems":[true,false]})";
  CHECK(valid(s, R"(["anything"])"));
  CHECK(valid(s, "[null]"));
  CHECK(valid(s, "[]"));
  CHECK(!valid(s, R"([1,"x"])"));
  CHECK(!valid(s, "[{},null]"));
});

// Sentence 5: JS pseudo-arrays (plain objects) are not arrays, so prefixItems ignores them.
// Code: the is_array gate in state::validate (validate.cc).
static Register s05("Pseudo-arrays (objects with numeric keys) are ignored.", [] {
  const char* s = R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})";
  CHECK(valid(s, R"({"0":"invalid","1":"valid","length":2})"));
  CHECK(valid(R"({"prefixItems":[false]})", R"({"0":1,"length":1})"));
});

int main() { return run("jsonschema_prefix_items_sentences_test"); }
