// Unit u6fdaef6a5b, module JsonSchemaItems (testdata/draft2020-12/items.json):
// one group per "Source semantics" sentence.
#include "sentence.h"

using namespace sentence;

// Sentence 1: `items` applies to all elements beyond the prefixItems length;
// with no prefixItems it applies to every element.
// Code: itemsStart + validateItems.
static Register s01("items applies beyond prefixItems; without prefixItems to every element.", [] {
  const char* all = R"({"items":{"type":"integer"}})";
  CHECK(valid(all, "[1,2,3]"));
  CHECK(!valid(all, R"([1,"x"])"));
  CHECK(!valid(all, R"(["x",1])"));
  CHECK(valid(all, "[]"));
  const char* tail = R"({"prefixItems":[{"type":"string"}],"items":{"type":"integer"}})";
  CHECK(valid(tail, R"(["a",1,2])"));   // element 0 is not checked by items
  CHECK(!valid(tail, R"(["a","b"])"));  // element 1 is
  CHECK(!valid(tail, R"([1])"));        // element 0 is checked by prefixItems
});

// Sentence 2: `prefixItems` validates positional schemas against the first N elements.
// Code: validatePrefixItems.
static Register s02("prefixItems validates the first N elements positionally.", [] {
  const char* s = R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})";
  CHECK(valid(s, R"([1,"a"])"));
  CHECK(!valid(s, R"(["a",1])"));
  CHECK(valid(s, "[1]"));  // fewer elements than prefixItems
  CHECK(valid(s, "[]"));
});

// Sentence 3: `items: false` after N prefixItems means no extra elements are allowed.
// Code: validateItems.
static Register s03("items:false after N prefixItems forbids extra elements.", [] {
  const char* s = R"({"prefixItems":[{},{},{}],"items":false})";
  CHECK(valid(s, "[]"));
  CHECK(valid(s, "[1,2]"));
  CHECK(valid(s, "[1,2,3]"));
  CHECK(!valid(s, "[1,2,3,4]"));
});

// Sentence 4: `items: true` / `items: false` accept / reject everything.
// Code: validateItems.
static Register s04("items:true accepts every element; items:false rejects any element.", [] {
  CHECK(valid(R"({"items":true})", R"([1,"a",null,{},[]])"));
  CHECK(valid(R"({"items":true})", "[]"));
  CHECK(!valid(R"({"items":false})", "[1]"));
  CHECK(!valid(R"({"items":false})", R"(["a"])"));
  CHECK(valid(R"({"items":false})", "[]"));
});

// Sentence 5: non-arrays are ignored by both keywords.
// Code: the is_array gate in state::validate (validate.cc).
static Register s05("Non-arrays are ignored by items and prefixItems.", [] {
  for (const char* s : {R"({"items":false})", R"({"items":{"type":"integer"}})",
                        R"({"prefixItems":[false]})", R"({"prefixItems":[{}],"items":false})"})
    for (const char* inst : {R"({"0":"invalid","length":1})", R"("foo")", "12", "null", "true"})
      CHECK(valid(s, inst));
});

// Sentence 6: `items` uses only the current schema's own prefixItems, not those in allOf/anyOf.
// Code: itemsStart.
static Register s06("items ignores prefixItems that live in allOf/anyOf subschemas.", [] {
  const char* s = R"({"allOf":[{"prefixItems":[{"minimum":3}]}],"items":{"minimum":5}})";
  CHECK(!valid(s, "[3,5]"));  // items applies to element 0 too
  CHECK(valid(s, "[5,5]"));
  CHECK(!valid(s, "[2,5]"));
  const char* a = R"({"anyOf":[{"prefixItems":[{}]}],"items":{"type":"integer"}})";
  CHECK(!valid(a, R"(["x"])"));
  CHECK(valid(a, "[1]"));
});

int main() { return run("jsonschema_items_sentences_test"); }
