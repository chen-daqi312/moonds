// Unit u0fc05e2bc1: one named group per theorem of theory module
// EvaluationAnnotations (internal/jsonschema/annotations.go).
#include <algorithm>
#include <map>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/annotations.h"

using namespace moonds::jsonschema;
using SSet = std::map<std::string, bool>;
using ISet = std::map<int, bool>;

template <class K>
static bool mem(const std::map<K, bool>& s, const K& k) {
  auto it = s.find(k);
  return it != s.end() && it->second;
}
static const std::vector<SSet> kSets = {{}, {{"a", true}}, {{"b", true}}, {{"a", true}, {"c", true}}};
static const std::vector<std::string> kKeys = {"a", "b", "c", "d"};

static annotations sample() {
  annotations a;
  a.endIndex = 2;
  a.evaluatedIndexes = {{5, true}};
  a.evaluatedProperties = {{"p", true}};
  return a;
}

// § merge (sets)
static void mem_none() { for (const auto& k : kKeys) CHECK(!mem(SSet{}, k)); }
static void mergeSet_nil_nil() { CHECK(merge(SSet{}, SSet{}).empty()); }
static void mergeSet_nil() { for (const auto& t : kSets) CHECK(merge(SSet{}, t) == t); }
static void mem_mergeSet() {
  for (const auto& s : kSets)
    for (const auto& t : kSets)
      for (const auto& k : kKeys) CHECK(mem(merge(s, t), k) == (mem(s, k) || mem(t, k)));
}
static void mem_mergeSet_left() {
  for (const auto& s : kSets)
    for (const auto& t : kSets)
      for (const auto& k : kKeys)
        if (mem(s, k)) CHECK(mem(merge(s, t), k));
}
static void mem_mergeSet_right() {
  for (const auto& s : kSets)
    for (const auto& t : kSets)
      for (const auto& k : kKeys)
        if (mem(t, k)) CHECK(mem(merge(s, t), k));
}

// § note*
static void noteIndex_mem() {
  annotations a = sample();
  a.noteIndex(3);
  CHECK(mem(a.evaluatedIndexes, 3));
  annotations e;
  e.noteIndex(0);
  CHECK(mem(e.evaluatedIndexes, 0));
}
static void noteIndex_preserves() {
  annotations a = sample();
  a.noteIndex(3);
  CHECK(mem(a.evaluatedIndexes, 5));
}
static void noteIndex_other() {
  annotations a = sample(), b = sample();
  b.noteIndex(9);
  CHECK(b.endIndex == a.endIndex && b.allItems == a.allItems &&
        b.evaluatedProperties == a.evaluatedProperties && b.allProperties == a.allProperties);
}
static void noteEndIndex_max() {
  for (int start : {0, 2, 7})
    for (int e : {0, 1, 2, 7, 10}) {
      annotations a;
      a.endIndex = start;
      a.noteEndIndex(e);
      CHECK(a.endIndex == std::max(start, e));
    }
}
static void noteEndIndex_mono() {
  annotations a = sample();
  int before = a.endIndex;
  a.noteEndIndex(0);
  CHECK(before <= a.endIndex);
}
static void noteEndIndex_covers() {
  annotations a = sample();
  a.noteEndIndex(11);
  CHECK(11 <= a.endIndex);
}
static void noteProperty_mem() {
  annotations a;
  a.noteProperty("x");
  CHECK(mem(a.evaluatedProperties, std::string("x")));
}
static void noteProperties_mem() {
  for (const auto& ps : kSets) {
    annotations a = sample();
    a.noteProperties(ps);
    for (const auto& k : kKeys)
      if (mem(ps, k)) CHECK(mem(a.evaluatedProperties, k));
  }
}
static void noteProperties_preserves() {
  for (const auto& ps : kSets) {
    annotations a = sample();
    a.noteProperties(ps);
    CHECK(mem(a.evaluatedProperties, std::string("p")));
  }
}

// § annotations::merge
static annotations other() {
  annotations b;
  b.allItems = true;
  b.endIndex = 4;
  b.evaluatedIndexes = {{1, true}};
  b.evaluatedProperties = {{"q", true}};
  return b;
}
static bool same(const annotations& x, const annotations& y) {
  return x.allItems == y.allItems && x.endIndex == y.endIndex &&
         x.evaluatedIndexes == y.evaluatedIndexes && x.allProperties == y.allProperties &&
         x.evaluatedProperties == y.evaluatedProperties;
}
static void merge_none() {
  annotations a = sample();
  a.merge(nullptr);
  CHECK(same(a, sample()));
}
static void merge_allItems() {
  for (bool x : {false, true})
    for (bool y : {false, true}) {
      annotations a, b;
      a.allItems = x;
      b.allItems = y;
      a.merge(b);
      CHECK(a.allItems == (x || y));
    }
}
static void merge_allProperties() {
  for (bool x : {false, true})
    for (bool y : {false, true}) {
      annotations a, b;
      a.allProperties = x;
      b.allProperties = y;
      a.merge(b);
      CHECK(a.allProperties == (x || y));
    }
}
static void merge_endIndex() {
  for (int x : {0, 3, 8})
    for (int y : {0, 4, 8}) {
      annotations a, b;
      a.endIndex = x;
      b.endIndex = y;
      a.merge(b);
      CHECK(a.endIndex == std::max(x, y));
    }
}
static void merge_endIndex_ge() {
  annotations a = sample(), b = other();
  a.merge(b);
  CHECK(a.endIndex >= sample().endIndex && a.endIndex >= b.endIndex);
}
static void merge_indexes() {
  annotations a = sample(), b = other();
  a.merge(b);
  for (int i = 0; i < 8; ++i)
    CHECK(mem(a.evaluatedIndexes, i) == (mem(sample().evaluatedIndexes, i) || mem(b.evaluatedIndexes, i)));
}
static void merge_properties() {
  annotations a = sample(), b = other();
  a.merge(b);
  for (std::string p : {"p", "q", "r"})
    CHECK(mem(a.evaluatedProperties, p) ==
          (mem(sample().evaluatedProperties, p) || mem(b.evaluatedProperties, p)));
}
static void merge_into_empty() {
  annotations a, b = other();
  a.merge(b);
  CHECK(a.allItems == b.allItems && a.endIndex == b.endIndex);
}

int main() {
  mem_none(); mergeSet_nil_nil(); mergeSet_nil(); mem_mergeSet(); mem_mergeSet_left();
  mem_mergeSet_right(); noteIndex_mem(); noteIndex_preserves(); noteIndex_other();
  noteEndIndex_max(); noteEndIndex_mono(); noteEndIndex_covers(); noteProperty_mem();
  noteProperties_mem(); noteProperties_preserves(); merge_none(); merge_allItems();
  merge_allProperties(); merge_endIndex(); merge_endIndex_ge(); merge_indexes();
  merge_properties(); merge_into_empty();
  return finish("jsonschema_annotations_props_test");
}
