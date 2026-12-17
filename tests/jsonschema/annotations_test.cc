// Tests for the annotations.go port (ValidationAnnotations).
#include "moonds/jsonschema/annotations.h"
#include "check.h"

using namespace moonds::jsonschema;

// noteIndex i marks exactly i as evaluated and leaves other indexes unchanged.
static void testNoteIndex() {
  annotations a;
  a.noteIndex(3);
  CHECK(a.evaluatedIndexes.count(3) && a.evaluatedIndexes.at(3));
  CHECK(a.evaluatedIndexes.size() == 1);
  a.noteIndex(5);
  CHECK(a.evaluatedIndexes.at(3) && a.evaluatedIndexes.at(5));
  CHECK(!a.evaluatedIndexes.count(4));
  a.noteIndex(3);
  CHECK(a.evaluatedIndexes.size() == 2);
}

// noteEndIndex keeps endIndex as the maximum of the old value and end.
static void testNoteEndIndex() {
  annotations a;
  CHECK(a.endIndex == 0);
  a.noteEndIndex(4);
  CHECK(a.endIndex == 4);
  a.noteEndIndex(2);
  CHECK(a.endIndex == 4);
  a.noteEndIndex(4);
  CHECK(a.endIndex == 4);
  a.noteEndIndex(7);
  CHECK(a.endIndex == 7);
  CHECK(a.evaluatedIndexes.empty());
}

// noteProperty p marks p; noteProperties ps adds every property of ps.
static void testNoteProperties() {
  annotations a;
  a.noteProperty("a");
  CHECK(a.evaluatedProperties.size() == 1 && a.evaluatedProperties.at("a"));
  a.noteProperties({{"b", true}, {"c", true}});
  CHECK(a.evaluatedProperties.size() == 3);
  CHECK(a.evaluatedProperties.at("a") && a.evaluatedProperties.at("b") && a.evaluatedProperties.at("c"));
  a.noteProperties({});
  CHECK(a.evaluatedProperties.size() == 3);
  CHECK(!a.allProperties);
}

// merge(s, t) adds t's keys to s; a nil s yields a copy of t.
static void testMergeSets() {
  std::map<int, bool> empty;
  std::map<int, bool> t{{1, true}, {2, true}};
  auto c = merge(empty, t);
  CHECK(c == t);                         // setUnion_empty_left
  CHECK(merge(t, empty) == t);           // setUnion_empty_right
  std::map<int, bool> s{{2, true}, {9, true}};
  auto u = merge(s, t);
  CHECK(u.size() == 3 && u.at(1) && u.at(2) && u.at(9));  // contains left and right
  for (auto& kv : u) CHECK(s.count(kv.first) || t.count(kv.first));  // nothing else
  std::map<std::string, bool> ps{{"x", true}};
  CHECK(merge(ps, std::map<std::string, bool>{{"y", true}}).size() == 2);
}

static bool same(const annotations& x, const annotations& y) {
  return x.allItems == y.allItems && x.endIndex == y.endIndex && x.evaluatedIndexes == y.evaluatedIndexes &&
         x.allProperties == y.allProperties && x.evaluatedProperties == y.evaluatedProperties;
}

static annotations sampleA() {
  annotations a;
  a.endIndex = 2;
  a.noteIndex(5);
  a.noteProperty("p");
  return a;
}

static annotations sampleB() {
  annotations b;
  b.allItems = true;
  b.endIndex = 4;
  b.noteIndex(1);
  b.allProperties = true;
  b.noteProperty("q");
  return b;
}

// merge a b: booleans or-ed, endIndex the maximum, sets unioned; nil: no change.
static void testMerge() {
  annotations a = sampleA(), b = sampleB();
  a.merge(&b);
  CHECK(a.allItems && a.allProperties);
  CHECK(a.endIndex == 4);
  CHECK(a.evaluatedIndexes.size() == 2 && a.evaluatedIndexes.at(1) && a.evaluatedIndexes.at(5));
  CHECK(a.evaluatedProperties.size() == 2 && a.evaluatedProperties.at("p") && a.evaluatedProperties.at("q"));
  annotations c = sampleA();
  c.merge(nullptr);
  CHECK(same(c, sampleA()));
  annotations d;
  d.merge(sampleA());  // reference overload
  CHECK(same(d, sampleA()));
}

static annotations merged(annotations x, const annotations& y) {
  x.merge(&y);
  return x;
}

// merge is monotone, commutative on its content, associative and idempotent.
static void testMergeLaws() {
  annotations a = sampleA(), b = sampleB(), c;
  c.endIndex = 9;
  c.noteIndex(2);
  c.noteProperty("r");
  annotations ab = merged(a, b);
  // monotone: everything evaluated in a stays evaluated after merging
  CHECK(ab.endIndex >= a.endIndex && (ab.allItems || !a.allItems) && (ab.allProperties || !a.allProperties));
  for (auto& kv : a.evaluatedIndexes) CHECK(ab.evaluatedIndexes.count(kv.first));
  for (auto& kv : a.evaluatedProperties) CHECK(ab.evaluatedProperties.count(kv.first));
  CHECK(same(merged(a, b), merged(b, a)));                          // commutative
  CHECK(same(merged(merged(a, b), c), merged(a, merged(b, c))));    // associative
  CHECK(same(merged(a, a), a));                                     // idempotent
  CHECK(same(merged(annotations{}, a), a));                         // empty is the unit
}

int main() {
  testNoteIndex();
  testNoteEndIndex();
  testNoteProperties();
  testMergeSets();
  testMerge();
  testMergeLaws();
  return finish("jsonschema_annotations_test");
}
