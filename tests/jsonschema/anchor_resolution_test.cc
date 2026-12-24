// Unit ubd33b6f60c: one group per "Source semantics" sentence of its module.
#include "sentence.h"

using namespace sentence;

// Sentence 1: `$anchor: "foo"` names its schema `B#foo`, where `B` is the base
// URI in effect (the nearest enclosing `$id`, resolved against its own parent base).
static Register a01("`$anchor` names its schema B#foo under the base URI in effect.", [] {
  // g01: no $id anywhere, the anchor lives in the root resource.
  const char* g01 = R"({"$ref":"#foo","$defs":{"A":{"$anchor":"foo","type":"integer"}}})";
  CHECK(valid(g01, "1"));
  CHECK(!valid(g01, R"("a")"));
  {
    auto s = parse(g01);
    std::unique_ptr<Resolved> r;
    CHECK(!resolve(s, &r, "http://example.com/root.json"));
    const resolvedInfo* ri = r->info(s.get());
    CHECK(ri && ri->anchors.count("foo") == 1);
    CHECK(ri && ri->anchors.at("foo").schema == s->Defs["A"].get());
    CHECK(ri && !ri->anchors.at("foo").dynamic);
    CHECK(s->ResolvedRef() == s->Defs["A"].get());
  }
  // g03: the anchor's base is nested.json resolved against the root's $id.
  const char* g03 = R"({"$id":"http://localhost:1234/draft2020-12/root",
    "$ref":"http://localhost:1234/draft2020-12/nested.json#foo",
    "$defs":{"A":{"$id":"nested.json","$defs":{"B":{"$anchor":"foo","type":"integer"}}}}})";
  CHECK(valid(g03, "1"));
  CHECK(!valid(g03, R"("a")"));
  {
    auto s = parse(g03);
    std::unique_ptr<Resolved> r;
    CHECK(!resolve(s, &r));
    const Schema* nested = s->Defs["A"].get();
    const resolvedInfo* ni = r->info(nested);
    CHECK(ni && ni->uri == "http://localhost:1234/draft2020-12/nested.json");
    CHECK(ni && ni->anchors.count("foo") == 1 && ni->anchors.at("foo").schema == nested->Defs.at("B").get());
    // The root resource does not hold the nested anchor.
    CHECK(r->info(s.get())->anchors.count("foo") == 0);
    // B's base is the nearest enclosing $id.
    CHECK(r->info(nested->Defs.at("B").get())->base == nested);
  }
});

// Sentence 2: a `$ref` is resolved against the current base: a fragment-only
// reference stays in the current resource, an absolute URI ignores the base, a
// relative path replaces the base's last segment.
static Register a02("A `$ref` resolves against the current base (fragment / absolute / relative).", [] {
  const std::string base = "http://localhost:1234/draft2020-12/dir/root.json";
  // fragment_ref_stays_in_resource
  CHECK(resolveURI(base, "#foo") == base + "#foo");
  CHECK(resolveURI(base, "#/$defs/A") == base + "#/$defs/A");
  // absolute_id_ignores_base
  CHECK(resolveURI(base, "http://other.example/x.json#foo") == "http://other.example/x.json#foo");
  CHECK(resolveURI(base, "http://localhost:1234/draft2020-12/bar") == "http://localhost:1234/draft2020-12/bar");
  // a relative path replaces the last segment
  CHECK(resolveURI(base, "nested.json") == "http://localhost:1234/draft2020-12/dir/nested.json");
  CHECK(resolveURI(base, "nested.json#foo") == "http://localhost:1234/draft2020-12/dir/nested.json#foo");
  // g02: an absolute $ref finds an anchor under an absolute $id, whatever the base.
  const char* g02 = R"({"$ref":"http://localhost:1234/draft2020-12/bar#foo",
    "$defs":{"A":{"$id":"http://localhost:1234/draft2020-12/bar","$anchor":"foo","type":"integer"}}})";
  CHECK(valid(g02, "1"));
  CHECK(!valid(g02, R"("a")"));
  CHECK(valid(g02, "1", "http://unrelated.example/base.json"));
  CHECK(!valid(g02, R"("a")", "http://unrelated.example/base.json"));
  // a fragment-only $ref inside a subresource stays in that subresource.
  const char* local = R"({"$id":"http://x.example/root.json",
    "$defs":{"R":{"$anchor":"t","type":"string"},
             "S":{"$id":"sub.json","$anchor":"t","type":"integer"},
             "U":{"$id":"use.json","$ref":"sub.json#t"}},
    "properties":{"p":{"$ref":"#t"},"q":{"$ref":"use.json"}}})";
  CHECK(valid(local, R"({"p":"s","q":1})"));
  CHECK(!valid(local, R"({"p":1})"));
  CHECK(!valid(local, R"({"q":"s"})"));
});

// Sentence 3: the same anchor name under different base URIs denotes different
// schemas; resolution picks the one whose resource matches the resolved URI.
static Register a03("The same anchor under different bases names different schemas.", [] {
  // g04
  const char* g04 = R"({"$id":"http://localhost:1234/draft2020-12/foobar",
    "$defs":{"A":{"$id":"child1","allOf":[
      {"$id":"child2","$anchor":"my_anchor","type":"number"},
      {"$anchor":"my_anchor","type":"string"}]}},
    "$ref":"child1#my_anchor"})";
  CHECK(valid(g04, R"("a")"));   // $ref resolves to /$defs/A/allOf/1
  CHECK(!valid(g04, "1"));       // $ref does not resolve to /$defs/A/allOf/0
  auto s = parse(g04);
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  const Schema* child1 = s->Defs["A"].get();
  const Schema* inChild2 = child1->AllOf[0].get();
  const Schema* inChild1 = child1->AllOf[1].get();
  CHECK(s->ResolvedRef() == inChild1);
  CHECK(r->info(child1)->anchors.at("my_anchor").schema == inChild1);
  CHECK(r->info(inChild2)->anchors.at("my_anchor").schema == inChild2);
  CHECK(r->info(s.get())->anchors.count("my_anchor") == 0);
  // Pointing at child2 instead selects the number schema.
  const char* other = R"({"$id":"http://localhost:1234/draft2020-12/foobar",
    "$defs":{"A":{"$id":"child1","allOf":[
      {"$id":"child2","$anchor":"my_anchor","type":"number"},
      {"$anchor":"my_anchor","type":"string"}]}},
    "$ref":"child2#my_anchor"})";
  CHECK(valid(other, "1"));
  CHECK(!valid(other, R"("a")"));
});

// Sentence 4: a reference that resolves to nothing is a validation failure.
static Register a04("A reference that resolves to nothing fails.", [] {
  // An unknown anchor in the current resource.
  const char* missingAnchor = R"({"$ref":"#nope","$defs":{"A":{"$anchor":"foo"}}})";
  {
    std::unique_ptr<Resolved> r;
    Error e = resolve(parse(missingAnchor), &r);
    CHECK(e);
    CHECK(has(e, "nope"));
  }
  CHECK(!valid(missingAnchor, "1"));
  CHECK(!valid(missingAnchor, "null"));
  // The anchor exists, but under another base than the one the $ref names.
  const char* wrongBase = R"({"$id":"http://localhost:1234/r.json","$ref":"#foo",
    "$defs":{"A":{"$id":"other.json","$anchor":"foo"}}})";
  CHECK(!valid(wrongBase, "1"));
  // A pointer to nothing.
  const char* missingPtr = R"({"$ref":"#/$defs/missing","$defs":{"A":{}}})";
  CHECK(!valid(missingPtr, "1"));
  // A remote resource that no loader can supply.
  const char* missingRemote = R"({"$ref":"http://localhost:1234/absent.json#foo"})";
  {
    std::unique_ptr<Resolved> r;
    CHECK(resolve(parse(missingRemote), &r));
  }
  CHECK(!valid(missingRemote, "1"));
  // The same schema with the target present is fine.
  CHECK(valid(R"({"$ref":"#foo","$defs":{"A":{"$anchor":"foo"}}})", "1"));
});

int main() { return run("jsonschema_anchor_resolution_test"); }
