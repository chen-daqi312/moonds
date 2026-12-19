// Tests for unit u59cd9fe6fa, module SchemaReferenceResolution (internal/jsonschema/resolve.go):
// one Register group per sentence of the module's "Source semantics", each
// added by the commit that implements that sentence.
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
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
  if (!e) return false;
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
// V resolves schema and validates instance against it.
[[maybe_unused]] static Error V(const std::string& schema, const std::string& instance) {
  return resolveOK(parse(schema))->Validate(MustParse(instance));
}

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before) std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_reference_resolution_test");
}

// Resolve refuses a schema that was already resolved, a base URI with a
// fragment, and, without a loader, any remote reference.
static Register refusals("Resolve refusals", [] {
  auto s = parse(R"({"type":"string"})");
  std::unique_ptr<Resolved> r1, r2;
  CHECK(!s->Resolve(nullptr, &r1));
  CHECK(has(s->Resolve(nullptr, &r2), "already resolved"));

  ResolveOptions frag;
  frag.BaseURI = "https://example.com/s.json#frag";
  CHECK(has(resolveErr(parse("{}"), frag), "must not have a fragment"));
  ResolveOptions noFrag;
  noFrag.BaseURI = "https://example.com/s.json";
  CHECK(!resolveErr(parse("{}"), noFrag));

  CHECK(has(resolveErr(parse(R"({"$ref":"https://example.com/other.json"})")),
            "no loader passed to Schema.Resolve"));
  CHECK(has(resolveErr(parse(R"({"properties":{"a":{"$dynamicRef":"https://example.com/o.json#x"}}})")),
            "no loader passed to Schema.Resolve"));
  // A local reference needs no loader.
  CHECK(!resolveErr(parse(R"({"$defs":{"a":{"type":"integer"}},"$ref":"#/$defs/a"})")));
});

// checkStructure: the schemas reachable from the root must form a tree — a
// schema met twice (shared child or cycle) or a nil subschema is an error.
static Register structure("checkStructure", [] {
  auto shared = std::make_shared<Schema>();
  auto dag = std::make_shared<Schema>();
  dag->Items = shared;
  dag->Not = shared;
  CHECK(has(resolveErr(dag), "do not form a tree"));

  auto cyc = std::make_shared<Schema>();
  cyc->AllOf = {std::make_shared<Schema>()};
  cyc->AllOf[0]->Items = cyc;
  CHECK(has(resolveErr(cyc), "do not form a tree"));
  cyc->AllOf.clear();  // break the ownership cycle

  auto nilProp = std::make_shared<Schema>();
  nilProp->Properties["x"] = nullptr;
  CHECK(has(resolveErr(nilProp), "properties/x is nil"));
  auto nilItem = std::make_shared<Schema>();
  nilItem->AnyOf = {std::make_shared<Schema>(), nullptr};
  CHECK(has(resolveErr(nilItem), "anyOf/1 is nil"));

  // Equal but distinct subschemas do form a tree.
  CHECK(!resolveErr(parse(R"({"properties":{"a":{},"b":{"items":{}}},"items":{}})")));
});

// checkLocal: every pattern / patternProperties key must compile; $vocabulary
// is only accepted on the 2020-12 meta-schema; required becomes a set.
static Register local("checkLocal", [] {
  CHECK(has(resolveErr(parse(R"({"pattern":"("})")), "pattern"));
  CHECK(has(resolveErr(parse(R"({"patternProperties":{"[":{}}})")), "patternProperties[[]"));
  // Every schema is checked and every problem reported.
  Error both = resolveErr(parse(R"({"properties":{"a":{"pattern":"("},"b":{"pattern":"["}}})"));
  CHECK(has(both, "/properties/a"));
  CHECK(has(both, "/properties/b"));
  auto good = resolveOK(parse(R"({"pattern":"^a+$","patternProperties":{"^x":{},"^y":{}}})"));
  const resolvedInfo* gi = good->info(good->Schema());
  CHECK(gi->hasPattern);
  CHECK(gi->patternProperties.size() == 2);

  CHECK(has(resolveErr(parse(R"({"$vocabulary":{"https://example.com/v":true}})")),
            "cannot validate a schema with $vocabulary"));
  CHECK(has(resolveErr(parse(R"({"$schema":"http://json-schema.org/draft-07/schema#","$vocabulary":{"https://example.com/v":true}})")),
            "cannot validate a schema with $vocabulary"));
  CHECK(!resolveErr(parse(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","$vocabulary":{"https://example.com/v":true}})")));

  auto req = resolveOK(parse(R"({"required":["a","b","a"]})"));
  const resolvedInfo* ri = req->info(req->Schema());
  CHECK(ri->isRequired.size() == 2);
  CHECK(ri->isRequired.count("a") == 1 && ri->isRequired.count("b") == 1 && ri->isRequired.count("c") == 0);
});

// resolveURIs: a schema without $id inherits its parent's base; with $id its
// base is the $id resolved against the parent base, which must be absolute and
// fragment-free; the root is also reachable by the original base URI; anchors
// are scoped to their base (a duplicate anchor's error is discarded, so the
// first one stays).
static Register uris("resolveURIs", [] {
  ResolveOptions o;
  o.BaseURI = "https://example.com/root.json";
  auto r = resolveOK(parse(R"({"$id":"https://example.com/schemas/main.json",
    "$defs":{"anch":{"$anchor":"A","type":"integer"},
             "dup":{"$anchor":"A","type":"string"},
             "noid":{"type":"string"},
             "withid":{"$id":"sub/child.json","$defs":{"inner":{"$anchor":"A"}}}}})"), o);
  const Schema* root = r->Schema();
  const Schema* anch = root->Defs.at("anch").get();
  const Schema* noid = root->Defs.at("noid").get();
  const Schema* withid = root->Defs.at("withid").get();
  const Schema* inner = withid->Defs.at("inner").get();
  CHECK(r->info(noid)->base == root);
  CHECK(r->info(root)->uri == "https://example.com/schemas/main.json");
  CHECK(r->info(withid)->base == withid);
  CHECK(r->info(withid)->uri == "https://example.com/schemas/sub/child.json");
  CHECK(r->info(inner)->base == withid);
  CHECK(r->resolvedURIs.at("https://example.com/schemas/main.json") == root);
  CHECK(r->resolvedURIs.at("https://example.com/root.json") == root);
  CHECK(r->resolvedURIs.at("https://example.com/schemas/sub/child.json") == withid);
  // Anchors are scoped: "A" in main is the first one; "A" in child is separate.
  CHECK(r->info(root)->anchors.at("A").schema == anch);
  CHECK(r->info(withid)->anchors.at("A").schema == inner);

  CHECK(has(resolveErr(parse(R"({"$id":"relative.json"})")), "does not resolve to an absolute URI"));
  CHECK(has(resolveErr(parse(R"({"$id":"https://example.com/a.json#f"})")), "must not have a fragment"));

  // The original base still names the root: this $ref resolves locally.
  auto viaBase = resolveOK(parse(R"({"$id":"https://example.com/b.json","$defs":{"x":{"type":"string"}},
    "properties":{"p":{"$ref":"https://example.com/root.json#/$defs/x"}}})"), o);
  CHECK(!viaBase->Validate(MustParse(R"({"p":"s"})")));
  CHECK(viaBase->Validate(MustParse(R"({"p":1})")));
});

// resolveRef: the fragment is a JSON pointer if empty or starting with '/',
// else an anchor; a $dynamicRef to a dynamic anchor is resolved at validation
// time, otherwise it acts as $ref — exactly one of the two outcomes is
// recorded.
static Register refs("resolveRef", [] {
  auto r = resolveOK(parse(R"({
    "$defs":{"a/b":{"type":"integer"},
             "x":{"$anchor":"X","type":"string"},
             "d":{"$dynamicAnchor":"D","type":"boolean"}},
    "properties":{"ptr":{"$ref":"#/$defs/a~1b"},
                  "empty":{"$ref":"#"},
                  "anc":{"$ref":"#X"},
                  "dynAsRef":{"$ref":"#D"},
                  "dyn":{"$dynamicRef":"#D"},
                  "lexAnchor":{"$dynamicRef":"#X"},
                  "lexPtr":{"$dynamicRef":"#/$defs/x"}}})"));
  const Schema* root = r->Schema();
  auto prop = [&](const char* n) { return root->Properties.at(n).get(); };
  auto def = [&](const char* n) { return root->Defs.at(n).get(); };
  CHECK(r->info(prop("ptr"))->resolvedRef == def("a/b"));
  CHECK(r->info(prop("empty"))->resolvedRef == root);
  CHECK(r->info(prop("anc"))->resolvedRef == def("x"));
  // $ref treats a dynamic anchor lexically.
  CHECK(r->info(prop("dynAsRef"))->resolvedRef == def("d"));
  // Exactly one outcome per $dynamicRef.
  const resolvedInfo* dyn = r->info(prop("dyn"));
  CHECK(dyn->dynamicRefAnchor == "D" && dyn->resolvedDynamicRef == nullptr);
  for (const char* n : {"lexAnchor", "lexPtr"}) {
    const resolvedInfo* lex = r->info(prop(n));
    CHECK(lex->dynamicRefAnchor.empty() && lex->resolvedDynamicRef == def("x"));
  }
  CHECK(!r->Validate(MustParse(R"({"ptr":3,"anc":"s","dyn":true,"lexAnchor":"t","lexPtr":"u"})")));
  CHECK(r->Validate(MustParse(R"({"dyn":1})")));
  CHECK(r->Validate(MustParse(R"({"lexPtr":1})")));

  CHECK(has(resolveErr(parse(R"({"$ref":"#nope"})")), "no anchor"));
  CHECK(resolveErr(parse(R"({"$ref":"#/$defs/missing"})")));
});

// Loaded documents are cached under both the URI they were loaded from and
// their canonical URI before their references are resolved, so the loader is
// never called twice for one URI and cycles of refs terminate.
static Register loadOnce("loaded once", [] {
  std::map<std::string, int> calls;
  ResolveOptions o;
  o.BaseURI = "https://example.com/root.json";
  o.loader = [&](const std::string& uri, SchemaPtr* out) {
    ++calls[uri];
    if (uri == "https://example.com/a.json") {
      *out = parse(R"({"$id":"https://example.com/canonical-a.json","type":"object",
                       "properties":{"b":{"$ref":"b.json"}}})");
      return Error();
    }
    if (uri == "https://example.com/b.json") {  // refers back to a, by both names
      *out = parse(R"({"properties":{"a":{"$ref":"a.json"},"a2":{"$ref":"canonical-a.json"}}})");
      return Error();
    }
    return Error("unknown " + uri);
  };
  auto r = resolveOK(parse(R"({"properties":{"x":{"$ref":"a.json"},
                                              "y":{"$ref":"a.json#/properties/b"},
                                              "z":{"$ref":"canonical-a.json"},
                                              "w":{"$ref":"b.json"}}})"), o);
  CHECK(calls.size() == 2);
  CHECK(calls["https://example.com/a.json"] == 1);
  CHECK(calls["https://example.com/b.json"] == 1);
  CHECK(!r->Validate(MustParse(R"({"x":{"b":{"a":{},"a2":{}}},"z":{},"w":{"a":{}}})")));
  CHECK(r->Validate(MustParse(R"({"x":5})")));
  CHECK(r->Validate(MustParse(R"({"w":{"a":5}})")));

  // A loader error names the URI.
  ResolveOptions bad;
  bad.loader = [](const std::string&, SchemaPtr*) { return Error("boom"); };
  CHECK(has(resolveErr(parse(R"({"$ref":"https://example.com/none.json"})"), bad),
            "loading https://example.com/none.json: boom"));
});
