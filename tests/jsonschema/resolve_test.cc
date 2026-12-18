// Tests for the port of internal/jsonschema/resolve.go (unit u1044db70e8,
// module SchemaResolution): one group per sentence of its semantics.
#include <functional>
#include <map>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/resolve.h"
#include "moonds/jsonschema/validate.h"

using namespace moonds::jsonschema;

static std::vector<std::function<void()>>& registry() {
  static std::vector<std::function<void()>> r;
  return r;
}
struct Register {
  explicit Register(std::function<void()> f) { registry().push_back(std::move(f)); }
};

static bool contains(const Error& e, const std::string& sub) {
  return e && e.message.find(sub) != std::string::npos;
}
static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  CHECK(!e);
  return s;
}

// checkStructure fails fast: a schema reachable twice (DAG or cycle) does not
// form a tree, a nil subschema is nil; every schema gets the path "root" or
// its JSON pointer from the root, map keys escaped.
static Register structure([] {
  auto d = std::make_shared<Schema>();
  Schema dag;
  dag.Items = d;
  dag.Contains = d;
  std::map<const Schema*, resolvedInfo> infos;
  CHECK(contains(dag.checkStructure(&infos), "do not form a tree"));

  auto tree = std::make_shared<Schema>();
  tree->Items = tree;  // a cycle
  std::map<const Schema*, resolvedInfo> infos2;
  CHECK(contains(tree->checkStructure(&infos2), "do not form a tree"));
  tree->Items.reset();  // break the ownership cycle

  Schema nilItem;
  nilItem.PrefixItems = {nullptr};
  std::map<const Schema*, resolvedInfo> infos3;
  CHECK(contains(nilItem.checkStructure(&infos3), "is nil"));
  infos3.clear();
  CHECK(contains(nilItem.checkStructure(&infos3), "prefixItems/0 is nil"));

  Schema nilProp;
  nilProp.Properties["a"] = nullptr;
  std::map<const Schema*, resolvedInfo> infos4;
  CHECK(contains(nilProp.checkStructure(&infos4), "is nil"));

  // TestPaths
  Schema root;
  root.Contains = std::make_shared<Schema>();
  root.Contains->Properties["p"] = std::make_shared<Schema>();
  root.Contains->Properties["~1"] = std::make_shared<Schema>();
  root.PrefixItems = {std::make_shared<Schema>(), std::make_shared<Schema>()};
  root.PrefixItems[1]->Items = std::make_shared<Schema>();
  std::map<const Schema*, resolvedInfo> pinfos;
  CHECK(!root.checkStructure(&pinfos));
  CHECK(pinfos.size() == 7);
  CHECK(pinfos[&root].path == "root");
  CHECK(pinfos[root.Contains.get()].path == "/contains");
  CHECK(pinfos[root.Contains->Properties["p"].get()].path == "/contains/properties/p");
  CHECK(pinfos[root.Contains->Properties["~1"].get()].path == "/contains/properties/~01");
  CHECK(pinfos[root.PrefixItems[0].get()].path == "/prefixItems/0");
  CHECK(pinfos[root.PrefixItems[1].get()].path == "/prefixItems/1");
  CHECK(pinfos[root.PrefixItems[1]->Items.get()].path == "/prefixItems/1/items");
  CHECK(root.path_ == "root");
});

// checkLocal reports all problems: $vocabulary outside the 2020-12
// meta-schema, uncompilable pattern/patternProperties; Required becomes a
// membership set.
static Register local([] {
  auto vocab = parse(R"({"$vocabulary":{"x":true}})");
  std::map<const Schema*, resolvedInfo> i1;
  CHECK(contains(vocab->check(&i1), "cannot validate a schema with $vocabulary"));
  auto meta = parse(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","$vocabulary":{"x":true}})");
  std::map<const Schema*, resolvedInfo> i2;
  CHECK(!meta->check(&i2));

  auto pat = parse(R"({"pattern":"]["})");
  std::map<const Schema*, resolvedInfo> i3;
  CHECK(contains(pat->check(&i3), "pattern"));
  auto pp = parse(R"({"patternProperties":{"*":{}}})");
  std::map<const Schema*, resolvedInfo> i4;
  CHECK(contains(pp->check(&i4), "patternProperties[*]"));

  // every problem is reported, without stopping
  auto both = parse(R"({"pattern":"][","patternProperties":{"*":{},"+":{}},"items":{"pattern":"("}})");
  std::map<const Schema*, resolvedInfo> i5;
  Error e = both->check(&i5);
  CHECK(contains(e, "root: pattern"));
  CHECK(contains(e, "patternProperties[*]"));
  CHECK(contains(e, "patternProperties[+]"));
  CHECK(contains(e, "/items: pattern"));

  auto req = parse(R"({"required":["a","b"]})");
  std::map<const Schema*, resolvedInfo> i6;
  CHECK(!req->check(&i6));
  CHECK(i6[req.get()].isRequired.count("a") == 1 && i6[req.get()].isRequired.count("b") == 1);
  CHECK(i6[req.get()].isRequired.count("c") == 0);
  // the set drives ApplyDefaults: a required property gets no default
  auto withDefault = parse(R"({"required":["a"],"properties":{"a":{"default":1},"b":{"default":2}}})");
  std::unique_ptr<Resolved> rs;
  CHECK(!Resolve(withDefault, ResolveOptions{}, &rs));
  Value inst = MustParse("{}");
  CHECK(!rs->ApplyDefaults(&inst));
  CHECK(Equal(inst, MustParse(R"({"b":2})")));
});

static Error prepare(Resolved* rs, const std::string& base) {
  if (Error e = rs->Schema()->check(&rs->resolvedInfos)) return e;
  return resolveURIs(rs, base);
}

// resolveURIs: $id resolved against the parent base (fragment-free, must be
// absolute); otherwise the parent's base is inherited; the loading URI names
// the root; anchors live in their base and the first binding wins.
static Register uris([] {
  // the doc example, loaded from http://a.com/root.json
  auto doc = parse(R"({"allOf":[{"$id":"sub1.json"},{"$id":"http://b.com"},{"not":{}}]})");
  Resolved rd(doc);
  CHECK(!prepare(&rd, "http://a.com/root.json"));
  const Schema* a0 = doc->AllOf[0].get();
  const Schema* a1 = doc->AllOf[1].get();
  const Schema* a2 = doc->AllOf[2].get();
  CHECK(rd.resolvedInfos[doc.get()].base == doc.get());
  CHECK(rd.resolvedInfos[a0].base == a0 && rd.resolvedInfos[a0].uri == "http://a.com/sub1.json");
  CHECK(rd.resolvedInfos[a1].base == a1 && rd.resolvedInfos[a1].uri == "http://b.com");
  CHECK(rd.resolvedInfos[a2].base == doc.get());
  CHECK(rd.resolvedInfos[a2->Not.get()].base == doc.get());
  CHECK(rd.resolvedURIs.size() == 3);
  CHECK(rd.resolvedURIs["http://a.com/root.json"] == doc.get());

  // TestResolveURIs, base ""
  auto t = parse(R"({"$id":"http://b.com","allOf":[{"$id":"/foo.json"},
      {"$id":"/bar.json","$anchor":"a","$dynamicAnchor":"da",
       "items":{"$anchor":"b","items":{"$id":"?items","$anchor":"c"}}}]})");
  Resolved rt(t);
  CHECK(!prepare(&rt, ""));
  const Schema* bar = t->AllOf[1].get();
  const Schema* items = bar->Items->Items.get();
  CHECK(rt.resolvedURIs[""] == t.get());
  CHECK(rt.resolvedURIs["http://b.com"] == t.get());
  CHECK(rt.resolvedURIs["http://b.com/foo.json"] == t->AllOf[0].get());
  CHECK(rt.resolvedURIs["http://b.com/bar.json"] == bar);
  CHECK(rt.resolvedURIs["http://b.com/bar.json?items"] == items);
  auto& ba = rt.resolvedInfos[bar].anchors;
  CHECK(ba.size() == 3);
  CHECK(ba["a"].schema == bar && !ba["a"].dynamic);
  CHECK(ba["da"].schema == bar && ba["da"].dynamic);
  CHECK(ba["b"].schema == bar->Items.get() && !ba["b"].dynamic);
  CHECK(rt.resolvedInfos[items].anchors.size() == 1 && rt.resolvedInfos[items].anchors["c"].schema == items);

  auto frag = parse(R"({"items":{"$id":"x#f"}})");
  Resolved rf(frag);
  CHECK(contains(prepare(&rf, "http://a.com"), "must not have a fragment"));
  auto rel = parse(R"({"$id":"x.json"})");
  Resolved rr(rel);
  CHECK(contains(prepare(&rr, ""), "does not resolve to an absolute URI"));

  // a duplicate anchor is ignored: the first binding is kept, no error
  auto dup = parse(R"({"$anchor":"x","items":{"$anchor":"x"}})");
  Resolved rdup(dup);
  CHECK(!prepare(&rdup, "http://a.com"));
  CHECK(rdup.resolvedInfos[dup.get()].anchors.size() == 1);
  CHECK(rdup.resolvedInfos[dup.get()].anchors["x"].schema == dup.get());
});

// resolveRef: the fragment-less part is looked up locally, then in the cache
// of loaded schemas, then through the loader. A non-empty fragment without a
// leading '/' is an anchor (missing: error; dynamic: returned as dynamic
// fragment); otherwise it is a JSON pointer.
static Register refs([] {
  auto s = parse(R"({"$id":"http://a.com/r.json","$defs":{"x":{"type":"string"},
      "y":{"$anchor":"foo","type":"integer"},"z":{"$dynamicAnchor":"dz"}},
      "properties":{"p":{"$ref":"#/$defs/x"},"q":{"$ref":"#foo"},"w":{"$ref":"#"},
                    "v":{"$ref":"r.json#/$defs/x"}}})");
  resolver r;
  Resolved* rs = nullptr;
  CHECK(!r.resolve(s.get(), "", &rs));
  const Schema* out = nullptr;
  std::string dyn = "unset";
  const Schema* p = s->Properties["p"].get();
  CHECK(!r.resolveRef(rs, p, "#/$defs/x", &out, &dyn));
  CHECK(out == s->Defs["x"].get() && dyn.empty());
  CHECK(!r.resolveRef(rs, p, "#foo", &out, &dyn));
  CHECK(out == s->Defs["y"].get() && dyn.empty());
  CHECK(!r.resolveRef(rs, p, "#dz", &out, &dyn));
  CHECK(out == s->Defs["z"].get() && dyn == "dz");
  CHECK(!r.resolveRef(rs, p, "#", &out, &dyn));
  CHECK(out == s.get());
  CHECK(contains(r.resolveRef(rs, p, "#nope", &out, &dyn), "no anchor"));
  CHECK(rs->info(s->Properties["v"].get())->resolvedRef == s->Defs["x"].get());

  // cache, then loader
  int calls = 0;
  resolver rl;
  rl.opts.loader = [&](const std::string& uri, SchemaPtr* o) {
    ++calls;
    *o = parse(R"({"$defs":{"t":{"type":"null"}}})");
    CHECK(uri == "http://other.com/s.json");
    return Error();
  };
  auto local = parse(R"({"$id":"http://a.com/l.json","items":{"$ref":"http://other.com/s.json#/$defs/t"},
                         "contains":{"$ref":"http://other.com/s.json"}})");
  Resolved* rls = nullptr;
  CHECK(!rl.resolve(local.get(), "", &rls));
  CHECK(calls == 1);
  CHECK(rls->info(local->Items.get())->resolvedRef != nullptr);
  CHECK(rls->info(local->Items.get())->resolvedRef->Type == "null");
  CHECK(rls->info(local->Contains.get())->resolvedRef == rl.loaded["http://other.com/s.json"]->Schema());
});

// A $dynamicRef ends up with exactly one of: a lexical target, or a dynamic
// anchor name.
static Register dynamic([] {
  auto s = parse(R"({"$id":"http://a.com/d.json","$dynamicAnchor":"node",
      "$defs":{"lex":{"$anchor":"plain"}},
      "items":{"$dynamicRef":"#node"},"contains":{"$dynamicRef":"#plain"},
      "not":{"$dynamicRef":"#/$defs/lex"}})");
  std::unique_ptr<Resolved> rs;
  CHECK(!Resolve(s, ResolveOptions{}, &rs));
  const resolvedInfo* dynInfo = rs->info(s->Items.get());
  CHECK(dynInfo->dynamicRefAnchor == "node" && dynInfo->resolvedDynamicRef == nullptr);
  for (const Schema* lexical : {s->Contains.get(), s->Not.get()}) {
    const resolvedInfo* li = rs->info(lexical);
    CHECK(li->dynamicRefAnchor.empty() && li->resolvedDynamicRef == s->Defs["lex"].get());
  }
  for (const Schema* x : rs->Schema()->all()) {
    if (x->DynamicRef.empty()) continue;
    const resolvedInfo* i = rs->info(x);
    CHECK((i->resolvedDynamicRef == nullptr) != i->dynamicRefAnchor.empty());
  }
});

// The loaded cache is filled before references are resolved, so the loader is
// called at most once per URI and reference cycles terminate (TestRefCycle).
static Register cycle([] {
  std::map<std::string, std::string> refs = {
      {"http://x.com/a.json", "b.json"}, {"http://x.com/b.json", "a.json"}};
  std::map<std::string, int> calls;
  ResolveOptions opts;
  opts.BaseURI = "http://x.com/root.json";
  opts.loader = [&](const std::string& uri, SchemaPtr* o) {
    ++calls[uri];
    auto it = refs.find(uri);
    if (it == refs.end()) return Error("unknown " + uri);
    *o = std::make_shared<Schema>();
    (*o)->Ref = it->second;
    return Error();
  };
  auto root = std::make_shared<Schema>();
  root->Ref = "a.json";
  std::unique_ptr<Resolved> rs;
  CHECK(!Resolve(root, opts, &rs));
  CHECK(calls.size() == 2);
  CHECK(calls["http://x.com/a.json"] == 1 && calls["http://x.com/b.json"] == 1);
  const Schema* a = root->ResolvedRef();
  CHECK(a != nullptr && a->Ref == "b.json");
  const Schema* b = a->ResolvedRef();
  CHECK(b != nullptr && b->Ref == "a.json");
  CHECK(b->ResolvedRef() == a);
  CHECK(rs->info(a) != nullptr && rs->info(b) != nullptr);
  CHECK(rs->loaded_.size() == 2);
});

// Resolve refuses an already-resolved schema; a base URI must not carry a
// fragment; without a loader every remote reference fails with "cannot
// resolve remote schemas"; defaults are validated only when ValidateDefaults
// is set.
static Register top([] {
  auto s = parse(R"({"type":"object"})");
  std::unique_ptr<Resolved> rs;
  CHECK(!Resolve(s, ResolveOptions{}, &rs));
  CHECK(rs->Schema() == s.get());
  std::unique_ptr<Resolved> again;
  CHECK(contains(Resolve(s, ResolveOptions{}, &again), "already resolved"));
  CHECK(contains(s->Resolve(nullptr, &again), "already resolved"));

  ResolveOptions fragBase;
  fragBase.BaseURI = "http://a.com/s.json#f";
  std::unique_ptr<Resolved> r2;
  CHECK(contains(parse("{}")->Resolve(&fragBase, &r2), "must not have a fragment"));

  std::unique_ptr<Resolved> r3;
  CHECK(contains(Resolve(parse(R"({"$ref":"http://remote.com/x.json"})"), ResolveOptions{}, &r3),
                 "cannot resolve remote schemas: no loader passed to Schema.Resolve"));

  const char* bad = R"({"properties":{"m":{"type":"integer","default":"x"}}})";
  std::unique_ptr<Resolved> r4;
  CHECK(!Resolve(parse(bad), ResolveOptions{}, &r4));
  ResolveOptions vd;
  vd.ValidateDefaults = true;
  std::unique_ptr<Resolved> r5;
  CHECK(Resolve(parse(bad), vd, &r5));
  std::unique_ptr<Resolved> r6;
  CHECK(!Resolve(parse(R"({"properties":{"m":{"type":"integer","default":3}}})"), vd, &r6));

  // Schema::Resolve does not own the schema; the result validates.
  Schema owned;
  owned.Type = "string";
  std::unique_ptr<Resolved> r7;
  CHECK(!owned.Resolve(nullptr, &r7));
  CHECK(r7->Schema() == &owned);
  CHECK(!r7->Validate(Value(std::string("x"))));
  CHECK(r7->Validate(Value(1.0)));
});

int main() {
  for (auto& f : registry()) f();
  return finish("jsonschema_resolve_test");
}
