// Unit ubd33b6f60c: one group per "Source semantics" sentence of its module.
#include "sentence.h"

using namespace sentence;

// Sentence 1: `Resolve` fails on a schema that has already been resolved (its root
// path is set); without a `Loader`, every remote reference fails; the base URI must
// have no fragment.
static Register s01("Resolve guards: already resolved, no loader, base URI fragment.", [] {
  // resolveGuard_fresh / resolveGuard_resolved / resolve_twice
  auto s = parse(R"({"properties":{"a":{"type":"string"}}})");
  CHECK(s->path_.empty());
  std::unique_ptr<Resolved> r1, r2, r3;
  CHECK(!s->Resolve(nullptr, &r1));
  CHECK(s->path_ == "root");
  CHECK(has(s->Resolve(nullptr, &r2), "already resolved"));
  CHECK(has(resolve(s, &r3), "already resolved"));
  // default_loader_fails: no loader, any remote reference fails.
  for (const char* ref : {"http://h/a.json", "http://h/b.json#foo", "c.json#/$defs/x"}) {
    std::unique_ptr<Resolved> r;
    CHECK(has(resolve(parse(std::string(R"({"$ref":")") + ref + R"("})"), &r, "http://h/root.json"), "no loader"));
  }
  // given_loader: the given loader is called with the absolute URI.
  std::vector<std::string> asked;
  Loader l = [&asked](const std::string& uri, SchemaPtr* out) -> Error {
    asked.push_back(uri);
    *out = parse(R"({"type":"integer"})");
    return Error();
  };
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(parse(R"({"$ref":"c.json"})"), &r, "http://h/root.json", l));
  CHECK(asked == std::vector<std::string>{"http://h/c.json"});
  CHECK(!r->Validate(MustParse("1")) && static_cast<bool>(r->Validate(MustParse(R"("x")"))));
  // baseGuard_fragment
  CHECK(has(resolve(parse("{}"), &r, "http://h/root.json#frag"), "fragment"));
  CHECK(!resolve(parse("{}"), &r, "http://h/root.json"));
});

// Sentence 2: `checkStructure` fails as soon as a schema value is reached twice
// (the graph is not a tree); the root's displayed path is `root`.
static Register s02("checkStructure: a schema reached twice fails; the root's path is `root`.", [] {
  // checkTree_nodup: a tree passes and every schema gets its pointer path.
  auto tree = parse(R"({"properties":{"p":{"items":{}}},"allOf":[{},{"not":{}}],"$defs":{"d~/":{}}})");
  std::map<const Schema*, resolvedInfo> infos;
  CHECK(!tree->checkStructure(&infos));
  CHECK(infos.size() == 7);
  CHECK(infos[tree.get()].path == "root");                                  // displayPath_root
  CHECK(infos[tree->Properties["p"]->Items.get()].path == "/properties/p/items");
  CHECK(infos[tree->AllOf[1]->Not.get()].path == "/allOf/1/not");
  CHECK(infos[tree->Defs["d~/"].get()].path == "/$defs/d~0~1");
  for (auto& [s, ri] : infos) CHECK(!ri.path.empty());                      // displayPath_ne_empty
  // checkTree_shared: one value in two places.
  auto shared = std::make_shared<Schema>();
  auto dag = std::make_shared<Schema>();
  dag->AllOf = {shared, std::make_shared<Schema>(), shared};
  std::map<const Schema*, resolvedInfo> i2;
  CHECK(static_cast<bool>(dag->checkStructure(&i2)));
  // A cycle is a schema reached twice, too; it is detected, not followed forever.
  auto cyc = std::make_shared<Schema>();
  cyc->Items = std::make_shared<Schema>();
  cyc->Items->Not = cyc;
  std::map<const Schema*, resolvedInfo> i3;
  CHECK(static_cast<bool>(cyc->checkStructure(&i3)));
  cyc->Items->Not.reset();
  std::unique_ptr<Resolved> r;
  CHECK(static_cast<bool>(resolve(dag, &r)));
});

static std::vector<std::string> localErrors(const Schema& s, std::map<const Schema*, resolvedInfo>* infos) {
  std::vector<std::string> errs;
  s.checkLocal([&errs](const Error& e) { errs.push_back(e.message); }, infos);
  return errs;
}

// Sentence 3: `check` runs `checkLocal` on every schema and joins all errors;
// `checkLocal` stops at a `basicChecks` failure, rejects `$vocabulary` unless
// `$schema` is draft 2020-12, reports every regexp that fails to compile, and
// builds the required-property set.
static Register s03("check joins every checkLocal error; checkLocal's four duties.", [] {
  // checkLocal_basic: Type and Types together fail basicChecks; nothing else is reported.
  {
    auto s = std::make_shared<Schema>();
    s->Type = "string";
    s->Types = {"null"};
    s->Pattern = "(";
    std::map<const Schema*, resolvedInfo> infos;
    infos[s.get()];
    auto errs = localErrors(*s, &infos);
    CHECK(errs.size() == 1 && errs[0].find("pattern") == std::string::npos);
  }
  // checkLocal_vocabulary / checkLocal_vocabulary_meta
  for (const char* d : {"", R"("$schema":"http://json-schema.org/draft-07/schema#",)"}) {
    auto s = parse(std::string("{") + d + R"("$vocabulary":{"v":true}})");
    std::map<const Schema*, resolvedInfo> infos;
    infos[s.get()];
    auto errs = localErrors(*s, &infos);
    CHECK(errs.size() == 1 && errs[0].find("$vocabulary") != std::string::npos);
  }
  {
    auto s = parse(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","$vocabulary":{"v":true}})");
    std::map<const Schema*, resolvedInfo> infos;
    infos[s.get()];
    CHECK(localErrors(*s, &infos).empty());
  }
  // checkLocal_bad_pattern / checkLocal_patternProps_count: every bad regexp is reported.
  {
    auto s = parse(R"({"pattern":"(a","patternProperties":{"[b":{},"ok":{},"(c":{}}})");
    std::map<const Schema*, resolvedInfo> infos;
    infos[s.get()];
    CHECK(localErrors(*s, &infos).size() == 3);
  }
  // checkLocal_ok + isRequired_iff
  {
    auto s = parse(R"({"pattern":"^a","patternProperties":{"^p":{}},"required":["x","y"]})");
    std::map<const Schema*, resolvedInfo> infos;
    infos[s.get()];
    CHECK(localErrors(*s, &infos).empty());
    const auto& req = infos[s.get()].isRequired;
    CHECK(req == (std::set<std::string>{"x", "y"}));
    CHECK(infos[s.get()].hasPattern && infos[s.get()].patternProperties.size() == 1);
  }
  // checkAll_ok_iff: check visits every schema and joins all their errors.
  {
    auto s = parse(R"({"items":{"pattern":"(1"},"not":{"not":{"pattern":"(2"}},"allOf":[{"pattern":"ok"}]})");
    std::map<const Schema*, resolvedInfo> infos;
    Error e = s->check(&infos);
    CHECK(has(e, "(1") && has(e, "(2"));
    auto good = parse(R"({"items":{"pattern":"1"},"not":{"not":{"required":["a"]}}})");
    std::map<const Schema*, resolvedInfo> i2;
    CHECK(!good->check(&i2));
    CHECK(i2[good->Not->Not.get()].isRequired.count("a") == 1);
  }
});

// Sentence 4: `resolveURIs`: a schema without `$id` inherits its parent's base; an
// `$id` must have no fragment and must resolve against the parent base to an
// absolute URI, which then becomes the base and is registered; the root is
// registered under the base URI.
static Register s04("resolveURIs: inherit, reject fragment/relative $id, register bases and the root.", [] {
  auto s = parse(R"({"$id":"http://h/dir/root.json",
    "properties":{"plain":{"items":{}},"c":{"$id":"child.json","not":{}}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://load/orig.json"));
  const Schema* plain = s->Properties["plain"].get();
  const Schema* child = s->Properties["c"].get();
  // baseStep_inherit / regTree_no_id
  CHECK(r->info(plain)->base == s.get());
  CHECK(r->info(plain->Items.get())->base == s.get());
  CHECK(r->info(plain)->uri.empty());
  // baseStep_id: child.json against the parent base becomes the child's base.
  CHECK(r->info(child)->uri == "http://h/dir/child.json");
  CHECK(r->info(child->Not.get())->base == child);
  CHECK(r->resolvedURIs.at("http://h/dir/child.json") == child);
  // resolveURIs_root / resolveURIs_root_id
  CHECK(r->resolvedURIs.at("http://load/orig.json") == s.get());
  CHECK(r->resolvedURIs.at("http://h/dir/root.json") == s.get());
  size_t bases = 0;
  for (auto& [u, x] : r->resolvedURIs) {
    (void)x;
    CHECK(u.find("://") != std::string::npos);  // baseStep_abs: every base is absolute
    ++bases;
  }
  CHECK(bases == 3);
  // A root without $id is registered only under the base URI.
  std::unique_ptr<Resolved> r2;
  auto noid = parse(R"({"items":{}})");
  CHECK(!resolve(noid, &r2, "http://h/x.json"));
  CHECK(r2->resolvedURIs.size() == 1 && r2->resolvedURIs.at("http://h/x.json") == noid.get());
  // baseStep_fragment / regTree_child_error: a fragment in a nested $id fails all.
  std::unique_ptr<Resolved> r3;
  CHECK(has(resolve(parse(R"({"$id":"http://h/a.json","items":{"$id":"b.json#x"}})"), &r3), "fragment"));
  // baseStep_relative: an $id that stays relative fails.
  CHECK(static_cast<bool>(resolve(parse(R"({"items":{"$id":"b.json"}})"), &r3)));
  CHECK(!resolve(parse(R"({"items":{"$id":"b.json"}})"), &r3, "http://h/a.json"));
});

// Sentence 5: anchors live in the base schema's map; `setAnchor`'s duplicate error
// is discarded by its caller, so the first anchor of a name wins.
static Register s05("Anchors live in the base's map; the first anchor of a name wins.", [] {
  auto s = parse(R"({"$id":"http://h/r.json",
    "$defs":{"a":{"$anchor":"x","type":"integer"},"b":{"$anchor":"x","type":"string"},
             "d":{"$dynamicAnchor":"dyn"},"e":{"$anchor":"both","$dynamicAnchor":"both"},
             "sub":{"$id":"sub.json","$defs":{"in":{"$anchor":"x"}}}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));  // the duplicate "x" is not an error
  const auto& m = r->info(s.get())->anchors;
  // setAnchor_find / setAnchor_duplicate: exactly one "x", pointing at one of a, b.
  CHECK(m.count("x") == 1);
  const Schema* first = m.at("x").schema;
  CHECK(first == s->Defs["a"].get() || first == s->Defs["b"].get());
  CHECK(!m.at("x").dynamic);
  // ...and $ref "#x" uses that same first anchor.
  auto ref = parse(R"({"$id":"http://h/r.json","$ref":"#x",
    "$defs":{"a":{"$anchor":"x","type":"integer"},"b":{"$anchor":"x","type":"string"}}})");
  std::unique_ptr<Resolved> r2;
  CHECK(!resolve(ref, &r2));
  CHECK(ref->ResolvedRef() == r2->info(ref.get())->anchors.at("x").schema);
  // A dynamic anchor is recorded with its flag.
  CHECK(m.at("dyn").schema == s->Defs["d"].get() && m.at("dyn").dynamic);
  // anchor_before_dynamic: on one schema `$anchor` is set first and stays static.
  CHECK(m.at("both").schema == s->Defs["e"].get() && !m.at("both").dynamic);
  // A nested resource keeps its own map.
  const Schema* sub = s->Defs["sub"].get();
  CHECK(r->info(sub)->anchors.at("x").schema == sub->Defs.at("in").get());
  // setAnchor_empty: subschemas that are not bases hold no anchors.
  CHECK(r->info(s->Defs["a"].get())->anchors.empty());
});

// Sentence 6: a ref fragment that is empty or starts with `/` is a JSON Pointer,
// otherwise an anchor name; an unknown anchor is an error; only a dynamic anchor
// yields a dynamic fragment.
static Register s06("Ref fragments: pointer or anchor; unknown anchors fail; dynamic only via $dynamicAnchor.", [] {
  auto s = parse(R"({"$id":"http://h/r.json",
    "$defs":{"t":{"$anchor":"t","type":"integer"},"d":{"$dynamicAnchor":"d","type":"string"}},
    "properties":{"whole":{"$ref":"#"},"empty":{"$ref":"http://h/r.json"},
                  "ptr":{"$ref":"#/$defs/t"},"anc":{"$ref":"#t"},
                  "dynStatic":{"$dynamicRef":"#t"},"dynDyn":{"$dynamicRef":"#d"},
                  "dynPtr":{"$dynamicRef":"#/$defs/d"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  auto P = [&](const char* k) { return s->Properties[k].get(); };
  CHECK(P("whole")->ResolvedRef() == s.get());                     // classify_empty
  CHECK(P("empty")->ResolvedRef() == s.get());
  CHECK(P("ptr")->ResolvedRef() == s->Defs["t"].get());            // classify_slash
  CHECK(P("anc")->ResolvedRef() == s->Defs["t"].get());            // classify_anchor + lookupAnchor_static
  // lookupAnchor_static: a $dynamicRef to a static anchor has a lexical target.
  CHECK(r->info(P("dynStatic"))->resolvedDynamicRef == s->Defs["t"].get());
  CHECK(r->info(P("dynStatic"))->dynamicRefAnchor.empty());
  // lookupAnchor_dynamic: only a dynamic anchor yields the dynamic fragment.
  CHECK(r->info(P("dynDyn"))->dynamicRefAnchor == "d");
  // A pointer fragment is never dynamic.
  CHECK(r->info(P("dynPtr"))->resolvedDynamicRef == s->Defs["d"].get());
  CHECK(r->info(P("dynPtr"))->dynamicRefAnchor.empty());
  // lookupAnchor_missing
  std::unique_ptr<Resolved> r2;
  CHECK(has(resolve(parse(R"({"$ref":"#zz","$defs":{"a":{"$anchor":"a"}}})"), &r2), "zz"));
  CHECK(static_cast<bool>(resolve(parse(R"({"$dynamicRef":"#zz"})"), &r2)));
  // "#a" is an anchor name even if a $defs key "a" exists; "#/a" is a pointer that fails.
  CHECK(static_cast<bool>(resolve(parse(R"({"$ref":"#a","$defs":{"a":{}}})"), &r2)));
  CHECK(static_cast<bool>(resolve(parse(R"({"$ref":"#/a","$defs":{"a":{}}})"), &r2)));
});

// Sentence 7: `resolveRefs`: `$ref` is always lexical; a `$dynamicRef` gets exactly
// one of a lexical target (no dynamic fragment) or a dynamic anchor name.
static Register s07("resolveRefs: $ref lexical; $dynamicRef exactly one of target or anchor name.", [] {
  auto s = parse(R"({"$id":"http://h/r.json",
    "$defs":{"t":{"$anchor":"t"},"d":{"$dynamicAnchor":"d"}},
    "properties":{"refDyn":{"$ref":"#d"},"refT":{"$ref":"#t"},
                  "dynT":{"$dynamicRef":"#t"},"dynD":{"$dynamicRef":"#d"},
                  "dynP":{"$dynamicRef":"#/$defs/t"},"none":{}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  auto I = [&](const char* k) { return r->info(s->Properties[k].get()); };
  // $ref is lexical even when it names a dynamic anchor.
  CHECK(I("refDyn")->resolvedRef == s->Defs["d"].get() && I("refDyn")->dynamicRefAnchor.empty());
  CHECK(I("refT")->resolvedRef == s->Defs["t"].get());
  // dynResult_exclusive: for every $dynamicRef exactly one is set.
  for (const char* k : {"dynT", "dynD", "dynP"}) {
    bool lexical = I(k)->resolvedDynamicRef != nullptr;
    bool dynamic = !I(k)->dynamicRefAnchor.empty();
    CHECK(lexical != dynamic);
  }
  CHECK(I("dynD")->dynamicRefAnchor == "d" && I("dynD")->resolvedDynamicRef == nullptr);  // dynResult_dynamic
  CHECK(I("dynT")->resolvedDynamicRef == s->Defs["t"].get());                              // dynResult_lexical
  CHECK(I("none")->resolvedRef == nullptr && I("none")->resolvedDynamicRef == nullptr &&
        I("none")->dynamicRefAnchor.empty());
  // refResult_dynamic_anchor: validation uses the dynamic scope for "d".
  const char* tree = R"({"$id":"http://h/tree.json","$dynamicAnchor":"node",
    "properties":{"kids":{"items":{"$dynamicRef":"#node"}}},"type":"object",
    "$defs":{"strict":{"$id":"strict.json","$dynamicAnchor":"node","$ref":"tree.json",
                       "unevaluatedProperties":false}}})";
  CHECK(valid(tree, R"({"kids":[{"x":1}]})"));
});

// Sentence 8: the loader cache is consulted before the loader, so each URI is
// loaded at most once, and a schema is cached under both its load URI and its
// canonical URI before its references are resolved (so reference cycles terminate).
static Register s08("Load cache: consulted first, keyed by load and canonical URI, before refs.", [] {
  std::map<std::string, std::string> docs{
      {"http://load/a.json", R"({"$id":"http://canon/a.json","properties":{"b":{"$ref":"http://load/b.json"}}})"},
      {"http://load/b.json", R"({"properties":{"a":{"$ref":"http://canon/a.json"},"self":{"$ref":"http://load/b.json"}}})"},
      {"http://load/int.json", R"({"type":"integer"})"}};
  std::map<std::string, int> calls;
  Loader l = [&](const std::string& uri, SchemaPtr* out) -> Error {
    ++calls[uri];
    auto it = docs.find(uri);
    if (it == docs.end()) return Error("no document " + uri);
    *out = parse(it->second);
    return Error();
  };
  auto s = parse(R"({"properties":{"x":{"$ref":"http://load/a.json"},"y":{"$ref":"http://load/a.json"},
    "z":{"$ref":"http://canon/a.json"},"i":{"$ref":"http://load/int.json"},"j":{"$ref":"http://load/int.json"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://root/r.json", l));  // cycle_no_reload: a -> b -> a terminates
  // fetch_cached / fetch_load: each URI loaded once.
  CHECK(calls["http://load/a.json"] == 1);
  CHECK(calls["http://load/b.json"] == 1);
  CHECK(calls["http://load/int.json"] == 1);
  // register_canon: the canonical URI is served from the cache.
  CHECK(calls.count("http://canon/a.json") == 0);
  CHECK(s->Properties["x"]->ResolvedRef() == s->Properties["y"]->ResolvedRef());
  CHECK(s->Properties["x"]->ResolvedRef() == s->Properties["z"]->ResolvedRef());
  CHECK(s->Properties["i"]->ResolvedRef() == s->Properties["j"]->ResolvedRef());
  CHECK(!r->Validate(MustParse(R"({"i":3,"x":{"b":{"a":{"b":{}}}}})")));
  CHECK(static_cast<bool>(r->Validate(MustParse(R"({"j":"no"})"))));
  // fetch_error: a failing load is reported, and not retried within one Resolve.
  calls.clear();
  auto bad = parse(R"({"properties":{"p":{"$ref":"http://load/none.json"},"q":{"$ref":"http://load/none.json"}}})");
  std::unique_ptr<Resolved> r2;
  CHECK(has(resolve(bad, &r2, "", l), "none.json"));
  CHECK(calls["http://load/none.json"] == 1);
});

int main() { return run("jsonschema_schema_reference_sentences_test"); }
