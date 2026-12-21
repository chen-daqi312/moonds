// Tests for unit u3ce9aa2bb5, module SchemaReferenceResolution
// (internal/jsonschema/resolve.go): the Resolve guard, the loader, the tree
// and local checks, base URIs, resolveURIs, anchors, $ref/$dynamicRef
// fragments and the load cache. One Register group per sentence.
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
#include "moonds/jsonschema/validate.h"

using namespace moonds::jsonschema;

static std::vector<std::pair<std::string, std::function<void()>>>& registry() {
  static std::vector<std::pair<std::string, std::function<void()>>> r;
  return r;
}
struct Register {
  Register(std::string name, std::function<void()> f) { registry().emplace_back(std::move(name), std::move(f)); }
};

static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) { std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str()); std::exit(1); }
  return s;
}
static Error resolve(const SchemaPtr& s, std::unique_ptr<Resolved>* r, const std::string& base = "",
                     Loader l = nullptr) {
  ResolveOptions o;
  o.BaseURI = base;
  o.loader = std::move(l);
  return Resolve(s, o, r);
}
static bool has(const Error& e, const std::string& sub) {
  return e && e.message.find(sub) != std::string::npos;
}
// A loader over fixed documents that counts its calls per URI.
struct CountingLoader {
  std::map<std::string, std::string> docs;
  std::shared_ptr<std::map<std::string, int>> calls = std::make_shared<std::map<std::string, int>>();
  Loader fn() const {
    auto d = docs;
    auto c = calls;
    return [d, c](const std::string& uri, SchemaPtr* out) -> Error {
      ++(*c)[uri];
      auto it = d.find(uri);
      if (it == d.end()) return Error("no such document " + uri);
      *out = parse(it->second);
      return Error();
    };
  }
};

// § The Resolve guard
static Register r01("Resolving an already-resolved schema fails.", [] {
  auto s = parse(R"({"type":"string"})");
  std::unique_ptr<Resolved> a, b;
  CHECK(!resolve(s, &a));
  CHECK(has(resolve(s, &b), "already resolved"));
});
static Register r02("A fresh schema passes the guard.", [] {
  auto s = parse(R"({"type":"string"})");
  CHECK(s->path_.empty());
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
});
static Register r03("`checkStructure` assigns the root the displayed path `root`, so a second `Resolve` fails.", [] {
  auto s = parse(R"({"items":{}})");
  std::unique_ptr<Resolved> r, r2;
  CHECK(!s->Resolve(nullptr, &r));
  CHECK(s->path_ == "root");
  CHECK(static_cast<bool>(s->Resolve(nullptr, &r2)));
});

// § The loader
static Register r04("Without a loader, every remote reference fails to load.", [] {
  for (const char* ref : {"http://x/a.json", "http://x/b.json#/$defs/c", "other.json"}) {
    auto s = parse(std::string(R"({"$ref":")") + ref + R"("})");
    std::unique_ptr<Resolved> r;
    CHECK(has(resolve(s, &r, "http://x/root.json"), "no loader"));
  }
});
static Register r05("A given loader is used as is.", [] {
  CountingLoader l;
  l.docs["http://x/int.json"] = R"({"type":"integer"})";
  auto s = parse(R"({"$ref":"http://x/int.json"})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "", l.fn()));
  CHECK((*l.calls)["http://x/int.json"] == 1);
  CHECK(!r->Validate(Value(3)) && static_cast<bool>(r->Validate(Value("x"))));
});
static Register r06("A base URI with a fragment is rejected.", [] {
  auto s = parse("{}");
  std::unique_ptr<Resolved> r;
  CHECK(has(resolve(s, &r, "http://x/a.json#frag"), "fragment"));
});

// § checkStructure
static Register r07("The check succeeds iff no schema repeats and none was seen before.", [] {
  auto shared = std::make_shared<Schema>();
  auto ok = std::make_shared<Schema>();
  ok->Properties["a"] = std::make_shared<Schema>();
  ok->Properties["b"] = std::make_shared<Schema>();
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(ok, &r));
  auto bad = std::make_shared<Schema>();
  bad->Properties["a"] = shared;
  bad->Items = shared;
  CHECK(static_cast<bool>(resolve(bad, &r)));
});
static Register r08("The subschemas pass the tree check exactly when no schema value appears twice.", [] {
  for (int twice = 0; twice < 2; ++twice) {
    auto s = std::make_shared<Schema>();
    auto c = std::make_shared<Schema>();
    s->AllOf = {c, twice ? c : std::make_shared<Schema>()};
    std::unique_ptr<Resolved> r;
    CHECK(static_cast<bool>(resolve(s, &r)) == static_cast<bool>(twice));
  }
});
static Register r09("A schema shared between two places (e.g. a cycle) fails the tree check.", [] {
  auto s = std::make_shared<Schema>();
  s->Not = s;  // a cycle back to the root
  std::unique_ptr<Resolved> r;
  CHECK(static_cast<bool>(resolve(s, &r)));
  s->Not.reset();  // break the cycle so the schema can be freed
});
static Register r10("The root's displayed path is `root`.", [] {
  auto s = parse(R"({"properties":{"p":{}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(r->info(s.get())->path == "root");
  CHECK(r->info(s->Properties["p"].get())->path == "/properties/p");
});
static Register r11("Every displayed path is non-empty, so every checked schema counts as resolved.", [] {
  auto s = parse(R"({"properties":{"p":{"items":{}}},"allOf":[{},{"not":{}}],"$defs":{"d":{}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  for (const Schema* x : s->all()) {
    CHECK(r->info(x) && !r->info(x)->path.empty());
    CHECK(!x->path_.empty());
  }
});

// § checkLocal
static Register r12("A `basicChecks` failure is reported on its own: no further checks run.", [] {
  auto s = std::make_shared<Schema>();
  s->Type = "string";
  s->Types = {"null"};
  s->Pattern = "(";  // would also fail, but is not reported
  std::unique_ptr<Resolved> r;
  Error e = resolve(s, &r);
  CHECK(has(e, "Type"));
  CHECK(!has(e, "pattern"));
});
static Register r13("`$vocabulary` is rejected unless `$schema` is draft 2020-12.", [] {
  auto s = parse(R"({"$schema":"http://json-schema.org/draft-07/schema#","$vocabulary":{"x":true}})");
  std::unique_ptr<Resolved> r;
  CHECK(has(resolve(s, &r), "$vocabulary"));
  auto n = parse(R"({"$vocabulary":{"x":true}})");
  CHECK(has(resolve(n, &r), "$vocabulary"));
});
static Register r14("The 2020-12 meta-schema may carry `$vocabulary`.", [] {
  auto s = parse(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","$vocabulary":{"x":true}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
});
static Register r15("A `pattern` that does not compile is reported.", [] {
  auto s = parse(R"({"pattern":"(ab"})");
  std::unique_ptr<Resolved> r;
  CHECK(has(resolve(s, &r), "pattern"));
});
static Register r16("Every bad `patternProperties` key is reported (errors are collected, not fail-fast).", [] {
  auto s = parse(R"({"patternProperties":{"(x":{},"[y":{},"ok":{}},"pattern":"(z"})");
  std::unique_ptr<Resolved> r;
  Error e = resolve(s, &r);
  CHECK(has(e, "(x") && has(e, "[y") && has(e, "(z"));
});
static Register r17("A schema whose regexps all compile and that has no `$vocabulary` passes.", [] {
  auto s = parse(R"({"pattern":"^a+$","patternProperties":{"^b":{},"c$":{}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
});
static Register r18("A property is required exactly when it is listed in `required`.", [] {
  auto s = parse(R"({"properties":{"a":{},"b":{}},"required":["a","z"]})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  const auto& req = r->info(s.get())->isRequired;
  CHECK(req.count("a") && req.count("z") && !req.count("b"));
});
static Register r19("`check` succeeds iff every schema in the tree passes its local check.", [] {
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(parse(R"({"items":{"pattern":"a"},"not":{"pattern":"b"}})"), &r));
  CHECK(has(resolve(parse(R"({"items":{"pattern":"a"},"not":{"not":{"pattern":"(b"}}})"), &r), "(b"));
});

// § Base URIs
static Register r20("A schema without `$id` inherits its parent's base URI.", [] {
  auto s = parse(R"({"$id":"http://x/a/root.json","properties":{"p":{"items":{}}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  const Schema* leaf = s->Properties["p"]->Items.get();
  CHECK(r->info(leaf)->base == s.get());
  CHECK(leaf->base_uri_ == "http://x/a/root.json");
});
static Register r21("An `$id` with a fragment is rejected.", [] {
  std::unique_ptr<Resolved> r;
  CHECK(has(resolve(parse(R"({"properties":{"p":{"$id":"http://x/b.json#f"}}})"), &r, "http://x/a.json"),
            "fragment"));
});
static Register r22("An `$id` that does not resolve to an absolute URI is rejected.", [] {
  std::unique_ptr<Resolved> r;
  CHECK(has(resolve(parse(R"({"properties":{"p":{"$id":"rel.json"}}})"), &r), "absolute"));
});
static Register r23("A valid `$id` becomes the new base: the `$id` resolved against the parent base.", [] {
  auto s = parse(R"({"properties":{"p":{"$id":"sub/b.json","items":{"$id":"c.json"}}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://x/dir/a.json"));
  const Schema* p = s->Properties["p"].get();
  CHECK(r->info(p)->uri == "http://x/dir/sub/b.json");
  CHECK(r->info(p->Items.get())->uri == "http://x/dir/sub/c.json");
});
static Register r24("Every base established by an `$id` is absolute.", [] {
  auto s = parse(R"({"$id":"http://h/r.json","$defs":{"a":{"$id":"a.json"},"b":{"$id":"../b.json"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  for (const Schema* x : s->all()) {
    if (x->ID.empty()) continue;
    const std::string& u = r->info(x)->uri;
    CHECK(u.rfind("http://", 0) == 0);
  }
});

// § resolveURIs
static Register r25("The original base URI always refers to the root, even if the root has an `$id`.", [] {
  auto s = parse(R"({"$id":"http://canon/r.json"})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://load/r.json"));
  CHECK(r->resolvedURIs.at("http://load/r.json") == s.get());
});
static Register r26("A root with a valid `$id` is also registered under its canonical URI.", [] {
  auto s = parse(R"({"$id":"http://canon/r.json"})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://load/r.json"));
  CHECK(r->resolvedURIs.at("http://canon/r.json") == s.get());
  CHECK(r->resolvedURIs.size() == 2);
});
static Register r27("A child without `$id` registers nothing of its own.", [] {
  auto s = parse(R"({"properties":{"a":{},"b":{"items":{}}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://x/r.json"));
  CHECK(r->resolvedURIs.size() == 1);
  for (const Schema* x : s->all())
    if (x != s.get()) CHECK(r->info(x)->uri.empty());
});
static Register r28("A bad `$id` anywhere below fails the whole resolution.", [] {
  std::unique_ptr<Resolved> r;
  CHECK(static_cast<bool>(resolve(parse(R"({"allOf":[{},{"items":{"not":{"$id":"x.json#f"}}}]})"), &r,
                                  "http://x/r.json")));
});

// § Anchors
static Register r29("An empty anchor name records nothing.", [] {
  auto s = parse(R"({"items":{}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(r->info(s.get())->anchors.empty());
  CHECK(!r->info(s.get())->anchors.count(""));
});
static Register r30("A new anchor refers to its schema, with its dynamic flag.", [] {
  auto s = parse(R"({"$defs":{"a":{"$anchor":"st"},"b":{"$dynamicAnchor":"dy"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  const auto& an = r->info(s.get())->anchors;
  CHECK(an.at("st").schema == s->Defs["a"].get() && !an.at("st").dynamic);
  CHECK(an.at("dy").schema == s->Defs["b"].get() && an.at("dy").dynamic);
});
static Register r31("A duplicate anchor does not replace the first one (the duplicate error is ignored).", [] {
  auto s = parse(R"({"$defs":{"a":{"$anchor":"x"},"b":{"$anchor":"x"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(r->info(s.get())->anchors.at("x").schema == s->Defs["a"].get());
});
static Register r32("On one schema `$anchor` is set before `$dynamicAnchor`, so a clash keeps the static one.", [] {
  auto s = parse(R"({"$defs":{"a":{"$anchor":"x","$dynamicAnchor":"x"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(!r->info(s.get())->anchors.at("x").dynamic);
});

// § Fragments of a reference
static Register r33("An empty fragment is the empty JSON Pointer (the whole referenced schema).", [] {
  auto s = parse(R"({"properties":{"p":{"$ref":"#"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://x/r.json"));
  CHECK(s->Properties["p"]->ResolvedRef() == s.get());
});
static Register r34("A fragment starting with `/` is a JSON Pointer.", [] {
  auto s = parse(R"({"$defs":{"d":{"type":"integer"}},"properties":{"p":{"$ref":"#/$defs/d"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(s->Properties["p"]->ResolvedRef() == s->Defs["d"].get());
});
static Register r35("Any other fragment names an anchor.", [] {
  auto s = parse(R"({"$defs":{"d":{"$anchor":"here"}},"properties":{"p":{"$ref":"#here"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(s->Properties["p"]->ResolvedRef() == s->Defs["d"].get());
});
static Register r36("An anchor that is not defined is an error.", [] {
  std::unique_ptr<Resolved> r;
  CHECK(static_cast<bool>(resolve(parse(R"({"properties":{"p":{"$ref":"#nowhere"}}})"), &r)));
  CHECK(static_cast<bool>(resolve(parse(R"({"properties":{"p":{"$dynamicRef":"#nowhere"}}})"), &r)));
});
static Register r37("A static anchor resolves with no dynamic fragment.", [] {
  auto s = parse(R"({"$defs":{"d":{"$anchor":"a"}},"properties":{"p":{"$dynamicRef":"#a"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  const resolvedInfo* i = r->info(s->Properties["p"].get());
  CHECK(i->dynamicRefAnchor.empty() && i->resolvedDynamicRef == s->Defs["d"].get());
});
static Register r38("A dynamic anchor resolves with the fragment as dynamic fragment.", [] {
  auto s = parse(R"({"$defs":{"d":{"$dynamicAnchor":"a"}},"properties":{"p":{"$dynamicRef":"#a"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(r->info(s->Properties["p"].get())->dynamicRefAnchor == "a");
});

// § $dynamicRef
static Register r39("`resolveRefs` for `$dynamicRef`: dynamic if the fragment names a dynamic anchor.", [] {
  for (const char* kw : {"$anchor", "$dynamicAnchor"}) {
    auto s = parse(std::string(R"({"$defs":{"d":{")") + kw + R"(":"a"}},"items":{"$dynamicRef":"#a"}})");
    std::unique_ptr<Resolved> r;
    CHECK(!resolve(s, &r));
    bool dynamic = std::string(kw) == "$dynamicAnchor";
    CHECK(!r->info(s->Items.get())->dynamicRefAnchor.empty() == dynamic);
  }
});
static Register r40("Exactly one of the two dynamic-ref fields is set (the invariant `validate` asserts).", [] {
  for (const char* kw : {"$anchor", "$dynamicAnchor"}) {
    auto s = parse(std::string(R"({"$defs":{"d":{")") + kw + R"(":"a"}},"items":{"$dynamicRef":"#a"}})");
    std::unique_ptr<Resolved> r;
    CHECK(!resolve(s, &r));
    const resolvedInfo* i = r->info(s->Items.get());
    CHECK((i->resolvedDynamicRef != nullptr) != !i->dynamicRefAnchor.empty());
  }
});
static Register r41("With a dynamic fragment, the reference is resolved at validation time.", [] {
  // The outer resource's dynamic anchor "t" overrides the inner default.
  auto s = parse(R"({"$id":"http://x/outer.json","$dynamicAnchor":"t","type":"object",
    "properties":{"v":{"$ref":"inner.json"}},
    "$defs":{"inner":{"$id":"inner.json","$defs":{"t":{"$dynamicAnchor":"t","type":"string"}},
                      "items":{"$dynamicRef":"#t"},"type":"array"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(!r->Validate(MustParse(R"({"v":[{}]})")));
  CHECK(static_cast<bool>(r->Validate(MustParse(R"({"v":["s"]})"))));
});
static Register r42("Without a dynamic fragment, a `$dynamicRef` behaves like a lexical `$ref`.", [] {
  auto s = parse(R"({"$defs":{"d":{"type":"integer"}},"properties":{"p":{"$dynamicRef":"#/$defs/d"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(r->info(s->Properties["p"].get())->resolvedDynamicRef == s->Defs["d"].get());
  CHECK(!r->Validate(MustParse(R"({"p":1})")) && static_cast<bool>(r->Validate(MustParse(R"({"p":"x"})"))));
});
static Register r43("`$ref` is always lexical: its target is the looked-up schema whatever the anchor kind.", [] {
  for (const char* kw : {"$anchor", "$dynamicAnchor"}) {
    auto s = parse(std::string(R"({"$defs":{"d":{")") + kw + R"(":"a"}},"items":{"$ref":"#a"}})");
    std::unique_ptr<Resolved> r;
    CHECK(!resolve(s, &r));
    CHECK(s->Items->ResolvedRef() == s->Defs["d"].get());
  }
});
static Register r44("A `$ref` to a dynamic anchor still resolves to that anchor's schema.", [] {
  auto s = parse(R"({"$defs":{"d":{"$dynamicAnchor":"a","type":"string"}},"items":{"$ref":"#a"},"type":"array"})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r));
  CHECK(s->Items->ResolvedRef() == s->Defs["d"].get());
  CHECK(!r->Validate(MustParse(R"(["s"])")) && static_cast<bool>(r->Validate(MustParse("[1]"))));
});

// § The load cache
static Register r45("A cached URI is never loaded again.", [] {
  CountingLoader l;
  l.docs["http://x/i.json"] = R"({"type":"integer"})";
  auto s = parse(R"({"properties":{"a":{"$ref":"http://x/i.json"},"b":{"$ref":"http://x/i.json"},
                                   "c":{"$ref":"http://x/i.json#"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "", l.fn()));
  CHECK((*l.calls)["http://x/i.json"] == 1);
});
static Register r46("An uncached URI is loaded with the loader.", [] {
  CountingLoader l;
  l.docs["http://x/a.json"] = R"({"type":"integer"})";
  l.docs["http://x/b.json"] = R"({"type":"string"})";
  auto s = parse(R"({"anyOf":[{"$ref":"http://x/a.json"},{"$ref":"http://x/b.json"}]})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "", l.fn()));
  CHECK((*l.calls)["http://x/a.json"] == 1 && (*l.calls)["http://x/b.json"] == 1);
});
static Register r47("A loader error is reported.", [] {
  CountingLoader l;
  auto s = parse(R"({"$ref":"http://x/missing.json"})");
  std::unique_ptr<Resolved> r;
  CHECK(has(resolve(s, &r, "", l.fn()), "no such document"));
});
static Register r48("After registration, the load URI hits the cache.", [] {
  CountingLoader l;
  auto s = parse(R"({"properties":{"self":{"$ref":"http://x/root.json"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://x/root.json", l.fn()));
  CHECK(l.calls->empty());
  CHECK(s->Properties["self"]->ResolvedRef() == s.get());
});
static Register r49("After registration, the canonical URI hits the cache too.", [] {
  CountingLoader l;
  l.docs["http://load/d.json"] = R"({"$id":"http://canon/d.json","type":"integer"})";
  auto s = parse(R"({"properties":{"a":{"$ref":"http://load/d.json"},"b":{"$ref":"http://canon/d.json"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "", l.fn()));
  CHECK((*l.calls)["http://load/d.json"] == 1);
  CHECK(l.calls->count("http://canon/d.json") == 0);
  CHECK(s->Properties["a"]->ResolvedRef() == s->Properties["b"]->ResolvedRef());
});
static Register r50("Because registration precedes ref resolution, a reference cycle back to the schema terminates.", [] {
  CountingLoader l;
  l.docs["http://x/b.json"] = R"({"properties":{"back":{"$ref":"http://x/a.json"}}})";
  auto s = parse(R"({"properties":{"next":{"$ref":"http://x/b.json"}}})");
  std::unique_ptr<Resolved> r;
  CHECK(!resolve(s, &r, "http://x/a.json", l.fn()));
  CHECK((*l.calls)["http://x/b.json"] == 1 && l.calls->count("http://x/a.json") == 0);
  CHECK(!r->Validate(MustParse(R"({"next":{"back":{"next":{}}}})")));
});

int main() {
  for (auto& [name, f] : registry()) {
    int before = g_failures;
    f();
    if (g_failures != before) std::fprintf(stderr, "group failed: %s\n", name.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_schema_reference_resolution_test");
}

