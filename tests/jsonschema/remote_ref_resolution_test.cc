// Tests for unit ub41b73b92d, module RemoteRefResolution
// (internal/jsonschema/resolve.go, json_pointer.go, validate.go and the
// draft2020-12 refRemote.json suite): `$ref` to documents supplied by the
// loader. One Register group per sentence of the module's "Source semantics";
// every test sentence of refRemote.json (theorems g0_t0 .. g14_t1) is a CHECK.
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

static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) { std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str()); std::exit(1); }
  return s;
}

// The documents loadRemote supplies (internal/jsonschema/testdata/remotes),
// by retrieval URI: `docs` of the theory module.
static const std::map<std::string, std::string>& remotes() {
  static const std::map<std::string, std::string> m = {
    {"http://localhost:1234/draft2020-12/integer.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})"},
    {"http://localhost:1234/draft2020-12/subSchemas.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
         "$defs":{"integer":{"type":"integer"},"refToInteger":{"$ref":"#/$defs/integer"}}})"},
    {"http://localhost:1234/draft2020-12/locationIndependentIdentifier.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
         "$defs":{"refToInteger":{"$ref":"#foo"},"A":{"$anchor":"foo","type":"integer"}}})"},
    {"http://localhost:1234/draft2020-12/baseUriChange/folderInteger.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})"},
    {"http://localhost:1234/draft2020-12/baseUriChangeFolder/folderInteger.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})"},
    {"http://localhost:1234/draft2020-12/baseUriChangeFolderInSubschema/folderInteger.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})"},
    {"http://localhost:1234/draft2020-12/name-defs.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
         "$defs":{"orNull":{"anyOf":[{"type":"null"},{"$ref":"#"}]}},"type":"string"})"},
    {"http://localhost:1234/draft2020-12/ref-and-defs.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
         "$id":"http://localhost:1234/draft2020-12/ref-and-defs.json",
         "$defs":{"inner":{"properties":{"bar":{"type":"string"}}}},"$ref":"#/$defs/inner"})"},
    {"http://localhost:1234/draft2020-12/nested/foo-ref-string.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
         "type":"object","properties":{"foo":{"$ref":"string.json"}}})"},
    {"http://localhost:1234/draft2020-12/nested/string.json",
     R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"string"})"},
    {"http://localhost:1234/draft2020-12/detached-ref.json",
     R"({"$id":"http://localhost:1234/draft2020-12/detached-ref.json",
         "$schema":"https://json-schema.org/draft/2020-12/schema",
         "$defs":{"foo":{"$ref":"#detached"},"detached":{"$anchor":"detached","type":"integer"}}})"},
    {"http://localhost:1234/different-id-ref-string.json",
     R"({"$id":"http://localhost:1234/real-id-ref-string.json",
         "$defs":{"bar":{"type":"string"}},"$ref":"#/$defs/bar"})"},
    {"http://localhost:1234/urn-ref-string.json",
     R"({"$id":"urn:uuid:feebdaed-ffff-0000-ffff-0000deadbeef",
         "$defs":{"bar":{"type":"string"}},"$ref":"#/$defs/bar"})"},
    {"http://localhost:1234/nested-absolute-ref-to-string.json",
     R"({"$defs":{"bar":{"$id":"http://localhost:1234/the-nested-id.json","type":"string"}},
         "$ref":"http://localhost:1234/the-nested-id.json"})"},
  };
  return m;
}

// loadRemote: the test loader. Records every URI it is asked for.
static std::map<std::string, int> g_loads;
static Error loadRemote(const std::string& uri, SchemaPtr* out) {
  ++g_loads[uri];
  auto it = remotes().find(uri);
  if (it == remotes().end()) return Error("no remote document " + uri);
  *out = parse(it->second);
  return Error();
}

// valid docs s x: resolve s with loadRemote and validate x.
static bool valid(const std::string& schema, const std::string& instance) {
  ResolveOptions o;
  o.loader = loadRemote;
  std::unique_ptr<Resolved> r;
  Error e = Resolve(parse(schema), o, &r);
  if (e) { std::fprintf(stderr, "resolve %s: %s\n", schema.c_str(), e.message.c_str()); return false; }
  return !r->Validate(MustParse(instance));
}

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before) std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_remote_ref_resolution_test");
}

// General laws: true accepts everything, false rejects everything; an empty
// reference is the base document and "#..." keeps the base document;
// numbers compare by value (1.0 == 1, 1.00 == 1).
static Register laws("general laws", [] {
  for (const char* x : {"1", "\"a\"", "null", "[1]", "{\"a\":1}"}) {
    CHECK(valid("true", x));
    CHECK(!valid("false", x));
  }
  CHECK(resolveURI("http://x/a.json#f", "") == "http://x/a.json");
  CHECK(resolveURI("http://x/a.json#f", "#/$defs/b") == "http://x/a.json#/$defs/b");
  CHECK(Equal(MustParse("1.0"), MustParse("1")));
  CHECK(Equal(MustParse("1.00"), MustParse("1")));
});

// 1. A remote document is fetched by its retrieval URI and applied in full
// (g0_t0, g0_t1_remote_ref_invalid).
static Register s01("remote document applied in full", [] {
  const char* g0 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
                       "$ref":"http://localhost:1234/draft2020-12/integer.json"})";
  g_loads.clear();
  CHECK(valid(g0, "1"));
  CHECK(g_loads["http://localhost:1234/draft2020-12/integer.json"] == 1);
  CHECK(!valid(g0, "\"a\""));
});

// 2. Pointer and anchor fragments are resolved inside the remote document
// (g1_t1_remote_fragment_invalid, g2_t1_remote_anchor_invalid).
static Register s02("fragments inside remote documents", [] {
  const char* g1 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/draft2020-12/subSchemas.json#/$defs/integer"})";
  CHECK(valid(g1, "1"));
  CHECK(!valid(g1, "\"a\""));
  const char* g2 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/draft2020-12/locationIndependentIdentifier.json#foo"})";
  CHECK(valid(g2, "1"));
  CHECK(!valid(g2, "\"a\""));
});

// 3. A $ref inside a remote document resolves against that document's base
// (g3_t1_ref_within_ref_invalid); so does an anchor ref reached through a
// pointer (g9: Location-independent identifier in remote ref).
static Register s03("refs inside remote documents", [] {
  const char* g3 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/draft2020-12/subSchemas.json#/$defs/refToInteger"})";
  CHECK(valid(g3, "1"));
  CHECK(!valid(g3, "\"a\""));
  const char* g9 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/draft2020-12/locationIndependentIdentifier.json#/$defs/refToInteger"})";
  CHECK(valid(g9, "1"));
  CHECK(!valid(g9, "\"foo\""));
});

// 4. A relative $id ending in "/" changes the folder for later relative
// references (g4_t1_base_uri_change_ref_invalid, g5, resolve_folder_id,
// resolve_in_folder).
static Register s04("folder $id changes the base", [] {
  CHECK(resolveURI("http://localhost:1234/draft2020-12/", "baseUriChange/") ==
        "http://localhost:1234/draft2020-12/baseUriChange/");
  CHECK(resolveURI("http://localhost:1234/draft2020-12/baseUriChange/", "folderInteger.json") ==
        "http://localhost:1234/draft2020-12/baseUriChange/folderInteger.json");
  const char* g4 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$id":"http://localhost:1234/draft2020-12/",
    "items":{"$id":"baseUriChange/","items":{"$ref":"folderInteger.json"}}})";
  CHECK(valid(g4, "[[1]]"));
  CHECK(!valid(g4, "[[\"a\"]]"));
  const char* g5 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$id":"http://localhost:1234/draft2020-12/scope_change_defs1.json",
    "type":"object","properties":{"list":{"$ref":"baseUriChangeFolder/"}},
    "$defs":{"baz":{"$id":"baseUriChangeFolder/","type":"array",
                    "items":{"$ref":"folderInteger.json"}}}})";
  CHECK(valid(g5, R"({"list":[1]})"));
  CHECK(!valid(g5, R"({"list":["a"]})"));
});

// 5. A folder $id in $defs is reachable with a pointer fragment
// (g6_t1_string_is_invalid, resolve_folder_fragment).
static Register s05("folder $id with pointer fragment", [] {
  CHECK(resolveURI("http://localhost:1234/draft2020-12/scope_change_defs2.json",
                   "baseUriChangeFolderInSubschema/#/$defs/bar") ==
        "http://localhost:1234/draft2020-12/baseUriChangeFolderInSubschema/#/$defs/bar");
  const char* g6 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$id":"http://localhost:1234/draft2020-12/scope_change_defs2.json",
    "type":"object","properties":{"list":{"$ref":"baseUriChangeFolderInSubschema/#/$defs/bar"}},
    "$defs":{"baz":{"$id":"baseUriChangeFolderInSubschema/",
      "$defs":{"bar":{"type":"array","items":{"$ref":"folderInteger.json"}}}}}})";
  CHECK(valid(g6, R"({"list":[1]})"));
  CHECK(!valid(g6, R"({"list":["a"]})"));
});

// 6. "#" inside a remote document refers to that document's root
// (g7_t2_object_is_invalid); g8: a remote whose root $ref points into its own
// $defs.
static Register s06("root ref inside remote document", [] {
  const char* g7 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$id":"http://localhost:1234/draft2020-12/object","type":"object",
    "properties":{"name":{"$ref":"name-defs.json#/$defs/orNull"}}})";
  CHECK(valid(g7, R"({"name":"foo"})"));
  CHECK(valid(g7, R"({"name":null})"));
  CHECK(!valid(g7, R"({"name":{"name":null}})"));
  const char* g8 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$id":"http://localhost:1234/draft2020-12/schema-remote-ref-ref-defs1.json",
    "$ref":"ref-and-defs.json"})";
  CHECK(!valid(g8, R"({"bar":1})"));
  CHECK(valid(g8, R"({"bar":"a"})"));
});

// 7. Remote documents without $id resolve their references against the
// retrieval URI (g10_t0_number_is_invalid, resolve_retrieval_uri).
static Register s07("retrieval URI is the base", [] {
  CHECK(resolveURI("http://localhost:1234/draft2020-12/nested/foo-ref-string.json", "string.json") ==
        "http://localhost:1234/draft2020-12/nested/string.json");
  const char* g10 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$id":"http://localhost:1234/draft2020-12/some-id",
    "properties":{"name":{"$ref":"nested/foo-ref-string.json"}}})";
  g_loads.clear();
  CHECK(!valid(g10, R"({"name":{"foo":1}})"));
  CHECK(g_loads.count("http://localhost:1234/draft2020-12/nested/string.json") == 1);
  CHECK(valid(g10, R"({"name":{"foo":"a"}})"));
});

// 8. A remote document whose $id differs from its retrieval URI is found
// under both (g11_t0, g12_t0_number_is_invalid, registry_both_uris).
static Register s08("remote found under retrieval URI and $id", [] {
  const char* g11 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/different-id-ref-string.json"})";
  CHECK(!valid(g11, "1"));
  CHECK(valid(g11, "\"foo\""));
  const char* g12 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/urn-ref-string.json"})";
  CHECK(!valid(g12, "1"));
  CHECK(valid(g12, "\"foo\""));
  // registry_both_uris: after loading by retrieval URI, a reference by the
  // document's $id reaches the same document without loading it again.
  g_loads.clear();
  const char* both = R"({"properties":{
      "a":{"$ref":"http://localhost:1234/different-id-ref-string.json"},
      "b":{"$ref":"http://localhost:1234/real-id-ref-string.json"}}})";
  CHECK(valid(both, R"({"a":"x","b":"y"})"));
  CHECK(!valid(both, R"({"b":1})"));
  CHECK(g_loads.count("http://localhost:1234/real-id-ref-string.json") == 0);
  // In the other order the $id is referenced before any document declares
  // it: the loader is asked for it once per resolution and fails, and the
  // reference is retried after the document has been loaded by its
  // retrieval URI, where it is found under its $id.
  g_loads.clear();
  const char* idFirst = R"({"properties":{
      "a":{"$ref":"http://localhost:1234/real-id-ref-string.json"},
      "b":{"$ref":"http://localhost:1234/different-id-ref-string.json"}}})";
  CHECK(valid(idFirst, R"({"a":"x","b":"y"})"));
  CHECK(!valid(idFirst, R"({"a":1})"));
  CHECK(g_loads["http://localhost:1234/real-id-ref-string.json"] == 2);
  CHECK(g_loads["http://localhost:1234/different-id-ref-string.json"] == 2);
});

// 9. Absolute $ids nested inside a remote document are registered
// (g13_t0_number_is_invalid), for the whole resolution (resolver::resources).
static Register s09("nested absolute $id in remote", [] {
  const char* g13 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/nested-absolute-ref-to-string.json"})";
  g_loads.clear();
  CHECK(!valid(g13, "1"));
  CHECK(valid(g13, "\"foo\""));
  CHECK(g_loads.count("http://localhost:1234/the-nested-id.json") == 0);
  // A reference to the nested $id from the root reaches it once its document
  // is loaded, whichever reference comes first (theory: `registry` holds
  // every `collect`ed resource). When its reference comes first, the lazy
  // loader is asked once, fails, and the reference is retried after its
  // document has been loaded; in the other order the loader is never asked.
  int order = 0;
  for (const char* both : {
         R"({"properties":{"a":{"$ref":"http://localhost:1234/nested-absolute-ref-to-string.json"},
                           "b":{"$ref":"http://localhost:1234/the-nested-id.json"}}})",
         R"({"properties":{"a":{"$ref":"http://localhost:1234/the-nested-id.json"},
                           "b":{"$ref":"http://localhost:1234/nested-absolute-ref-to-string.json"}}})"}) {
    g_loads.clear();
    CHECK(valid(both, R"({"a":"x","b":"y"})"));
    CHECK(!valid(both, R"({"a":1})"));
    CHECK(!valid(both, R"({"b":1})"));
    // valid() resolved three times; per resolution at most one (failed) ask.
    CHECK(g_loads["http://localhost:1234/the-nested-id.json"] == (order++ == 0 ? 0 : 3));
  }
  // A document the loader cannot supply is still an error, and the loader is
  // asked for it only once even though the reference is retried.
  g_loads.clear();
  {
    ResolveOptions o;
    o.loader = loadRemote;
    std::unique_ptr<Resolved> r;
    Error e = Resolve(parse(R"({"allOf":[{"$ref":"http://localhost:1234/missing.json"},
                                          {"$ref":"http://localhost:1234/missing.json#/x"}]})"), o, &r);
    CHECK(e && e.message.find("loading http://localhost:1234/missing.json") != std::string::npos);
    CHECK(g_loads["http://localhost:1234/missing.json"] == 1);
  }
});

// 10. A $ref chain inside a remote finds a detached $anchor
// (g14_t1_non_number_is_invalid).
static Register s10("ref chain finds detached anchor", [] {
  const char* g14 = R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "$ref":"http://localhost:1234/draft2020-12/detached-ref.json#/$defs/foo"})";
  CHECK(valid(g14, "1"));
  CHECK(!valid(g14, "\"a\""));
});
