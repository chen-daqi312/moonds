// Tests for unit u89fc1fad63, module DynamicRefResolution
// (internal/jsonschema/testdata/draft2020-12/dynamicRef.json against
// resolve.go / validate.go): one Register group per sentence of the module's
// "Source semantics". Every theorem of DynamicRefResolution.lean (groups
// g01..g20) is exercised as a CHECK.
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
  Register(std::string name, std::function<void()> f) {
    registry().emplace_back(std::move(name), std::move(f));
  }
};

static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) {
    std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str());
    std::exit(1);
  }
  return s;
}

// REMOTES: tree.json, extendible-dynamic-ref.json, detached-dynamicref.json
// (internal/jsonschema/testdata/remotes/draft2020-12, verbatim).
static const std::map<std::string, std::string>& remotes() {
  static const std::map<std::string, std::string> m = {
    {"http://localhost:1234/draft2020-12/tree.json",
     R"JSON({
       "$id":"http://localhost:1234/draft2020-12/tree.json",
       "$dynamicAnchor":"node",
       "type":"object",
       "properties":{
         "data":true,
         "children":{"type":"array","items":{"$dynamicRef":"#node"}}
       }
     })JSON"},
    {"http://localhost:1234/draft2020-12/extendible-dynamic-ref.json",
     R"JSON({
       "$id":"http://localhost:1234/draft2020-12/extendible-dynamic-ref.json",
       "type":"object",
       "properties":{
         "elements":{"type":"array","items":{"$dynamicRef":"#elements"}}
       },
       "required":["elements"],
       "additionalProperties":false,
       "$defs":{"elements":{"$dynamicAnchor":"elements"}}
     })JSON"},
    {"http://localhost:1234/draft2020-12/detached-dynamicref.json",
     R"JSON({
       "$id":"http://localhost:1234/draft2020-12/detached-dynamicref.json",
       "$defs":{
         "foo":{"$dynamicRef":"#detached"},
         "detached":{"$dynamicAnchor":"detached","type":"integer"}
       }
     })JSON"},
  };
  return m;
}

static Error loadRemote(const std::string& uri, SchemaPtr* out) {
  auto it = remotes().find(uri);
  if (it == remotes().end()) return Error("no remote document " + uri);
  *out = parse(it->second);
  return Error();
}

// valid/bad: resolve schema (self-contained, no loader) and validate instance.
static bool valid(const std::string& schema, const std::string& instance) {
  std::unique_ptr<Resolved> r;
  Error e = Resolve(parse(schema), {}, &r);
  if (e) {
    std::fprintf(stderr, "resolve %s: %s\n", schema.c_str(), e.message.c_str());
    return false;
  }
  return !r->Validate(MustParse(instance));
}
static bool bad(const std::string& schema, const std::string& instance) {
  return !valid(schema, instance);
}

// validR/badR: same but with the REMOTES loader.
static bool validR(const std::string& schema, const std::string& instance) {
  ResolveOptions o;
  o.loader = loadRemote;
  std::unique_ptr<Resolved> r;
  Error e = Resolve(parse(schema), o, &r);
  if (e) {
    std::fprintf(stderr, "resolve %s: %s\n", schema.c_str(), e.message.c_str());
    return false;
  }
  return !r->Validate(MustParse(instance));
}
static bool badR(const std::string& schema, const std::string& instance) {
  return !validR(schema, instance);
}

// ---- groups ----

// Sentence 1: $dynamicRef is first resolved exactly like $ref. If its fragment
// is a plain name and the statically resolved schema declares a $dynamicAnchor
// of that name (the bookend), the target is replaced by the first schema in the
// dynamic scope (outermost resource first) that declares a $dynamicAnchor of
// that name; otherwise it behaves as $ref.
// Covered by: g01 (bookend in same schema), g04 (typical dynamic resolution),
//             g10 (relative dynamic reference, bookend in outer scope),
//             g11 (bookend absent → behaves as $ref), g19 (pointer fragment →
//             behaves as $ref to boolean schemas).
static Register s1(
    "S1 $dynamicRef bookend detection and outermost-first scope search", [] {
  // g01: $dynamicRef to $dynamicAnchor in same schema resource — bookend
  // triggers; since only the root resource is in scope the dynAnchor in the
  // same resource is found, restricting items to strings.
  const char* g01 = R"J({
    "$id":"https://test.json-schema.org/dynamicRef-dynamicAnchor-same-schema/root",
    "type":"array","items":{"$dynamicRef":"#items"},
    "$defs":{"foo":{"$dynamicAnchor":"items","type":"string"}}
  })J";
  CHECK(valid(g01, R"(["foo","bar"])"));    // g01_t1: array of strings is valid
  CHECK(bad(g01,   R"(["foo",42])"));       // g01_t2: non-string element is invalid

  // g04: typical dynamic resolution — root has $dynamicAnchor "items":string;
  // "list" (nested $id) has the bookend $dynamicAnchor "items" (no constraint).
  // When items are validated via dynRef the outermost resource (root) is found
  // first → type:string wins.
  const char* g04 = R"J({
    "$id":"https://test.json-schema.org/typical-dynamic-resolution/root",
    "$ref":"list",
    "$defs":{
      "foo":{"$dynamicAnchor":"items","type":"string"},
      "list":{
        "$id":"list","type":"array",
        "items":{"$dynamicRef":"#items"},
        "$defs":{"items":{"$dynamicAnchor":"items"}}
      }
    }
  })J";
  CHECK(valid(g04, R"(["foo","bar"])"));    // g04_t1
  CHECK(bad(g04,   R"(["foo",42])"));       // g04_t2

  // g10: relative dynamic reference — both root and "extended" declare
  // $dynamicAnchor "meta"; root is outermost and its constraint (foo:const
  // "pass") is applied when bar.baz is validated.
  const char* g10 = R"J({
    "$id":"https://test.json-schema.org/relative-dynamic-reference/root",
    "$dynamicAnchor":"meta",
    "type":"object","properties":{"foo":{"const":"pass"}},
    "$ref":"extended",
    "$defs":{
      "extended":{
        "$id":"extended","$dynamicAnchor":"meta",
        "type":"object","properties":{"bar":{"$ref":"bar"}}
      },
      "bar":{
        "$id":"bar","type":"object",
        "properties":{"baz":{"$dynamicRef":"extended#meta"}}
      }
    }
  })J";
  CHECK(valid(g10, R"({"foo":"pass","bar":{"baz":{"foo":"pass"}}})"));  // g10_t1
  CHECK(bad(g10,   R"({"foo":"pass","bar":{"baz":{"foo":"fail"}}})"));  // g10_t2

  // g11: without bookend ($anchor instead of $dynamicAnchor in "extended") —
  // dynRef behaves like $ref; root's meta constraint is not applied.
  const char* g11 = R"J({
    "$id":"https://test.json-schema.org/relative-dynamic-reference-without-bookend/root",
    "$dynamicAnchor":"meta",
    "type":"object","properties":{"foo":{"const":"pass"}},
    "$ref":"extended",
    "$defs":{
      "extended":{
        "$id":"extended","$anchor":"meta",
        "type":"object","properties":{"bar":{"$ref":"bar"}}
      },
      "bar":{
        "$id":"bar","type":"object",
        "properties":{"baz":{"$dynamicRef":"extended#meta"}}
      }
    }
  })J";
  // g11_t1: recursive part need not validate against root (foo:"fail" ok)
  CHECK(valid(g11, R"({"foo":"pass","bar":{"baz":{"foo":"fail"}}})"));

  // g19: $dynamicRef with a JSON-pointer fragment ("#/$defs/true",
  // "#/$defs/false") — pointer never triggers dynamic resolution; the target
  // is the statically resolved boolean schema.
  const char* g19 = R"J({
    "$defs":{"true":true,"false":false},
    "properties":{
      "true":{"$dynamicRef":"#/$defs/true"},
      "false":{"$dynamicRef":"#/$defs/false"}
    }
  })J";
  CHECK(valid(g19, R"({"true":1})"));    // g19_t1: dynRef to true schema
  CHECK(bad(g19,   R"({"false":1})"));   // g19_t2: dynRef to false schema
});

// Sentence 2: $anchor of the same name never participates in dynamic
// resolution; a JSON-pointer fragment never triggers it.
// Covered by: g02 ($dynamicRef to $anchor — no bookend, falls back to $ref),
//             g03 ($ref to $dynamicAnchor — always lexical),
//             g05 ($dynamicRef with pointer fragment — pointer never triggers),
//             g07 ($anchor same name as $dynamicAnchor is not used),
//             g08 ($dynamicRef without matching $dynamicAnchor in target → $ref),
//             g09 ($dynamicRef with non-matching $dynamicAnchor name → $ref).
static Register s2(
    "S2 $anchor never participates in dynamic resolution; pointer never triggers", [] {
  // g02: $dynamicRef to $anchor "items" in same schema — the target anchor is
  // not dynamic, so no bookend; falls back to $ref → type:string from foo.
  const char* g02 = R"J({
    "$id":"https://test.json-schema.org/dynamicRef-anchor-same-schema/root",
    "type":"array","items":{"$dynamicRef":"#items"},
    "$defs":{"foo":{"$anchor":"items","type":"string"}}
  })J";
  CHECK(valid(g02, R"(["foo","bar"])"));    // g02_t1: strings valid
  CHECK(bad(g02,   R"(["foo",42])"));       // g02_t2: non-strings invalid

  // g03: $ref to $dynamicAnchor — $ref is always lexical; dynamic search never
  // runs regardless of the target's $dynamicAnchor.
  const char* g03 = R"J({
    "$id":"https://test.json-schema.org/ref-dynamicAnchor-same-schema/root",
    "type":"array","items":{"$ref":"#items"},
    "$defs":{"foo":{"$dynamicAnchor":"items","type":"string"}}
  })J";
  CHECK(valid(g03, R"(["foo","bar"])"));    // g03_t1
  CHECK(bad(g03,   R"(["foo",42])"));       // g03_t2

  // g05: $dynamicRef with JSON-pointer fragment "#/$defs/items" — pointer
  // never triggers dynamic resolution; behaves like $ref to that pointer
  // target (type:number in list's $defs/items).
  const char* g05 = R"J({
    "$id":"https://test.json-schema.org/dynamicRef-without-anchor/root",
    "$ref":"list",
    "$defs":{
      "foo":{"$dynamicAnchor":"items","type":"string"},
      "list":{
        "$id":"list","type":"array",
        "items":{"$dynamicRef":"#/$defs/items"},
        "$defs":{"items":{"$dynamicAnchor":"items","type":"number"}}
      }
    }
  })J";
  CHECK(bad(g05,   R"(["foo","bar"])"));    // g05_t1: strings not numbers
  CHECK(valid(g05, R"([24,42])"));          // g05_t2: numbers valid

  // g07: $anchor with same name "items" as a $dynamicAnchor in an outer scope
  // is never considered during dynamic resolution — only $dynamicAnchor
  // declarations count.  The list's default $dynamicAnchor "items" (no type)
  // accepts everything.
  const char* g07 = R"J({
    "$id":"https://test.json-schema.org/dynamic-resolution-ignores-anchors/root",
    "$ref":"list",
    "$defs":{
      "foo":{"$anchor":"items","type":"string"},
      "list":{
        "$id":"list","type":"array",
        "items":{"$dynamicRef":"#items"},
        "$defs":{"items":{"$dynamicAnchor":"items"}}
      }
    }
  })J";
  // g07_t1: array is valid because $anchor "items" in root is ignored
  CHECK(valid(g07, R"(["foo",42])"));

  // g08: $dynamicRef in list's items to "#items" but list's $defs/items has
  // $anchor (not $dynamicAnchor) → no bookend → behaves as $ref to items
  // (which has no type constraint) → any array is valid.
  const char* g08 = R"J({
    "$id":"https://test.json-schema.org/dynamic-resolution-without-bookend/root",
    "$ref":"list",
    "$defs":{
      "foo":{"$dynamicAnchor":"items","type":"string"},
      "list":{
        "$id":"list","type":"array",
        "items":{"$dynamicRef":"#items"},
        "$defs":{"items":{"$anchor":"items"}}
      }
    }
  })J";
  CHECK(valid(g08, R"(["foo",42])"));      // g08_t1: any array valid

  // g09: list's $defs/items has $anchor "items" and $dynamicAnchor "foo"
  // (name does not match the dynRef fragment "items") → no bookend; behaves
  // as $ref.
  const char* g09 = R"J({
    "$id":"https://test.json-schema.org/unmatched-dynamic-anchor/root",
    "$ref":"list",
    "$defs":{
      "foo":{"$dynamicAnchor":"items","type":"string"},
      "list":{
        "$id":"list","type":"array",
        "items":{"$dynamicRef":"#items"},
        "$defs":{"items":{"$anchor":"items","$dynamicAnchor":"foo"}}
      }
    }
  })J";
  CHECK(valid(g09, R"(["foo",42])"));      // g09_t1: any array valid
});

// Sentence 3: The dynamic scope is the sequence of schema resources entered
// during evaluation; following a reference enters the target's own resource
// (intermediate resources that are never entered are skipped), and leaving a
// subschema leaves its scope.
// Covered by: g06 (intermediate scopes without matching anchor don't affect
//             resolution), g12 (multiple dynamic paths via if/then/else),
//             g13 (scope left after if branch; not reused by dynRef in then),
//             g20 (bar resource skipped because main refs item directly).
static Register s3(
    "S3 dynamic scope: entered resources searched outermost-first; intermediates"
    " skipped; leaving a subschema leaves its scope", [] {
  // g06: root → intermediate-scope (no dynAnchor "items") → list (bookend
  // $dynamicAnchor "items"). The scope when list's dynRef fires is
  // [root, intermediate-scope, list]; root is outermost and has
  // $dynamicAnchor "items":string → type:string wins.
  const char* g06 = R"J({
    "$id":"https://test.json-schema.org/dynamic-resolution-with-intermediate-scopes/root",
    "$ref":"intermediate-scope",
    "$defs":{
      "foo":{"$dynamicAnchor":"items","type":"string"},
      "intermediate-scope":{"$id":"intermediate-scope","$ref":"list"},
      "list":{
        "$id":"list","type":"array",
        "items":{"$dynamicRef":"#items"},
        "$defs":{"items":{"$dynamicAnchor":"items"}}
      }
    }
  })J";
  CHECK(valid(g06, R"(["foo","bar"])"));    // g06_t1
  CHECK(bad(g06,   R"(["foo",42])"));       // g06_t2

  // g12: multiple dynamic paths — if kindOfList=="numbers" go to numberList,
  // else to stringList; each introduces its own $dynamicAnchor "itemType".
  const char* g12 = R"J({
    "$id":"https://test.json-schema.org/dynamic-ref-with-multiple-paths/main",
    "if":{"properties":{"kindOfList":{"const":"numbers"}},"required":["kindOfList"]},
    "then":{"$ref":"numberList"},
    "else":{"$ref":"stringList"},
    "$defs":{
      "genericList":{
        "$id":"genericList",
        "properties":{"list":{"items":{"$dynamicRef":"#itemType"}}},
        "$defs":{"defaultItemType":{"$dynamicAnchor":"itemType"}}
      },
      "numberList":{
        "$id":"numberList",
        "$defs":{"itemType":{"$dynamicAnchor":"itemType","type":"number"}},
        "$ref":"genericList"
      },
      "stringList":{
        "$id":"stringList",
        "$defs":{"itemType":{"$dynamicAnchor":"itemType","type":"string"}},
        "$ref":"genericList"
      }
    }
  })J";
  CHECK(valid(g12, R"({"kindOfList":"numbers","list":[1.1]})"));      // g12_t1
  CHECK(bad(g12,   R"({"kindOfList":"numbers","list":["foo"]})"));    // g12_t2
  CHECK(bad(g12,   R"({"kindOfList":"strings","list":[1.1]})"));      // g12_t3
  CHECK(valid(g12, R"({"kindOfList":"strings","list":["foo"]})"));    // g12_t4

  // g13: after leaving a dynamic scope it is not used by a $dynamicRef.
  // "first_scope" is entered for the if-condition then LEFT; second_scope
  // (then) is in scope when start's dynRef fires. Dynamic scope at that
  // point: [main, second_scope, start]. Outermost search finds second_scope's
  // dynAnchor "thingy" (type:null). Hence only null is valid.
  const char* g13 = R"J({
    "$id":"https://test.json-schema.org/dynamic-ref-leaving-dynamic-scope/main",
    "if":{"$id":"first_scope",
          "$defs":{"thingy":{"$dynamicAnchor":"thingy","type":"number"}}},
    "then":{"$id":"second_scope","$ref":"start",
            "$defs":{"thingy":{"$dynamicAnchor":"thingy","type":"null"}}},
    "$defs":{
      "start":{"$id":"start","$dynamicRef":"inner_scope#thingy"},
      "thingy":{"$id":"inner_scope","$dynamicAnchor":"thingy","type":"string"}
    }
  })J";
  CHECK(bad(g13,   R"("a string")"));   // g13_t1: string ≠ null
  CHECK(bad(g13,   R"(42)"));           // g13_t2: number ≠ null (first_scope left)
  CHECK(valid(g13, R"(null)"));         // g13_t3: null matches second_scope's thingy

  // g20: main refs "item" directly (never entering "bar"). The dynamic scope
  // when item evaluates its dynRef "#content" is [main, item]. bar's
  // $dynamicAnchor "content":string is NOT in scope; item's own
  // $dynamicAnchor "content":integer IS found (it is the bookend and also
  // the only scope entry that declares it).
  const char* g20 = R"J({
    "$id":"https://test.json-schema.org/dynamic-ref-skips-intermediate-resource/main",
    "type":"object",
    "properties":{"bar-item":{"$ref":"item"}},
    "$defs":{
      "bar":{
        "$id":"bar","type":"array",
        "items":{"$ref":"item"},
        "$defs":{
          "item":{
            "$id":"item","type":"object",
            "properties":{"content":{"$dynamicRef":"#content"}},
            "$defs":{"defaultContent":{"$dynamicAnchor":"content","type":"integer"}}
          },
          "content":{"$dynamicAnchor":"content","type":"string"}
        }
      }
    }
  })J";
  CHECK(valid(g20, R"({"bar-item":{"content":42}})"));        // g20_t1: integer passes
  CHECK(bad(g20,   R"({"bar-item":{"content":"value"}})"));   // g20_t2: string fails
});

// Sentence 4: `unevaluatedProperties` sees properties evaluated through
// `$ref`/`$dynamicRef`.
// Covered by: g14 (strict-tree uses $dynamicRef + unevaluatedProperties to
//             reject misspelled properties deep in the recursive tree).
static Register s4(
    "S4 unevaluatedProperties sees properties evaluated through"
    " $ref/$dynamicRef", [] {
  // g14: strict-tree.json ($dynamicAnchor "node") refs tree.json and adds
  // unevaluatedProperties:false. Any object property not evaluated by
  // tree.json's "data"/"children" properties is rejected.
  const char* g14 = R"J({
    "$id":"http://localhost:1234/draft2020-12/strict-tree.json",
    "$dynamicAnchor":"node",
    "$ref":"tree.json",
    "unevaluatedProperties":false
  })J";
  // g14_t1: "daat" is not "data" or "children" → misspelled → invalid
  CHECK(badR(g14, R"({"children":[{"daat":1}]})"));
  // g14_t2: "data" is a known property of tree.json → valid
  CHECK(validR(g14, R"({"children":[{"data":1}]})"));
});

// Sentence 5: Remote documents `tree.json`, `extendible-dynamic-ref.json`,
// `detached-dynamicref.json` are preloaded as REMOTES.
// Covered by: g15 (strict-extendible extends extendible-dynamic-ref.json),
//             g16 ($ref first in allOf), g17 ($defs first in allOf),
//             g18 ($ref to $dynamicRef inside detached-dynamicref.json).
static Register s5(
    "S5 remote documents preloaded: tree.json, extendible-dynamic-ref.json,"
    " detached-dynamicref.json", [] {
  // g15: strict-extendible.json refs extendible-dynamic-ref.json and adds a
  // $dynamicAnchor "elements" that restricts each element to {a:required,
  // additionalProperties:false}. The extendible's $dynamicRef "#elements"
  // bookends to the outermost resource's $dynamicAnchor "elements".
  const char* g15 = R"J({
    "$id":"http://localhost:1234/draft2020-12/strict-extendible.json",
    "$ref":"extendible-dynamic-ref.json",
    "$defs":{
      "elements":{
        "$dynamicAnchor":"elements",
        "properties":{"a":true},
        "required":["a"],
        "additionalProperties":false
      }
    }
  })J";
  CHECK(badR(g15,  R"({"a":true})"));                           // g15_t1: bad parent
  CHECK(badR(g15,  R"({"elements":[{"b":1}]})"));               // g15_t2: missing "a"
  CHECK(validR(g15, R"({"elements":[{"a":1}]})"));              // g15_t3: correct

  // g16: allOf [$ref to extendible, $defs with elements] — defs first
  const char* g16 = R"J({
    "$id":"http://localhost:1234/draft2020-12/strict-extendible-allof-defs-first.json",
    "allOf":[
      {"$ref":"extendible-dynamic-ref.json"},
      {"$defs":{"elements":{
        "$dynamicAnchor":"elements",
        "properties":{"a":true},
        "required":["a"],
        "additionalProperties":false
      }}}
    ]
  })J";
  CHECK(badR(g16,  R"({"a":true})"));
  CHECK(badR(g16,  R"({"elements":[{"b":1}]})"));
  CHECK(validR(g16, R"({"elements":[{"a":1}]})"));

  // g17: allOf [$defs with elements, $ref to extendible] — ref first
  const char* g17 = R"J({
    "$id":"http://localhost:1234/draft2020-12/strict-extendible-allof-ref-first.json",
    "allOf":[
      {"$defs":{"elements":{
        "$dynamicAnchor":"elements",
        "properties":{"a":true},
        "required":["a"],
        "additionalProperties":false
      }}},
      {"$ref":"extendible-dynamic-ref.json"}
    ]
  })J";
  CHECK(badR(g17,  R"({"a":true})"));
  CHECK(badR(g17,  R"({"elements":[{"b":1}]})"));
  CHECK(validR(g17, R"({"elements":[{"a":1}]})"));

  // g18: $ref to $dynamicRef finds detached $dynamicAnchor — the $ref target
  // (foo) itself contains a $dynamicRef to the detached anchor; that anchor's
  // scope is the detached resource so the dynRef is effectively a plain $ref
  // to the type:integer schema.
  const char* g18 =
    R"J({"$ref":"http://localhost:1234/draft2020-12/detached-dynamicref.json#/$defs/foo"})J";
  CHECK(validR(g18, R"(1)"));      // g18_t1: integer valid
  CHECK(badR(g18,   R"("a")"));    // g18_t2: string invalid
});

// ---- main ----
int main() {
  for (auto& g : registry()) {
    int before = g_failures;
    g.second();
    std::printf("%s %s\n", g_failures == before ? "PASS" : "FAIL", g.first.c_str());
  }
  return finish("jsonschema_dynamic_ref_resolution_test");
}

