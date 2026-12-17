// Tests for the json_pointer.go port (JsonPointerNavigation).
#include "moonds/jsonschema/json_pointer.h"
#include "check.h"
#include "moonds/jsonschema/schema.h"

using namespace moonds::jsonschema;

// escape: ~ -> ~0, / -> ~1; unescape inverts it; escaped never contains /.
static void testEscape() {
  CHECK(escapeJSONPointerSegment("a/b~c") == "a~1b~0c");
  CHECK(escapeJSONPointerSegment("~1") == "~01");
  CHECK(unescapeJSONPointerSegment("a~1b~0c") == "a/b~c");
  CHECK(unescapeJSONPointerSegment("~01") == "~1");
  CHECK(unescapeJSONPointerSegment("~2~") == "~2~");
  const char* samples[] = {"", "plain", "/", "~", "~0", "~1", "//~~", "a~/b", "~~01/"};
  for (const char* x : samples) {
    std::string e = escapeJSONPointerSegment(x);
    CHECK(unescapeJSONPointerSegment(e) == x);
    CHECK(e.find('/') == std::string::npos);
  }
}

static std::vector<std::string> P(const std::string& p) {
  std::vector<std::string> segs{"junk"};
  Error e = parseJSONPointer(p, &segs);
  if (e) return {"<error>"};
  return segs;
}

// parse: "" is the root; must start with "/"; split on every "/"; unescape on "~".
static void testParse() {
  CHECK(P("").empty());
  CHECK(P("a/b") == std::vector<std::string>{"<error>"});
  CHECK(P("/") == std::vector<std::string>{""});
  CHECK(P("/a/b") == (std::vector<std::string>{"a", "b"}));
  CHECK(P("/a//b") == (std::vector<std::string>{"a", "", "b"}));
  CHECK(P("/a/") == (std::vector<std::string>{"a", ""}));
  CHECK(P("/a~1b/c~0d") == (std::vector<std::string>{"a/b", "c~d"}));
  CHECK(P("/%25") == std::vector<std::string>{"%25"});  // no percent decoding here
}

// array segment: not "-", no leading zeroes, an integer, in bounds.
static void testArrayIndex() {
  size_t i = 99;
  CHECK(!arrayIndex("0", 3, &i) && i == 0);
  CHECK(!arrayIndex("2", 3, &i) && i == 2);
  CHECK(arrayIndex("3", 3, &i));
  CHECK(arrayIndex("-", 3, &i));
  CHECK(arrayIndex("01", 3, &i));
  CHECK(arrayIndex("00", 3, &i));
  CHECK(arrayIndex("", 3, &i));
  CHECK(arrayIndex("1a", 3, &i));
  CHECK(arrayIndex("+1", 3, &i));
  CHECK(arrayIndex(" 1", 3, &i));
  CHECK(arrayIndex("99999999999999999999999", 3, &i));
  CHECK(arrayIndex("0", 0, &i));
}

static const Schema* D(const Schema& root, const std::string& ptr) {
  const Schema* out = nullptr;
  if (dereferenceJSONPointer(&root, ptr, &out)) return nullptr;
  return out;
}

// deref walks fields, slices and map keys; fails on unknown fields, missing
// keys, nil references and non-schema final values.
static void testDeref() {
  Schema root;
  Error e = root.UnmarshalJSON(MustParse(R"({
    "properties": {"a/b": {"type": "string"}, "c": {"items": {"type": "integer"}}},
    "$defs": {"x": {"title": "X"}},
    "prefixItems": [{"title": "p0"}, {"title": "p1"}],
    "not": {"title": "n"}
  })"));
  CHECK(!e);
  CHECK(D(root, "") == &root);
  const Schema* p1 = D(root, "/prefixItems/1");
  CHECK(p1 && p1->Title == "p1");
  CHECK(D(root, "/properties/a~1b") && D(root, "/properties/a~1b") == root.Properties.at("a/b").get());
  CHECK(D(root, "/properties/c/items") && D(root, "/properties/c/items")->Type == "integer");
  CHECK(D(root, "/$defs/x") && D(root, "/$defs/x")->Title == "X");
  CHECK(D(root, "/not") && D(root, "/not")->Title == "n");
  CHECK(!D(root, "/bogus"));             // unknown field
  CHECK(!D(root, "/properties/zz"));     // missing key
  CHECK(!D(root, "/items"));             // nil reference
  CHECK(!D(root, "/properties"));        // final value is not a schema
  CHECK(!D(root, "/prefixItems/2"));     // out of bounds
  CHECK(!D(root, "/prefixItems/01"));    // leading zero
  CHECK(!D(root, "/title"));             // not a schema field
  CHECK(!D(root, "properties"));         // no leading '/'
}

int main() {
  testEscape();
  testParse();
  testArrayIndex();
  testDeref();
  return finish("jsonschema_json_pointer_test");
}
