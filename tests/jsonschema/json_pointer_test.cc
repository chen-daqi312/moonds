// Tests for the json_pointer.go port (JsonPointerNavigation).
#include "moonds/jsonschema/json_pointer.h"
#include "moonds/jsonschema/resolve.h"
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
  CHECK(!arrayIndex("+1", 3, &i) && i == 1);  // strconv.Atoi accepts a sign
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

// Error text of a failed deref ("" on success).
static std::string DE(const Schema& root, const std::string& ptr) {
  const Schema* out = nullptr;
  Error e = dereferenceJSONPointer(&root, ptr, &out);
  return e ? e.message : std::string();
}
static bool has(const std::string& s, const std::string& sub) { return s.find(sub) != std::string::npos; }

// jsonPointerEscaper / jsonPointerUnescaper: ordered, non-overlapping,
// left-to-right replacement.
static void testReplacers() {
  CHECK(jsonPointerEscaper.Replace("~/") == "~0~1");
  CHECK(jsonPointerEscaper.Replace("plain") == "plain");
  CHECK(jsonPointerUnescaper.Replace("~01") == "~1");    // not "/": ~0 is consumed first
  CHECK(jsonPointerUnescaper.Replace("~~0") == "~~");
  CHECK(jsonPointerUnescaper.Replace("x~2") == "x~2");   // other ~ kept
  CHECK(jsonPointerUnescaper.Replace("~") == "~");
}

// lookupSchemaField: by JSON name; "type" names Type/Types and holds no schema.
static void testLookupSchemaField() {
  CHECK(lookupSchemaField("type").kind == schemaFieldKind::scalar);
  CHECK(lookupSchemaField("type").info == nullptr);
  CHECK(lookupSchemaField("items").kind == schemaFieldKind::schema);
  CHECK(lookupSchemaField("prefixItems").kind == schemaFieldKind::slice);
  CHECK(lookupSchemaField("properties").kind == schemaFieldKind::map);
  CHECK(lookupSchemaField("$defs").kind == schemaFieldKind::map);
  CHECK(lookupSchemaField("title").kind == schemaFieldKind::scalar);
  CHECK(lookupSchemaField("nope").kind == schemaFieldKind::none);
  CHECK(lookupSchemaField("Items").kind == schemaFieldKind::none);  // C++/Go field name is not the JSON name
}

// The theory's example arena: root has properties={a}, items, prefixItems=[3,4].
static void testDerefTheoryExamples() {
  Schema root;
  CHECK(!root.UnmarshalJSON(MustParse(R"({
    "properties": {"a": {"title": "1"}},
    "items": {"title": "2"},
    "prefixItems": [{"title": "3"}, {"title": "4"}]
  })")));
  CHECK(D(root, "/properties/a") && D(root, "/properties/a")->Title == "1");      // ex_props
  CHECK(D(root, "/prefixItems/1") && D(root, "/prefixItems/1")->Title == "4");    // ex_prefix
  CHECK(has(DE(root, "/prefixItems/2"), "out of bounds"));                        // ex_oob
  CHECK(has(DE(root, "/prefixItems/01"), "leading zeroes"));                      // ex_zero
  CHECK(has(DE(root, "/type"), "does not refer to a schema"));                    // ex_type
  CHECK(has(DE(root, "/nope"), "no schema field"));                               // ex_nofield
  CHECK(has(DE(root, "items"), "does not begin with '/'"));                       // ex_noslash
  CHECK(DE(root, "") == "" && D(root, "") == &root);                              // deref_empty
  CHECK(has(DE(root, "/prefixItems/-"), "\"-\""));                                // step_dash
  CHECK(has(DE(root, "/properties/zz"), "no key"));                               // step_missing_key
  CHECK(has(DE(root, "/type/x"), "not a schema, slice or map"));                  // past a scalar
  CHECK(has(DE(root, "/prefixItems"), "does not refer to a schema"));             // ends on a slice
  CHECK(has(DE(root, "/properties"), "does not refer to a schema"));              // ends on a map
  // A nil single-schema field: ending there is a nil result, going past fails.
  const Schema* out = &root;
  CHECK(!dereferenceJSONPointer(&root, "/not", &out) && out == nullptr);
  CHECK(has(DE(root, "/not/title"), "navigated to nil reference"));
  // Types (a list) is reached through "type" too.
  Schema t;
  CHECK(!t.UnmarshalJSON(MustParse(R"({"type": ["string", "null"]})")));
  CHECK(has(DE(t, "/type"), "does not refer to a schema"));
}

// A $ref whose pointer ends on a nil subschema is rejected by Resolve.
static void testRefToNil() {
  Schema s;
  CHECK(!s.UnmarshalJSON(MustParse(R"({"properties": {"x": {"$ref": "#/not"}}})")));
  std::unique_ptr<Resolved> r;
  Error e = s.Resolve(nullptr, &r);
  CHECK(e && has(e.message, "nil schema"));
  Schema ok;
  CHECK(!ok.UnmarshalJSON(MustParse(R"({"$defs": {"d": {"type": "string"}}, "$ref": "#/$defs/d"})")));
  std::unique_ptr<Resolved> r2;
  CHECK(!ok.Resolve(nullptr, &r2));
}

int main() {
  testEscape();
  testParse();
  testArrayIndex();
  testDeref();
  testReplacers();
  testLookupSchemaField();
  testDerefTheoryExamples();
  testRefToNil();
  return finish("jsonschema_json_pointer_test");
}
