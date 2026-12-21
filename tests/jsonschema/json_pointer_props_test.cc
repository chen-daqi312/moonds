// Unit u0fc05e2bc1: one named group per theorem of theory module
// JsonPointerNavigation (internal/jsonschema/json_pointer.go).
#include <string>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/json_pointer.h"
#include "moonds/jsonschema/schema.h"

using namespace moonds::jsonschema;
using Segs = std::vector<std::string>;

static const std::vector<std::string> kSamples = {
    "", "a", "~", "/", "~0", "~1", "a/b~c", "~~//", "x~2", "~01", "/~/", "plain_text", "é/ü~"};

static std::string esc(const std::string& s) { return escapeJSONPointerSegment(s); }
static std::string unesc(const std::string& s) { return unescapeJSONPointerSegment(s); }
static bool parseOk(const std::string& p, Segs* out) { return !parseJSONPointer(p, out); }
static bool hasNo(const std::string& s, char c) { return s.find(c) == std::string::npos; }

// § Escaping
static void unescape_escape() { for (const auto& s : kSamples) CHECK(unesc(esc(s)) == s); }
static void slash_not_mem_escape() { for (const auto& s : kSamples) CHECK(hasNo(esc(s), '/')); }
static void escape_eq_self() {
  for (const auto& s : kSamples)
    if (hasNo(s, '~') && hasNo(s, '/')) CHECK(esc(s) == s);
}
static void unescape_eq_self() {
  for (const auto& s : kSamples)
    if (hasNo(s, '~')) CHECK(unesc(s) == s);
}
static void length_le_escape() { for (const auto& s : kSamples) CHECK(s.size() <= esc(s).size()); }
static void unescape_single_pass() { CHECK(unesc("~01") == "~1"); }
static void escape_example() { CHECK(esc("a/b~c") == "a~1b~0c"); }
static void escape_unescape_not_id() { CHECK(esc(unesc("~2")) != "~2"); }

// § Splitting (observed through parse: "/" + x splits x at every '/')
static void splitSlash_ne_nil() {
  for (const auto& s : kSamples) {
    Segs segs;
    if (parseOk("/" + s, &segs)) CHECK(!segs.empty());
  }
}
static void splitSlash_of_no_slash() {
  Segs segs;
  CHECK(parseOk("/abc", &segs) && (segs == Segs{"abc"}));
}
static void splitSlash_append_slash() {
  Segs segs;
  CHECK(parseOk("/x/y/z", &segs) && (segs == Segs{"x", "y", "z"}));
}
static void splitSlash_no_coalesce() {
  Segs segs;
  CHECK(parseOk("///", &segs) && (segs == Segs{"", "", ""}));
}
static void slash_not_mem_of_mem_splitSlash() {
  for (std::string p : {"/a/b", "//", "/a~1b/c", "/~0/~1/"}) {
    Segs segs;
    CHECK(parseOk(p, &segs));
    // only escaped slashes survive inside a segment, never raw separators
    size_t raw = 0;
    for (char c : p) raw += c == '/';
    CHECK(segs.size() == raw);
  }
}

// § Parsing
static void parse_empty() {
  Segs segs{"junk"};
  CHECK(parseOk("", &segs) && segs.empty());
}
static void parse_no_leading_slash() {
  Segs segs;
  CHECK(!parseOk("a/b", &segs));
  CHECK(!parseOk("#/a", &segs));
}
static void parse_slash() {
  Segs segs;
  CHECK(parseOk("/", &segs) && (segs == Segs{""}));
}
static void parse_double_slash() {
  Segs segs;
  CHECK(parseOk("//", &segs) && (segs == Segs{"", ""}));
}
static void parse_escaped_slash() {
  Segs segs;
  CHECK(parseOk("/a~1b", &segs) && (segs == Segs{"a/b"}));
}
static std::string pointerOf(const Segs& segs) {
  std::string p;
  for (const auto& s : segs) p += "/" + esc(s);
  return p;
}
static void splitSlash_pointerOf() {
  Segs in{"a/b", "~", "", "c"};
  std::string p = pointerOf(in);
  CHECK(p == "/a~1b/~0//c");
}
static void escape_eq_of_no_tilde() {
  for (const auto& s : kSamples)
    if (hasNo(esc(s), '~')) CHECK(esc(s) == s);
}
static void parse_pointerOf() {
  for (const Segs& in : {Segs{"a"}, Segs{"a/b", "~", ""}, Segs{"", ""}, Segs{"~01", "x~2"}}) {
    Segs out;
    CHECK(parseOk(pointerOf(in), &out) && out == in);
  }
}

// § Array segments
static bool idx(const std::string& seg, size_t len, size_t* out) { return !arrayIndex(seg, len, out); }
static void arraySegment_dash() {
  size_t n;
  for (size_t len : {0, 1, 5}) CHECK(!idx("-", len, &n));
}
static void arraySegment_leading_zero() { size_t n; CHECK(!idx("01", 5, &n)); }
static void arraySegment_zero() { size_t n = 9; CHECK(idx("0", 3, &n) && n == 0); }
static void arraySegment_non_numeric() { size_t n; CHECK(!idx("x", 3, &n)); }
static void arraySegment_negative() { size_t n; CHECK(!idx("-1", 3, &n)); }
static void arraySegment_plus_sign() { size_t n = 9; CHECK(idx("+1", 3, &n) && n == 1); }
static void arraySegment_at_len() { size_t n; CHECK(!idx("3", 3, &n)); }
static void arraySegment_lt() {
  for (std::string seg : {"0", "1", "2", "+2", "3", "10", "x", "-0"})
    for (size_t len = 0; len < 5; ++len) {
      size_t n = 0;
      if (idx(seg, len, &n)) CHECK(n < len);
    }
}
static void arraySegment_empty() {
  size_t n;
  for (std::string seg : {"0", "+0", "1", "-", ""}) CHECK(!idx(seg, 0, &n));
}

// § Dereferencing
static Schema mk(const char* json) {
  Schema s;
  Error e = s.UnmarshalJSON(MustParse(json));
  CHECK(!e);
  return s;
}
static const Schema* D(const Schema& root, const std::string& ptr) {
  const Schema* out = nullptr;
  if (dereferenceJSONPointer(&root, ptr, &out)) return nullptr;
  return out;
}
static void lookupType_single() {
  Schema s = mk(R"({"type": "string"})");
  CHECK(lookupSchemaField("type").kind == schemaFieldKind::scalar);
  CHECK(!D(s, "/type"));  // names Type, which is not a schema
}
static void lookupType_multi() {
  Schema s = mk(R"({"type": ["string", "null"]})");
  CHECK(lookupSchemaField("type").kind == schemaFieldKind::scalar);
  CHECK(!D(s, "/type"));     // names Types, not a schema
  CHECK(!D(s, "/type/0"));   // and is not traversable to a schema
}
static void walk_isSchema() {
  Schema s = mk(R"({"properties": {"a": {"items": {"title": "I"}}}, "prefixItems": [{"title": "P"}]})");
  for (std::string p : {"", "/properties/a", "/properties/a/items", "/prefixItems/0",
                        "/properties", "/prefixItems", "/title", "/nope"}) {
    const Schema* r = D(s, p);
    if (p == "" || p == "/properties/a" || p == "/properties/a/items" || p == "/prefixItems/0")
      CHECK(r != nullptr);
    else
      CHECK(r == nullptr);
  }
}
static void deref_root() {
  Schema s = mk(R"({"title": "root"})");
  CHECK(D(s, "") == &s);
}
static void walk_end_non_schema() {
  Schema s = mk(R"({"title": "t", "properties": {"a": {}}, "prefixItems": [{}]})");
  CHECK(!D(s, "/title"));
  CHECK(!D(s, "/properties"));
  CHECK(!D(s, "/prefixItems"));
}
static void walk_other() {
  Schema s = mk(R"({"title": "t"})");
  CHECK(!D(s, "/title/x"));
  CHECK(!D(s, "/not/x"));      // absent (nil) schema has no children
  CHECK(!D(s, "/items"));      // nil final value
}
static void walk_field() {
  Schema s = mk(R"({"not": {"properties": {"k": {"title": "K"}}}})");
  const Schema* n = D(s, "/not");
  CHECK(n != nullptr);
  const Schema* k = D(s, "/not/properties/k");
  CHECK(k != nullptr && k->Title == "K");
  CHECK(n && D(*n, "/properties/k") == k);  // continuing from the field's value
}

int main() {
  unescape_escape(); slash_not_mem_escape(); escape_eq_self(); unescape_eq_self();
  length_le_escape(); unescape_single_pass(); escape_example(); escape_unescape_not_id();
  splitSlash_ne_nil(); splitSlash_of_no_slash(); splitSlash_append_slash();
  splitSlash_no_coalesce(); slash_not_mem_of_mem_splitSlash();
  parse_empty(); parse_no_leading_slash(); parse_slash(); parse_double_slash();
  parse_escaped_slash(); splitSlash_pointerOf(); escape_eq_of_no_tilde(); parse_pointerOf();
  arraySegment_dash(); arraySegment_leading_zero(); arraySegment_zero();
  arraySegment_non_numeric(); arraySegment_negative(); arraySegment_plus_sign();
  arraySegment_at_len(); arraySegment_lt(); arraySegment_empty();
  lookupType_single(); lookupType_multi(); walk_isSchema(); deref_root();
  walk_end_non_schema(); walk_other(); walk_field();
  return finish("jsonschema_json_pointer_props_test");
}
