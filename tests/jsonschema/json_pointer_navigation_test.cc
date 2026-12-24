// Unit ubd33b6f60c: one group per "Source semantics" sentence of its module.
#include "sentence.h"

using namespace sentence;

// Sentence 1: escapeJSONPointerSegment / unescapeJSONPointerSegment are
// strings.NewReplacer rewrites; unescaping is a single left-to-right pass, so `~01`
// decodes to `~1` (never to `/`), and unescape ∘ escape is the identity.
static Register j01("Segment escaping is a replacer; unescape is one left-to-right pass.", [] {
  CHECK(escapeJSONPointerSegment("a/b~c") == "a~1b~0c");          // escape_example
  CHECK(unescapeJSONPointerSegment("~01") == "~1");               // unescape_single_pass
  CHECK(unescapeJSONPointerSegment("~01") != "/");
  CHECK(escapeJSONPointerSegment(unescapeJSONPointerSegment("~2")) != "~2");  // escape_unescape_not_id
  CHECK(unescapeJSONPointerSegment("~2") == "~2");
  CHECK(jsonPointerEscaper.Replace("~/") == "~0~1");
  CHECK(jsonPointerUnescaper.Replace("~0~1") == "~/");
  // unescape_escape, slash_not_mem_escape, length_le_escape over every string
  // of length <= 4 on the alphabet {a, ~, /, 0, 1}.
  const std::string alpha = "a~/01";
  std::vector<std::string> all{""};
  for (size_t len = 0, from = 0; len < 4; ++len) {
    size_t to = all.size();
    for (size_t i = from; i < to; ++i)
      for (char c : alpha) all.push_back(all[i] + c);
    from = to;
  }
  CHECK(all.size() == 1 + 5 + 25 + 125 + 625);
  for (const std::string& x : all) {
    std::string e = escapeJSONPointerSegment(x);
    CHECK(unescapeJSONPointerSegment(e) == x);
    CHECK(e.find('/') == std::string::npos);
    CHECK(x.size() <= e.size());
    if (x.find('~') == std::string::npos && x.find('/') == std::string::npos) CHECK(e == x);  // escape_eq_self
    if (x.find('~') == std::string::npos) CHECK(unescapeJSONPointerSegment(x) == x);          // unescape_eq_self
  }
});

static std::vector<std::string> segsOf(const std::string& p, bool* ok) {
  std::vector<std::string> segs{"stale"};
  Error e = parseJSONPointer(p, &segs);
  *ok = !e;
  return segs;
}

// Sentence 2: parseJSONPointer "" is the empty segment list (the root); any other
// pointer must begin with `/`; the rest is split on every `/` without coalescing,
// so a trailing `/` yields a final empty segment; segments are unescaped only if
// `~` occurs.
static Register j02("Parsing: root, leading `/`, split without coalescing, unescape on `~`.", [] {
  bool ok = false;
  CHECK(segsOf("", &ok).empty() && ok);                                          // parse_empty
  for (const char* bad : {"a", "a/b", "~1", "#/a"}) {                           // parse_no_leading_slash
    segsOf(bad, &ok);
    CHECK(!ok);
  }
  CHECK(segsOf("/", &ok) == std::vector<std::string>{""} && ok);                  // parse_slash
  CHECK(segsOf("//", &ok) == (std::vector<std::string>{"", ""}) && ok);           // parse_double_slash
  CHECK(segsOf("/a/", &ok) == (std::vector<std::string>{"a", ""}) && ok);         // trailing slash
  CHECK(segsOf("/a//b", &ok) == (std::vector<std::string>{"a", "", "b"}) && ok);  // no coalescing
  CHECK(segsOf("/a~1b", &ok) == std::vector<std::string>{"a/b"} && ok);           // parse_escaped_slash
  CHECK(segsOf("/~01", &ok) == std::vector<std::string>{"~1"} && ok);
  CHECK(segsOf("/a%2Fb", &ok) == std::vector<std::string>{"a%2Fb"} && ok);        // no other decoding
  // parse_pointerOf: escaping each segment and joining with "/" round-trips.
  std::vector<std::vector<std::string>> lists{{}, {""}, {"a/b", "~"}, {"", "x~1", "/"}, {"$defs", "A", "0"}};
  for (const auto& l : lists) {
    std::string p;
    for (const auto& s : l) p += "/" + escapeJSONPointerSegment(s);
    CHECK(segsOf(p, &ok) == l && ok);
  }
});

static bool idx(const std::string& seg, size_t len, size_t* out) { return !arrayIndex(seg, len, out); }

// Sentence 3: an array segment must not be `-`, must not have leading zeroes,
// must parse with strconv.Atoi (which accepts an optional sign) and must be in bounds.
static Register j03("Array segments: no `-`, no leading zeroes, Atoi with sign, in bounds.", [] {
  size_t i = 99;
  CHECK(!idx("-", 5, &i));                     // arraySegment_dash
  CHECK(!idx("01", 5, &i));                    // arraySegment_leading_zero
  CHECK(!idx("00", 5, &i));
  CHECK(idx("0", 3, &i) && i == 0);            // arraySegment_zero
  CHECK(!idx("x", 3, &i));                     // arraySegment_non_numeric
  CHECK(!idx("1x", 3, &i));
  CHECK(!idx("", 3, &i));
  CHECK(!idx("+", 3, &i));
  CHECK(!idx("-1", 3, &i));                    // arraySegment_negative
  CHECK(idx("+1", 3, &i) && i == 1);           // arraySegment_plus_sign
  CHECK(idx("-0", 3, &i) && i == 0);           // Atoi("-0") == 0, which is in bounds
  CHECK(!idx("3", 3, &i));                     // arraySegment_at_len
  CHECK(idx("2", 3, &i) && i == 2);
  CHECK(!idx("99999999999999999999999", 3, &i));
  for (size_t len = 0; len < 4; ++len)         // arraySegment_lt / arraySegment_empty
    for (const char* s : {"0", "1", "2", "3", "+0", "+2"})
      if (idx(s, len, &i)) CHECK(i < len);
  // Through dereferenceJSONPointer, on a []*Schema field.
  auto s = parse(R"({"allOf":[{"type":"string"},{"type":"integer"},{"type":"null"}]})");
  const Schema* out = nullptr;
  CHECK(!dereferenceJSONPointer(s.get(), "/allOf/1", &out) && out == s->AllOf[1].get());
  CHECK(!dereferenceJSONPointer(s.get(), "/allOf/+2", &out) && out == s->AllOf[2].get());
  CHECK(dereferenceJSONPointer(s.get(), "/allOf/-", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/allOf/01", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/allOf/3", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/allOf/-1", &out));
});

// Sentence 4: lookupSchemaField "type" returns `Type` when it is non-zero,
// otherwise `Types`.
static Register j04("`type` refers to Type when it is non-zero, otherwise to Types.", [] {
  CHECK(lookupSchemaField("type").kind == schemaFieldKind::scalar);  // a scalar field, never a schema
  auto single = parse(R"({"type":"integer"})");
  schemaTypeField f = lookupSchemaTypeField(*single);              // lookupType_single
  CHECK(f.single && f.type == &single->Type && *f.type == "integer" && f.types == nullptr);
  auto multi = parse(R"({"type":["integer","null"]})");
  f = lookupSchemaTypeField(*multi);                               // lookupType_multi
  CHECK(!f.single && f.types == &multi->Types && f.type == nullptr);
  CHECK(*f.types == (std::vector<std::string>{"integer", "null"}));
  auto none = parse(R"({})");
  f = lookupSchemaTypeField(*none);                                // Type empty: Types (nil)
  CHECK(!f.single && f.types == &none->Types && f.types->empty());
  // Either way "type" holds no subschema, so a pointer ending there is not a schema.
  const Schema* out = nullptr;
  CHECK(dereferenceJSONPointer(single.get(), "/type", &out));
  CHECK(dereferenceJSONPointer(multi.get(), "/type", &out));
  CHECK(dereferenceJSONPointer(multi.get(), "/type/0", &out));
});

// Sentence 5: dereferenceJSONPointer walks schema fields, slices and maps and
// succeeds only if it ends on a schema.
static Register j05("Dereferencing walks fields, slices and maps and must end on a schema.", [] {
  auto s = parse(R"({"$defs":{"a/b":{"items":{"type":"string"}},"m":{"properties":{"x":{"not":{}}}}},
                    "allOf":[{"$defs":{"in":{"minimum":1}}}],"title":"t","minimum":3})");
  const Schema* out = nullptr;
  CHECK(!dereferenceJSONPointer(s.get(), "", &out) && out == s.get());                       // deref_root
  CHECK(!dereferenceJSONPointer(s.get(), "/$defs/a~1b", &out) && out == s->Defs["a/b"].get());  // map
  CHECK(!dereferenceJSONPointer(s.get(), "/$defs/a~1b/items", &out) &&                       // field
        out == s->Defs["a/b"]->Items.get());
  CHECK(!dereferenceJSONPointer(s.get(), "/$defs/m/properties/x/not", &out) &&
        out == s->Defs["m"]->Properties["x"]->Not.get());
  CHECK(!dereferenceJSONPointer(s.get(), "/allOf/0/$defs/in", &out) &&                       // slice
        out == s->AllOf[0]->Defs["in"].get());
  // Ending on a non-schema value is an error (walk_end_non_schema).
  CHECK(dereferenceJSONPointer(s.get(), "/title", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/minimum", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/$defs", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/allOf", &out));
  // Nothing can be navigated through a non-schema value (walk_other).
  CHECK(dereferenceJSONPointer(s.get(), "/title/x", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/minimum/0", &out));
  // Unknown fields and map keys fail.
  CHECK(dereferenceJSONPointer(s.get(), "/nosuchfield", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/$defs/zz", &out));
  CHECK(dereferenceJSONPointer(s.get(), "/$defs/a/b", &out));  // unescaped "/" splits
  // An absent subschema is no schema: it has no children, and a $ref to it fails.
  CHECK(dereferenceJSONPointer(s.get(), "/not/type", &out));
  out = s.get();
  Error e = dereferenceJSONPointer(s.get(), "/not", &out);
  CHECK(e || out == nullptr);
  CHECK(!valid(R"({"properties":{"p":{"$ref":"#/not"}}})", "{}"));
  // A pointer that does not parse is an error.
  CHECK(dereferenceJSONPointer(s.get(), "$defs", &out));
});

int main() { return run("jsonschema_json_pointer_navigation_test"); }
