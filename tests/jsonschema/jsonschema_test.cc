// Tests for the jsonschema port (schema.go, validate.go, json_pointer.go,
// util.go, annotations.go): the draft 2020-12 unevaluatedProperties suite
// and direct checks of each ported definition.
#include <stdexcept>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

#include "moonds/jsonschema/json_pointer.h"
#include "moonds/jsonschema/util.h"
#include "moonds/jsonschema/validate.h"

static int g_failures = 0;
static int g_checks = 0;
#define CHECK(...)                                                                         \
  do {                                                                                     \
    ++g_checks;                                                                            \
    if (!(__VA_ARGS__)) {                                                                  \
      ++g_failures;                                                                        \
      std::fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #__VA_ARGS__); \
    }                                                                                      \
  } while (0)

using namespace moonds::jsonschema;

static SchemaPtr parseSchema(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) std::fprintf(stderr, "unmarshal %s: %s\n", text.c_str(), e.message.c_str());
  return s;
}

static std::unique_ptr<Resolved> resolve(SchemaPtr s) {
  std::unique_ptr<Resolved> r;
  Error e = Resolve(s, ResolveOptions{}, &r);
  if (e) std::fprintf(stderr, "resolve: %s\n", e.message.c_str());
  return r;
}

static void testSuite() {
  std::ifstream in(JSONSCHEMA_TESTDATA);
  std::stringstream ss;
  ss << in.rdbuf();
  Value groups = MustParse(ss.str());
  CHECK(groups.as_array().size() == 40);
  int cases = 0;
  for (auto& g : groups.as_array()) {
    const std::string desc = g.find("description")->as_string();
    auto schema = std::make_shared<Schema>();
    Error ue = schema->UnmarshalJSON(*g.find("schema"));
    CHECK(!ue);
    std::unique_ptr<Resolved> rs;
    Error re = Resolve(schema, ResolveOptions{}, &rs);
    if (re) {
      std::fprintf(stderr, "%s: resolve: %s\n", desc.c_str(), re.message.c_str());
      CHECK(!re);
      continue;
    }
    for (auto& t : g.find("tests")->as_array()) {
      ++cases;
      bool want = t.find("valid")->as_bool();
      Error ve = rs->Validate(*t.find("data"));
      bool got = !ve;
      if (got != want)
        std::fprintf(stderr, "%s / %s: got valid=%d want %d (%s)\n", desc.c_str(),
                     t.find("description")->as_string().c_str(), got, want, ve.message.c_str());
      CHECK(got == want);
    }
  }
  CHECK(cases == 122);
}

// schema.go
static void testSchema() {
  // Schema, falseSchema, MarshalJSON/UnmarshalJSON round trips.
  Value v;
  CHECK(!Schema{}.MarshalJSON(&v) && v.dump() == "true");
  CHECK(!falseSchema()->MarshalJSON(&v) && v.dump() == "false");
  auto s = parseSchema(R"({"type":["string","null"],"minLength":2.0,"const":null,"x-extra":1,
                           "properties":{"a":{"type":"integer"}},"allOf":[true,false]})");
  CHECK(s->Types.size() == 2 && s->Type.empty());
  CHECK(s->MinLength && *s->MinLength == 2);
  CHECK(s->Const && s->Const->is_null());
  CHECK(s->Extra.count("x-extra") == 1);
  CHECK(s->AllOf.size() == 2 && s->AllOf[1]->Not != nullptr);
  CHECK(!s->MarshalJSON(&v));
  auto s2 = std::make_shared<Schema>();
  CHECK(!s2->UnmarshalJSON(v));
  Value v2;
  CHECK(!s2->MarshalJSON(&v2) && Equal(v, v2));
  CHECK(v.find("type")->is_array());
  CHECK(v.find("allOf")->as_array()[1].dump() == "false");
  Schema bad;
  bad.UnmarshalJSON(MustParse("{}"));
  CHECK(bad.UnmarshalJSON(MustParse(R"({"minLength":1.5})")));  // not an integer
  CHECK(bad.UnmarshalJSON(MustParse("3")));                         // not a schema

  // String
  Schema named;
  named.ID = "https://x/y";
  CHECK(named.String() == "https://x/y");
  Schema anchored;
  anchored.Anchor = "a";
  CHECK(anchored.String() == "anchor a");
  CHECK(Schema{}.String() == "<anonymous schema>");

  // basicChecks
  Schema both;
  both.Type = "string";
  both.Types = {"null"};
  CHECK(both.basicChecks());
  CHECK(both.MarshalJSON(&v));
  Schema defs;
  defs.Defs["a"] = std::make_shared<Schema>();
  defs.Definitions["b"] = std::make_shared<Schema>();
  CHECK(defs.basicChecks());
  CHECK(!Schema{}.basicChecks());

  // integer
  integer i;
  CHECK(!i.UnmarshalJSON(Value(3.0)) && i.v == 3);
  CHECK(i.UnmarshalJSON(Value(3.5)));
  CHECK(i.UnmarshalJSON(Value("3")));

  // Ptr
  Schema p;
  p.MinLength = Ptr<int64_t>(3);
  p.Maximum = Ptr(2.5);
  CHECK(*p.MinLength == 3 && *p.Maximum == 2.5);

  // anchorInfo
  anchorInfo ai{&p, true};
  CHECK(ai.schema == &p && ai.dynamic);

  // every, everyChild, all, children
  auto tree = parseSchema(R"({"properties":{"a":{"items":{}},"b":{}},"not":{},"prefixItems":[{},{}]})");
  CHECK(tree->children().size() == 5);
  CHECK(tree->all().size() == 7);
  int visited = 0;
  CHECK(!tree->every([&](const Schema*) { return ++visited < 3; }));
  CHECK(visited == 3);
  int kids = 0;
  CHECK(!tree->everyChild([&](Schema*) { return ++kids < 2; }));
  CHECK(kids == 2);
  CHECK(tree->every([](const Schema*) { return true; }));

  // schemaType, schemaSliceType, schemaMapType, structFieldInfo, schemaFieldInfos, schemaFieldMap
  CHECK(schemaType == typeid(SchemaPtr));
  CHECK(schemaSliceType == typeid(std::vector<SchemaPtr>));
  CHECK(schemaMapType == typeid(std::map<std::string, SchemaPtr>));
  CHECK(schemaFieldMap.size() == schemaFieldInfos.size());
  const structFieldInfo* props = schemaFieldMap.at("properties");
  CHECK(props->name == "Properties" && props->type == &schemaMapType);
  CHECK(schemaFieldMap.at("items")->type == &schemaType);
  CHECK(schemaFieldMap.at("allOf")->type == &schemaSliceType);
  CHECK(schemaFieldMap.at("$ref")->type == &typeid(std::string));
  CHECK(schemaFieldMap.count("type") == 0);

  // schemaWithoutMethods: field-by-field encoding, no boolean shortcut
  Schema empty;
  Value obj = Value::object();
  schemaWithoutMethods{&empty}.marshal(&obj);
  CHECK(obj.dump() == "{}");
  CHECK(!schemaWithoutMethods{&empty}.unmarshal(MustParse(R"({"title":"t","maxItems":4})")));
  CHECK(empty.Title == "t" && empty.MaxItems && *empty.MaxItems == 4);

  // ResolvedRef
  auto refd = parseSchema(R"({"$ref":"#/$defs/a","$defs":{"a":{"type":"string"}}})");
  CHECK(refd->ResolvedRef() == nullptr);
  auto rr = resolve(refd);
  CHECK(rr && refd->ResolvedRef() == refd->Defs.at("a").get());
}

// validate.go
static void testValidate() {
  // draft202012 and Resolved::Validate
  CHECK(std::string(draft202012) == "https://json-schema.org/draft/2020-12/schema");
  auto old = parseSchema(R"({"$schema":"http://json-schema.org/draft-07/schema#"})");
  auto ro = resolve(old);
  CHECK(ro && ro->Validate(Value(1)));
  auto s = parseSchema(R"({"$schema":"https://json-schema.org/draft/2020-12/schema",
    "type":"object","required":["n"],"properties":{"n":{"type":"integer","minimum":0},
    "tags":{"type":"array","items":{"type":"string"},"uniqueItems":true,"default":[]},
    "mode":{"enum":["a","b"],"default":"a"}},"additionalProperties":false})");
  auto rs = resolve(s);
  CHECK(rs != nullptr);
  CHECK(!rs->Validate(MustParse(R"({"n":3,"tags":["x","y"]})")));
  CHECK(rs->Validate(MustParse(R"({"n":-1})")));
  CHECK(rs->Validate(MustParse(R"({"n":1.5})")));
  CHECK(rs->Validate(MustParse(R"({})")));
  CHECK(rs->Validate(MustParse(R"({"n":1,"tags":["x","x"]})")));
  CHECK(rs->Validate(MustParse(R"({"n":1,"zzz":0})")));

  // Resolved::validateDefaults
  CHECK(!rs->validateDefaults());
  auto badDefault = parseSchema(R"({"properties":{"m":{"type":"integer","default":"x"}}})");
  std::unique_ptr<Resolved> rb;
  ResolveOptions vo;
  vo.ValidateDefaults = true;
  CHECK(Resolve(badDefault, vo, &rb));

  // Resolved::ApplyDefaults and state::applyDefaults
  Value inst = MustParse(R"({"n":1})");
  CHECK(!rs->ApplyDefaults(&inst));
  CHECK(Equal(inst, MustParse(R"({"n":1,"tags":[],"mode":"a"})")));
  Value keep = MustParse(R"({"n":1,"mode":"b"})");
  CHECK(!rs->ApplyDefaults(&keep));
  CHECK(keep.find("mode")->as_string() == "b");
  auto reqDefault = parseSchema(R"({"required":["r"],"properties":{"r":{"default":1}}})");
  auto rq = resolve(reqDefault);
  Value none = Value::object();
  CHECK(!rq->ApplyDefaults(&none) && none.as_object().empty());
  state st{rs.get(), {}, 0};
  Value notObj(5);
  CHECK(!st.applyDefaults(&notObj, rs->root()) && notObj.as_number() == 5);

  // state and state::validate: annotations reach the caller only on success
  auto ap = parseSchema(R"({"properties":{"a":true},"patternProperties":{"^b":true}})");
  auto ra = resolve(ap);
  annotations anns;
  state st2{ra.get(), {}, 0};
  CHECK(!st2.validate(MustParse(R"({"a":1,"bb":2,"c":3})"), ra->root(), &anns));
  CHECK(anns.evaluatedProperties.count("a") && anns.evaluatedProperties.count("bb") &&
        !anns.evaluatedProperties.count("c"));
  CHECK(st2.depth == 0 && st2.stack.empty());

  // state::resolveDynamicRef: lexical and dynamic
  auto dyn = parseSchema(R"({"$id":"https://e/root","$dynamicAnchor":"node","$ref":"list",
     "$defs":{"list":{"$id":"list","$dynamicAnchor":"node","type":"array","items":{"$dynamicRef":"#node"}},
              "lex":{"$dynamicRef":"#/$defs/list"}}})");
  auto rd = resolve(dyn);
  CHECK(rd != nullptr);
  const Schema* items = dyn->Defs.at("list")->Items.get();
  state st3{rd.get(), {}, 0};
  st3.stack = {rd->root()};
  const Schema* target = nullptr;
  CHECK(!st3.resolveDynamicRef(items, &target) && target == rd->root());
  st3.stack.clear();
  CHECK(st3.resolveDynamicRef(items, &target));  // empty dynamic scope
  const Schema* lex = dyn->Defs.at("lex").get();
  CHECK(!st3.resolveDynamicRef(lex, &target) && target == dyn->Defs.at("list").get());
  CHECK(!rd->Validate(MustParse("[[],[[]]]")));
  CHECK(rd->Validate(MustParse("[1]")));

  // property, properties
  Value o = MustParse(R"({"x":1,"y":null})");
  CHECK(property(o, "y") && property(o, "y")->is_null());
  CHECK(property(o, "z") == nullptr);
  CHECK(property(Value(1), "x") == nullptr);
  auto ps = properties(o);
  CHECK(ps.size() == 2 && ps[0].first == "x" && ps[1].first == "y");
  CHECK(properties(Value("s")).empty());

  // numPropertiesBounds, propertyMap, structProperties, structPropertiesOf
  auto b = numPropertiesBounds(o);
  CHECK(b.first == 2 && b.second == 2);
  StructType t{"T", {{"A", ""}, {"B", "b,omitempty"}, {"C", "-"}, {"D", "dd"}}};
  propertyMap pm = structPropertiesOf(t);
  CHECK(pm.size() == 3 && pm.count("A") && pm.count("b") && pm.count("dd") && !pm.count("C"));
  CHECK(pm.at("b").omitEmpty && !pm.at("A").omitEmpty && pm.at("b").field.Name == "B");
  {
    std::lock_guard<std::mutex> lock(structProperties.mu);
    CHECK(structProperties.m.count("T") == 1);
  }
  auto sb = numPropertiesBounds(t, nullptr);
  CHECK(sb.first == 2 && sb.second == 3);
  auto sb2 = numPropertiesBounds(t, [](const std::string& p) { return p == "b"; });
  CHECK(sb2.first == 3 && sb2.second == 3);
  auto mp = parseSchema(R"({"minProperties":1,"maxProperties":2})");
  auto rm = resolve(mp);
  CHECK(rm->Validate(MustParse("{}")));
  CHECK(!rm->Validate(MustParse(R"({"a":1})")));
  CHECK(rm->Validate(MustParse(R"({"a":1,"b":2,"c":3})")));
}

// json_pointer.go port tests
static void testJSONPointer() {
  // escapeJSONPointerSegment / jsonPointerEscaper
  CHECK(escapeJSONPointerSegment("foo") == "foo");
  CHECK(escapeJSONPointerSegment("a~b") == "a~0b");
  CHECK(escapeJSONPointerSegment("a/b") == "a~1b");
  CHECK(escapeJSONPointerSegment("~1") == "~01");   // theorem escape_tilde_one
  CHECK(jsonPointerEscaper.Replace("x/y~z") == "x~1y~0z");

  // unescapeJSONPointerSegment / jsonPointerUnescaper
  CHECK(unescapeJSONPointerSegment("a~0b") == "a~b");
  CHECK(unescapeJSONPointerSegment("a~1b") == "a/b");
  CHECK(unescapeJSONPointerSegment("~01") == "~1");  // ~0 -> ~, then 1 stays
  CHECK(unescapeJSONPointerSegment("~2") == "~2");   // unknown escape untouched
  CHECK(unescapeJSONPointerSegment("foo") == "foo");
  CHECK(jsonPointerUnescaper.Replace("a~1b~0c") == "a/b~c");

  // round-trip: unescape(escape(s)) == s
  for (const std::string s : {"", "foo", "a/b", "~", "~1", "a~b/c"})
    CHECK(unescapeJSONPointerSegment(escapeJSONPointerSegment(s)) == s);

  // escaped segment never contains '/'
  for (const std::string s : {"a/b", "/", "x/y/z", "foo"})
    CHECK(escapeJSONPointerSegment(s).find('/') == std::string::npos);

  // parseJSONPointer
  std::vector<std::string> segs;
  CHECK(!parseJSONPointer("", &segs) && segs.empty());         // root
  CHECK(!parseJSONPointer("/", &segs) && segs == std::vector<std::string>{""});  // one empty seg
  CHECK(!parseJSONPointer("/a/b", &segs) &&
        segs == (std::vector<std::string>{"a", "b"}));
  CHECK(!parseJSONPointer("/a~1b/c~0d", &segs) &&
        segs == (std::vector<std::string>{"a/b", "c~d"}));
  CHECK(parseJSONPointer("noslash", &segs));                    // must start with '/'
  CHECK(!parseJSONPointer("/a//b", &segs) && segs.size() == 3); // empty middle seg

  // lookupSchemaField
  auto s = std::make_shared<Schema>();
  s->Not = std::make_shared<Schema>();
  s->Not->Type = "string";
  const Schema* found = nullptr;
  CHECK(!lookupSchemaField(s.get(), "not", &found) && found == s->Not.get());
  CHECK(lookupSchemaField(s.get(), "allOf", &found));      // slice, not single
  CHECK(lookupSchemaField(s.get(), "unknown", &found));    // no such field

  // dereferenceJSONPointer
  auto root = std::make_shared<Schema>();
  root->Defs["item"] = std::make_shared<Schema>();
  root->Defs["item"]->Type = "integer";
  root->AllOf.push_back(std::make_shared<Schema>());
  root->AllOf[0]->Type = "object";
  const Schema* target = nullptr;
  CHECK(!dereferenceJSONPointer(root.get(), "", &target) && target == root.get());
  CHECK(!dereferenceJSONPointer(root.get(), "/$defs/item", &target) &&
        target == root->Defs["item"].get());
  CHECK(!dereferenceJSONPointer(root.get(), "/allOf/0", &target) &&
        target == root->AllOf[0].get());
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/1", &target));  // OOB
  // A digit string far beyond size_t is an error, not an exception.
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/99999999999999999999999999", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/-", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/00", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/x", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/$defs/missing", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/-", &target));  // '-' invalid
  CHECK(dereferenceJSONPointer(root.get(), "/allOf/00", &target)); // leading zero
}

// util.go port tests
static void testUtil() {
  // equalValue
  CHECK(equalValue(Value(1), Value(1)));
  CHECK(!equalValue(Value(1), Value(2)));
  CHECK(!equalValue(Value("x"), Value(1)));
  CHECK(equalValue(MustParse(R"({"b":2,"a":1})"), MustParse(R"({"a":1,"b":2})")));
  CHECK(!equalValue(MustParse(R"([1,2])"), MustParse(R"([2,1])")));

  // hashValue: equal values must hash equally
  CHECK(hashValue(Value()) == hashValue(Value(nullptr)));
  CHECK(hashValue(MustParse(R"({"a":1,"b":2})")) ==
        hashValue(MustParse(R"({"b":2,"a":1})")));
  CHECK(hashValue(Value(1)) == hashValue(Value(1)));
  // different values should (almost certainly) hash differently
  CHECK(hashValue(Value(1)) != hashValue(Value(2)));
  CHECK(hashValue(Value("x")) != hashValue(Value("y")));

  // jsonNumber
  double d = 0;
  CHECK(jsonNumber(Value(3.5), &d) && d == 3.5);
  CHECK(jsonNumber(Value(0), &d) && d == 0);
  CHECK(!jsonNumber(Value("x"), &d));
  CHECK(!jsonNumber(Value(true), &d));
  CHECK(!jsonNumber(Value(), &d));

  // jsonType
  CHECK(jsonType(Value()) == "null");
  CHECK(jsonType(Value(true)) == "boolean");
  CHECK(jsonType(Value(false)) == "boolean");
  CHECK(jsonType(Value(1)) == "integer");
  CHECK(jsonType(Value(1.5)) == "number");
  CHECK(jsonType(Value("s")) == "string");
  CHECK(jsonType(MustParse("[]")) == "array");
  CHECK(jsonType(MustParse("{}")) == "object");

  // assert: no-op for empty error
  bool threw = false;
  try { assert(Error()); } catch (...) { threw = true; }
  CHECK(!threw);
  // assert: throws for non-empty error
  try { assert(Error("boom")); } catch (const std::exception&) { threw = true; }
  CHECK(threw);
}

// util.go: numbers as rationals, hash agrees with Equal, jsonType, assert(cond)
static void testValueEquality() {
  // numbers compare by mathematical value
  CHECK(equalValue(MustParse("1"), MustParse("1.0")));
  CHECK(equalValue(MustParse("0"), MustParse("-0")));
  CHECK(Equal(MustParse("[1,2]"), MustParse("[1.0,2e0]")));
  // different kinds are unequal
  CHECK(!equalValue(Value(nullptr), Value(0)));
  CHECK(!equalValue(Value("0"), Value(0)));
  // objects: same size, every key equal, order-independent
  CHECK(equalValue(MustParse(R"({"a":1,"b":[2]})"), MustParse(R"({"b":[2.0],"a":1})")));
  CHECK(!equalValue(MustParse(R"({"a":1})"), MustParse(R"({"a":1,"b":2})")));

  // hashValue writes the same bytes for Equal values
  CHECK(hashValue(MustParse("0")) == hashValue(MustParse("-0")));
  CHECK(hashValue(MustParse("1")) == hashValue(MustParse("1.0")));
  CHECK(hashValue(MustParse(R"({"a":[1,{"x":2}],"b":3})")) ==
        hashValue(MustParse(R"({"b":3.0,"a":[1.0,{"x":2}]})")));
  CHECK(hashValue(MustParse("[1,2]")) != hashValue(MustParse("[2,1]")));
  CHECK(hashValue(MustParse("-1")) != hashValue(MustParse("1")));

  // jsonNumber: normalised rational
  jsonRat r;
  CHECK(jsonNumber(MustParse("2.0"), &r) && !r.neg && r.num == 1 && r.exp2 == 1);
  CHECK(jsonNumber(MustParse("-0.5"), &r) && r.neg && r.num == 1 && r.exp2 == -1);
  CHECK(jsonNumber(MustParse("-0"), &r) && !r.neg && r.num == 0 && r.exp2 == 0);
  CHECK(jsonNumber(MustParse("12"), &r) && r.num == 3 && r.exp2 == 2);
  jsonRat r2;
  CHECK(jsonNumber(MustParse("12.0"), &r2) && r == r2);
  CHECK(!jsonNumber(Value("12"), &r));

  // jsonType
  CHECK(jsonType(Value()) == "null");
  CHECK(jsonType(MustParse("3")) == "integer");
  CHECK(jsonType(MustParse("3.0")) == "integer");
  CHECK(jsonType(MustParse("3.5")) == "number");
  CHECK(jsonType(Value(true)) == "boolean");
  CHECK(jsonType(Value("s")) == "string");
  CHECK(jsonType(MustParse("[]")) == "array");
  CHECK(jsonType(MustParse("{}")) == "object");

  // assert panics exactly when its condition is false
  bool threw = false;
  try { assert(true); } catch (...) { threw = true; }
  CHECK(!threw);
  threw = false;
  try { assert(false, "cond"); } catch (const std::logic_error&) { threw = true; }
  CHECK(threw);

  // uniqueItems uses the rational equality: 1 and 1.0 are duplicates
  auto u = parseSchema(R"({"uniqueItems":true})");
  auto ru = resolve(u);
  CHECK(ru != nullptr);
  CHECK(ru->Validate(MustParse("[1, 1.0]")));
  CHECK(ru->Validate(MustParse(R"([{"a":1,"b":2},{"b":2,"a":1.0}])")));
  CHECK(!ru->Validate(MustParse(R"([1, "1", null, 0, false, [], {}])")));
}

// schema.go: representation statements of SchemaRepresentation
static void testSchemaRepresentation() {
  auto has = [](const Error& e, const std::string& sub) {
    return e && e.message.find(sub) != std::string::npos;
  };
  // Type/Types and Defs/Definitions are exclusive; marshaling refuses both.
  {
    Schema s; s.Type = "string"; s.Types = {"string", "null"};
    Value out;
    CHECK(s.basicChecks());
    CHECK(s.MarshalJSON(&out));
    Schema d; d.Defs["a"] = std::make_shared<Schema>(); d.Definitions["b"] = std::make_shared<Schema>();
    CHECK(d.basicChecks());
    CHECK(d.MarshalJSON(&out));
  }
  // type round-trips: "…" fills Type, […] fills Types, anything else errors.
  {
    Schema a; CHECK(!a.UnmarshalJSON(MustParse(R"({"type":"integer"})")));
    CHECK(a.Type == "integer" && a.Types.empty());
    Schema b; CHECK(!b.UnmarshalJSON(MustParse(R"({"type":["integer","null"]})")));
    CHECK(b.Type.empty() && b.Types.size() == 2);
    Schema c; CHECK(c.UnmarshalJSON(MustParse(R"({"type":3})")));
    Value va, vb; Schema a2, b2;
    CHECK(!a.MarshalJSON(&va) && !a2.UnmarshalJSON(va) && a2.Type == a.Type && a2.Types == a.Types);
    CHECK(!b.MarshalJSON(&vb) && !b2.UnmarshalJSON(vb) && b2.Type == b.Type && b2.Types == b.Types);
    Schema none; Value vn;
    CHECK(!none.MarshalJSON(&vn) && (!vn.is_object() || !vn.find("type")));
  }
  // true -> empty schema, false -> {not: {}}
  {
    Schema t; CHECK(!t.UnmarshalJSON(Value(true)));
    CHECK(!t.Not && t.children().empty());
    Schema f; CHECK(!f.UnmarshalJSON(Value(false)));
    CHECK(f.Not && f.Not->children().empty() && f.children().size() == 1);
  }
  // integer keywords
  {
    integer i;
    CHECK(!i.UnmarshalJSON(MustParse("1.0")) && i.v == 1);
    CHECK(has(i.UnmarshalJSON(MustParse("1.5")), "not an integer value"));
    CHECK(has(i.UnmarshalJSON(MustParse("3000000000")), "integer is out of range"));
    CHECK(has(i.UnmarshalJSON(MustParse("1e30")), "cannot be unmarshaled into an int"));
    CHECK(has(i.UnmarshalJSON(Value("1")), "not a number"));
    Schema s;
    CHECK(has(s.UnmarshalJSON(MustParse(R"({"minLength":1.5})")), "not an integer value"));
  }
  // const: null is present-and-null, distinct from absent
  {
    Schema c; CHECK(!c.UnmarshalJSON(MustParse(R"({"const":null})")));
    CHECK(c.Const.has_value() && c.Const->kind() == Value::Kind::Null);
    Schema n; CHECK(!n.UnmarshalJSON(MustParse(R"({})")));
    CHECK(!n.Const.has_value());
  }
  // String(): URI, then anchor qualified by base URI (static before
  // dynamic), then JSON-pointer path, then <anonymous schema>.
  {
    auto root = parseSchema(R"({"$id":"https://ex/root",
      "$defs":{"a":{"$anchor":"A","$dynamicAnchor":"D"},"d":{"$dynamicAnchor":"D2"},
               "p":{"type":"string"},"q~/r":{}},
      "properties":{"x":{"$id":"sub"}},
      "allOf":[{},{"items":{}}]})");
    auto r = resolve(root);
    CHECK(r != nullptr);
    CHECK(root->String() == "https://ex/root");
    CHECK(root->Defs["a"]->String() == "\"https://ex/root\", anchor A");
    CHECK(root->Defs["d"]->String() == "\"https://ex/root\", anchor D2");
    CHECK(root->Defs["p"]->String() == "/$defs/p");
    CHECK(root->Defs["q~/r"]->String() == "/$defs/q~0~1r");
    CHECK(root->Properties["x"]->String() == "https://ex/sub");
    CHECK(root->AllOf[1]->Items->String() == "/allOf/1/items");
    // the path names the schema the pointer dereferences to
    const Schema* target = nullptr;
    CHECK(!dereferenceJSONPointer(root.get(), root->AllOf[1]->Items->String(), &target) &&
          target == root->AllOf[1]->Items.get());
  }
  // every: preorder, stops at first false; fields in JSON-name order,
  // map children in sorted key order.
  {
    auto s = parseSchema(R"({"properties":{"b":{"title":"pb"},"a":{"title":"pa"}},
      "allOf":[{"title":"all0"}],"$defs":{"z":{"title":"dz"}},
      "items":{"title":"it","not":{"title":"itnot"}}})");
    std::vector<std::string> seen;
    s->every([&](const Schema* x) { seen.push_back(x->Title); return true; });
    // JSON names sorted: $defs < allOf < items < properties
    std::vector<std::string> want = {"", "dz", "all0", "it", "itnot", "pa", "pb"};
    CHECK(seen == want);
    int calls = 0;
    CHECK(!s->every([&](const Schema* x) { ++calls; return x->Title != "all0"; }));
    CHECK(calls == 3);
    CHECK(s->all().size() == 7);
    CHECK(s->children().size() == 5);  // dz, all0, it, pa, pb
  }
}

// annotations.go port tests (standalone merge + member methods)
static void testAnnotations() {
  annotations a, b;
  a.noteIndex(2);
  a.noteProperty("x");
  a.noteEndIndex(3);
  b.noteIndex(5);
  b.noteProperty("y");
  b.noteEndIndex(7);

  // member merge
  annotations c = a;
  c.merge(b);
  CHECK(c.evaluatedIndexes.count(2) && c.evaluatedIndexes.count(5));
  CHECK(c.evaluatedProperties.count("x") && c.evaluatedProperties.count("y"));
  CHECK(c.endIndex == 7);

  // standalone merge
  annotations d = merge(a, b);
  CHECK(d.evaluatedIndexes.count(2) && d.evaluatedIndexes.count(5));
  CHECK(d.evaluatedProperties.count("x") && d.evaluatedProperties.count("y"));
  CHECK(d.endIndex == 7);

  // noteProperties
  std::map<std::string, bool> ps{{"p", true}, {"q", false}, {"r", true}};
  a.noteProperties(ps);
  CHECK(a.evaluatedProperties.count("p") && a.evaluatedProperties.count("r"));
  CHECK(!a.evaluatedProperties["q"]);  // a false entry is not "evaluated"

  // merging nil leaves a unchanged
  {
    annotations g = a, h = a;
    g.merge(static_cast<const annotations*>(nullptr));
    CHECK(g.evaluatedProperties == h.evaluatedProperties && g.endIndex == h.endIndex &&
          g.evaluatedIndexes == h.evaluatedIndexes);
  }
  // generic merge[K]: nil s -> copy of t; otherwise t's keys are added to s
  {
    std::map<int, bool> t1{{1, true}, {4, true}};
    CHECK(merge<int>(nullptr, t1) == t1);
    std::map<int, bool> s1{{2, true}};
    auto u = merge(&s1, t1);
    CHECK(u.size() == 3 && u[1] && u[2] && u[4]);
    // monotone: a key true in s is never cleared by t
    std::map<std::string, bool> s2{{"k", true}}, t2{{"k", false}};
    CHECK(merge(&s2, t2)["k"]);
  }
  // merge is commutative on content and idempotent
  {
    annotations ab = merge(a, b), ba = merge(b, a), aa = merge(a, a);
    CHECK(ab.endIndex == ba.endIndex && ab.evaluatedIndexes == ba.evaluatedIndexes &&
          ab.evaluatedProperties == ba.evaluatedProperties);
    CHECK(aa.endIndex == a.endIndex && aa.evaluatedProperties == a.evaluatedProperties);
  }

  // allItems / allProperties flags propagate
  annotations e;
  e.allItems = true;
  annotations f;
  f.allProperties = true;
  annotations g = merge(e, f);
  CHECK(g.allItems && g.allProperties);
}

// json_pointer.go statements not covered by testJSONPointer
static void testJSONPointerStatements() {
  std::vector<std::string> segs;
  // segments are split on every '/' without coalescing: a trailing '/'
  // yields a final empty segment
  CHECK(!parseJSONPointer("/a/", &segs) &&
        segs == (std::vector<std::string>{"a", ""}));
  CHECK(!parseJSONPointer("//", &segs) &&
        segs == (std::vector<std::string>{"", ""}));
  // unescaping only changes a segment when '~' occurs
  CHECK(!parseJSONPointer("/plain/x1", &segs) &&
        segs == (std::vector<std::string>{"plain", "x1"}));

  auto root = std::make_shared<Schema>();
  root->Defs["d"] = std::make_shared<Schema>();
  root->Properties["p"] = std::make_shared<Schema>();
  const Schema* target = nullptr;
  // map keys are walked
  CHECK(!dereferenceJSONPointer(root.get(), "/properties/p", &target) &&
        target == root->Properties["p"].get());
  // unknown field fails
  CHECK(dereferenceJSONPointer(root.get(), "/noSuchKeyword", &target));
  // nil reference fails: Not is unset
  CHECK(dereferenceJSONPointer(root.get(), "/not", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/not/type", &target));
  // final value that is not a schema fails (a map, a slice)
  CHECK(dereferenceJSONPointer(root.get(), "/$defs", &target));
  CHECK(dereferenceJSONPointer(root.get(), "/allOf", &target));
}

// annotations.go statements not covered by testAnnotations
static void testAnnotationStatements() {
  // noteIndex marks exactly i and leaves other indexes unchanged
  annotations a;
  a.noteIndex(1);
  auto before = a.evaluatedIndexes;
  a.noteIndex(4);
  CHECK(a.evaluatedIndexes[4] && a.evaluatedIndexes.size() == before.size() + 1);
  CHECK(a.evaluatedIndexes[1] && !a.evaluatedIndexes.count(2));
  // noteEndIndex keeps the maximum, never lowers it
  a.noteEndIndex(5);
  a.noteEndIndex(2);
  CHECK(a.endIndex == 5);
  // merge is monotone: everything in a survives in merge(a, b)
  annotations b;
  b.noteProperty("z");
  b.noteEndIndex(1);
  annotations m = merge(a, b);
  CHECK(m.endIndex >= a.endIndex && m.evaluatedIndexes[1] && m.evaluatedIndexes[4]);
  // merge is associative
  annotations c;
  c.allItems = true;
  c.noteIndex(9);
  annotations l = merge(merge(a, b), c), r = merge(a, merge(b, c));
  CHECK(l.allItems == r.allItems && l.allProperties == r.allProperties &&
        l.endIndex == r.endIndex && l.evaluatedIndexes == r.evaluatedIndexes &&
        l.evaluatedProperties == r.evaluatedProperties);
  // idempotent on indexes as well as properties
  annotations aa = merge(a, a);
  CHECK(aa.evaluatedIndexes == a.evaluatedIndexes && aa.allItems == a.allItems);
}

// util.go statements not covered by testUtil
static void testEqualityStatements() {
  // null differs from empty containers, and from each other
  CHECK(!equalValue(Value(nullptr), MustParse("[]")));
  CHECK(!equalValue(Value(nullptr), MustParse("{}")));
  CHECK(!equalValue(MustParse("[]"), MustParse("{}")));
  CHECK(equalValue(MustParse("[]"), MustParse("[]")));
  // numbers compare by value inside containers
  CHECK(equalValue(MustParse("[1,2]"), MustParse("[1.0,2.0]")));
  // maps: same length required
  CHECK(!equalValue(MustParse(R"({"a":1})"), MustParse(R"({"a":1,"b":2})")));
  CHECK(!equalValue(MustParse(R"({"a":1,"b":2})"), MustParse(R"({"a":1})")));
  // jsonType: integral floats are "integer", an empty array is still an array
  CHECK(jsonType(MustParse("1.0")) == "integer");
  CHECK(jsonType(MustParse("-3.0")) == "integer");
  CHECK(jsonType(MustParse("0.5")) == "number");
  CHECK(jsonType(MustParse("[]")) == "array");
  // jsonNumber normalises: 2 and 2.0 and 4/2 give the same rational
  jsonRat r1, r2;
  CHECK(jsonNumber(MustParse("2"), &r1) && jsonNumber(MustParse("2.0"), &r2) && r1 == r2);
  CHECK(jsonNumber(MustParse("0.25"), &r1) && jsonNumber(MustParse("2.5e-1"), &r2) && r1 == r2);
  // hashValue agrees with Equal across kinds that differ
  CHECK(hashValue(Value(nullptr)) != hashValue(MustParse("[]")));
  CHECK(hashValue(MustParse("[]")) != hashValue(MustParse("{}")));
  CHECK(hashValue(MustParse("[1,2]")) == hashValue(MustParse("[1.0,2.0]")));
  // assert panics exactly when the condition is false
  bool threw = false;
  try { assert(true, "ok"); } catch (...) { threw = true; }
  CHECK(!threw);
  try { assert(false, "bad"); } catch (const std::exception&) { threw = true; }
  CHECK(threw);
}

// schema.go statements not covered by testSchema
static void testSchemaStatements() {
  // Defs and Definitions are exclusive; marshaling refuses both
  {
    Schema s;
    s.Defs["a"] = std::make_shared<Schema>();
    s.Definitions["b"] = std::make_shared<Schema>();
    CHECK(s.basicChecks());
    Value v;
    CHECK(s.MarshalJSON(&v));
  }
  // type omitted when neither Type nor Types is set; a non-string,
  // non-array type is an error
  {
    Schema s; s.Title = "t";
    Value v;
    CHECK(!s.MarshalJSON(&v) && v.find("type") == nullptr);
    Schema bad;
    CHECK(bad.UnmarshalJSON(MustParse(R"({"type":3})")));
  }
  // integer keyword accepts an integral float inside a schema
  {
    Schema s;
    CHECK(!s.UnmarshalJSON(MustParse(R"({"minLength":2.0})")));
    CHECK(s.MinLength && *s.MinLength == 2);
  }
  // const: absent vs present-null
  {
    Schema a, n;
    CHECK(!a.UnmarshalJSON(MustParse("{}")) && !a.Const.has_value());
    CHECK(!n.UnmarshalJSON(MustParse(R"({"const":null})")) &&
          n.Const.has_value() && n.Const->is_null());
  }
  // map children are visited in sorted key order
  {
    auto s = parseSchema(R"({"$defs":{"b":{"title":"B"},"a":{"title":"A"},"c":{"title":"C"}}})");
    std::vector<std::string> seen;
    s->every([&](const Schema* x) { if (!x->Title.empty()) seen.push_back(x->Title); return true; });
    CHECK(seen == (std::vector<std::string>{"A", "B", "C"}));
  }
}

int main() {
  testSuite();
  testSchema();
  testValidate();
  testJSONPointer();
  testUtil();
  testAnnotations();
  testSchemaStatements();
  testEqualityStatements();
  testAnnotationStatements();
  testJSONPointerStatements();
  testValueEquality();
  testSchemaRepresentation();
  if (g_failures) {
    std::fprintf(stderr, "jsonschema_test: %d of %d check(s) failed\n", g_failures, g_checks);
    return 1;
  }
  std::printf("jsonschema_test: all %d checks passed\n", g_checks);
  return 0;
}
