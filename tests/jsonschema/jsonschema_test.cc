// Tests for the jsonschema port (schema.go, validate.go): the draft 2020-12
// unevaluatedProperties suite formalised in JsonSchemaDraft2020UnevaluatedProperties,
// plus direct checks of each ported definition.
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>

#include "moonds/jsonschema/resolve.h"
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
  CHECK(!Schema{}.MarshalJSON(&v) && v.dump() == "{}");
  CHECK(!falseSchema()->MarshalJSON(&v) && v.dump() == R"({"not":{}})");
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
  CHECK(v.find("allOf")->as_array()[1].dump() == R"({"not":{}})");
  Schema bad;
  bad.UnmarshalJSON(MustParse("{}"));
  CHECK(bad.UnmarshalJSON(MustParse(R"({"minLength":1.5})")));  // not an integer
  CHECK(bad.UnmarshalJSON(MustParse("3")));                         // not a schema

  // String
  // The URI, base URI and path are known after resolution.
  Schema named;
  named.ID = "https://x/y";
  {
    std::unique_ptr<Resolved> r;
    CHECK(!named.Resolve(nullptr, &r));
  }
  CHECK(named.String() == "https://x/y");
  Schema anchored;
  anchored.Anchor = "a";
  CHECK(anchored.String() == ", anchor a");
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

int main() {
  testSuite();
  testSchema();
  testValidate();
  if (g_failures) {
    std::fprintf(stderr, "jsonschema_test: %d of %d check(s) failed\n", g_failures, g_checks);
    return 1;
  }
  std::printf("jsonschema_test: all %d checks passed\n", g_checks);
  return 0;
}
