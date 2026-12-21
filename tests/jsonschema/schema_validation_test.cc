// Tests for unit ud372946a0c, module SchemaValidation (internal/jsonschema/validate.go):
// one Register group per sentence of the module's "Source semantics", each
// added by the commit that implements that sentence.
#include <cstdio>
#include <cstdlib>
#include <functional>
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
[[maybe_unused]] static bool has(const Error& e, const std::string& sub) {
  if (!e) { std::fprintf(stderr, "expected an error containing \"%s\"\n", sub.c_str()); return false; }
  if (e.message.find(sub) != std::string::npos) return true;
  std::fprintf(stderr, "error \"%s\" does not contain \"%s\"\n", e.message.c_str(), sub.c_str());
  return false;
}
[[maybe_unused]] static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) { std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str()); std::exit(1); }
  return s;
}
[[maybe_unused]] static std::unique_ptr<Resolved> resolveOK(SchemaPtr s, const ResolveOptions& o = {}) {
  std::unique_ptr<Resolved> r;
  Error e = Resolve(std::move(s), o, &r);
  if (e) { std::fprintf(stderr, "resolve: %s\n", e.message.c_str()); std::exit(1); }
  return r;
}
[[maybe_unused]] static Error resolveErr(SchemaPtr s, const ResolveOptions& o = {}) {
  std::unique_ptr<Resolved> r;
  return Resolve(std::move(s), o, &r);
}
// ok/bad: schema text validates / rejects instance text.
[[maybe_unused]] static bool ok(const std::string& schema, const std::string& inst) {
  Error e = resolveOK(parse(schema))->Validate(MustParse(inst));
  if (e) std::fprintf(stderr, "%s on %s: unexpected error %s\n", schema.c_str(), inst.c_str(), e.message.c_str());
  return !e;
}
[[maybe_unused]] static bool bad(const std::string& schema, const std::string& inst) {
  Error e = resolveOK(parse(schema))->Validate(MustParse(inst));
  if (!e) std::fprintf(stderr, "%s on %s: expected an error\n", schema.c_str(), inst.c_str());
  return static_cast<bool>(e);
}

// ---- groups ----
// S1: Validate refuses a $schema other than draft 2020-12, then validates the
// root; every present keyword must hold; success hands annotations to the
// caller, failure hands over none.
static Register s1("validate_draft_and_annotations", [] {
  CHECK(ok(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})", "3"));
  CHECK(bad(R"({"$schema":"http://json-schema.org/draft-07/schema#"})", "3"));
  CHECK(ok("{}", "3"));
  CHECK(bad(R"({"type":"integer","minimum":5})", "3"));
  // annotations from a successful allOf branch reach unevaluatedProperties ...
  CHECK(ok(R"({"allOf":[{"properties":{"a":{}}}],"unevaluatedProperties":false})", R"({"a":1})"));
  // ... a failed anyOf branch hands over none
  CHECK(bad(R"({"anyOf":[{"properties":{"a":{"type":"string"}}},{"required":["b"]}],"unevaluatedProperties":false})",
            R"({"a":1,"b":2})"));
});
// S2: type/types (number admits integers), enum (empty rejects all), const.
static Register s2("type_enum_const", [] {
  CHECK(ok(R"({"type":"number"})", "3"));
  CHECK(bad(R"({"type":"integer"})", "3.5"));
  CHECK(ok(R"({"type":"integer"})", "3.0"));
  CHECK(bad(R"({"type":"string"})", "3"));
  CHECK(ok(R"({"type":["null","number"]})", "7"));
  CHECK(ok(R"({"type":["null","number"]})", "null"));
  CHECK(bad(R"({"type":["null","number"]})", "\"x\""));
  CHECK(bad(R"({"enum":[]})", "1"));
  CHECK(ok(R"({"enum":[1,"a",{"b":2}]})", R"({"b":2})"));
  CHECK(bad(R"({"enum":[1,"a"]})", "2"));
  CHECK(ok(R"({"const":null})", "null"));
  CHECK(bad(R"({"const":null})", "0"));
  CHECK(ok(R"({"const":[1,2]})", "[1,2]"));
  CHECK(bad(R"({"const":[1,2]})", "[2,1]"));
});
// S3: numeric keywords only on numbers (multipleOf as floats, 0 rejects all);
// string keywords only on strings, lengths in code points, pattern must match.
static Register s3("numeric_and_string_keywords", [] {
  CHECK(bad(R"({"minimum":5})", "4"));
  CHECK(ok(R"({"minimum":5})", "5"));
  CHECK(bad(R"({"maximum":5})", "6"));
  CHECK(bad(R"({"exclusiveMinimum":5})", "5"));
  CHECK(bad(R"({"exclusiveMaximum":5})", "5"));
  CHECK(ok(R"({"exclusiveMaximum":5})", "4.9"));
  CHECK(ok(R"({"multipleOf":0.5})", "2.5"));
  CHECK(bad(R"({"multipleOf":2})", "3"));
  CHECK(bad(R"({"multipleOf":0})", "0"));
  CHECK(ok(R"({"minimum":5,"multipleOf":0})", "\"s\""));  // not a number
  CHECK(bad(R"({"minLength":2})", "\"a\""));
  CHECK(bad(R"({"maxLength":2})", "\"abc\""));
  CHECK(ok(R"({"maxLength":2})", "\"\u00e9\u00e9\""));  // 2 code points, 4 bytes
  CHECK(ok(R"({"maxLength":1})", "\"\\ud83d\\ude00\""));    // 1 code point
  CHECK(bad(R"({"pattern":"^a+$"})", "\"ab\""));
  CHECK(ok(R"({"pattern":"b"})", "\"abc\""));
  CHECK(ok(R"({"minLength":5,"pattern":"^z$"})", "3"));  // not a string
});
// S4: $ref validates against the referenced schema and keeps its annotations.
static Register s4("ref", [] {
  CHECK(ok(R"({"$defs":{"i":{"type":"integer"}},"$ref":"#/$defs/i"})", "1"));
  CHECK(bad(R"({"$defs":{"i":{"type":"integer"}},"$ref":"#/$defs/i"})", "\"1\""));
  CHECK(ok(R"({"$defs":{"p":{"properties":{"a":{}}}},"$ref":"#/$defs/p","unevaluatedProperties":false})",
           R"({"a":1})"));
  CHECK(bad(R"({"$defs":{"p":{"properties":{"a":{}}}},"$ref":"#/$defs/p","unevaluatedProperties":false})",
            R"({"a":1,"b":2})"));
});
// S5: allOf every, anyOf one+, oneOf exactly one; successful subschemas give
// annotations; not inverts and gives none; if selects then/else.
static Register s5("logic", [] {
  CHECK(ok(R"({"allOf":[{"type":"integer"},{"minimum":1}]})", "2"));
  CHECK(bad(R"({"allOf":[{"type":"integer"},{"minimum":1}]})", "0"));
  CHECK(ok(R"({"anyOf":[{"type":"string"},{"minimum":1}]})", "2"));
  CHECK(bad(R"({"anyOf":[{"type":"string"},{"minimum":1}]})", "0"));
  CHECK(ok(R"({"oneOf":[{"type":"integer"},{"minimum":5}]})", "2"));
  CHECK(bad(R"({"oneOf":[{"type":"integer"},{"minimum":1}]})", "2"));
  CHECK(bad(R"({"oneOf":[{"type":"string"},{"type":"null"}]})", "2"));
  CHECK(ok(R"({"anyOf":[{"properties":{"a":{}}},{"properties":{"b":{}}}],"unevaluatedProperties":false})",
           R"({"a":1,"b":2})"));
  CHECK(ok(R"({"not":{"type":"string"}})", "1"));
  CHECK(bad(R"({"not":{"type":"string"}})", "\"s\""));
  CHECK(bad(R"({"not":{"not":{"properties":{"a":{}}}},"unevaluatedProperties":false})", R"({"a":1})"));
  CHECK(ok(R"({"if":{"type":"integer"},"then":{"minimum":0},"else":{"type":"string"}})", "1"));
  CHECK(bad(R"({"if":{"type":"integer"},"then":{"minimum":0},"else":{"type":"string"}})", "-1"));
  CHECK(bad(R"({"if":{"type":"integer"},"then":{"minimum":0},"else":{"type":"string"}})", "null"));
  CHECK(ok(R"({"if":{"type":"integer"}})", "null"));
  CHECK(ok(R"({"if":{"type":"integer"},"else":{"type":"null"}})", "-1"));
});
// S6: array keywords and unevaluatedItems.
static Register s6("arrays", [] {
  const char* pi = R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})";
  CHECK(ok(pi, "[1]"));
  CHECK(ok(pi, R"([1,"a",null])"));
  CHECK(bad(pi, R"(["a"])"));
  CHECK(ok(R"({"prefixItems":[{}],"items":{"type":"string"}})", R"([1,"a","b"])"));
  CHECK(bad(R"({"prefixItems":[{}],"items":{"type":"string"}})", R"([1,"a",2])"));
  CHECK(ok(R"({"contains":{"type":"string"}})", R"([1,"a"])"));
  CHECK(bad(R"({"contains":{"type":"string"}})", "[1,2]"));
  CHECK(ok(R"({"contains":{"type":"string"},"minContains":0})", "[1,2]"));
  CHECK(bad(R"({"contains":{"type":"string"},"minContains":2})", R"(["a",1])"));
  CHECK(bad(R"({"contains":{"type":"string"},"maxContains":1})", R"(["a","b"])"));
  CHECK(bad(R"({"minItems":2})", "[1]"));
  CHECK(bad(R"({"maxItems":1})", "[1,2]"));
  CHECK(bad(R"({"uniqueItems":true})", R"([{"a":1},{"a":1}])"));
  CHECK(ok(R"({"uniqueItems":true})", R"([1,"1"])"));
  CHECK(ok(R"({"prefixItems":[{}],"unevaluatedItems":false})", "[1]"));
  CHECK(bad(R"({"prefixItems":[{}],"unevaluatedItems":false})", "[1,2]"));
  CHECK(ok(R"({"contains":{"type":"string"},"unevaluatedItems":{"type":"integer"}})", R"(["a",1,"b"])"));
  CHECK(bad(R"({"contains":{"type":"string"},"unevaluatedItems":{"type":"integer"}})", R"(["a",null])"));
  CHECK(ok(R"({"items":{},"unevaluatedItems":false})", "[1,2,3]"));
  // after unevaluatedItems everything counts as evaluated for the parent
  CHECK(ok(R"({"allOf":[{"unevaluatedItems":true}],"unevaluatedItems":false})", "[1,2]"));
});
// S7: object keywords and unevaluatedProperties.
static Register s7("objects", [] {
  CHECK(ok(R"({"properties":{"a":{"type":"string"}}})", "{}"));
  CHECK(bad(R"({"properties":{"a":{"type":"string"}}})", R"({"a":1})"));
  CHECK(bad(R"({"patternProperties":{"^x":{"type":"string"}}})", R"({"xa":1})"));
  CHECK(ok(R"({"patternProperties":{"^x":{"type":"string"}}})", R"({"ya":1})"));
  const char* ap = R"({"properties":{"a":{}},"patternProperties":{"^x":{}},"additionalProperties":false})";
  CHECK(ok(ap, R"({"a":1,"xz":2})"));
  CHECK(bad(ap, R"({"a":1,"b":2})"));
  CHECK(ok(R"({"propertyNames":{"maxLength":2}})", R"({"ab":1})"));
  CHECK(bad(R"({"propertyNames":{"maxLength":2}})", R"({"abc":1})"));
  CHECK(bad(R"({"required":["a"]})", "{}"));
  CHECK(bad(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"b":1})"));
  CHECK(bad(R"({"minProperties":2})", R"({"a":1})"));
  CHECK(bad(R"({"maxProperties":1})", R"({"a":1,"b":2})"));
  CHECK(bad(R"({"dependentSchemas":{"a":{"required":["b"]}}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentSchemas":{"a":{"required":["b"]}}})", R"({"c":1})"));
  CHECK(ok(R"({"properties":{"a":{}},"unevaluatedProperties":{"type":"integer"}})", R"({"a":"s","b":2})"));
  CHECK(bad(R"({"properties":{"a":{}},"unevaluatedProperties":{"type":"integer"}})", R"({"a":"s","b":"t"})"));
  CHECK(ok(R"({"dependentSchemas":{"a":{"properties":{"b":{}}}},"properties":{"a":{}},"unevaluatedProperties":false})",
           R"({"a":1,"b":2})"));
});
// S8: a struct's properties are its fields; json tags rename/omit and mark
// omitempty, which the property iterator honors for zero fields.
static Register s8("struct_properties", [] {
  StructType t{"T", {{"A", ""}, {"B", "b,omitempty"}, {"C", "-"}, {"D", "dee"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.size() == 3);
  CHECK(m.count("A") == 1 && !m.at("A").omitEmpty);
  CHECK(m.count("b") == 1 && m.at("b").omitEmpty && m.at("b").field.Name == "B");
  CHECK(m.count("C") == 0);
  CHECK(m.count("dee") == 1);
  // zero-valued fields without omitempty are present: the lower bound counts
  // them; omitempty fields count only when required.
  auto none = [](const std::string&) { return false; };
  auto reqB = [](const std::string& n) { return n == "b"; };
  CHECK(numPropertiesBounds(t, none) == std::make_pair(2, 3));
  CHECK(numPropertiesBounds(t, reqB) == std::make_pair(3, 3));
});
// S9: $dynamicRef uses the outermost dynamic-scope schema with a matching
// $dynamicAnchor; the stack is restored after each call.
static Register s9("dynamic_ref_outermost", [] {
  // tree's own "node" anchor is the tree (objects); the root resource, which
  // is outermost on the dynamic stack, re-anchors "node" to strings.
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"tree",
    "$defs":{
      "str":{"$dynamicAnchor":"node","type":"string"},
      "tree":{"$id":"https://e.com/tree","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}}}})";
  CHECK(ok(s, R"({"kids":["leaf","x"]})"));
  CHECK(bad(s, R"({"kids":[1]})"));
  CHECK(bad(s, R"({"kids":[{"kids":[]}]})"));  // outermost wins over tree's own anchor
  // the tree alone: its own anchor is the outermost, so kids are trees
  const char* t = R"({"$id":"https://e.com/tree","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}})";
  CHECK(ok(t, R"({"kids":[{"kids":[]}]})"));
  CHECK(bad(t, R"({"kids":["leaf"]})"));
  // repeated validations with one Resolved agree: the stack is restored
  auto r = resolveOK(parse(s));
  for (int i = 0; i < 3; i++) {
    CHECK(!r->Validate(MustParse(R"({"kids":["a"]})")));
    CHECK(static_cast<bool>(r->Validate(MustParse(R"({"kids":[true]})"))));
  }
});
// S10: a map instance whose key kind is not string is an error before any
// object keyword. In the C++ port an object Value's keys are std::string by
// construction, so the error case cannot be built; what is checked is that
// object keywords run on every object instance and never on a non-object.
static Register s10("object_keys_are_strings", [] {
  Value o = Value::object();
  CHECK(o.is_object());
  CHECK(bad(R"({"required":["a"]})", "{}"));
  CHECK(ok(R"({"required":["a"],"minProperties":3,"additionalProperties":false})", "[1]"));
  CHECK(ok(R"({"required":["a"],"propertyNames":false})", "\"s\""));
  CHECK(bad(R"({"propertyNames":false})", R"({"1":0})"));
});
// S11: a $dynamicRef behaves like $ref when no dynamic anchor applies, else
// uses the outermost dynamic-scope frame's anchor; no frame is an error.
static Register s11("dynamic_ref_lexical_or_dynamic", [] {
  // anchor is a plain $anchor: lexical, like $ref
  CHECK(ok(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", "1"));
  CHECK(bad(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", "\"s\""));
  // dynamic anchor, single frame: resolves to it
  CHECK(ok(R"({"$id":"https://e.com/a","$defs":{"d":{"$dynamicAnchor":"y","type":"null"}},"$dynamicRef":"#y"})",
           "null"));
  // a $dynamicRef to an anchor nothing defines does not resolve
  CHECK(static_cast<bool>(resolveErr(parse(R"({"$dynamicRef":"#nowhere"})"))));
});
// S12: validateDefaults validates each default against its own schema as
// root; Resolve runs it only with ValidateDefaults.
static Register s12("validate_defaults", [] {
  const char* s = R"({"properties":{"a":{"type":"integer","default":"x"}}})";
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(!resolveErr(parse(s)));
  CHECK(static_cast<bool>(resolveErr(parse(s), on)));
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":3}}})"), on));
  // the default's schema is its own root: an unevaluatedProperties sibling at
  // the outer root does not see it
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"default":{"q":1},"properties":{"q":{}}}},"unevaluatedProperties":false})"), on));
});
// S13: ApplyDefaults fills only missing non-required properties with a
// default; numPropertiesBounds is (len,len) for maps; validateDefaults
// rejects dynamic refs.
static Register s13("apply_defaults_bounds", [] {
  auto r = resolveOK(parse(R"({"required":["r"],"properties":{
     "a":{"default":1},"b":{"default":2},"r":{"default":3},"c":{}}})"));
  Value v = MustParse(R"({"b":"keep"})");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("a") && equalValue(*v.find("a"), Value(1)));
  CHECK(v.find("b") && equalValue(*v.find("b"), Value("keep")));
  CHECK(v.find("r") == nullptr);
  CHECK(v.find("c") == nullptr);
  CHECK(numPropertiesBounds(MustParse(R"({"a":1,"b":2})")) == std::make_pair(2, 2));
  CHECK(numPropertiesBounds(MustParse("{}")) == std::make_pair(0, 0));
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(parse(R"({"$id":"https://e.com/d","$defs":{"x":{"$dynamicAnchor":"n"}},
     "properties":{"a":{"$dynamicRef":"#n","default":1}}})"), on)));
});

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before) std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  return finish("jsonschema_schema_validation_test");
}
