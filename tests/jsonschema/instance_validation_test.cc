// Tests for unit u59cd9fe6fa, module SchemaInstanceValidation (internal/jsonschema/validate.go):
// one Register group per sentence of the module's "Source semantics", each
// added by the commit that implements that sentence.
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

[[maybe_unused]] static bool has(const Error& e, const std::string& sub) {
  if (!e) return false;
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
// V resolves schema and validates instance against it.
[[maybe_unused]] static Error V(const std::string& schema, const std::string& instance) {
  return resolveOK(parse(schema))->Validate(MustParse(instance));
}

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before) std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_instance_validation_test");
}

// Only schemas whose $schema is empty or the 2020-12 URI can be validated.
static Register version("$schema", [] {
  CHECK(!V(R"({"type":"integer"})", "1"));
  CHECK(!V(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})", "1"));
  CHECK(has(V(R"({"$schema":"http://json-schema.org/draft-07/schema#"})", "1"), "cannot validate version"));
  CHECK(has(V(R"({"$schema":"https://json-schema.org/draft/2019-09/schema"})", "{}"), "only " +
            std::string(draft202012)));
  // Defaults are validated under the same rule.
  ResolveOptions o;
  o.ValidateDefaults = true;
  CHECK(has(resolveErr(parse(R"({"$schema":"x","default":1})"), o), "cannot validate version"));
});

// type: the instance's JSON type must match; "integer" also satisfies "number".
static Register types("type", [] {
  CHECK(!V(R"({"type":"number"})", "3"));
  CHECK(!V(R"({"type":"number"})", "3.5"));
  CHECK(!V(R"({"type":"integer"})", "3.0"));  // an integral number is an integer
  CHECK(has(V(R"({"type":"integer"})", "3.5"), "type"));
  CHECK(has(V(R"({"type":"string"})", "null"), "has type \"null\""));
  CHECK(!V(R"({"type":["null","number"]})", "7"));
  CHECK(!V(R"({"type":["null","number"]})", "null"));
  CHECK(has(V(R"({"type":["null","integer"]})", "\"s\""), "type"));
  CHECK(has(V(R"({"type":["integer"]})", "1.25"), "type"));
  for (const char* t : {"object", "array", "boolean"})
    CHECK(V(std::string(R"({"type":")") + t + "\"}", "0"));
  CHECK(!V("{}", R"([1,{"a":null}])"));  // no type keyword: anything goes
});

// enum: nil means absent (accept); otherwise the instance must equal some
// element, so an empty enum rejects everything. const: must equal the value
// (a null const included).
static Register enumConst("enum and const", [] {
  CHECK(!V("{}", "1"));  // enum absent
  CHECK(has(V(R"({"enum":[]})", "1"), "enum"));
  CHECK(has(V(R"({"enum":[]})", "null"), "enum"));
  CHECK(!V(R"({"enum":[1,"a",null]})", "null"));
  CHECK(!V(R"({"enum":[1,"a",null]})", "1.0"));
  CHECK(!V(R"({"enum":[{"k":[1,2]}]})", R"({"k":[1,2]})"));
  CHECK(has(V(R"({"enum":[1,"a"]})", "2"), "does not equal any of the values"));
  // A schema built in code: an empty, non-nil Enum rejects; a nil one accepts.
  auto emptyEnum = std::make_shared<Schema>();
  emptyEnum->Enum.emplace();
  CHECK(has(resolveOK(emptyEnum)->Validate(Value(1)), "enum"));
  CHECK(!resolveOK(std::make_shared<Schema>())->Validate(Value(1)));
  // "enum": [] survives unmarshaling as present.
  CHECK(parse(R"({"enum":[]})")->Enum.has_value());
  CHECK(!parse("{}")->Enum.has_value());

  CHECK(!V(R"({"const":null})", "null"));
  CHECK(has(V(R"({"const":null})", "0"), "const"));
  CHECK(has(V(R"({"const":null})", "false"), "const"));
  CHECK(!V(R"({"const":{"a":[1]}})", R"({"a":[1]})"));
  CHECK(has(V(R"({"const":{"a":[1]}})", R"({"a":[2]})"), "const"));
  CHECK(!V(R"({"const":2})", "2.0"));
});

// Numeric keywords (multipleOf, minimum, maximum, exclusive bounds) apply only
// to numbers; string keywords only to strings, counting code points.
static Register bounds("numeric and string keywords", [] {
  const char* numeric = R"({"multipleOf":2,"minimum":5,"maximum":9,"exclusiveMinimum":4,"exclusiveMaximum":10})";
  CHECK(!V(numeric, "\"abc\""));  // not a number: ignored
  CHECK(!V(numeric, "[1]"));
  CHECK(!V(numeric, "6"));
  CHECK(has(V(numeric, "7"), "multipleOf"));
  CHECK(has(V(R"({"minimum":5})", "4.5"), "minimum"));
  CHECK(!V(R"({"minimum":5})", "5"));
  CHECK(has(V(R"({"maximum":5})", "5.5"), "maximum"));
  CHECK(!V(R"({"maximum":5})", "5"));
  CHECK(has(V(R"({"exclusiveMinimum":5})", "5"), "exclusiveMinimum"));
  CHECK(has(V(R"({"exclusiveMaximum":5})", "5"), "exclusiveMaximum"));
  CHECK(!V(R"({"multipleOf":0.1})", "0.3"));
  CHECK(has(V(R"({"multipleOf":0.1})", "0.35"), "multipleOf"));

  const char* str = R"({"minLength":2,"maxLength":3,"pattern":"^a"})";
  CHECK(!V(str, "1"));  // not a string: ignored
  CHECK(!V(str, "true"));
  CHECK(!V(str, "\"ab\""));
  CHECK(has(V(str, "\"a\""), "minLength"));
  CHECK(has(V(str, "\"abcd\""), "maxLength"));
  CHECK(has(V(str, "\"ba\""), "pattern"));
  // "é漢" is 5 bytes but 2 code points; "😀" is 4 bytes, 1 code point.
  CHECK(!V(R"({"maxLength":2})", "\"é漢\""));
  CHECK(has(V(R"({"minLength":3})", "\"é漢\""), "has length 2"));
  CHECK(!V(R"({"maxLength":1})", "\"😀\""));
});

// $ref validates against the referenced schema; a dynamic $dynamicRef
// validates against the target of the matching dynamic anchor in the
// outermost scope on the stack.
static Register dynamic("$ref and $dynamicRef", [] {
  const char* ref = R"({"$defs":{"pos":{"minimum":0}},"$ref":"#/$defs/pos","type":"integer"})";
  CHECK(!V(ref, "3"));
  CHECK(has(V(ref, "-1"), "minimum"));

  // The tree's children are nodes; validated through strict-tree, the
  // outermost "node" anchor is strict-tree's, so children are strict too.
  const char* tree = R"({"$id":"https://example.com/tree","$dynamicAnchor":"node","type":"object",
    "properties":{"data":true,"children":{"type":"array","items":{"$dynamicRef":"#node"}}}})";
  const std::string strict = std::string(R"({"$id":"https://example.com/strict-tree","$dynamicAnchor":"node",
    "$ref":"tree","unevaluatedProperties":false,"$defs":{"tree":)") + tree + "}}";
  CHECK(!V(tree, R"({"children":[{"daat":1}]})"));
  CHECK(!V(strict, R"({"children":[{"data":1,"children":[]}]})"));
  CHECK(has(V(strict, R"({"children":[{"daat":1}]})"), "unevaluatedProperties"));
  CHECK(has(V(strict, R"({"children":[{"children":[{"daat":1}]}]})"), "unevaluatedProperties"));
  CHECK(has(V(strict, R"({"daat":1})"), "unevaluatedProperties"));

  // A $dynamicRef whose fragment is not a dynamic anchor acts as $ref.
  const char* lexical = R"({"$defs":{"s":{"$anchor":"s","type":"string"}},"$dynamicRef":"#s"})";
  CHECK(!V(lexical, "\"x\""));
  CHECK(has(V(lexical, "1"), "type"));
});

// allOf needs every subschema, anyOf at least one (all are tried, for
// annotations), oneOf exactly one, not none; if selects then/else.
static Register logic("logic keywords", [] {
  const char* allOf = R"({"allOf":[{"type":"integer"},{"minimum":3}]})";
  CHECK(!V(allOf, "4"));
  CHECK(has(V(allOf, "2"), "allOf"));
  CHECK(has(V(allOf, "3.5"), "allOf"));

  const char* anyOf = R"({"anyOf":[{"type":"string"},{"minimum":3}]})";
  CHECK(!V(anyOf, "\"s\""));
  CHECK(!V(anyOf, "4"));
  CHECK(has(V(anyOf, "1"), "anyOf: did not validate against any"));
  // Both branches are tried: each contributes its evaluated properties.
  const char* anyAnn = R"({"anyOf":[{"properties":{"a":true}},{"properties":{"b":true}}],
                           "unevaluatedProperties":false})";
  CHECK(!V(anyAnn, R"({"a":1,"b":2})"));
  CHECK(has(V(anyAnn, R"({"a":1,"c":2})"), "unevaluatedProperties"));

  const char* oneOf = R"({"oneOf":[{"type":"integer"},{"minimum":0}]})";
  CHECK(!V(oneOf, "-1"));
  CHECK(!V(oneOf, "1.5"));
  CHECK(has(V(oneOf, "5"), "validated against both"));
  CHECK(has(V(oneOf, "-1.5"), "oneOf: did not validate against any"));

  CHECK(has(V(R"({"not":{"type":"string"}})", "\"x\""), "not"));
  CHECK(!V(R"({"not":{"type":"string"}})", "1"));
  // "not" contributes no annotations.
  CHECK(has(V(R"({"not":{"not":{"properties":{"a":true}}},"unevaluatedProperties":false})", R"({"a":1})"),
            "unevaluatedProperties"));

  const char* cond = R"({"if":{"type":"integer"},"then":{"minimum":0},"else":{"type":"string"}})";
  CHECK(!V(cond, "1"));
  CHECK(has(V(cond, "-1"), "minimum"));
  CHECK(!V(cond, "\"s\""));
  CHECK(has(V(cond, "true"), "type"));
  CHECK(!V(R"({"if":{"type":"integer"}})", "\"no then or else\""));
  CHECK(!V(R"({"if":{"type":"integer"},"then":{"minimum":0}})", "\"else absent\""));
});

// Arrays: prefixItems per position (shorter arrays are fine), items for the
// rest, contains with minContains (0 allows no match)/maxContains,
// min/maxItems, uniqueItems, and unevaluatedItems for items no keyword
// evaluated.
static Register arrays("array keywords", [] {
  const char* prefix = R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})";
  CHECK(!V(prefix, "[]"));
  CHECK(!V(prefix, "[1]"));
  CHECK(!V(prefix, R"([1,"a",true])"));
  CHECK(has(V(prefix, R"(["a"])"), "prefixItems"));
  const char* rest = R"({"prefixItems":[{"type":"integer"}],"items":{"type":"string"}})";
  CHECK(!V(rest, R"([1,"a","b"])"));
  CHECK(has(V(rest, "[1,2]"), "items"));

  CHECK(!V(R"({"contains":{"type":"string"},"minContains":0})", "[1,2]"));
  CHECK(has(V(R"({"contains":{"type":"string"}})", "[1]"), "contains"));
  CHECK(has(V(R"({"contains":{"type":"string"},"minContains":2})", R"(["a",1])"), "minContains"));
  CHECK(!V(R"({"contains":{"type":"string"},"minContains":2})", R"(["a","b"])"));
  CHECK(has(V(R"({"contains":{"type":"string"},"maxContains":1})", R"(["a","b"])"), "maxContains"));
  CHECK(!V(R"({"minContains":5})", "[]"));  // without contains, ignored

  CHECK(has(V(R"({"minItems":2})", "[1]"), "minItems"));
  CHECK(has(V(R"({"maxItems":1})", "[1,2]"), "maxItems"));
  CHECK(has(V(R"({"uniqueItems":true})", "[1,1.0]"), "uniqueItems"));
  CHECK(has(V(R"({"uniqueItems":true})", R"([{"a":[1]},{"a":[1]}])"), "uniqueItems"));
  CHECK(!V(R"({"uniqueItems":true})", R"([1,"1",true,null,[1]])"));
  CHECK(!V(R"({"uniqueItems":false})", "[1,1]"));
  CHECK(!V(R"({"minItems":3,"maxItems":0,"uniqueItems":true})", "\"not an array\""));

  CHECK(!V(R"({"prefixItems":[true],"unevaluatedItems":false})", "[1]"));
  CHECK(has(V(R"({"prefixItems":[true],"unevaluatedItems":false})", "[1,2]"), "unevaluatedItems"));
  CHECK(!V(R"({"items":true,"unevaluatedItems":false})", "[1,2]"));
  const char* viaContains = R"({"contains":{"type":"string"},"unevaluatedItems":{"type":"integer"}})";
  CHECK(!V(viaContains, R"(["a",1,"b"])"));
  CHECK(has(V(viaContains, R"(["a",true])"), "unevaluatedItems"));
  const char* inPlace = R"({"allOf":[{"prefixItems":[true,true]}],"unevaluatedItems":false})";
  CHECK(!V(inPlace, "[1,2]"));
  CHECK(has(V(inPlace, "[1,2,3]"), "unevaluatedItems"));
});

// Objects: properties, patternProperties (compiled regexps),
// additionalProperties for the rest, propertyNames, min/maxProperties,
// required, dependentRequired, dependentSchemas, and unevaluatedProperties for
// properties not evaluated here or by in-place subschemas.
static Register objects("object keywords", [] {
  CHECK(has(V(R"({"properties":{"a":{"type":"integer"}}})", R"({"a":"s"})"), "property a"));
  CHECK(!V(R"({"properties":{"a":{"type":"integer"}}})", R"({"b":"s"})"));
  const char* pat = R"({"patternProperties":{"^x-":{"type":"integer"},"y$":{"minimum":0}}})";
  CHECK(!V(pat, R"({"x-a":1,"zy":2,"q":"s"})"));
  CHECK(has(V(pat, R"({"x-a":"s"})"), "patternProperties: x-a"));
  CHECK(has(V(pat, R"({"x-y":-1})"), "patternProperties: x-y"));  // matches both
  const char* addl = R"({"properties":{"a":true},"patternProperties":{"^b":true},"additionalProperties":false})";
  CHECK(!V(addl, R"({"a":1,"bb":2})"));
  CHECK(has(V(addl, R"({"c":1})"), "additionalProperties: c"));
  CHECK(has(V(R"({"propertyNames":{"maxLength":2}})", R"({"abc":1})"), "propertyNames"));
  CHECK(!V(R"({"propertyNames":{"maxLength":2}})", R"({"ab":1})"));
  CHECK(has(V(R"({"minProperties":2})", R"({"a":1})"), "minProperties"));
  CHECK(has(V(R"({"maxProperties":1})", R"({"a":1,"b":2})"), "maxProperties"));
  CHECK(has(V(R"({"required":["a","b"]})", R"({"a":1})"), "missing property \"b\""));
  CHECK(!V(R"({"required":["a"]})", R"({"a":null})"));
  CHECK(has(V(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1})"), "dependentRequired"));
  CHECK(!V(R"({"dependentRequired":{"a":["b"]}})", R"({"c":1})"));
  CHECK(has(V(R"({"dependentSchemas":{"a":{"required":["c"]}}})", R"({"a":1})"), "dependentSchemas"));
  CHECK(!V(R"({"dependentSchemas":{"a":{"required":["c"]}}})", R"({"b":1})"));
  CHECK(!V(R"({"required":["a"],"minProperties":9,"additionalProperties":false})", "[1]"));  // not an object

  const char* unev = R"({"properties":{"a":true},"unevaluatedProperties":false})";
  CHECK(!V(unev, R"({"a":1})"));
  CHECK(has(V(unev, R"({"a":1,"b":2})"), "unevaluatedProperties: b"));
  // In-place subschemas (allOf, dependentSchemas, $ref) count; nested ones do not.
  CHECK(!V(R"({"allOf":[{"properties":{"b":true}}],"properties":{"a":true},"unevaluatedProperties":false})",
           R"({"a":1,"b":2})"));
  CHECK(!V(R"({"dependentSchemas":{"a":{"properties":{"b":true}}},"properties":{"a":true},"unevaluatedProperties":false})",
           R"({"a":1,"b":2})"));
  CHECK(!V(R"({"$defs":{"d":{"properties":{"b":true}}},"$ref":"#/$defs/d","unevaluatedProperties":false})",
           R"({"b":2})"));
  CHECK(has(V(R"({"properties":{"o":{"properties":{"b":true}}},"unevaluatedProperties":false})", R"({"o":{},"b":1})"),
            "unevaluatedProperties: b"));
  CHECK(!V(R"({"unevaluatedProperties":{"type":"integer"}})", R"({"a":1})"));
});

// Struct instances: zero optional fields may count as absent; minProperties is
// checked against the upper bound and maxProperties against the lower bound.
static Register structs("struct instances", [] {
  StructType t{"u59cd9fe6fa_T", {{"A", "a"}, {"B", "b,omitempty"}, {"C", "c,omitempty"}, {"D", "-"}, {"E", ""}}};
  auto props = structPropertiesOf(t);
  CHECK(props.size() == 4);  // D is skipped; E keeps its field name
  CHECK(props.count("E") == 1 && !props.at("E").omitEmpty && props.at("b").omitEmpty);
  // a and E always appear; b and c are optional, but c is required.
  auto bounds = numPropertiesBounds(t, [](const std::string& p) { return p == "c"; });
  CHECK(bounds.first == 3 && bounds.second == 4);
  auto noReq = numPropertiesBounds(t, nullptr);
  CHECK(noReq.first == 2 && noReq.second == 4);

  Schema s;
  s.MinProperties = 4;  // reachable: all four can be present
  CHECK(!checkNumProperties(s, noReq));
  s.MinProperties = 5;
  CHECK(has(checkNumProperties(s, noReq), "minProperties: object has 4 properties"));
  Schema m;
  m.MaxProperties = 2;  // reachable: the optional fields can be zero
  CHECK(!checkNumProperties(m, noReq));
  m.MaxProperties = 1;
  CHECK(has(checkNumProperties(m, noReq), "maxProperties: object has 2 properties"));
  // A map has one count, used for both bounds.
  CHECK(numPropertiesBounds(MustParse(R"({"x":1,"y":2})")) == std::make_pair(2, 2));
  CHECK(has(V(R"({"maxProperties":1})", R"({"x":1,"y":2})"), "maxProperties: object has 2"));
});

// ApplyDefaults fills missing, non-required map properties from their
// subschema's default.
static Register defaults("ApplyDefaults", [] {
  auto r = resolveOK(parse(R"({"properties":{"a":{"default":1},"b":{"default":2},
    "c":{"default":3},"d":{},"e":{"default":{"k":[null]}}},"required":["c"]})"));
  Value inst = MustParse(R"({"b":5})");
  CHECK(!r->ApplyDefaults(&inst));
  CHECK(Equal(inst, MustParse(R"({"b":5,"a":1,"e":{"k":[null]}})")));  // b kept; c required; d no default
  CHECK(inst.find("c") == nullptr && inst.find("d") == nullptr);
  // Applying again changes nothing.
  Value again = inst;
  CHECK(!r->ApplyDefaults(&again));
  CHECK(Equal(again, inst));
  // A present null is not missing.
  Value withNull = MustParse(R"({"a":null})");
  CHECK(!r->ApplyDefaults(&withNull));
  CHECK(withNull.find("a")->is_null());
  // Non-map instances are left alone; a nil instance is an error.
  Value n(3);
  CHECK(!r->ApplyDefaults(&n));
  CHECK(Equal(n, Value(3)));
  CHECK(has(r->ApplyDefaults(nullptr), "nil instance"));
});
