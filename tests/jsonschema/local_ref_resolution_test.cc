// Tests for unit u05ef70e253, module LocalRefResolution
// (internal/jsonschema/resolve.go, json_pointer.go, schema.go, validate.go and
// the draft2020-12 ref.json suite): `$ref` resolution within one document set.
// One section per sentence of the module's "Source semantics"; one Register
// group per theorem of LocalRefResolution.lean (94 groups). Schemas and
// instances are the theory's own J terms written as JSON.
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/json_pointer.h"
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

// `docs` of the theory: the draft 2020-12 metaschema and its vocabularies,
// supplied by the loader under their retrieval URIs.
static const std::map<std::string, std::string>& remotes() {
  static const std::map<std::string, std::string> m = {
    {"https://json-schema.org/draft/2020-12/schema",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/schema","$vocabulary":{"https://json-schema.org/draft/2020-12/vocab/core":true,"https://json-schema.org/draft/2020-12/vocab/applicator":true,"https://json-schema.org/draft/2020-12/vocab/unevaluated":true,"https://json-schema.org/draft/2020-12/vocab/validation":true,"https://json-schema.org/draft/2020-12/vocab/meta-data":true,"https://json-schema.org/draft/2020-12/vocab/format-annotation":true,"https://json-schema.org/draft/2020-12/vocab/content":true},"$dynamicAnchor":"meta","title":"Core and Validation specifications meta-schema","allOf":[{"$ref":"meta/core"},{"$ref":"meta/applicator"},{"$ref":"meta/unevaluated"},{"$ref":"meta/validation"},{"$ref":"meta/meta-data"},{"$ref":"meta/format-annotation"},{"$ref":"meta/content"}],"type":["object","boolean"],"$comment":"This meta-schema also defines keywords that have appeared in previous drafts in order to prevent incompatible extensions as they remain in common use.","properties":{"definitions":{"$comment":"\"definitions\" has been replaced by \"$defs\".","type":"object","additionalProperties":{"$dynamicRef":"#meta"},"deprecated":true,"default":{}},"dependencies":{"$comment":"\"dependencies\" has been split and replaced by \"dependentSchemas\" and \"dependentRequired\" in order to serve their differing semantics.","type":"object","additionalProperties":{"anyOf":[{"$dynamicRef":"#meta"},{"$ref":"meta/validation#/$defs/stringArray"}]},"deprecated":true,"default":{}},"$recursiveAnchor":{"$comment":"\"$recursiveAnchor\" has been replaced by \"$dynamicAnchor\".","$ref":"meta/core#/$defs/anchorString","deprecated":true},"$recursiveRef":{"$comment":"\"$recursiveRef\" has been replaced by \"$dynamicRef\".","$ref":"meta/core#/$defs/uriReferenceString","deprecated":true}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/core",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/core","$dynamicAnchor":"meta","title":"Core vocabulary meta-schema","type":["object","boolean"],"properties":{"$id":{"$ref":"#/$defs/uriReferenceString","$comment":"Non-empty fragments not allowed.","pattern":"^[^#]*#?$"},"$schema":{"$ref":"#/$defs/uriString"},"$ref":{"$ref":"#/$defs/uriReferenceString"},"$anchor":{"$ref":"#/$defs/anchorString"},"$dynamicRef":{"$ref":"#/$defs/uriReferenceString"},"$dynamicAnchor":{"$ref":"#/$defs/anchorString"},"$vocabulary":{"type":"object","propertyNames":{"$ref":"#/$defs/uriString"},"additionalProperties":{"type":"boolean"}},"$comment":{"type":"string"},"$defs":{"type":"object","additionalProperties":{"$dynamicRef":"#meta"}}},"$defs":{"anchorString":{"type":"string","pattern":"^[A-Za-z_][-A-Za-z0-9._]*$"},"uriString":{"type":"string","format":"uri"},"uriReferenceString":{"type":"string","format":"uri-reference"}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/applicator",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/applicator","$dynamicAnchor":"meta","title":"Applicator vocabulary meta-schema","type":["object","boolean"],"properties":{"prefixItems":{"$ref":"#/$defs/schemaArray"},"items":{"$dynamicRef":"#meta"},"contains":{"$dynamicRef":"#meta"},"additionalProperties":{"$dynamicRef":"#meta"},"properties":{"type":"object","additionalProperties":{"$dynamicRef":"#meta"},"default":{}},"patternProperties":{"type":"object","additionalProperties":{"$dynamicRef":"#meta"},"propertyNames":{"format":"regex"},"default":{}},"dependentSchemas":{"type":"object","additionalProperties":{"$dynamicRef":"#meta"},"default":{}},"propertyNames":{"$dynamicRef":"#meta"},"if":{"$dynamicRef":"#meta"},"then":{"$dynamicRef":"#meta"},"else":{"$dynamicRef":"#meta"},"allOf":{"$ref":"#/$defs/schemaArray"},"anyOf":{"$ref":"#/$defs/schemaArray"},"oneOf":{"$ref":"#/$defs/schemaArray"},"not":{"$dynamicRef":"#meta"}},"$defs":{"schemaArray":{"type":"array","minItems":1,"items":{"$dynamicRef":"#meta"}}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/unevaluated",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/unevaluated","$dynamicAnchor":"meta","title":"Unevaluated applicator vocabulary meta-schema","type":["object","boolean"],"properties":{"unevaluatedItems":{"$dynamicRef":"#meta"},"unevaluatedProperties":{"$dynamicRef":"#meta"}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/validation",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/validation","$dynamicAnchor":"meta","title":"Validation vocabulary meta-schema","type":["object","boolean"],"properties":{"type":{"anyOf":[{"$ref":"#/$defs/simpleTypes"},{"type":"array","items":{"$ref":"#/$defs/simpleTypes"},"minItems":1,"uniqueItems":true}]},"const":true,"enum":{"type":"array","items":true},"multipleOf":{"type":"number","exclusiveMinimum":0},"maximum":{"type":"number"},"exclusiveMaximum":{"type":"number"},"minimum":{"type":"number"},"exclusiveMinimum":{"type":"number"},"maxLength":{"$ref":"#/$defs/nonNegativeInteger"},"minLength":{"$ref":"#/$defs/nonNegativeIntegerDefault0"},"pattern":{"type":"string","format":"regex"},"maxItems":{"$ref":"#/$defs/nonNegativeInteger"},"minItems":{"$ref":"#/$defs/nonNegativeIntegerDefault0"},"uniqueItems":{"type":"boolean","default":false},"maxContains":{"$ref":"#/$defs/nonNegativeInteger"},"minContains":{"$ref":"#/$defs/nonNegativeInteger","default":1},"maxProperties":{"$ref":"#/$defs/nonNegativeInteger"},"minProperties":{"$ref":"#/$defs/nonNegativeIntegerDefault0"},"required":{"$ref":"#/$defs/stringArray"},"dependentRequired":{"type":"object","additionalProperties":{"$ref":"#/$defs/stringArray"}}},"$defs":{"nonNegativeInteger":{"type":"integer","minimum":0},"nonNegativeIntegerDefault0":{"$ref":"#/$defs/nonNegativeInteger","default":0},"simpleTypes":{"enum":["array","boolean","integer","null","number","object","string"]},"stringArray":{"type":"array","items":{"type":"string"},"uniqueItems":true,"default":[]}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/meta-data",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/meta-data","$dynamicAnchor":"meta","title":"Meta-data vocabulary meta-schema","type":["object","boolean"],"properties":{"title":{"type":"string"},"description":{"type":"string"},"default":true,"deprecated":{"type":"boolean","default":false},"readOnly":{"type":"boolean","default":false},"writeOnly":{"type":"boolean","default":false},"examples":{"type":"array","items":true}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/format-annotation",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/format-annotation","$dynamicAnchor":"meta","title":"Format vocabulary meta-schema for annotation results","type":["object","boolean"],"properties":{"format":{"type":"string"}}})J"},
    {"https://json-schema.org/draft/2020-12/meta/content",
     R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://json-schema.org/draft/2020-12/meta/content","$dynamicAnchor":"meta","title":"Content vocabulary meta-schema","type":["object","boolean"],"properties":{"contentEncoding":{"type":"string"},"contentMediaType":{"type":"string"},"contentSchema":{"$dynamicRef":"#meta"}}})J"},
  };
  return m;
}

static Error loadRemote(const std::string& uri, SchemaPtr* out) {
  auto it = remotes().find(uri);
  if (it == remotes().end()) return Error("no remote document " + uri);
  *out = parse(it->second);
  return Error();
}

// valid docs s x: resolve s with the metaschema loader and validate x.
static bool valid(const std::string& schema, const std::string& instance) {
  ResolveOptions o;
  o.loader = loadRemote;
  std::unique_ptr<Resolved> r;
  Error e = Resolve(parse(schema), o, &r);
  if (e) { std::fprintf(stderr, "resolve %s: %s\n", schema.c_str(), e.message.c_str()); return false; }
  return !r->Validate(MustParse(instance));
}

// ptrTokens frag: percent-decode the fragment, then parseJSONPointer.
using Toks = std::vector<std::string>;
[[maybe_unused]] static Toks ptrTokens(const std::string& frag) {
  Toks segs;
  Error e = parseJSONPointer(percentDecode(frag), &segs);
  if (e) return Toks{"<error: " + e.message + ">"};
  return segs;
}

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before) std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_local_ref_resolution_test");
}

// --------------------------------------------------------------------------
// laws. General laws: true accepts and false rejects every instance; a fragment-only reference keeps the base document; an empty reference is the base without its fragment; numbers compare by value.
static const char g9[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"#/$defs/bool","$defs":{"bool":true}})J";
static const char g10[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"#/$defs/bool","$defs":{"bool":false}})J";
static Register ev_true("ev_true", [] {
  for (const char* x : {"1", "\"a\"", "null", "[1]", "{\"a\":1}", "true", "false"}) CHECK(valid("true", x));
});
static Register ev_false("ev_false", [] {
  for (const char* x : {"1", "\"a\"", "null", "[1]", "{\"a\":1}", "true", "false"}) CHECK(!valid("false", x));
});
static Register resolve_fragment("resolve_fragment", [] {
  for (const char* b : {"http://x/a.json", "http://x/a.json#f", "urn:a:b", "file:///c:/d.json#/x"}) {
    std::string sb = b; std::string stripped = sb.substr(0, sb.find('#'));
    for (const char* r : {"#", "#/$defs/a", "#foo"}) CHECK(resolveURI(b, r) == stripped + r);
  }
});
static Register resolve_empty("resolve_empty", [] {
  for (const char* b : {"http://x/a.json", "http://x/a.json#f", "urn:a:b#/x", "file:///d.json"}) {
    std::string sb = b;
    CHECK(resolveURI(b, "") == sb.substr(0, sb.find('#')));
  }
});
static Register numEq_scaled("numEq_scaled", [] {
  CHECK(Equal(MustParse("1.0"), MustParse("1")));
  CHECK(Equal(MustParse("1.00"), MustParse("1")));
});
static Register g9_t0_any_value_is_valid("g9_t0_any_value_is_valid", [] { CHECK(valid(g9, R"J("foo")J")); });
static Register g10_t0_any_value_is_invalid("g10_t0_any_value_is_invalid", [] { CHECK(!valid(g10, R"J("foo")J")); });

// --------------------------------------------------------------------------
// s01. `#` refers to the root and recursion through it validates nested instances.
static const char g0[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","properties":{"foo":{"$ref":"#"}},"additionalProperties":false})J";
static Register g0_t0_match("g0_t0_match", [] { CHECK(valid(g0, R"J({"foo":false})J")); });
static Register g0_t1_recursive_match("g0_t1_recursive_match", [] { CHECK(valid(g0, R"J({"foo":{"foo":false}})J")); });
static Register g0_t2_mismatch("g0_t2_mismatch", [] { CHECK(!valid(g0, R"J({"bar":false})J")); });
static Register g0_t3_recursive_mismatch("g0_t3_recursive_mismatch", [] { CHECK(!valid(g0, R"J({"foo":{"bar":false}})J")); });

// --------------------------------------------------------------------------
// s02. JSON-pointer fragments navigate objects by key and arrays by index.
static const char g1[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","properties":{"foo":{"type":"integer"},"bar":{"$ref":"#/properties/foo"}}})J";
static const char g2[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","prefixItems":[{"type":"integer"},{"$ref":"#/prefixItems/0"}]})J";
static const char g4[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$defs":{"a":{"type":"integer"},"b":{"$ref":"#/$defs/a"},"c":{"$ref":"#/$defs/b"}},"$ref":"#/$defs/c"})J";
static Register g1_t0_match("g1_t0_match", [] { CHECK(valid(g1, R"J({"bar":3})J")); });
static Register g1_t1_mismatch("g1_t1_mismatch", [] { CHECK(!valid(g1, R"J({"bar":true})J")); });
static Register g2_t0_match_array("g2_t0_match_array", [] { CHECK(valid(g2, R"J([1,2])J")); });
static Register g2_t1_mismatch_array("g2_t1_mismatch_array", [] { CHECK(!valid(g2, R"J([1,"foo"])J")); });
static Register g4_t0_nested_ref_valid("g4_t0_nested_ref_valid", [] { CHECK(valid(g4, R"J(5)J")); });
static Register g4_t1_nested_ref_invalid("g4_t1_nested_ref_invalid", [] { CHECK(!valid(g4, R"J("a")J")); });

// --------------------------------------------------------------------------
// s03. Pointer tokens are percent-decoded and then ~1/~0 unescaped.
static const char g3[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$defs":{"tilde~field":{"type":"integer"},"slash/field":{"type":"integer"},"percent%field":{"type":"integer"}},"properties":{"tilde":{"$ref":"#/$defs/tilde~0field"},"slash":{"$ref":"#/$defs/slash~1field"},"percent":{"$ref":"#/$defs/percent%25field"}}})J";
static const char g12[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","properties":{"foo\"bar":{"$ref":"#/$defs/foo%22bar"}},"$defs":{"foo\"bar":{"type":"number"}}})J";
static Register ptr_tilde("ptr_tilde", [] {
  CHECK(ptrTokens("/$defs/tilde~0field") == Toks{"$defs", "tilde~field"});
});
static Register ptr_slash("ptr_slash", [] {
  CHECK(ptrTokens("/$defs/slash~1field") == Toks{"$defs", "slash/field"});
});
static Register ptr_percent("ptr_percent", [] {
  CHECK(ptrTokens("/$defs/percent%25field") == Toks{"$defs", "percent%field"});
});
static Register ptr_quote("ptr_quote", [] {
  CHECK(ptrTokens("/$defs/foo%22bar") == Toks{"$defs", "foo\"bar"});
});
static Register g3_t0_slash_invalid("g3_t0_slash_invalid", [] { CHECK(!valid(g3, R"J({"slash":"aoeu"})J")); });
static Register g3_t1_tilde_invalid("g3_t1_tilde_invalid", [] { CHECK(!valid(g3, R"J({"tilde":"aoeu"})J")); });
static Register g3_t2_percent_invalid("g3_t2_percent_invalid", [] { CHECK(!valid(g3, R"J({"percent":"aoeu"})J")); });
static Register g3_t3_slash_valid("g3_t3_slash_valid", [] { CHECK(valid(g3, R"J({"slash":123})J")); });
static Register g3_t4_tilde_valid("g3_t4_tilde_valid", [] { CHECK(valid(g3, R"J({"tilde":123})J")); });
static Register g3_t5_percent_valid("g3_t5_percent_valid", [] { CHECK(valid(g3, R"J({"percent":123})J")); });
static Register g12_t0_object_with_numbers_is_valid("g12_t0_object_with_numbers_is_valid", [] { CHECK(valid(g12, R"J({"foo\"bar":1})J")); });
static Register g12_t1_object_with_strings_is_invalid("g12_t1_object_with_strings_is_invalid", [] { CHECK(!valid(g12, R"J({"foo\"bar":"1"})J")); });

// --------------------------------------------------------------------------
// s04. Empty pointer tokens select members named by the empty string.
static const char g34[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$defs":{"":{"$defs":{"":{"type":"number"}}}},"allOf":[{"$ref":"#/$defs//$defs/"}]})J";
static Register ptr_empty_tokens("ptr_empty_tokens", [] {
  CHECK(ptrTokens("/$defs//$defs/") == Toks{"$defs", "", "$defs", ""});
});
static Register g34_t0_number_is_valid("g34_t0_number_is_valid", [] { CHECK(valid(g34, R"J(1)J")); });
static Register g34_t1_non_number_is_invalid("g34_t1_non_number_is_invalid", [] { CHECK(!valid(g34, R"J("a")J")); });

// --------------------------------------------------------------------------
// s05. `$ref` is an applicator evaluated alongside its sibling keywords.
static const char g5[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$defs":{"reffed":{"type":"array"}},"properties":{"foo":{"$ref":"#/$defs/reffed","maxItems":2}}})J";
static const char g7[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","properties":{"$ref":{"type":"string"}}})J";
static const char g8[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","properties":{"$ref":{"$ref":"#/$defs/is-string"}},"$defs":{"is-string":{"type":"string"}}})J";
static Register g5_t0_ref_valid_maxitems_valid("g5_t0_ref_valid_maxitems_valid", [] { CHECK(valid(g5, R"J({"foo":[]})J")); });
static Register g5_t1_ref_valid_maxitems_invalid("g5_t1_ref_valid_maxitems_invalid", [] { CHECK(!valid(g5, R"J({"foo":[1,2,3]})J")); });
static Register g5_t2_ref_invalid("g5_t2_ref_invalid", [] { CHECK(!valid(g5, R"J({"foo":"string"})J")); });
static Register g7_t0_property_named_ref_valid("g7_t0_property_named_ref_valid", [] { CHECK(valid(g7, R"J({"$ref":"a"})J")); });
static Register g7_t1_property_named_ref_invalid("g7_t1_property_named_ref_invalid", [] { CHECK(!valid(g7, R"J({"$ref":2})J")); });
static Register g8_t0_property_named_ref_valid("g8_t0_property_named_ref_valid", [] { CHECK(valid(g8, R"J({"$ref":"a"})J")); });
static Register g8_t1_property_named_ref_invalid("g8_t1_property_named_ref_invalid", [] { CHECK(!valid(g8, R"J({"$ref":2})J")); });

// --------------------------------------------------------------------------
// s06. A referenced schema is evaluated in its own scope and does not see sibling annotations.
static const char g13[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$defs":{"A":{"unevaluatedProperties":false}},"properties":{"prop1":{"type":"string"}},"$ref":"#/$defs/A"})J";
static Register g13_t0_referenced_subschema_doesn_t_see_annotations_from_properties("g13_t0_referenced_subschema_doesn_t_see_annotations_from_properties", [] { CHECK(!valid(g13, R"J({"prop1":"match"})J")); });

// --------------------------------------------------------------------------
// s07. Values inside `enum` are data and their `$ref` members are never resolved.
static const char g14[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$defs":{"a_string":{"type":"string"}},"enum":[{"$ref":"#/$defs/a_string"}]})J";
static Register g14_t0_do_not_evaluate_the_ref_inside_the_enum_matching_any_string("g14_t0_do_not_evaluate_the_ref_inside_the_enum_matching_any_string", [] { CHECK(!valid(g14, R"J("this is a string")J")); });
static Register g14_t1_do_not_evaluate_the_ref_inside_the_enum_definition_exact_mat("g14_t1_do_not_evaluate_the_ref_inside_the_enum_definition_exact_mat", [] { CHECK(!valid(g14, R"J({"type":"string"})J")); });
static Register g14_t2_match_the_enum_exactly("g14_t2_match_the_enum_exactly", [] { CHECK(valid(g14, R"J({"$ref":"#/$defs/a_string"})J")); });

// --------------------------------------------------------------------------
// s08. A relative `$id` is resolved against the nearest enclosing base.
static const char g11[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"http://localhost:1234/draft2020-12/tree","description":"tree of nodes","type":"object","properties":{"meta":{"type":"string"},"nodes":{"type":"array","items":{"$ref":"node"}}},"required":["meta","nodes"],"$defs":{"node":{"$id":"http://localhost:1234/draft2020-12/node","description":"node","type":"object","properties":{"value":{"type":"number"},"subtree":{"$ref":"tree"}},"required":["value"]}}})J";
static const char g15[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"http://example.com/schema-relative-uri-defs1.json","properties":{"foo":{"$id":"schema-relative-uri-defs2.json","$defs":{"inner":{"properties":{"bar":{"type":"string"}}}},"$ref":"#/$defs/inner"}},"$ref":"schema-relative-uri-defs2.json"})J";
static const char g16[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"http://example.com/schema-refs-absolute-uris-defs1.json","properties":{"foo":{"$id":"http://example.com/schema-refs-absolute-uris-defs2.json","$defs":{"inner":{"properties":{"bar":{"type":"string"}}}},"$ref":"#/$defs/inner"}},"$ref":"schema-refs-absolute-uris-defs2.json"})J";
static const char g17[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"http://example.com/a.json","$defs":{"x":{"$id":"http://example.com/b/c.json","not":{"$defs":{"y":{"$id":"d.json","type":"number"}}}}},"allOf":[{"$ref":"http://example.com/b/d.json"}]})J";
static Register resolve_nearest_parent("resolve_nearest_parent", [] {
  CHECK(resolveURI("http://example.com/b/c.json", "d.json") == "http://example.com/b/d.json");
});
static Register resolve_sibling("resolve_sibling", [] {
  CHECK(resolveURI("http://localhost:1234/draft2020-12/node", "tree") == "http://localhost:1234/draft2020-12/tree");
});
static Register g11_t0_valid_tree("g11_t0_valid_tree", [] { CHECK(valid(g11, R"J({"meta":"root","nodes":[{"value":1,"subtree":{"meta":"child","nodes":[{"value":1.1},{"value":1.2}]}},{"value":2,"subtree":{"meta":"child","nodes":[{"value":2.1},{"value":2.2}]}}]})J")); });
static Register g11_t1_invalid_tree("g11_t1_invalid_tree", [] { CHECK(!valid(g11, R"J({"meta":"root","nodes":[{"value":1,"subtree":{"meta":"child","nodes":[{"value":"string is invalid"},{"value":1.2}]}},{"value":2,"subtree":{"meta":"child","nodes":[{"value":2.1},{"value":2.2}]}}]})J")); });
static Register g15_t0_invalid_on_inner_field("g15_t0_invalid_on_inner_field", [] { CHECK(!valid(g15, R"J({"foo":{"bar":1},"bar":"a"})J")); });
static Register g15_t1_invalid_on_outer_field("g15_t1_invalid_on_outer_field", [] { CHECK(!valid(g15, R"J({"foo":{"bar":"a"},"bar":1})J")); });
static Register g15_t2_valid_on_both_fields("g15_t2_valid_on_both_fields", [] { CHECK(valid(g15, R"J({"foo":{"bar":"a"},"bar":"a"})J")); });
static Register g16_t0_invalid_on_inner_field("g16_t0_invalid_on_inner_field", [] { CHECK(!valid(g16, R"J({"foo":{"bar":1},"bar":"a"})J")); });
static Register g16_t1_invalid_on_outer_field("g16_t1_invalid_on_outer_field", [] { CHECK(!valid(g16, R"J({"foo":{"bar":"a"},"bar":1})J")); });
static Register g16_t2_valid_on_both_fields("g16_t2_valid_on_both_fields", [] { CHECK(valid(g16, R"J({"foo":{"bar":"a"},"bar":"a"})J")); });
static Register g17_t0_number_is_valid("g17_t0_number_is_valid", [] { CHECK(valid(g17, R"J(1)J")); });
static Register g17_t1_non_number_is_invalid("g17_t1_non_number_is_invalid", [] { CHECK(!valid(g17, R"J("a")J")); });

// --------------------------------------------------------------------------
// s09. `$id` is applied before `$ref` resolves.
static const char g18[] = R"J({"$comment":"$id must be evaluated before $ref to get the proper $ref destination","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://example.com/draft2020-12/ref-and-id1/base.json","$ref":"int.json","$defs":{"bigint":{"$comment":"canonical uri: https://example.com/ref-and-id1/int.json","$id":"int.json","maximum":10},"smallint":{"$comment":"canonical uri: https://example.com/ref-and-id1-int.json","$id":"/draft2020-12/ref-and-id1-int.json","maximum":2}}})J";
static Register resolve_id_before_ref("resolve_id_before_ref", [] {
  CHECK(resolveURI("https://example.com/draft2020-12/ref-and-id1/base.json", "int.json") == "https://example.com/draft2020-12/ref-and-id1/int.json");
});
static Register g18_t0_data_is_valid_against_first_definition("g18_t0_data_is_valid_against_first_definition", [] { CHECK(valid(g18, R"J(5)J")); });
static Register g18_t1_data_is_invalid_against_first_definition("g18_t1_data_is_invalid_against_first_definition", [] { CHECK(!valid(g18, R"J(50)J")); });

// --------------------------------------------------------------------------
// s10. Plain-name fragments resolve to `$anchor` in the same resource, not in embedded resources.
static const char g19[] = R"J({"$comment":"$id must be evaluated before $ref to get the proper $ref destination","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"https://example.com/draft2020-12/ref-and-id2/base.json","$ref":"#bigint","$defs":{"bigint":{"$comment":"canonical uri: /ref-and-id2/base.json#/$defs/bigint; another valid uri for this location: /ref-and-id2/base.json#bigint","$anchor":"bigint","maximum":10},"smallint":{"$comment":"canonical uri: https://example.com/ref-and-id2#/$defs/smallint; another valid uri for this location: https://example.com/ref-and-id2/#bigint","$id":"https://example.com/draft2020-12/ref-and-id2/","$anchor":"bigint","maximum":2}}})J";
static Register g19_t0_data_is_valid_against_first_definition("g19_t0_data_is_valid_against_first_definition", [] { CHECK(valid(g19, R"J(5)J")); });
static Register g19_t1_data_is_invalid_against_first_definition("g19_t1_data_is_invalid_against_first_definition", [] { CHECK(!valid(g19, R"J(50)J")); });

// --------------------------------------------------------------------------
// s11. URNs are absolute base URIs and fragments resolve against them.
static const char g20[] = R"J({"$comment":"URIs do not have to have HTTP(s) schemes","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed","minimum":30,"properties":{"foo":{"$ref":"urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed"}}})J";
static const char g21[] = R"J({"$comment":"URIs do not have to have HTTP(s) schemes","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:uuid:deadbeef-1234-00ff-ff00-4321feebdaed","properties":{"foo":{"$ref":"#/$defs/bar"}},"$defs":{"bar":{"type":"string"}}})J";
static const char g22[] = R"J({"$comment":"RFC 8141 §2.2","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:example:1/406/47452/2","properties":{"foo":{"$ref":"#/$defs/bar"}},"$defs":{"bar":{"type":"string"}}})J";
static const char g23[] = R"J({"$comment":"RFC 8141 §2.3.1","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:example:foo-bar-baz-qux?+CCResolve:cc=uk","properties":{"foo":{"$ref":"#/$defs/bar"}},"$defs":{"bar":{"type":"string"}}})J";
static const char g24[] = R"J({"$comment":"RFC 8141 §2.3.2","$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:example:weather?=op=map&lat=39.56&lon=-104.85&datetime=1969-07-21T02:56:15Z","properties":{"foo":{"$ref":"#/$defs/bar"}},"$defs":{"bar":{"type":"string"}}})J";
static const char g25[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:uuid:deadbeef-1234-0000-0000-4321feebdaed","properties":{"foo":{"$ref":"urn:uuid:deadbeef-1234-0000-0000-4321feebdaed#/$defs/bar"}},"$defs":{"bar":{"type":"string"}}})J";
static const char g26[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"urn:uuid:deadbeef-1234-ff00-00ff-4321feebdaed","properties":{"foo":{"$ref":"urn:uuid:deadbeef-1234-ff00-00ff-4321feebdaed#something"}},"$defs":{"bar":{"$anchor":"something","type":"string"}}})J";
static const char g27[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed","$defs":{"foo":{"$id":"urn:uuid:deadbeef-4321-ffff-ffff-1234feebdaed","$defs":{"bar":{"type":"string"}},"$ref":"#/$defs/bar"}}})J";
static Register resolve_urn("resolve_urn", [] {
  CHECK(resolveURI("http://example.com/x.json", "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed") == "urn:uuid:deadbeef-1234-ffff-ffff-4321feebdaed");
});
static Register resolve_urn_fragment("resolve_urn_fragment", [] {
  CHECK(resolveURI("urn:example:weather?=op=map&lat=39.56", "#/$defs/bar") == "urn:example:weather?=op=map&lat=39.56#/$defs/bar");
});
static Register g20_t0_valid_under_the_urn_ided_schema("g20_t0_valid_under_the_urn_ided_schema", [] { CHECK(valid(g20, R"J({"foo":37})J")); });
static Register g20_t1_invalid_under_the_urn_ided_schema("g20_t1_invalid_under_the_urn_ided_schema", [] { CHECK(!valid(g20, R"J({"foo":12})J")); });
static Register g21_t0_a_string_is_valid("g21_t0_a_string_is_valid", [] { CHECK(valid(g21, R"J({"foo":"bar"})J")); });
static Register g21_t1_a_non_string_is_invalid("g21_t1_a_non_string_is_invalid", [] { CHECK(!valid(g21, R"J({"foo":12})J")); });
static Register g22_t0_a_string_is_valid("g22_t0_a_string_is_valid", [] { CHECK(valid(g22, R"J({"foo":"bar"})J")); });
static Register g22_t1_a_non_string_is_invalid("g22_t1_a_non_string_is_invalid", [] { CHECK(!valid(g22, R"J({"foo":12})J")); });
static Register g23_t0_a_string_is_valid("g23_t0_a_string_is_valid", [] { CHECK(valid(g23, R"J({"foo":"bar"})J")); });
static Register g23_t1_a_non_string_is_invalid("g23_t1_a_non_string_is_invalid", [] { CHECK(!valid(g23, R"J({"foo":12})J")); });
static Register g24_t0_a_string_is_valid("g24_t0_a_string_is_valid", [] { CHECK(valid(g24, R"J({"foo":"bar"})J")); });
static Register g24_t1_a_non_string_is_invalid("g24_t1_a_non_string_is_invalid", [] { CHECK(!valid(g24, R"J({"foo":12})J")); });
static Register g25_t0_a_string_is_valid("g25_t0_a_string_is_valid", [] { CHECK(valid(g25, R"J({"foo":"bar"})J")); });
static Register g25_t1_a_non_string_is_invalid("g25_t1_a_non_string_is_invalid", [] { CHECK(!valid(g25, R"J({"foo":12})J")); });
static Register g26_t0_a_string_is_valid("g26_t0_a_string_is_valid", [] { CHECK(valid(g26, R"J({"foo":"bar"})J")); });
static Register g26_t1_a_non_string_is_invalid("g26_t1_a_non_string_is_invalid", [] { CHECK(!valid(g26, R"J({"foo":12})J")); });
static Register g27_t0_a_string_is_valid("g27_t0_a_string_is_valid", [] { CHECK(valid(g27, R"J("bar")J")); });
static Register g27_t1_a_non_string_is_invalid("g27_t1_a_non_string_is_invalid", [] { CHECK(!valid(g27, R"J(12)J")); });

// --------------------------------------------------------------------------
// s12. Subschemas under `if`, `then` and `else` with `$id` are addressable.
static const char g28[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"http://example.com/ref/if","if":{"$id":"http://example.com/ref/if","type":"integer"}})J";
static const char g29[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"http://example.com/ref/then","then":{"$id":"http://example.com/ref/then","type":"integer"}})J";
static const char g30[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"http://example.com/ref/else","else":{"$id":"http://example.com/ref/else","type":"integer"}})J";
static Register g28_t0_a_non_integer_is_invalid_due_to_the_ref("g28_t0_a_non_integer_is_invalid_due_to_the_ref", [] { CHECK(!valid(g28, R"J("foo")J")); });
static Register g28_t1_an_integer_is_valid("g28_t1_an_integer_is_valid", [] { CHECK(valid(g28, R"J(12)J")); });
static Register g29_t0_a_non_integer_is_invalid_due_to_the_ref("g29_t0_a_non_integer_is_invalid_due_to_the_ref", [] { CHECK(!valid(g29, R"J("foo")J")); });
static Register g29_t1_an_integer_is_valid("g29_t1_an_integer_is_valid", [] { CHECK(valid(g29, R"J(12)J")); });
static Register g30_t0_a_non_integer_is_invalid_due_to_the_ref("g30_t0_a_non_integer_is_invalid_due_to_the_ref", [] { CHECK(!valid(g30, R"J("foo")J")); });
static Register g30_t1_an_integer_is_valid("g30_t1_an_integer_is_valid", [] { CHECK(valid(g30, R"J(12)J")); });

// --------------------------------------------------------------------------
// s13. Absolute-path references keep only scheme and authority of the base.
static const char g31[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"http://example.com/ref/absref.json","$defs":{"a":{"$id":"http://example.com/ref/absref/foobar.json","type":"number"},"b":{"$id":"http://example.com/absref/foobar.json","type":"string"}},"$ref":"/absref/foobar.json"})J";
static Register resolve_absolute_path("resolve_absolute_path", [] {
  CHECK(resolveURI("http://example.com/ref/absref.json", "/absref/foobar.json") == "http://example.com/absref/foobar.json");
});
static Register g31_t0_a_string_is_valid("g31_t0_a_string_is_valid", [] { CHECK(valid(g31, R"J("foo")J")); });
static Register g31_t1_an_integer_is_invalid("g31_t1_an_integer_is_invalid", [] { CHECK(!valid(g31, R"J(12)J")); });

// --------------------------------------------------------------------------
// s14. File URIs resolve pointer fragments on Unix and Windows paths.
static const char g32[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"file:///folder/file.json","$defs":{"foo":{"type":"number"}},"$ref":"#/$defs/foo"})J";
static const char g33[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$id":"file:///c:/folder/file.json","$defs":{"foo":{"type":"number"}},"$ref":"#/$defs/foo"})J";
static Register resolve_file_windows("resolve_file_windows", [] {
  CHECK(resolveURI("file:///c:/folder/file.json", "#/$defs/foo") == "file:///c:/folder/file.json#/$defs/foo");
});
static Register g32_t0_number_is_valid("g32_t0_number_is_valid", [] { CHECK(valid(g32, R"J(1)J")); });
static Register g32_t1_non_number_is_invalid("g32_t1_non_number_is_invalid", [] { CHECK(!valid(g32, R"J("a")J")); });
static Register g33_t0_number_is_valid("g33_t0_number_is_valid", [] { CHECK(valid(g33, R"J(1)J")); });
static Register g33_t1_non_number_is_invalid("g33_t1_non_number_is_invalid", [] { CHECK(!valid(g33, R"J("a")J")); });

// --------------------------------------------------------------------------
// s15. The metaschema is loaded as a remote and its references are followed.
static const char g6[] = R"J({"$schema":"https://json-schema.org/draft/2020-12/schema","$ref":"https://json-schema.org/draft/2020-12/schema"})J";
static Register g6_t0_remote_ref_valid("g6_t0_remote_ref_valid", [] { CHECK(valid(g6, R"J({"minLength":1})J")); });
static Register g6_t1_remote_ref_invalid("g6_t1_remote_ref_invalid", [] { CHECK(!valid(g6, R"J({"minLength":-1})J")); });
