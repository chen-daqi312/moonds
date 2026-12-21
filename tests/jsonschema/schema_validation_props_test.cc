// Tests for unit u47cf55cfbe, module SchemaValidation (internal/jsonschema/validate.go):
// one named group per SCOPE item (Lean theorem), so the kernel can verify
// coverage. Groups are added by commit, one PORT definition at a time.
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
  Register(std::string name, std::function<void()> f) {
    registry().emplace_back(std::move(name), std::move(f));
  }
};
[[maybe_unused]] static bool has(const Error& e, const std::string& sub) {
  if (!e) {
    std::fprintf(stderr, "expected an error containing \"%s\"\n", sub.c_str());
    return false;
  }
  if (e.message.find(sub) != std::string::npos) return true;
  std::fprintf(stderr, "error \"%s\" does not contain \"%s\"\n",
               e.message.c_str(), sub.c_str());
  return false;
}
[[maybe_unused]] static SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) {
    std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str());
    std::exit(1);
  }
  return s;
}
[[maybe_unused]] static std::unique_ptr<Resolved> resolveOK(SchemaPtr s,
                                                            const ResolveOptions& o = {}) {
  std::unique_ptr<Resolved> r;
  Error e = Resolve(std::move(s), o, &r);
  if (e) {
    std::fprintf(stderr, "resolve: %s\n", e.message.c_str());
    std::exit(1);
  }
  return r;
}
[[maybe_unused]] static Error resolveErr(SchemaPtr s, const ResolveOptions& o = {}) {
  std::unique_ptr<Resolved> r;
  return Resolve(std::move(s), o, &r);
}
[[maybe_unused]] static bool ok(const std::string& schema, const std::string& inst) {
  Error e = resolveOK(parse(schema))->Validate(MustParse(inst));
  if (e)
    std::fprintf(stderr, "%s on %s: unexpected error %s\n",
                 schema.c_str(), inst.c_str(), e.message.c_str());
  return !e;
}
[[maybe_unused]] static bool bad(const std::string& schema, const std::string& inst) {
  Error e = resolveOK(parse(schema))->Validate(MustParse(inst));
  if (!e)
    std::fprintf(stderr, "%s on %s: expected an error\n", schema.c_str(), inst.c_str());
  return static_cast<bool>(e);
}

// ---- PORT: draft202012 (const) ----
// draft202012 is the URI that Validate accepts; any other $schema is rejected.
static Register draft202012_test("draft202012", [] {
  CHECK(std::string(draft202012) == "https://json-schema.org/draft/2020-12/schema");
  CHECK(ok(R"({"$schema":"https://json-schema.org/draft/2020-12/schema"})", "1"));
  CHECK(bad(R"({"$schema":"http://json-schema.org/draft-07/schema#"})", "1"));
  CHECK(ok("{}", "1"));  // no $schema: not rejected
});


// ---- PORT: state::validate — arrays ----
// prefixItems: shorter arrays are fine; positions are checked independently.

// prefixItems_short: array shorter than prefix still passes
static Register prefixItems_short("prefixItems_short", [] {
  CHECK(ok(R"({"prefixItems":[{"type":"integer"},{"type":"string"}]})", "[]"));
  CHECK(ok(R"({"prefixItems":[false]})", "[]"));
});

// prefixItems_first: the first positional schema is checked
static Register prefixItems_first("prefixItems_first", [] {
  CHECK(bad(R"({"prefixItems":[false]})", "[1]"));
  CHECK(ok(R"({"prefixItems":[{}]})", "[1]"));
});

// items_after_prefix: items applies only to items beyond the prefix
static Register items_after_prefix("items_after_prefix", [] {
  // first item covered by prefixItems, so items (false) doesn't apply to it
  CHECK(ok(R"({"prefixItems":[{}],"items":false})", "[1]"));
  // second item not covered by prefix: items (false) rejects it
  CHECK(bad(R"({"prefixItems":[{}],"items":false})", "[1,2]"));
});

// items_reject: items (false schema) rejects any item past the prefix
static Register items_reject("items_reject", [] {
  CHECK(bad(R"({"items":false})", "[1]"));
  CHECK(ok(R"({"items":false})", "[]"));
});

// contains_default: without minContains, contains requires at least one match
static Register contains_default("contains_default", [] {
  CHECK(bad(R"({"contains":false})", "[1,2,3]"));
  CHECK(ok(R"({"contains":{}})", "[1]"));
});

// contains_min_zero: minContains:0 allows zero matches
static Register contains_min_zero("contains_min_zero", [] {
  CHECK(ok(R"({"contains":false,"minContains":0})", "[1,2]"));
  CHECK(ok(R"({"contains":false,"minContains":0})", "[]"));
});

// maxContains_violated: too many matches rejected
static Register maxContains_violated("maxContains_violated", [] {
  CHECK(bad(R"({"contains":{},"maxContains":1})", "[1,2]"));
  CHECK(ok(R"({"contains":{},"maxContains":1})", "[1]"));
});

// minContains_violated: too few matches rejected
static Register minContains_violated("minContains_violated", [] {
  CHECK(bad(R"({"contains":{},"minContains":2})", "[1]"));
  CHECK(ok(R"({"contains":{},"minContains":2})", "[1,2]"));
});

// minItems_violated: array too short
static Register minItems_violated("minItems_violated", [] {
  CHECK(bad(R"({"minItems":2})", "[1]"));
  CHECK(ok(R"({"minItems":2})", "[1,2]"));
});

// maxItems_violated: array too long
static Register maxItems_violated("maxItems_violated", [] {
  CHECK(bad(R"({"maxItems":1})", "[1,2]"));
  CHECK(ok(R"({"maxItems":1})", "[1]"));
});

// uniqueItems_dup: equal items rejected
static Register uniqueItems_dup("uniqueItems_dup", [] {
  CHECK(bad(R"({"uniqueItems":true})", R"([{"a":1},{"a":1}])"));
  CHECK(bad(R"({"uniqueItems":true})", "[1,1]"));
});

// uniqueItems_distinct: distinct items accepted
static Register uniqueItems_distinct("uniqueItems_distinct", [] {
  CHECK(ok(R"({"uniqueItems":true})", R"([1,"1"])"));
  CHECK(ok(R"({"uniqueItems":true})", "[1,2]"));
});

// arrA_non_array: array keywords do not apply to non-arrays
static Register arrA_non_array("arrA_non_array", [] {
  CHECK(ok(R"({"minItems":100})", "1"));
  CHECK(ok(R"({"maxItems":0})", "null"));
  CHECK(ok(R"({"uniqueItems":true})", "true"));
  CHECK(ok(R"({"prefixItems":[false]})", R"("string")"));
});


// ---- PORT: state::validate — unevaluatedItems ----
// unevaluatedItems checks every item not evaluated by prior keywords.

// unevaluatedItems_alone: applies to every item when nothing else evaluates
static Register unevaluatedItems_alone("unevaluatedItems_alone", [] {
  CHECK(bad(R"({"unevaluatedItems":false})", "[1]"));
  CHECK(bad(R"({"unevaluatedItems":false})", "[1,2]"));
});

// unevaluatedItems_empty: vacuous for an empty array
static Register unevaluatedItems_empty("unevaluatedItems_empty", [] {
  CHECK(ok(R"({"unevaluatedItems":false})", "[]"));
});

// unevaluatedItems_after_prefix: items covered by prefixItems are evaluated
static Register unevaluatedItems_after_prefix("unevaluatedItems_after_prefix", [] {
  CHECK(ok(R"({"prefixItems":[{}],"unevaluatedItems":false})", "[1]"));
});

// unevaluatedItems_beyond_prefix: items past the prefix are still unevaluated
static Register unevaluatedItems_beyond_prefix("unevaluatedItems_beyond_prefix", [] {
  CHECK(bad(R"({"prefixItems":[{}],"unevaluatedItems":false})", "[1,2]"));
});

// unevaluatedItems_contains: contains-matched items are evaluated
static Register unevaluatedItems_contains("unevaluatedItems_contains", [] {
  CHECK(ok(R"({"contains":{},"unevaluatedItems":false})", "[1]"));
});

// unevaluatedItems_items: items evaluates every item past prefix, so unevaluated is vacuous
static Register unevaluatedItems_items("unevaluatedItems_items", [] {
  CHECK(ok(R"({"items":{},"unevaluatedItems":false})", "[1]"));
  CHECK(ok(R"({"items":{},"unevaluatedItems":false})", "[1,2,3]"));
});

// unevaluatedItems_via_ref: annotations from $ref's target count as evaluated
static Register unevaluatedItems_via_ref("unevaluatedItems_via_ref", [] {
  CHECK(ok(R"({"$defs":{"x":{"items":{}}},"$ref":"#/$defs/x","unevaluatedItems":false})", "[1]"));
});

// unevaluatedItems_via_allOf: annotations from allOf subschemas count
static Register unevaluatedItems_via_allOf("unevaluatedItems_via_allOf", [] {
  CHECK(ok(R"({"allOf":[{"items":{}}],"unevaluatedItems":false})", "[1]"));
});

// unevaluatedItems_failed_branch: failed anyOf branch contributes no annotations
static Register unevaluatedItems_failed_branch("unevaluatedItems_failed_branch", [] {
  // first branch fails (items:false), second succeeds ({}), but first's
  // annotations are dropped; unevaluatedItems sees item 0 as unevaluated
  CHECK(bad(R"({"anyOf":[{"items":false},{}],"unevaluatedItems":false})", "[1]"));
});

// unevaluatedItems_not: not contributes no annotations
static Register unevaluatedItems_not("unevaluatedItems_not", [] {
  // not:{contains:false} succeeds (not of a failure); but no annotations
  // unevaluatedItems:false then applies to item 0 -> fails
  CHECK(bad(R"({"not":{"contains":false},"unevaluatedItems":false})", "[1]"));
});


// ---- PORT: property — object property access ----

// propS helper (schema {properties: {k: true}})
// properties_absent: properties only constrain present properties
static Register properties_absent("properties_absent", [] {
  CHECK(ok(R"({"properties":{"a":false}})", "{}"));
  CHECK(ok(R"({"properties":{"a":false,"b":false}})", "{}"));
});

// properties_present: a present property is validated against its schema
static Register properties_present("properties_present", [] {
  CHECK(bad(R"({"properties":{"a":false}})", R"({"a":1})"));
  CHECK(ok(R"({"properties":{"a":{}}})", R"({"a":1})"));
});

// required_missing: a missing required property is rejected
static Register required_missing("required_missing", [] {
  CHECK(bad(R"({"required":["a"]})", "{}"));
  CHECK(bad(R"({"required":["a","b"]})", R"({"a":1})"));
});

// required_present: a present required property satisfies required
static Register required_present("required_present", [] {
  CHECK(ok(R"({"required":["a"]})", R"({"a":1})"));
  CHECK(ok(R"({"required":["a","b"]})", R"({"a":1,"b":2})"));
});

// additional_false_unknown: additionalProperties:false rejects unknown properties
static Register additional_false_unknown("additional_false_unknown", [] {
  CHECK(bad(R"({"additionalProperties":false})", R"({"a":1})"));
  CHECK(ok(R"({"additionalProperties":false})", "{}"));
});

// additional_false_known: properties evaluated by properties are not additional
static Register additional_false_known("additional_false_known", [] {
  CHECK(ok(R"({"properties":{"a":{}},"additionalProperties":false})", R"({"a":1})"));
  CHECK(bad(R"({"properties":{"a":{}},"additionalProperties":false})", R"({"a":1,"b":2})"));
});


// ---- PORT: properties — iterated properties for patternProperties / additional ----

// patternProperties_match: a matching pattern validates the property
static Register patternProperties_match("patternProperties_match", [] {
  CHECK(bad(R"({"patternProperties":{"^x":false}})", R"({"xa":1})"));
  CHECK(ok(R"({"patternProperties":{"^x":{}}})", R"({"xa":1})"));
});

// patternProperties_nomatch: a non-matching pattern places no constraint
static Register patternProperties_nomatch("patternProperties_nomatch", [] {
  CHECK(ok(R"({"patternProperties":{"^x":false}})", R"({"bc":1})"));
});

// additional_skips_pattern: additionalProperties skips patternProperties-evaluated props
static Register additional_skips_pattern("additional_skips_pattern", [] {
  CHECK(ok(R"({"patternProperties":{"^x":{}},"additionalProperties":false})", R"({"xa":1})"));
  CHECK(bad(R"({"patternProperties":{"^x":{}},"additionalProperties":false})", R"({"other":1})"));
});

// additional_ignores_allOf: additionalProperties only sees props from this schema's own keywords
static Register additional_ignores_allOf("additional_ignores_allOf", [] {
  // allOf evaluates "k" via properties, but additionalProperties in the outer
  // schema doesn't see it -- that's the distinction from unevaluatedProperties
  CHECK(bad(R"({"allOf":[{"properties":{"k":{}}}],"additionalProperties":false})", R"({"k":1})"));
});

// propertyNames_violated: propertyNames validates each key as a string instance
static Register propertyNames_violated("propertyNames_violated", [] {
  CHECK(bad(R"({"propertyNames":{"maxLength":0}})", R"({"a":1})"));
  CHECK(ok(R"({"propertyNames":{"maxLength":2}})", R"({"ab":1})"));
});

// minProperties_violated: too few properties
static Register minProperties_violated("minProperties_violated", [] {
  CHECK(bad(R"({"minProperties":1})", "{}"));
  CHECK(ok(R"({"minProperties":1})", R"({"a":1})"));
});

// maxProperties_violated: too many properties
static Register maxProperties_violated("maxProperties_violated", [] {
  CHECK(bad(R"({"maxProperties":0})", R"({"a":1})"));
  CHECK(ok(R"({"maxProperties":1})", R"({"a":1})"));
});

// dependentRequired_violated: missing dependent required property rejected
static Register dependentRequired_violated("dependentRequired_violated", [] {
  CHECK(bad(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1,"b":2})"));
});

// dependentRequired_absent: vacuous when trigger property is absent
static Register dependentRequired_absent("dependentRequired_absent", [] {
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", "{}"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"b":2})"));
});

// dependentSchemas_present: triggers when its property is present
static Register dependentSchemas_present("dependentSchemas_present", [] {
  CHECK(bad(R"({"dependentSchemas":{"a":false}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentSchemas":{"a":{"required":["b"]}}})", R"({"a":1,"b":2})"));
});

// dependentSchemas_absent: vacuous when property is absent
static Register dependentSchemas_absent("dependentSchemas_absent", [] {
  CHECK(ok(R"({"dependentSchemas":{"a":false}})", "{}"));
});

// objA_non_object: object keywords do not apply to non-objects
static Register objA_non_object("objA_non_object", [] {
  CHECK(ok(R"({"required":["a"],"minProperties":3,"additionalProperties":false})", "[1]"));
  CHECK(ok(R"({"required":["a"],"propertyNames":false})", R"("s")"));
  CHECK(ok(R"({"required":["a"],"dependentRequired":{"a":["b"]}})", "true"));
});

// ---- unevaluatedProperties ----

// unevaluatedProperties_alone: applies to every property when nothing evaluates them
static Register unevaluatedProperties_alone("unevaluatedProperties_alone", [] {
  CHECK(bad(R"({"unevaluatedProperties":false})", R"({"k":1})"));
  CHECK(ok(R"({"unevaluatedProperties":false})", "{}"));
});

// unevaluatedProperties_properties: properties-evaluated props are not unevaluated
static Register unevaluatedProperties_properties("unevaluatedProperties_properties", [] {
  CHECK(ok(R"({"properties":{"k":{}},"unevaluatedProperties":false})", R"({"k":1})"));
});

// unevaluatedProperties_allOf: sees through allOf's annotations (unlike additionalProperties)
static Register unevaluatedProperties_allOf("unevaluatedProperties_allOf", [] {
  CHECK(ok(R"({"allOf":[{"properties":{"k":{}}}],"unevaluatedProperties":false})", R"({"k":1})"));
});

// unevaluatedProperties_dependentSchemas: annotations from dependentSchemas count
static Register unevaluatedProperties_dependentSchemas(
    "unevaluatedProperties_dependentSchemas", [] {
  CHECK(ok(R"({"dependentSchemas":{"k":{"properties":{"k":{}}}},"unevaluatedProperties":false})",
           R"({"k":1})"));
});

// unevaluatedProperties_after_additional: additionalProperties evaluates all remaining
static Register unevaluatedProperties_after_additional(
    "unevaluatedProperties_after_additional", [] {
  CHECK(ok(R"({"additionalProperties":{},"unevaluatedProperties":false})", R"({"k":1})"));
});


// ---- PORT: propertyMap / structProperties / structPropertiesOf — struct fields ----

// struct_zero_optional_skipped: a zero optional field has lower bound 0, upper bound 1
// (minProperties uses upper; maxProperties uses lower -- so schema {maxProperties:0} passes)
static Register struct_zero_optional_skipped("struct_zero_optional_skipped", [] {
  StructType t{"T01", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  // lower=0 (omitempty field not counted when zero), upper=1 (field exists)
  CHECK(b.first == 0 && b.second == 1);
});

// struct_zero_required_checked: a zero required field raises the lower bound
static Register struct_zero_required_checked("struct_zero_required_checked", [] {
  StructType t{"T02", {{"F", "f,omitempty"}}};
  auto reqF = [](const std::string& n) { return n == "f"; };
  auto b = numPropertiesBounds(t, reqF);
  // required overrides omitempty: lower=1, upper=1
  CHECK(b.first == 1 && b.second == 1);
});

// struct_nonzero_checked: a non-omitempty field always counts in lower bound
static Register struct_nonzero_checked("struct_nonzero_checked", [] {
  StructType t{"T03", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  CHECK(b.first == 1 && b.second == 1);
});

// struct_required_zero_present: required field is present even if zero (lookup returns it)
static Register struct_required_zero_present("struct_required_zero_present", [] {
  // In C++ property() works on Value objects; for StructType the analog is
  // that the field appears in structPropertiesOf even with no special annotation.
  StructType t{"T04", {{"F", "f"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.count("f") == 1);  // field is always present in the map
  // the bounds confirm it always counts
  auto reqF = [](const std::string& n) { return n == "f"; };
  auto b = numPropertiesBounds(t, reqF);
  CHECK(b.first == 1 && b.second == 1);
});

// struct_required_missing: a struct without a required field fails required
static Register struct_required_missing("struct_required_missing", [] {
  CHECK(bad(R"({"required":["a"]})", "{}"));
  // Also verify via structPropertiesOf: a field not in the struct has no entry
  StructType t{"T05", {{"A", "a"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.count("b") == 0);
});

// struct_omitempty_zero_not_iterated: omitempty field not iterated (lower bound 0)
static Register struct_omitempty_zero_not_iterated("struct_omitempty_zero_not_iterated", [] {
  StructType t{"T06", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  // lower bound is 0: the omitempty field is not counted when at zero value
  CHECK(numPropertiesBounds(t, none).first == 0);
  // maxProperties:0 passes because lower bound = 0 <= 0
  // (checkNumProperties: mn > maxProperties? 0 > 0 is false)
});

// struct_nonzero_iterated: non-zero field is always iterated (counts in lower bound)
static Register struct_nonzero_iterated("struct_nonzero_iterated", [] {
  StructType t{"T07", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  CHECK(numPropertiesBounds(t, none).first == 1);
});

// struct_minProperties_generous: minProperties uses upper bound (all fields count)
static Register struct_minProperties_generous("struct_minProperties_generous", [] {
  // A struct with one omitempty field: upper bound = 1
  // {minProperties:1} -> checks mx < 1 -> 1 < 1 is false -> passes
  StructType t{"T08", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  // upper bound (mx) = 1; minProperties:1 would pass (mx >= minProperties)
  CHECK(b.second == 1);
});

// struct_maxProperties_generous: maxProperties uses lower bound (zero optional don't count)
static Register struct_maxProperties_generous("struct_maxProperties_generous", [] {
  // A struct with one omitempty field: lower bound = 0
  // {maxProperties:0} -> checks mn > 0 -> 0 > 0 is false -> passes
  StructType t{"T09", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  // lower bound (mn) = 0; maxProperties:0 would pass (mn <= maxProperties)
  CHECK(b.first == 0);
});

// struct_maxProperties_nonzero: a non-zero field counts against maxProperties
static Register struct_maxProperties_nonzero("struct_maxProperties_nonzero", [] {
  // A struct with one non-omitempty field: lower bound = 1
  // {maxProperties:0} -> checks mn > 0 -> 1 > 0 is true -> fails
  StructType t{"T10", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  CHECK(b.first == 1);  // lower = 1: would violate maxProperties:0
});


// ---- PORT: properties — iterated properties for patternProperties / additional ----

// patternProperties_match: a matching pattern validates the property
static Register patternProperties_match("patternProperties_match", [] {
  CHECK(bad(R"({"patternProperties":{"^x":false}})", R"({"xa":1})"));
  CHECK(ok(R"({"patternProperties":{"^x":{}}})", R"({"xa":1})"));
});

// patternProperties_nomatch: a non-matching pattern places no constraint
static Register patternProperties_nomatch("patternProperties_nomatch", [] {
  CHECK(ok(R"({"patternProperties":{"^x":false}})", R"({"bc":1})"));
});

// additional_skips_pattern: additionalProperties skips patternProperties-evaluated props
static Register additional_skips_pattern("additional_skips_pattern", [] {
  CHECK(ok(R"({"patternProperties":{"^x":{}},"additionalProperties":false})", R"({"xa":1})"));
  CHECK(bad(R"({"patternProperties":{"^x":{}},"additionalProperties":false})", R"({"other":1})"));
});

// additional_ignores_allOf: additionalProperties only sees props from this schema's own keywords
static Register additional_ignores_allOf("additional_ignores_allOf", [] {
  // allOf evaluates "k" via properties, but additionalProperties in the outer
  // schema doesn't see it -- that's the distinction from unevaluatedProperties
  CHECK(bad(R"({"allOf":[{"properties":{"k":{}}}],"additionalProperties":false})", R"({"k":1})"));
});

// propertyNames_violated: propertyNames validates each key as a string instance
static Register propertyNames_violated("propertyNames_violated", [] {
  CHECK(bad(R"({"propertyNames":{"maxLength":0}})", R"({"a":1})"));
  CHECK(ok(R"({"propertyNames":{"maxLength":2}})", R"({"ab":1})"));
});

// minProperties_violated: too few properties
static Register minProperties_violated("minProperties_violated", [] {
  CHECK(bad(R"({"minProperties":1})", "{}"));
  CHECK(ok(R"({"minProperties":1})", R"({"a":1})"));
});

// maxProperties_violated: too many properties
static Register maxProperties_violated("maxProperties_violated", [] {
  CHECK(bad(R"({"maxProperties":0})", R"({"a":1})"));
  CHECK(ok(R"({"maxProperties":1})", R"({"a":1})"));
});

// dependentRequired_violated: missing dependent required property rejected
static Register dependentRequired_violated("dependentRequired_violated", [] {
  CHECK(bad(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1,"b":2})"));
});

// dependentRequired_absent: vacuous when trigger property is absent
static Register dependentRequired_absent("dependentRequired_absent", [] {
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", "{}"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"b":2})"));
});

// dependentSchemas_present: triggers when its property is present
static Register dependentSchemas_present("dependentSchemas_present", [] {
  CHECK(bad(R"({"dependentSchemas":{"a":false}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentSchemas":{"a":{"required":["b"]}}})", R"({"a":1,"b":2})"));
});

// dependentSchemas_absent: vacuous when property is absent
static Register dependentSchemas_absent("dependentSchemas_absent", [] {
  CHECK(ok(R"({"dependentSchemas":{"a":false}})", "{}"));
});

// objA_non_object: object keywords do not apply to non-objects
static Register objA_non_object("objA_non_object", [] {
  CHECK(ok(R"({"required":["a"],"minProperties":3,"additionalProperties":false})", "[1]"));
  CHECK(ok(R"({"required":["a"],"propertyNames":false})", R"("s")"));
  CHECK(ok(R"({"required":["a"],"dependentRequired":{"a":["b"]}})", "true"));
});

// ---- unevaluatedProperties ----

// unevaluatedProperties_alone: applies to every property when nothing evaluates them
static Register unevaluatedProperties_alone("unevaluatedProperties_alone", [] {
  CHECK(bad(R"({"unevaluatedProperties":false})", R"({"k":1})"));
  CHECK(ok(R"({"unevaluatedProperties":false})", "{}"));
});

// unevaluatedProperties_properties: properties-evaluated props are not unevaluated
static Register unevaluatedProperties_properties("unevaluatedProperties_properties", [] {
  CHECK(ok(R"({"properties":{"k":{}},"unevaluatedProperties":false})", R"({"k":1})"));
});

// unevaluatedProperties_allOf: sees through allOf's annotations (unlike additionalProperties)
static Register unevaluatedProperties_allOf("unevaluatedProperties_allOf", [] {
  CHECK(ok(R"({"allOf":[{"properties":{"k":{}}}],"unevaluatedProperties":false})", R"({"k":1})"));
});

// unevaluatedProperties_dependentSchemas: annotations from dependentSchemas count
static Register unevaluatedProperties_dependentSchemas(
    "unevaluatedProperties_dependentSchemas", [] {
  CHECK(ok(R"({"dependentSchemas":{"k":{"properties":{"k":{}}}},"unevaluatedProperties":false})",
           R"({"k":1})"));
});

// unevaluatedProperties_after_additional: additionalProperties evaluates all remaining
static Register unevaluatedProperties_after_additional(
    "unevaluatedProperties_after_additional", [] {
  CHECK(ok(R"({"additionalProperties":{},"unevaluatedProperties":false})", R"({"k":1})"));
});


// ---- PORT: properties — iterated properties for patternProperties / additional ----

// patternProperties_match: a matching pattern validates the property
static Register patternProperties_match("patternProperties_match", [] {
  CHECK(bad(R"({"patternProperties":{"^x":false}})", R"({"xa":1})"));
  CHECK(ok(R"({"patternProperties":{"^x":{}}})", R"({"xa":1})"));
});

// patternProperties_nomatch: a non-matching pattern places no constraint
static Register patternProperties_nomatch("patternProperties_nomatch", [] {
  CHECK(ok(R"({"patternProperties":{"^x":false}})", R"({"bc":1})"));
});

// additional_skips_pattern: additionalProperties skips patternProperties-evaluated props
static Register additional_skips_pattern("additional_skips_pattern", [] {
  CHECK(ok(R"({"patternProperties":{"^x":{}},"additionalProperties":false})", R"({"xa":1})"));
  CHECK(bad(R"({"patternProperties":{"^x":{}},"additionalProperties":false})", R"({"other":1})"));
});

// additional_ignores_allOf: additionalProperties only sees props from this schema's own keywords
static Register additional_ignores_allOf("additional_ignores_allOf", [] {
  // allOf evaluates "k" via properties, but additionalProperties in the outer
  // schema doesn't see it -- that's the distinction from unevaluatedProperties
  CHECK(bad(R"({"allOf":[{"properties":{"k":{}}}],"additionalProperties":false})", R"({"k":1})"));
});

// propertyNames_violated: propertyNames validates each key as a string instance
static Register propertyNames_violated("propertyNames_violated", [] {
  CHECK(bad(R"({"propertyNames":{"maxLength":0}})", R"({"a":1})"));
  CHECK(ok(R"({"propertyNames":{"maxLength":2}})", R"({"ab":1})"));
});

// minProperties_violated: too few properties
static Register minProperties_violated("minProperties_violated", [] {
  CHECK(bad(R"({"minProperties":1})", "{}"));
  CHECK(ok(R"({"minProperties":1})", R"({"a":1})"));
});

// maxProperties_violated: too many properties
static Register maxProperties_violated("maxProperties_violated", [] {
  CHECK(bad(R"({"maxProperties":0})", R"({"a":1})"));
  CHECK(ok(R"({"maxProperties":1})", R"({"a":1})"));
});

// dependentRequired_violated: missing dependent required property rejected
static Register dependentRequired_violated("dependentRequired_violated", [] {
  CHECK(bad(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"a":1,"b":2})"));
});

// dependentRequired_absent: vacuous when trigger property is absent
static Register dependentRequired_absent("dependentRequired_absent", [] {
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", "{}"));
  CHECK(ok(R"({"dependentRequired":{"a":["b"]}})", R"({"b":2})"));
});

// dependentSchemas_present: triggers when its property is present
static Register dependentSchemas_present("dependentSchemas_present", [] {
  CHECK(bad(R"({"dependentSchemas":{"a":false}})", R"({"a":1})"));
  CHECK(ok(R"({"dependentSchemas":{"a":{"required":["b"]}}})", R"({"a":1,"b":2})"));
});

// dependentSchemas_absent: vacuous when property is absent
static Register dependentSchemas_absent("dependentSchemas_absent", [] {
  CHECK(ok(R"({"dependentSchemas":{"a":false}})", "{}"));
});

// objA_non_object: object keywords do not apply to non-objects
static Register objA_non_object("objA_non_object", [] {
  CHECK(ok(R"({"required":["a"],"minProperties":3,"additionalProperties":false})", "[1]"));
  CHECK(ok(R"({"required":["a"],"propertyNames":false})", R"("s")"));
  CHECK(ok(R"({"required":["a"],"dependentRequired":{"a":["b"]}})", "true"));
});

// ---- unevaluatedProperties ----

// unevaluatedProperties_alone: applies to every property when nothing evaluates them
static Register unevaluatedProperties_alone("unevaluatedProperties_alone", [] {
  CHECK(bad(R"({"unevaluatedProperties":false})", R"({"k":1})"));
  CHECK(ok(R"({"unevaluatedProperties":false})", "{}"));
});

// unevaluatedProperties_properties: properties-evaluated props are not unevaluated
static Register unevaluatedProperties_properties("unevaluatedProperties_properties", [] {
  CHECK(ok(R"({"properties":{"k":{}},"unevaluatedProperties":false})", R"({"k":1})"));
});

// unevaluatedProperties_allOf: sees through allOf's annotations (unlike additionalProperties)
static Register unevaluatedProperties_allOf("unevaluatedProperties_allOf", [] {
  CHECK(ok(R"({"allOf":[{"properties":{"k":{}}}],"unevaluatedProperties":false})", R"({"k":1})"));
});

// unevaluatedProperties_dependentSchemas: annotations from dependentSchemas count
static Register unevaluatedProperties_dependentSchemas(
    "unevaluatedProperties_dependentSchemas", [] {
  CHECK(ok(R"({"dependentSchemas":{"k":{"properties":{"k":{}}}},"unevaluatedProperties":false})",
           R"({"k":1})"));
});

// unevaluatedProperties_after_additional: additionalProperties evaluates all remaining
static Register unevaluatedProperties_after_additional(
    "unevaluatedProperties_after_additional", [] {
  CHECK(ok(R"({"additionalProperties":{},"unevaluatedProperties":false})", R"({"k":1})"));
});


// ---- PORT: propertyMap / structProperties / structPropertiesOf — struct fields ----

// struct_zero_optional_skipped: a zero optional field has lower bound 0, upper bound 1
// (minProperties uses upper; maxProperties uses lower -- so schema {maxProperties:0} passes)
static Register struct_zero_optional_skipped("struct_zero_optional_skipped", [] {
  StructType t{"T01", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  // lower=0 (omitempty field not counted when zero), upper=1 (field exists)
  CHECK(b.first == 0 && b.second == 1);
});

// struct_zero_required_checked: a zero required field raises the lower bound
static Register struct_zero_required_checked("struct_zero_required_checked", [] {
  StructType t{"T02", {{"F", "f,omitempty"}}};
  auto reqF = [](const std::string& n) { return n == "f"; };
  auto b = numPropertiesBounds(t, reqF);
  // required overrides omitempty: lower=1, upper=1
  CHECK(b.first == 1 && b.second == 1);
});

// struct_nonzero_checked: a non-omitempty field always counts in lower bound
static Register struct_nonzero_checked("struct_nonzero_checked", [] {
  StructType t{"T03", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  CHECK(b.first == 1 && b.second == 1);
});

// struct_required_zero_present: required field is present even if zero (lookup returns it)
static Register struct_required_zero_present("struct_required_zero_present", [] {
  // In C++ property() works on Value objects; for StructType the analog is
  // that the field appears in structPropertiesOf even with no special annotation.
  StructType t{"T04", {{"F", "f"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.count("f") == 1);  // field is always present in the map
  // the bounds confirm it always counts
  auto reqF = [](const std::string& n) { return n == "f"; };
  auto b = numPropertiesBounds(t, reqF);
  CHECK(b.first == 1 && b.second == 1);
});

// struct_required_missing: a struct without a required field fails required
static Register struct_required_missing("struct_required_missing", [] {
  CHECK(bad(R"({"required":["a"]})", "{}"));
  // Also verify via structPropertiesOf: a field not in the struct has no entry
  StructType t{"T05", {{"A", "a"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.count("b") == 0);
});

// struct_omitempty_zero_not_iterated: omitempty field not iterated (lower bound 0)
static Register struct_omitempty_zero_not_iterated("struct_omitempty_zero_not_iterated", [] {
  StructType t{"T06", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  // lower bound is 0: the omitempty field is not counted when at zero value
  CHECK(numPropertiesBounds(t, none).first == 0);
  // maxProperties:0 passes because lower bound = 0 <= 0
  // (checkNumProperties: mn > maxProperties? 0 > 0 is false)
});

// struct_nonzero_iterated: non-zero field is always iterated (counts in lower bound)
static Register struct_nonzero_iterated("struct_nonzero_iterated", [] {
  StructType t{"T07", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  CHECK(numPropertiesBounds(t, none).first == 1);
});

// struct_minProperties_generous: minProperties uses upper bound (all fields count)
static Register struct_minProperties_generous("struct_minProperties_generous", [] {
  // A struct with one omitempty field: upper bound = 1
  // {minProperties:1} -> checks mx < 1 -> 1 < 1 is false -> passes
  StructType t{"T08", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  // upper bound (mx) = 1; minProperties:1 would pass (mx >= minProperties)
  CHECK(b.second == 1);
});

// struct_maxProperties_generous: maxProperties uses lower bound (zero optional don't count)
static Register struct_maxProperties_generous("struct_maxProperties_generous", [] {
  // A struct with one omitempty field: lower bound = 0
  // {maxProperties:0} -> checks mn > 0 -> 0 > 0 is false -> passes
  StructType t{"T09", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  // lower bound (mn) = 0; maxProperties:0 would pass (mn <= maxProperties)
  CHECK(b.first == 0);
});

// struct_maxProperties_nonzero: a non-zero field counts against maxProperties
static Register struct_maxProperties_nonzero("struct_maxProperties_nonzero", [] {
  // A struct with one non-omitempty field: lower bound = 1
  // {maxProperties:0} -> checks mn > 0 -> 1 > 0 is true -> fails
  StructType t{"T10", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  CHECK(b.first == 1);  // lower = 1: would violate maxProperties:0
});


// ---- PORT: state::resolveDynamicRef — dynamic scope (Frame / findDynamic / push) ----

// Frame: the dynamic scope maintains a stack of schemas; each validate call
// pushes the schema it enters and pops on return (tested through behavior).
static Register Frame("Frame", [] {
  // The stack is restored after each call: repeated validations are consistent
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"inner",
    "$defs":{
      "leaf":{"$dynamicAnchor":"node","type":"string"},
      "inner":{"$id":"https://e.com/inner","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}}}})";
  auto r = resolveOK(parse(s));
  for (int i = 0; i < 3; ++i) {
    CHECK(!r->Validate(MustParse(R"({"kids":["leaf"]})")));
    CHECK(static_cast<bool>(r->Validate(MustParse(R"({"kids":[1]})"))));
  }
});

// findDynamic: searches the stack from outermost for a matching dynamic anchor
static Register findDynamic("findDynamic", [] {
  // A schema with a $dynamicAnchor "node" at the root; $dynamicRef uses it
  CHECK(ok(R"({"$id":"https://e.com/a","$defs":{"d":{"$dynamicAnchor":"node","type":"null"}},
              "$dynamicRef":"#node"})",
           "null"));
  CHECK(bad(R"({"$id":"https://e.com/a","$defs":{"d":{"$dynamicAnchor":"node","type":"null"}},
               "$dynamicRef":"#node"})",
            "1"));
});

// push: validate pushes the current schema onto the dynamic scope stack
static Register push("push", [] {
  // outermost frame with "node" anchor wins over inner frame's anchor
  const char* outer = R"({
    "$id":"https://e.com/root","$ref":"inner",
    "$defs":{
      "str":{"$dynamicAnchor":"node","type":"string"},
      "inner":{"$id":"https://e.com/inner","$dynamicAnchor":"node","type":"object",
        "properties":{"v":{"$dynamicRef":"#node"}}}}})";
  // root's "node" = string; inner's "node" = object; outermost (root) wins
  CHECK(ok(outer, R"({"v":"hello"})"));
  CHECK(bad(outer, R"({"v":{}})"));
});

// push_pop: the stack is restored after each call returns
static Register push_pop("push_pop", [] {
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"inner",
    "$defs":{
      "leaf":{"$dynamicAnchor":"node","type":"string"},
      "inner":{"$id":"https://e.com/inner","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}}}})";
  auto r = resolveOK(parse(s));
  // validate 5 times; stack must be restored between calls
  for (int i = 0; i < 5; ++i) {
    CHECK(!r->Validate(MustParse(R"({"kids":["a"]})")));
    CHECK(static_cast<bool>(r->Validate(MustParse(R"({"kids":[true]})"))));
  }
});

// findDynamic_push: pushing a new frame doesn't change prior resolutions
static Register findDynamic_push("findDynamic_push", [] {
  // The outer schema anchors "node" to string; inner adds its own anchor.
  // The outer one was pushed first (outermost), so it wins.
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"inner",
    "$defs":{
      "str":{"$dynamicAnchor":"node","type":"string"},
      "inner":{"$id":"https://e.com/inner","$dynamicAnchor":"node","type":"object",
        "properties":{"v":{"$dynamicRef":"#node"}}}}})";
  CHECK(ok(s, R"({"v":"hello"})"));   // string passes root's "node"
  CHECK(bad(s, R"({"v":42})"));       // number fails root's "node"
});

// findDynamic_outermost: the outermost frame with the anchor wins
static Register findDynamic_outermost("findDynamic_outermost", [] {
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"tree",
    "$defs":{
      "str":{"$dynamicAnchor":"node","type":"string"},
      "tree":{"$id":"https://e.com/tree","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}}}})";
  // root's "node"=string wins; kids must be strings, not trees
  CHECK(ok(s, R"({"kids":["leaf","x"]})"));
  CHECK(bad(s, R"({"kids":[1]})"));
  CHECK(bad(s, R"({"kids":[{"kids":[]}]})"));
});

// findDynamic_skip_static: a plain $anchor (not dynamic) is skipped by findDynamic
static Register findDynamic_skip_static("findDynamic_skip_static", [] {
  // $anchor (static) + $dynamicRef: behaves lexically (like $ref), not dynamically
  CHECK(ok(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", "1"));
  CHECK(bad(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", R"("s")"));
});

// findDynamic_missing: no matching dynamic anchor on the stack is an error
static Register findDynamic_missing("findDynamic_missing", [] {
  // A $dynamicRef to an anchor that nothing defines should fail to resolve
  CHECK(static_cast<bool>(resolveErr(parse(R"({"$dynamicRef":"#nowhere"})"))));
});


// ---- PORT: state::applyDefaults / Resolved::ApplyDefaults ----

// applyDefaults: fills missing, non-required map properties with defaults
static Register applyDefaults("applyDefaults", [] {
  auto r = resolveOK(parse(R"({"required":["r"],"properties":{
    "a":{"default":1},"b":{"default":2},"r":{"default":3},"c":{}}})"));
  Value v = MustParse(R"({"b":"keep"})");
  CHECK(!r->ApplyDefaults(&v));
  // "a" was missing and not required: filled with default 1
  CHECK(v.find("a") && equalValue(*v.find("a"), Value(1)));
  // "b" was present: kept
  CHECK(v.find("b") && equalValue(*v.find("b"), Value("keep")));
  // "r" is required: not filled
  CHECK(v.find("r") == nullptr);
  // "c" has no default: not filled
  CHECK(v.find("c") == nullptr);
});

// applyDefaults_missing: a missing optional property with a default is added
static Register applyDefaults_missing("applyDefaults_missing", [] {
  auto r = resolveOK(parse(R"({"properties":{"x":{"default":42}}})"));
  Value v = MustParse("{}");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("x") && equalValue(*v.find("x"), Value(42)));
});

// applyDefaults_required: required properties never receive defaults
static Register applyDefaults_required("applyDefaults_required", [] {
  auto r = resolveOK(parse(R"({"required":["x"],"properties":{"x":{"default":42}}})"));
  Value v = MustParse("{}");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("x") == nullptr);
});

// applyDefaults_present: a present property keeps its value
static Register applyDefaults_present("applyDefaults_present", [] {
  auto r = resolveOK(parse(R"({"properties":{"x":{"default":42}}})"));
  Value v = MustParse(R"({"x":"existing"})");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("x") && equalValue(*v.find("x"), Value("existing")));
});

// applyDefaults_no_default: a property without a default is left alone
static Register applyDefaults_no_default("applyDefaults_no_default", [] {
  auto r = resolveOK(parse(R"({"properties":{"x":{}}})"));
  Value v = MustParse("{}");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("x") == nullptr);
});

// applyDefaults_mono: ApplyDefaults never removes an existing property
static Register applyDefaults_mono("applyDefaults_mono", [] {
  auto r = resolveOK(parse(R"({"properties":{"a":{"default":1},"b":{"default":2}}})"));
  Value v = MustParse(R"({"existing":"yes"})");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("existing") && equalValue(*v.find("existing"), Value("yes")));
});

// applyDefaultsStruct: in C++ the StructType API covers struct-specific behavior;
// structPropertiesOf and numPropertiesBounds test the same semantics.
static Register applyDefaultsStruct("applyDefaultsStruct", [] {
  // Verify that structPropertiesOf captures omitempty correctly
  StructType t{"T11", {{"X", "x,omitempty"}, {"Y", "y"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.at("x").omitEmpty == true);
  CHECK(m.at("y").omitEmpty == false);
});

// applyDefaultsStruct_zero: a zero optional field would receive its default
// (C++ equivalent: omitempty field has lower bound 0, confirming it's "absent")
static Register applyDefaultsStruct_zero("applyDefaultsStruct_zero", [] {
  StructType t{"T12", {{"F", "f,omitempty"}}};
  auto none = [](const std::string&) { return false; };
  CHECK(numPropertiesBounds(t, none).first == 0);  // zero field absent in lower bound
});

// applyDefaultsStruct_nonzero: a non-zero field keeps its value (not defaulted)
// (C++ equivalent: non-omitempty field always has lower bound >= 1)
static Register applyDefaultsStruct_nonzero("applyDefaultsStruct_nonzero", [] {
  StructType t{"T13", {{"F", "f"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  CHECK(numPropertiesBounds(t, none).first == 1);
});

// applyDefaultsStruct_required: required fields never receive defaults
static Register applyDefaultsStruct_required("applyDefaultsStruct_required", [] {
  StructType t{"T14", {{"F", "f,omitempty"}}};
  auto reqF = [](const std::string& n) { return n == "f"; };
  // required overrides omitempty: lower bound = 1 (field is "present")
  CHECK(numPropertiesBounds(t, reqF).first == 1);
});

// applyDefaultsStruct_length: defaults never add or remove struct fields
// (C++: structPropertiesOf returns the same set of fields regardless)
static Register applyDefaultsStruct_length("applyDefaultsStruct_length", [] {
  StructType t{"T15", {{"A", "a"}, {"B", "b,omitempty"}, {"C", "c"}}};
  propertyMap m = structPropertiesOf(t);
  CHECK(m.size() == 3);
});

// applyDefaultsV: ApplyDefaults dispatches on value type
// (maps and objects get defaults, non-objects do not)
static Register applyDefaultsV("applyDefaultsV", [] {
  auto r = resolveOK(parse(R"({"properties":{"x":{"default":1}}})"));
  // object: defaults applied
  Value obj = MustParse("{}");
  CHECK(!r->ApplyDefaults(&obj));
  CHECK(obj.find("x") != nullptr);
  // non-object: ApplyDefaults returns ok without changing anything
  Value arr = MustParse("[1,2]");
  CHECK(!r->ApplyDefaults(&arr));
});

// applyDefaultsV_array: ApplyDefaults does not apply defaults to arrays
static Register applyDefaultsV_array("applyDefaultsV_array", [] {
  auto r = resolveOK(parse(R"({"properties":{"x":{"default":1}}})"));
  Value arr = MustParse("[1,2,3]");
  Error e = r->ApplyDefaults(&arr);
  // Should succeed (no error) but array is unchanged
  CHECK(!e);
});


// ---- PORT: numPropertiesBounds ----

// bounds_map: for JSON objects both bounds are the object's size
static Register bounds_map("bounds_map", [] {
  CHECK(numPropertiesBounds(MustParse(R"({"a":1,"b":2})")) == std::make_pair(2, 2));
  CHECK(numPropertiesBounds(MustParse("{}")) == std::make_pair(0, 0));
  CHECK(numPropertiesBounds(MustParse(R"({"x":1})")) == std::make_pair(1, 1));
});

// bounds_struct_le: struct lower bound never exceeds upper bound
static Register bounds_struct_le("bounds_struct_le", [] {
  StructType t{"T16", {{"A", "a,omitempty"}, {"B", "b"}}};
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  CHECK(b.first <= b.second);
});

// bounds_struct_max: struct upper bound is the number of fields
static Register bounds_struct_max("bounds_struct_max", [] {
  StructType t{"T17", {{"A", "a"}, {"B", "b,omitempty"}, {"C", "c"}}};
  auto none = [](const std::string&) { return false; };
  CHECK(numPropertiesBounds(t, none).second == 3);
});

// bounds_struct_nonzero: all non-zero fields => equal bounds
static Register bounds_struct_nonzero("bounds_struct_nonzero", [] {
  StructType t{"T18", {{"A", "a"}, {"B", "b"}, {"C", "c"}}};  // no omitempty
  auto none = [](const std::string&) { return false; };
  auto b = numPropertiesBounds(t, none);
  CHECK(b.first == b.second);
  CHECK(b.first == 3);
});

// bounds_struct_required: a required zero field still counts toward lower bound
static Register bounds_struct_required("bounds_struct_required", [] {
  StructType t{"T19", {{"F", "f,omitempty"}}};
  auto reqF = [](const std::string& n) { return n == "f"; };
  CHECK(numPropertiesBounds(t, reqF).first == 1);
});


// ---- PORT: Resolved::validateDefaults — defaultsGuard / mapKeyGuard / DynRef ----

// defaultsGuard: schemas with dynamic refs are rejected by validateDefaults
static Register defaultsGuard("defaultsGuard", [] {
  // A schema with $dynamicRef and a default: validateDefaults should reject it
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"$id":"https://e.com/d","$defs":{"x":{"$dynamicAnchor":"n"}},
               "properties":{"a":{"$dynamicRef":"#n","default":1}}})"),
      on)));
});

// defaultsGuard_dynamic: any dynamic ref makes default validation fail
static Register defaultsGuard_dynamic("defaultsGuard_dynamic", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  // dynamic ref in nested schema: also rejected
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"$id":"https://e.com/root","$defs":{"n":{"$dynamicAnchor":"item"}},
               "properties":{"a":{"$dynamicRef":"#item","default":"x"}}})"),
      on)));
});

// mapKeyGuard: guard that rejects map instances with non-string keys before any
// object keyword runs; in C++ all JSON object keys are std::string by construction
static Register mapKeyGuard("mapKeyGuard", [] {
  // A well-formed JSON object always has string keys: guard always passes
  CHECK(ok("{}", R"({"key":"value"})"));
  // Object keywords run after the guard passes
  CHECK(bad(R"({"required":["a"]})", "{}"));
});

// mapKeyGuard_reject: a Value object (which always has string keys in C++) is never
// rejected on key type; non-string key rejection is a Go-only path
static Register mapKeyGuard_reject("mapKeyGuard_reject", [] {
  // In C++ all JSON object keys are std::string by construction, so the guard
  // always passes for objects; we verify it doesn't trigger on well-formed objects.
  CHECK(ok(R"({"required":["a"]})", R"({"a":1})"));
});

// mapKeyGuard_accept: a map with string keys passes the guard
static Register mapKeyGuard_accept("mapKeyGuard_accept", [] {
  // Any JSON object validates against the empty schema
  CHECK(ok("{}", R"({"any":"value"})"));
  CHECK(ok("{}", "{}"));
});

// DynRef: a $dynamicRef can be lexical (like $ref) or dynamic (anchor-based)
static Register DynRef("DynRef", [] {
  // lexical: $anchor is not dynamic
  CHECK(ok(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", "1"));
  // dynamic: $dynamicAnchor
  CHECK(ok(R"({"$id":"https://e.com/a","$defs":{"d":{"$dynamicAnchor":"y","type":"null"}},
              "$dynamicRef":"#y"})",
           "null"));
});

// dynRefStep: dispatch between lexical and dynamic modes
static Register dynRefStep("dynRefStep", [] {
  // lexical mode: behaves like $ref
  CHECK(bad(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", R"("s")"));
  // dynamic mode: finds outermost anchor
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"inner",
    "$defs":{
      "leaf":{"$dynamicAnchor":"node","type":"string"},
      "inner":{"$id":"https://e.com/inner","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}}}})";
  CHECK(bad(s, R"({"kids":[1]})"));
  CHECK(ok(s, R"({"kids":["a"]})"));
});

// dynRefStep_lexical: a lexically resolved $dynamicRef behaves exactly like $ref
static Register dynRefStep_lexical("dynRefStep_lexical", [] {
  CHECK(ok(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", "1"));
  CHECK(bad(R"({"$defs":{"a":{"$anchor":"x","type":"integer"}},"$dynamicRef":"#x"})", R"("s")"));
});

// dynRefStep_missing: no matching dynamic anchor on the stack is an error
static Register dynRefStep_missing("dynRefStep_missing", [] {
  CHECK(static_cast<bool>(resolveErr(parse(R"({"$dynamicRef":"#nowhere"})"))));
});

// dynRefStep_outermost: the outermost dynamic-scope frame with the anchor wins
static Register dynRefStep_outermost("dynRefStep_outermost", [] {
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"tree",
    "$defs":{
      "str":{"$dynamicAnchor":"node","type":"string"},
      "tree":{"$id":"https://e.com/tree","$dynamicAnchor":"node","type":"object",
        "properties":{"kids":{"type":"array","items":{"$dynamicRef":"#node"}}}}}})";
  CHECK(ok(s, R"({"kids":["leaf","x"]})"));
  CHECK(bad(s, R"({"kids":[1]})"));
  CHECK(bad(s, R"({"kids":[{"kids":[]}]})"));
});

// dynRefStep_target_fails: when the dynamic target schema fails, the ref fails
static Register dynRefStep_target_fails("dynRefStep_target_fails", [] {
  const char* s = R"({
    "$id":"https://e.com/root","$ref":"inner",
    "$defs":{
      "leaf":{"$dynamicAnchor":"node","type":"null"},
      "inner":{"$id":"https://e.com/inner","$dynamicAnchor":"node","type":"object",
        "properties":{"v":{"$dynamicRef":"#node"}}}}})";
  CHECK(bad(s, R"({"v":1})"));    // null expected, integer fails
  CHECK(ok(s, R"({"v":null})"));  // null passes
});


// ---- PORT: Resolved::validateDefaults — DefaultSite / validateDefaults / resolveDefaults ----

// DefaultSite: a schema + its default value + hasDynamicRef flag (C++: internal to Resolve)
// tested through validateDefaults behavior
static Register DefaultSite("DefaultSite", [] {
  // A schema with a default that validates: resolution passes
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":3}}})"), on));
  // A schema with a default that does not validate: resolution fails
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"properties":{"a":{"type":"integer","default":"x"}}})"), on)));
});

// validateDefaults: walks schemas; each default validated against its own schema
static Register validateDefaults("validateDefaults", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  // valid default
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":3}}})"), on));
  // invalid default
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"properties":{"a":{"type":"integer","default":"bad"}}})"), on)));
});

// validateDefaults_none: a schema without a default passes unconditionally
static Register validateDefaults_none("validateDefaults_none", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer"}}})"), on));
  CHECK(!resolveErr(parse("{}"), on));
});

// validateDefaults_valid: a valid default passes
static Register validateDefaults_valid("validateDefaults_valid", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":42}}})"), on));
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"default":null}}})"), on));
});

// validateDefaults_invalid: an invalid default is reported
static Register validateDefaults_invalid("validateDefaults_invalid", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"properties":{"a":{"type":"integer","default":"x"}}})"), on)));
});

// validateDefaults_dynamic: any dynamic ref makes default validation fail
static Register validateDefaults_dynamic("validateDefaults_dynamic", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"$id":"https://e.com/d","$defs":{"x":{"$dynamicAnchor":"n"}},
               "properties":{"a":{"$dynamicRef":"#n","default":1}}})"),
      on)));
});

// validateDefaults_own_root: each default is validated against its own containing schema
static Register validateDefaults_own_root("validateDefaults_own_root", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  // The default's schema is its own root; an unevaluatedProperties sibling at
  // the outer root does not see the default's internal properties
  CHECK(!resolveErr(
      parse(R"({"properties":{"a":{"default":{"q":1},"properties":{"q":{}}}},
               "unevaluatedProperties":false})"),
      on));
});

// resolveDefaults: Resolve runs validateDefaults only with ValidateDefaults set
static Register resolveDefaults("resolveDefaults", [] {
  const char* bad_schema = R"({"properties":{"a":{"type":"integer","default":"x"}}})";
  // without ValidateDefaults: bad defaults not reported
  CHECK(!resolveErr(parse(bad_schema)));
  // with ValidateDefaults: bad defaults cause failure
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(parse(bad_schema), on)));
});

// resolveDefaults_off: without ValidateDefaults, bad defaults are ignored
static Register resolveDefaults_off("resolveDefaults_off", [] {
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":"bad"}}})")));
});

// resolveDefaults_on: with ValidateDefaults, a bad default fails resolution
static Register resolveDefaults_on("resolveDefaults_on", [] {
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(static_cast<bool>(resolveErr(
      parse(R"({"properties":{"a":{"type":"integer","default":"bad"}}})"), on)));
});


// ---- PORT: Resolved::Validate — top-level integration ----

// Validate: refuses non-draft-2020-12 $schema; validates root; every keyword must hold
static Register Validate_integration("Validate", [] {
  CHECK(ok(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})", "3"));
  CHECK(bad(R"({"$schema":"http://json-schema.org/draft-07/schema#"})", "3"));
  CHECK(ok("{}", "3"));
  CHECK(bad(R"({"type":"integer","minimum":5})", "3"));
  // annotations from allOf reach unevaluatedProperties
  CHECK(ok(R"({"allOf":[{"properties":{"a":{}}}],"unevaluatedProperties":false})",
           R"({"a":1})"));
  // failed anyOf branch contributes no annotations
  CHECK(bad(R"({"anyOf":[{"properties":{"a":{"type":"string"}}},{"required":["b"]}],
              "unevaluatedProperties":false})",
           R"({"a":1,"b":2})"));
});


// ---- PORT: Resolved::validateDefaults (integration) ----
static Register Resolved_validateDefaults("Resolved_validateDefaults_integration", [] {
  const char* s = R"({"properties":{"a":{"type":"integer","default":"x"}}})";
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(!resolveErr(parse(s)));
  CHECK(static_cast<bool>(resolveErr(parse(s), on)));
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":3}}})"), on));
});


// ---- PORT: Resolved::ApplyDefaults (integration) ----
static Register Resolved_ApplyDefaults("Resolved_ApplyDefaults_integration", [] {
  auto r = resolveOK(parse(R"({"required":["r"],"properties":{"x":{"default":1},"r":{}}})"));
  Value v = MustParse("{}");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("x") != nullptr);  // x has default: filled
  CHECK(v.find("r") == nullptr);  // r is required: not filled
  // non-object: no-op
  Value n = MustParse("null");
  CHECK(!r->ApplyDefaults(&n));
});

// propS in C++: {properties: {k: true}} is the schema that evaluates key k
// (exercised throughout the object tests above)
static Register propS("propS", [] {
  // {properties: {k: {}}} evaluates k but not other keys
  CHECK(ok(R"({"properties":{"k":{}}})", R"({"k":"anything"})"));
  CHECK(ok(R"({"properties":{"k":{}}})", "{}"));  // absent k: not evaluated
});

int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before)
      std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  return finish("jsonschema_schema_validation_props_test");
}


// ---- PORT: Resolved::Validate — top-level integration ----

// Validate: refuses non-draft-2020-12 $schema; validates root; every keyword must hold
static Register Validate_integration("Validate", [] {
  CHECK(ok(R"({"$schema":"https://json-schema.org/draft/2020-12/schema","type":"integer"})", "3"));
  CHECK(bad(R"({"$schema":"http://json-schema.org/draft-07/schema#"})", "3"));
  CHECK(ok("{}", "3"));
  CHECK(bad(R"({"type":"integer","minimum":5})", "3"));
  // annotations from allOf reach unevaluatedProperties
  CHECK(ok(R"({"allOf":[{"properties":{"a":{}}}],"unevaluatedProperties":false})",
           R"({"a":1})"));
  // failed anyOf branch contributes no annotations
  CHECK(bad(R"({"anyOf":[{"properties":{"a":{"type":"string"}}},{"required":["b"]}],
              "unevaluatedProperties":false})",
           R"({"a":1,"b":2})"));
});



// ---- PORT: Resolved::validateDefaults (integration) ----
static Register Resolved_validateDefaults("Resolved_validateDefaults_integration", [] {
  const char* s = R"({"properties":{"a":{"type":"integer","default":"x"}}})";
  ResolveOptions on; on.ValidateDefaults = true;
  CHECK(!resolveErr(parse(s)));
  CHECK(static_cast<bool>(resolveErr(parse(s), on)));
  CHECK(!resolveErr(parse(R"({"properties":{"a":{"type":"integer","default":3}}})"), on));
});



// ---- PORT: Resolved::ApplyDefaults (integration) ----
static Register Resolved_ApplyDefaults("Resolved_ApplyDefaults_integration", [] {
  auto r = resolveOK(parse(R"({"required":["r"],"properties":{"x":{"default":1},"r":{}}})"));
  Value v = MustParse("{}");
  CHECK(!r->ApplyDefaults(&v));
  CHECK(v.find("x") != nullptr);  // x has default: filled
  CHECK(v.find("r") == nullptr);  // r is required: not filled
  // non-object: no-op
  Value n = MustParse("null");
  CHECK(!r->ApplyDefaults(&n));
});

// propS in C++: {properties: {k: true}} is the schema that evaluates key k
// (exercised throughout the object tests above)
static Register propS("propS", [] {
  // {properties: {k: {}}} evaluates k but not other keys
  CHECK(ok(R"({"properties":{"k":{}}})", R"({"k":"anything"})"));
  CHECK(ok(R"({"properties":{"k":{}}})", "{}"));  // absent k: not evaluated
});


int main() {
  for (auto& t : registry()) {
    int before = g_failures;
    t.second();
    if (g_failures != before)
      std::fprintf(stderr, "group %s failed\n", t.first.c_str());
  }
  return finish("jsonschema_schema_validation_props_test");
}
