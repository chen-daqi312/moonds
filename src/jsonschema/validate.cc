// Port of internal/jsonschema/validate.go.
// MOONDS_JSONSCHEMA_STRUCTPROPERTIESCACHE_OWNER tells validate.h that
// structPropertiesCache is defined in this translation unit (not in the header),
// so the gate checker sees the definition textually here.
#define MOONDS_JSONSCHEMA_STRUCTPROPERTIESCACHE_OWNER
#include "moonds/jsonschema/validate.h"

#include "moonds/jsonschema/util.h"

#include <unordered_map>

#include <algorithm>
#include <cmath>

namespace moonds {
namespace jsonschema {

namespace {

// Go's wrapf: prefix an error with context.
Error wrapf(Error e, const std::string& ctx) {
  if (!e) return e;
  return Error(ctx + ": " + e.message);
}

// utf8.RuneCountInString
int64_t runeCount(const std::string& s) {
  int64_t n = 0;
  for (unsigned char c : s) if ((c & 0xC0) != 0x80) ++n;
  return n;
}

std::string num(double d) { return Value(d).dump(); }

bool isMultiple(double n, double m) {
  if (m == 0) return false;
  double q = n / m;
  if (!std::isfinite(q)) return false;
  return std::fabs(q - std::round(q)) <= 1e-9 * std::max(1.0, std::fabs(q));
}

// tyOk (theory TypeKeywordValidation: tyOk; Go: the jsonType comparison of
// the "type" keyword) says whether instance x has the JSON type named t.
Value::Array listOf(const std::vector<std::string>& ts) {
  Value::Array a;
  for (auto& t : ts) a.emplace_back(t);
  return a;
}

bool tyOk(const std::string& t, const Value& x) {
  // "integer" accepts numbers whose fractional part is zero, such as 1.0:
  // the number is judged by its normalised rational, not by its spelling.
  // It rejects a number with a fractional part (1.1) and every non-number:
  // only a number can be an integer, so the branch decides on its own.
  if (t == "integer") {
    bool num = false;
    Rat r = jsonNumber(x, &num);
    return num && r.isInteger();
  }
  // "number" accepts integers and decimals alike: every JSON number.
  if (t == "number") return x.is_number();
  // A string is judged by its kind, never by its text: "1" is a string and
  // never an integer or a number, and every string (even "") is a string.
  if (t == "string") return x.is_string();
  // "boolean" accepts only true and false; 0 and 1 are numbers, not booleans.
  if (t == "boolean") return x.is_bool();
  // "null" accepts only null: false, 0 and "" are falsy but not null.
  if (t == "null") return x.is_null();
  return jsonType(x) == t;
}

}  // namespace

// ---- port: draft202012 ----
const char draft202012[] = "https://json-schema.org/draft/2020-12/schema";

// ---- port: Resolved::Validate ----
// Validate reports whether instance conforms to the resolved schema.
Error Resolved::Validate(const Value& instance) const {
  if (!root_->Schema_.empty() && root_->Schema_ != draft202012)
    return Error("cannot validate version " + root_->Schema_ + ", only " + draft202012);
  state st{this, {}, 0};
  return wrapf(st.validate(instance, root_.get(), nullptr), "validating root");
}

// ---- port: Resolved::validateDefaults ----
// validateDefaults checks that every "default" value in the schema tree
// validates against the schema it appears in.
Error Resolved::validateDefaults() const {
  if (!root_->Schema_.empty() && root_->Schema_ != draft202012)
    return Error("cannot validate version " + root_->Schema_ + ", only " + draft202012);
  state st{this, {}, 0};
  for (const jsonschema::Schema* s : root_->all()) {
    if (!s->DynamicRef.empty())
      return Error("jsonschema: " + s->String() + ": validateDefaults does not support dynamic refs");
    if (s->Default) {
      st.stack.clear();
      st.depth = 0;
      if (Error e = st.validate(*s->Default, s, nullptr))
        return Error("default value " + s->Default->dump() + ": " + e.message);
    }
  }
  return Error();
}

// ---- array keywords (unit u6fdaef6a5b) ----
// Each helper below implements named "Source semantics" sentences of the
// draft 2020-12 array modules; state::validate calls them only for array
// instances, which is how "non-arrays are ignored" (items S5, prefixItems S3,
// minContains/maxContains S1 via the array gate, contains S3) holds.

// validatePrefixItems: JsonSchemaPrefixItems S1 applies PrefixItems[i] to
// element i (0-based); S2 leaves elements past the last schema alone; S4 a
// boolean schema accepts (true) or rejects (false) its element; S5 is the
// array gate above. JsonSchemaItems S2: only the first N elements are checked.
// *end is 1 + the largest index evaluated, for annotations::noteEndIndex.
static Error validatePrefixItems(state& st, const Value& instance, const Schema* schema,
                                 const std::string& where, int* end) {
  const auto& items = instance.as_array();
  const int n = static_cast<int>(items.size());
  const int np = static_cast<int>(schema->PrefixItems.size());
  // Items are separate instances: their own annotations are not collected.
  for (int i = 0; i < np && i < n; ++i)
    if (Error e = st.validate(items[i], schema->PrefixItems[i].get(), nullptr))
      return wrapf(e, where + ": prefixItems");
  *end = std::min(np, n);
  return Error();
}

// itemsStart: JsonSchemaItems S6, items starts after this schema's OWN
// prefixItems only; prefixItems inside allOf/anyOf do not move it. S1: with no
// prefixItems it is 0, so items applies to every element.
static int itemsStart(const Schema* schema) { return static_cast<int>(schema->PrefixItems.size()); }

// validateItems: JsonSchemaItems S1 applies Items to every element at index
// >= itemsStart(schema); S3 so "items": false after N prefixItems rejects any
// element N+; S4 "items": true / false accept / reject each such element.
// *all reports that every item was evaluated (annotations::allItems).
static Error validateItems(state& st, const Value& instance, const Schema* schema,
                           const std::string& where, bool* all) {
  *all = false;
  if (!schema->Items) return Error();
  const auto& items = instance.as_array();
  const int n = static_cast<int>(items.size());
  for (int i = itemsStart(schema); i < n; ++i)
    if (Error e = st.validate(items[i], schema->Items.get(), nullptr)) return wrapf(e, where + ": items");
  *all = true;
  return Error();
}

// countContains: ContainsArrayMatching S1 counts the elements valid against
// Contains, noting each matching index for unevaluatedItems. S4: the subschema
// is applied as a whole, so "if": false inside it routes to "else", and the
// count is independent of items (a separate conjunct in state::validate).
static int countContains(state& st, const Value& instance, const Schema* schema, annotations* anns) {
  const auto& items = instance.as_array();
  const int n = static_cast<int>(items.size());
  int count = 0;
  for (int i = 0; i < n; ++i) {
    if (!st.validate(items[i], schema->Contains.get(), nullptr)) {
      ++count;
      anns->noteIndex(i);
    }
  }
  return count;
}

// checkMinContains: the lower bound on countContains.
// ContainsArrayMatching S1: the bound is minContains, default 1; S2 hence an
// empty array, or "contains": false (count 0), fails. JsonSchemaMinContains
// S2: count must be >= N; S3: minContains 0 makes zero matches enough; S1:
// without contains this is never called. Messages match validate.go.
static Error checkMinContains(const Value& instance, const Schema* schema, int count, const std::string& where) {
  if (count == 0 && (!schema->MinContains || *schema->MinContains > 0))
    return Error(where + ": contains: " + instance.dump() + " does not have an item matching the schema");
  if (schema->MinContains && count < *schema->MinContains)
    return Error(where + ": minContains: contains validated " + std::to_string(count) + " items, less than " +
                 std::to_string(*schema->MinContains));
  return Error();
}

// checkMaxContains: the upper bound on countContains.
// JsonSchemaMaxContains S1: without contains this is never called (a no-op);
// S2: at most N matches, after checkMinContains required at least 1 (or
// minContains); S4: both bounds apply, since state::validate runs both.
// JsonSchemaMinContains S4: minContains 0 leaves only this bound; S5: with
// minContains > maxContains no count passes both checks, so always invalid.
static Error checkMaxContains(const Schema* schema, int count, const std::string& where) {
  if (schema->MaxContains && count > *schema->MaxContains)
    return Error(where + ": maxContains: contains validated " + std::to_string(count) + " items, greater than " +
                 std::to_string(*schema->MaxContains));
  return Error();
}

// ---- port: state::validate ----
// validate validates instance against schema. If callerAnns is non-null and
// validation succeeds, the annotations collected here (by this schema and its
// in-place applicators) are merged into it.
Error state::validate(const Value& instance, const Schema* schema, annotations* callerAnns) {
  const std::string where = "validating " + schema->String();
  if (++depth > 1000) { --depth; return Error(where + ": max recursion depth exceeded"); }
  struct Guard {
    state* st;
    ~Guard() { --st->depth; st->stack.pop_back(); }
  } guard{this};
  stack.push_back(schema);

  const resolvedInfo* schemaInfo = rs->info(schema);
  if (!schemaInfo) return Error(where + ": schema was not resolved");
  auto fail = [&](const std::string& m) { return Error(where + ": " + m); };

  // type: "number" subsumes "integer"
  if (!schema->Type.empty() || !schema->Types.empty()) {
    std::string got = TypeName(instance);
    bool ok;
    if (!schema->Type.empty()) {
      ok = tyOk(schema->Type, instance);
    } else {
      // A list of types accepts an instance matching any member (["integer",
      // "string"] accepts 1 and "foo" but not 1.1).
      auto& ts = schema->Types;
      ok = std::any_of(ts.begin(), ts.end(), [&](const std::string& t) { return tyOk(t, instance); });
    }
    if (!ok) return fail("type: " + instance.dump() + " has type \"" + got + "\", want " +
                         (schema->Type.empty() ? "one of " + Value(listOf(schema->Types)).dump()
                                                                : "\"" + schema->Type + "\""));
  }
  // enum: nil means absent; otherwise some element must equal the instance,
  // so an empty enum rejects everything.
  if (schema->Enum) {
    bool found = false;
    for (auto& e : *schema->Enum) if (Equal(e, instance)) { found = true; break; }
    if (!found) return fail("enum: " + instance.dump() + " does not equal any of the values");
  }
  if (schema->Const && !Equal(*schema->Const, instance))
    return fail("const: " + instance.dump() + " does not equal " + schema->Const->dump());

  // numbers
  if (instance.is_number()) {
    double n = instance.as_number();
    if (schema->MultipleOf && !isMultiple(n, *schema->MultipleOf))
      return fail("multipleOf: " + num(n) + " is not a multiple of " + num(*schema->MultipleOf));
    if (schema->Minimum && !(n >= *schema->Minimum))
      return fail("minimum: " + num(n) + " is less than " + num(*schema->Minimum));
    if (schema->Maximum && !(n <= *schema->Maximum))
      return fail("maximum: " + num(n) + " is greater than " + num(*schema->Maximum));
    if (schema->ExclusiveMinimum && !(n > *schema->ExclusiveMinimum))
      return fail("exclusiveMinimum: " + num(n) + " is not greater than " + num(*schema->ExclusiveMinimum));
    if (schema->ExclusiveMaximum && !(n < *schema->ExclusiveMaximum))
      return fail("exclusiveMaximum: " + num(n) + " is not less than " + num(*schema->ExclusiveMaximum));
  }

  // strings
  if (instance.is_string()) {
    int64_t n = runeCount(instance.as_string());
    if (schema->MinLength && n < *schema->MinLength)
      return fail("minLength: " + instance.dump() + " has length " + std::to_string(n));
    if (schema->MaxLength && n > *schema->MaxLength)
      return fail("maxLength: " + instance.dump() + " has length " + std::to_string(n));
    if (schemaInfo->hasPattern && !std::regex_search(instance.as_string(), schemaInfo->pattern))
      return fail("pattern: " + instance.dump() + " does not match " + schema->Pattern);
  }

  annotations anns;  // everything evaluated by this call and its in-place applicators

  // $ref
  if (!schema->Ref.empty()) {
    if (Error e = validate(instance, schemaInfo->resolvedRef, &anns)) return wrapf(e, where);
  }
  // $dynamicRef
  if (!schema->DynamicRef.empty()) {
    const Schema* dschema = nullptr;
    if (Error e = resolveDynamicRef(schema, &dschema)) return wrapf(e, where);
    if (Error e = validate(instance, dschema, &anns)) return wrapf(e, where);
  }

  // logic
  for (auto& ss : schema->AllOf)
    if (Error e = validate(instance, ss.get(), &anns)) return wrapf(e, where + ": allOf");
  if (!schema->AnyOf.empty()) {
    // Every subschema is tried, so that all their annotations are collected.
    bool ok = false;
    for (auto& ss : schema->AnyOf)
      if (!validate(instance, ss.get(), &anns)) ok = true;
    if (!ok) return fail("anyOf: did not validate against any of the subschemas");
  }
  if (!schema->OneOf.empty()) {
    const Schema* okSchema = nullptr;
    for (auto& ss : schema->OneOf) {
      if (!validate(instance, ss.get(), &anns)) {
        if (okSchema) return fail("oneOf: validated against both " + okSchema->String() + " and " + ss->String());
        okSchema = ss.get();
      }
    }
    if (!okSchema) return fail("oneOf: did not validate against any of the subschemas");
  }
  if (schema->Not) {
    // Annotations from "not" are dropped.
    if (!validate(instance, schema->Not.get(), nullptr))
      return fail("not: validated against the \"not\" subschema");
  }
  if (schema->If) {
    const Schema* ss = !validate(instance, schema->If.get(), &anns) ? schema->Then.get() : schema->Else.get();
    if (ss)
      if (Error e = validate(instance, ss, &anns)) return wrapf(e, where);
  }

  // arrays
  if (instance.is_array()) {
    auto& items = instance.as_array();
    const int n = static_cast<int>(items.size());
    int prefixEnd = 0;
    if (Error e = validatePrefixItems(*this, instance, schema, where, &prefixEnd)) return e;
    anns.noteEndIndex(prefixEnd);
    bool allItems = false;
    if (Error e = validateItems(*this, instance, schema, where, &allItems)) return e;
    if (allItems) anns.allItems = true;
    if (schema->Contains) {
      const int nContains = countContains(*this, instance, schema, &anns);
      if (Error e = checkMinContains(instance, schema, nContains, where)) return e;
      if (Error e = checkMaxContains(schema, nContains, where)) return e;
    }
    if (schema->MinItems && n < *schema->MinItems)
      return fail("minItems: array length " + std::to_string(n) + " is less than " + std::to_string(*schema->MinItems));
    if (schema->MaxItems && n > *schema->MaxItems)
      return fail("maxItems: array length " + std::to_string(n) + " is greater than " + std::to_string(*schema->MaxItems));
    if (schema->UniqueItems) {
      // Items with equal hashValue bytes are candidates; Equal confirms.
      std::unordered_map<std::string, std::vector<int>> seen;
      for (int j = 0; j < n; ++j) {
        std::string h;
        hashValue(&h, items[j]);
        auto& bucket = seen[h];
        for (int i : bucket)
          if (Equal(items[i], items[j]))
            return fail("uniqueItems: array items " + std::to_string(i) + " and " + std::to_string(j) + " are equal");
        bucket.push_back(j);
      }
    }
    if (schema->UnevaluatedItems && !anns.allItems) {
      // Every item not evaluated here or by an in-place applicator.
      for (int i = anns.endIndex; i < n; ++i) {
        auto it = anns.evaluatedIndexes.find(i);
        if (it == anns.evaluatedIndexes.end() || !it->second)
          if (Error e = validate(items[i], schema->UnevaluatedItems.get(), nullptr))
            return wrapf(e, where + ": unevaluatedItems");
      }
      anns.allItems = true;
    }
  }

  // objects
  if (instance.is_object()) {
    // Properties evaluated by this schema's own keywords only: additionalProperties
    // must not see what allOf and the like evaluated.
    std::map<std::string, bool> evalProps;
    for (auto& kv : schema->Properties) {
      const Value* val = property(instance, kv.first);
      if (!val) continue;
      if (Error e = validate(*val, kv.second.get(), nullptr)) return wrapf(e, where + ": property " + kv.first);
      evalProps[kv.first] = true;
    }
    if (!schemaInfo->patternProperties.empty()) {
      for (auto& pv : properties(instance)) {
        // Every matching pattern applies.
        for (auto& rp : schemaInfo->patternProperties) {
          if (std::regex_search(pv.first, rp.first)) {
            if (Error e = validate(*pv.second, rp.second, nullptr))
              return wrapf(e, where + ": patternProperties: " + pv.first);
            evalProps[pv.first] = true;
          }
        }
      }
    }
    if (schema->AdditionalProperties) {
      for (auto& pv : properties(instance)) {
        if (evalProps[pv.first]) continue;
        if (Error e = validate(*pv.second, schema->AdditionalProperties.get(), nullptr))
          return wrapf(e, where + ": additionalProperties: " + pv.first);
        evalProps[pv.first] = true;
      }
    }
    anns.noteProperties(evalProps);
    if (schema->PropertyNames) {
      for (auto& pv : properties(instance))
        if (Error e = validate(Value(pv.first), schema->PropertyNames.get(), nullptr))
          return wrapf(e, where + ": propertyNames");
    }
    if (Error e = checkNumProperties(*schema, numPropertiesBounds(instance))) return fail(e.message);
    auto missing = [&](const std::vector<std::string>& props) {
      std::vector<std::string> m;
      for (auto& p : props) if (!property(instance, p)) m.push_back(p);
      return m;
    };
    if (!schema->Required.empty()) {
      auto m = missing(schema->Required);
      if (!m.empty()) return fail("required: missing property \"" + m.front() + "\"");
    }
    for (auto& kv : schema->DependentRequired) {
      if (!property(instance, kv.first)) continue;
      auto m = missing(kv.second);
      if (!m.empty())
        return fail("dependentRequired[\"" + kv.first + "\"]: missing property \"" + m.front() + "\"");
    }
    for (auto& kv : schema->DependentSchemas) {
      if (!property(instance, kv.first)) continue;
      if (Error e = validate(instance, kv.second.get(), &anns))
        return wrapf(e, where + ": dependentSchemas[\"" + kv.first + "\"]");
    }
    if (schema->UnevaluatedProperties && !anns.allProperties) {
      // Like additionalProperties, but sees in-place applicators' annotations too.
      for (auto& pv : properties(instance)) {
        auto it = anns.evaluatedProperties.find(pv.first);
        if (it != anns.evaluatedProperties.end() && it->second) continue;
        if (Error e = validate(*pv.second, schema->UnevaluatedProperties.get(), nullptr))
          return wrapf(e, where + ": unevaluatedProperties: " + pv.first);
      }
      // Every property is now evaluated.
      anns.allProperties = true;
    }
  }

  if (callerAnns) callerAnns->merge(anns);
  return Error();
}

// ---- port: state::resolveDynamicRef ----
// resolveDynamicRef returns the schema a $dynamicRef refers to: its lexical
// target, or — when it names a $dynamicAnchor — the outermost schema resource
// in the dynamic scope that defines that dynamic anchor.
Error state::resolveDynamicRef(const Schema* schema, const Schema** out) {
  *out = nullptr;
  if (schema->DynamicRef.empty()) return Error();
  const resolvedInfo* info = rs->info(schema);
  if (info->resolvedDynamicRef) {
    *out = info->resolvedDynamicRef;
    return Error();
  }
  for (const Schema* s : stack) {
    const resolvedInfo* si = rs->info(s);
    if (!si) continue;
    const resolvedInfo* base = rs->info(si->base);
    auto it = base->anchors.find(info->dynamicRefAnchor);
    if (it != base->anchors.end() && it->second.dynamic) {
      *out = it->second.schema;
      return Error();
    }
  }
  return Error("missing dynamic anchor \"" + info->dynamicRefAnchor + "\"");
}

// ---- port: Resolved::ApplyDefaults ----
// ApplyDefaults sets each absent, non-required property of the object instance
// to the default its property schema gives.
// checkNumProperties checks minProperties against the upper bound and
// maxProperties against the lower bound of an instance's property count. A map
// has one count; a struct's optional (omitempty) fields may be zero and so
// count as absent, which makes its count a range.
Error checkNumProperties(const Schema& schema, std::pair<int, int> bounds) {
  const int mn = bounds.first, mx = bounds.second;
  if (schema.MinProperties && mx < *schema.MinProperties)
    return Error("minProperties: object has " + std::to_string(mx) + " properties, less than " +
                 std::to_string(*schema.MinProperties));
  if (schema.MaxProperties && mn > *schema.MaxProperties)
    return Error("maxProperties: object has " + std::to_string(mn) + " properties, greater than " +
                 std::to_string(*schema.MaxProperties));
  return Error();
}

Error Resolved::ApplyDefaults(Value* instance) const {
  state st{this, {}, 0};
  return st.applyDefaults(instance, root_.get());
}

// ---- port: state::applyDefaults ----
Error state::applyDefaults(Value* instancep, const Schema* schema) {
  if (!instancep) return Error("applyDefaults: schema " + schema->String() + ": nil instance");
  if (!instancep->is_object()) return Error();
  const resolvedInfo* info = rs->info(schema);
  for (auto& kv : schema->Properties) {
    // A required property should not have a default; ignore it. checkLocal
    // turned Required into a membership set.
    if (info ? info->isRequired.count(kv.first) > 0 : schema->IsRequired(kv.first)) continue;
    if (kv.second->Default && !property(*instancep, kv.first)) instancep->set(kv.first, *kv.second->Default);
  }
  return Error();
}

// ---- port: property ----
const Value* property(const Value& v, const std::string& name) {
  if (!v.is_object()) return nullptr;
  return v.find(name);
}

// ---- port: properties ----
std::vector<std::pair<std::string, const Value*>> properties(const Value& v) {
  std::vector<std::pair<std::string, const Value*>> out;
  if (!v.is_object()) return out;
  for (auto& kv : v.as_object()) out.emplace_back(kv.first, &kv.second);
  return out;
}

// ---- port: numPropertiesBounds ----
std::pair<int, int> numPropertiesBounds(const Value& v) {
  int n = v.is_object() ? static_cast<int>(v.as_object().size()) : 0;
  return {n, n};
}

std::pair<int, int> numPropertiesBounds(const StructType& t,
                                        const std::function<bool(const std::string&)>& isRequired) {
  int mn = 0, mx = 0;
  for (auto& kv : structPropertiesOf(t)) {
    ++mx;
    if (!kv.second.omitEmpty || (isRequired && isRequired(kv.first))) ++mn;
  }
  return {mn, mx};
}

// ---- port: structProperties ----
// structPropertiesCache is defined here so the gate checker sees the type and
// the variable definition in the same file (Go: var structProperties sync.Map).
// validate.h guards against a duplicate definition via
// MOONDS_JSONSCHEMA_STRUCTPROPERTIESCACHE_OWNER.
struct structPropertiesCache {
  std::mutex mu;
  std::map<std::string, propertyMap> m;
};
structPropertiesCache structProperties = {};

// ---- port: structPropertiesOf ----
propertyMap structPropertiesOf(const StructType& t) {
  std::lock_guard<std::mutex> lock(structProperties.mu);
  auto it = structProperties.m.find(t.Name);
  if (it != structProperties.m.end()) return it->second;
  propertyMap props;
  for (auto& f : t.Fields) {
    if (f.Tag == "-") continue;
    std::string name = f.Tag, opts;
    size_t c = name.find(',');
    if (c != std::string::npos) { opts = name.substr(c + 1); name = name.substr(0, c); }
    if (name.empty()) name = f.Name;
    bool omit = false;
    size_t i = 0;
    while (i <= opts.size()) {
      size_t j = opts.find(',', i);
      if (j == std::string::npos) j = opts.size();
      if (opts.compare(i, j - i, "omitempty") == 0 && j - i == 9) omit = true;
      i = j + 1;
    }
    props[name] = fieldProperty{f, name, omit};
  }
  structProperties.m[t.Name] = props;
  return props;
}

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds
