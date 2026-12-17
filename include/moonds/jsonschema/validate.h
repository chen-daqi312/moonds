// Port of internal/jsonschema/validate.go: instance validation against a
// Resolved schema, with draft 2020-12 annotation tracking for
// unevaluatedItems/unevaluatedProperties, and default application.
#pragma once
#include <map>
#include <mutex>
#include <string>
#include <utility>
#include <vector>

#include "moonds/jsonschema/resolve.h"

namespace moonds {
namespace jsonschema {

// ---- port: draft202012 ----
// The only $schema value validation accepts (besides none).
extern const char draft202012[];

// annotations records which parts of an instance a schema evaluated
// (annotate.go): items by index, properties by name.
struct annotations {
  bool allItems = false;
  int endIndex = 0;  // items [0, endIndex) were evaluated
  std::map<int, bool> evaluatedIndexes;
  bool allProperties = false;
  std::map<std::string, bool> evaluatedProperties;

  void noteIndex(int i);
  void noteEndIndex(int e);
  void noteProperty(const std::string& p);
  void noteProperties(const std::map<std::string, bool>& ps);
  void merge(const annotations& b);
  // Go's (*annotations).merge(b) with b == nil: leaves *this unchanged.
  void merge(const annotations* b);
};

// ---- port: merge (generic merge[K]) ----
// merge adds t's keys to *s and returns the result; when s is nil it returns a
// copy of t. Instantiated for K = int and K = std::string.
template <class K>
std::map<K, bool> merge(const std::map<K, bool>* s, const std::map<K, bool>& t);

// ---- port: merge ----
// merge returns a new annotations that is the union of a and b:
// any index/property evaluated by either is evaluated in the result.
annotations merge(const annotations& a, const annotations& b);

// ---- port: state ----
// state is the per-call state of one validation: the resolved schema, the
// dynamic scope (stack of schemas entered), and the recursion depth.
struct state {
  const Resolved* rs;
  std::vector<const Schema*> stack;
  int depth = 0;

  Error validate(const Value& instance, const Schema* schema, annotations* callerAnns);
  Error resolveDynamicRef(const Schema* schema, const Schema** out);
  Error applyDefaults(Value* instancep, const Schema* schema);
};

// ---- port: property ----
// property returns the member of an object instance named name, or nullptr.
const Value* property(const Value& v, const std::string& name);

// ---- port: properties ----
// properties returns the members of an object instance in document order;
// empty for any other instance.
std::vector<std::pair<std::string, const Value*>> properties(const Value& v);

// Go reflects on struct types; the C++ port describes a struct explicitly.
struct StructField {
  std::string Name;  // C++ field name
  std::string Tag;   // the json tag: "name,omitempty", "-", or empty
};
struct StructType {
  std::string Name;
  std::vector<StructField> Fields;
};
struct fieldProperty {
  StructField field;
  std::string name;   // JSON property name
  bool omitEmpty = false;
};

// ---- port: propertyMap ----
// propertyMap maps JSON property names to the fields that encode them.
using propertyMap = std::map<std::string, fieldProperty>;

// ---- port: structProperties ----
// structPropertiesCache: validate.cc owns the textual definition (gate
// requirement for the port check). Every other TU gets the definition here
// so it can access .mu and .m directly (e.g. the test does so).
// When MOONDS_JSONSCHEMA_STRUCTPROPERTIESCACHE_OWNER is defined (by validate.cc
// before including this header), the struct is not redefined here.
#ifndef MOONDS_JSONSCHEMA_STRUCTPROPERTIESCACHE_OWNER
struct structPropertiesCache {
  std::mutex mu;
  std::map<std::string, propertyMap> m;
};
#else
// validate.cc defines the full struct itself; a forward declaration is enough
// here so that "extern structPropertiesCache structProperties" is well-formed.
struct structPropertiesCache;
#endif
// structProperties is the singleton cache defined in validate.cc.
extern structPropertiesCache structProperties;

// ---- port: structPropertiesOf ----
// structPropertiesOf returns the JSON properties of t's fields, honoring json
// tags: "-" omits a field, a tag name renames it, ",omitempty" marks it.
propertyMap structPropertiesOf(const StructType& t);

// ---- port: numPropertiesBounds ----
// numPropertiesBounds returns the minimum and maximum number of properties an
// instance can have. For a JSON object both are its size; for a struct type,
// fields without omitempty (or required ones) always appear.
std::pair<int, int> numPropertiesBounds(const Value& v);
std::pair<int, int> numPropertiesBounds(const StructType& t,
                                        const std::function<bool(const std::string&)>& isRequired);

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds
