// Port of internal/jsonschema/schema.go: the JSON Schema draft 2020-12 Schema
// type, its JSON encoding, and traversal over subschemas.
#pragma once
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <typeinfo>
#include <vector>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace jsonschema {

struct Schema;
using SchemaPtr = std::shared_ptr<Schema>;
struct ResolveOptions;
class Resolved;
struct resolvedInfo;

// ---- port: Schema ----
// Schema is a JSON schema object (draft 2020-12). Unset optional keywords are
// empty/nullopt/nullptr, as Go's zero values. The true schema is Schema{} and
// the false schema is falseSchema() ({"not": {}}).
struct Schema {
  // core
  std::string ID;       // $id
  std::string Schema_;  // $schema
  std::string Ref;      // $ref
  std::string Comment;  // $comment
  std::map<std::string, SchemaPtr> Defs;         // $defs
  std::map<std::string, SchemaPtr> Definitions;  // definitions (pre-2019 name)
  std::string Anchor;         // $anchor
  std::string DynamicAnchor;  // $dynamicAnchor
  std::string DynamicRef;     // $dynamicRef
  std::map<std::string, bool> Vocabulary;  // $vocabulary

  // metadata
  std::string Title;
  std::string Description;
  std::optional<Value> Default;
  bool Deprecated = false;
  bool ReadOnly = false;
  bool WriteOnly = false;
  std::vector<Value> Examples;

  // validation: exactly one of Type and Types is used for "type"
  std::string Type;
  std::vector<std::string> Types;
  // Enum: nullopt is Go's nil slice (keyword absent, accepts everything); an
  // engaged empty vector is "enum": [] and rejects every instance.
  std::optional<std::vector<Value>> Enum;
  std::optional<Value> Const;  // a present JSON null is Value(nullptr)

  // numbers
  std::optional<double> MultipleOf;
  std::optional<double> Minimum;
  std::optional<double> Maximum;
  std::optional<double> ExclusiveMinimum;
  std::optional<double> ExclusiveMaximum;

  // strings
  std::optional<int64_t> MinLength;
  std::optional<int64_t> MaxLength;
  std::string Pattern;

  // arrays
  std::vector<SchemaPtr> PrefixItems;
  SchemaPtr Items;
  std::optional<int64_t> MinItems;
  std::optional<int64_t> MaxItems;
  SchemaPtr AdditionalItems;
  bool UniqueItems = false;
  SchemaPtr Contains;
  std::optional<int64_t> MinContains;
  std::optional<int64_t> MaxContains;
  SchemaPtr UnevaluatedItems;

  // objects
  std::optional<int64_t> MinProperties;
  std::optional<int64_t> MaxProperties;
  std::vector<std::string> Required;
  std::map<std::string, std::vector<std::string>> DependentRequired;
  std::map<std::string, SchemaPtr> Properties;
  std::map<std::string, SchemaPtr> PatternProperties;
  SchemaPtr AdditionalProperties;
  SchemaPtr PropertyNames;
  SchemaPtr UnevaluatedProperties;

  // logic
  std::vector<SchemaPtr> AllOf;
  std::vector<SchemaPtr> AnyOf;
  std::vector<SchemaPtr> OneOf;
  SchemaPtr Not;
  SchemaPtr If;
  SchemaPtr Then;
  SchemaPtr Else;
  std::map<std::string, SchemaPtr> DependentSchemas;

  // other
  std::string ContentEncoding;
  std::string ContentMediaType;
  SchemaPtr ContentSchema;
  std::string Format;

  // Keywords this type does not model, kept for round-tripping.
  std::map<std::string, Value> Extra;

  std::string String() const;
  // The schema this schema's $ref resolved to, once its root was resolved;
  // nullptr when it has no $ref or is unresolved.
  const Schema* ResolvedRef() const;
  Error basicChecks() const;
  Error MarshalJSON(Value* out) const;
  Error UnmarshalJSON(const Value& data);

  bool every(const std::function<bool(const Schema*)>& f) const;
  bool everyChild(const std::function<bool(Schema*)>& f) const;
  std::vector<const Schema*> all() const;
  std::vector<Schema*> children() const;

  bool IsRequired(const std::string& prop) const;

  // ---- port: Schema::Resolve ---- (defined in resolve.cc)
  // Resolve prepares this schema for validation: structural and local checks,
  // base URIs and anchors, then $ref/$dynamicRef targets. opts may be null.
  // The schema must outlive the result; a schema is resolved at most once.
  Error Resolve(const ResolveOptions* opts, std::unique_ptr<Resolved>* out) const;
  // ---- port: Schema::check ----
  Error check(std::map<const Schema*, resolvedInfo>* infos) const;
  // ---- port: Schema::checkStructure ----
  Error checkStructure(std::map<const Schema*, resolvedInfo>* infos) const;
  // ---- port: Schema::checkLocal ----
  void checkLocal(const std::function<void(const Error&)>& report,
                  std::map<const Schema*, resolvedInfo>* infos) const;

  // Set by checkStructure: "root" or the JSON pointer from the root. A
  // non-empty path means the schema was already resolved.
  mutable std::string path_;
  // Set by resolveURIs: the URI of this schema when it is a schema resource
  // (the root or a schema with $id), and the URI of its enclosing resource.
  // They are the `uri` and `baseUri` inputs of String.
  mutable std::string uri_;
  mutable std::string base_uri_;

  // Set by Resolve (see resolve.h); not part of the JSON encoding.
  const Schema* resolved_ref_ = nullptr;
};

// ---- port: falseSchema ----
// falseSchema returns a new schema that fails every instance: {"not": {}}.
SchemaPtr falseSchema();

// ---- port: anchorInfo ----
// anchorInfo records what an $anchor or $dynamicAnchor in a schema resource
// names, and whether it was dynamic.
struct anchorInfo {
  const Schema* schema = nullptr;
  bool dynamic = false;
};

// ---- port: schemaWithoutMethods ----
// schemaWithoutMethods is a view of a Schema encoded field by field from
// schemaFieldInfos, without the special cases of Schema::MarshalJSON (boolean
// schemas, "type") — Go's method-less type conversion that avoids recursion.
struct schemaWithoutMethods {
  Schema* s;
  void marshal(Value* obj) const;           // appends every non-empty field
  Error unmarshal(const Value& obj) const;  // sets every known field
};

// ---- port: integer ----
// integer is a JSON integer keyword value; like Go's integer it also accepts a
// number with a zero fractional part, such as 1.0.
struct integer {
  int64_t v = 0;
  Error UnmarshalJSON(const Value& data);
};

// ---- port: Ptr ----
// Ptr returns its argument as a set optional, for initializing Schema fields
// such as MinLength: s.MinLength = Ptr<int64_t>(3).
template <typename T>
std::optional<T> Ptr(T x) {
  return std::optional<T>(std::move(x));
}

// ---- port: schemaType ----
// Field types that hold subschemas.
extern const std::type_info& schemaType;       // SchemaPtr
// ---- port: schemaSliceType ----
extern const std::type_info& schemaSliceType;  // std::vector<SchemaPtr>
// ---- port: schemaMapType ----
extern const std::type_info& schemaMapType;    // std::map<std::string, SchemaPtr>

// ---- port: structFieldInfo ----
// structFieldInfo describes one Schema field: its JSON name, its C++ type, and
// accessors used for encoding and for walking subschemas.
struct structFieldInfo {
  std::string name;      // C++ field name
  std::string jsonName;  // JSON keyword
  const std::type_info* type;
  std::function<bool(const Schema&)> empty;
  std::function<Value(const Schema&, Error*)> get;
  std::function<Error(Schema&, const Value&)> set;
  // For subschema fields: call f on each child; stop and return false if f does.
  std::function<bool(const Schema&, const std::function<bool(Schema*)>&)> visit;
  // Like visit, but nil children are passed too (as nullptr), each with its
  // path segment below the keyword: "" for a single schema, the index for a
  // slice, the (unescaped) key for a map. Used by checkStructure.
  std::function<bool(const Schema&, const std::function<bool(const std::string&, Schema*)>&)> visitPaths;
};

// ---- port: schemaFieldInfos ----
// schemaFieldInfos lists every encoded Schema field except "type".
extern const std::vector<structFieldInfo> schemaFieldInfos;

// ---- port: schemaFieldMap ----
// schemaFieldMap maps a JSON keyword to its entry in schemaFieldInfos.
extern const std::map<std::string, const structFieldInfo*> schemaFieldMap;

// ---- end ----
}  // namespace jsonschema
}  // namespace moonds
