// Schema resolution (internal/jsonschema/resolve.go): structural and local
// checks, base URIs and anchors from $id/$anchor/$dynamicAnchor, and the
// targets of $ref/$dynamicRef (local, cached, or loaded), computed once
// before validation.
#pragma once
#include <functional>
#include <map>
#include <memory>
#include <regex>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "moonds/jsonschema/schema.h"

namespace moonds {
namespace jsonschema {

// ---- port: Loader ----
// Loader fetches the schema named by an absolute, fragment-free URI that is
// not part of the tree being resolved. It is called at most once per URI.
using Loader = std::function<Error(const std::string& uri, SchemaPtr* out)>;

// ---- port: ResolveOptions ----
struct ResolveOptions {
  // BaseURI is the URI the root was loaded from. It must not have a fragment;
  // empty means none.
  std::string BaseURI;
  // Loader loads remote schemas; without one every remote reference fails
  // with "cannot resolve remote schemas: no loader passed to Schema.Resolve".
  Loader loader;
  // ValidateDefaults validates every "default" value against its schema.
  bool ValidateDefaults = false;
};

// resolvedInfo is what resolution learned about one schema.
struct resolvedInfo {
  const Schema* s = nullptr;
  std::string path;                   // "root" or JSON pointer from the root
  const Schema* parent = nullptr;
  const Schema* base = nullptr;       // the enclosing schema resource
  std::string uri;                    // set on resources (bases) only
  std::map<std::string, anchorInfo> anchors;  // on bases only
  const Schema* resolvedRef = nullptr;
  const Schema* resolvedDynamicRef = nullptr;  // lexical $dynamicRef target
  std::string dynamicRefAnchor;                // set when it acts dynamically
  std::set<std::string> isRequired;            // Required as a set
  bool hasPattern = false;
  std::regex pattern;
  std::vector<std::pair<std::regex, const Schema*>> patternProperties;
};

// ---- port: Resolved ----
// Resolved is a schema prepared for validation.
class Resolved {
 public:
  explicit Resolved(SchemaPtr root = nullptr) : root_(std::move(root)) {}

  // ---- port: Resolved::Schema ----
  // Schema returns the root schema that was resolved.
  const jsonschema::Schema* Schema() const { return root_.get(); }
  const jsonschema::Schema* root() const { return root_.get(); }
  const resolvedInfo* info(const jsonschema::Schema* s) const {
    auto it = resolvedInfos.find(s);
    return it == resolvedInfos.end() ? nullptr : &it->second;
  }

  // Defined in validate.cc (port of validate.go).
  Error Validate(const Value& instance) const;
  Error ApplyDefaults(Value* instance) const;
  Error validateDefaults() const;

  SchemaPtr root_;                 // owning, or non-owning when from Schema::Resolve
  std::vector<SchemaPtr> loaded_;  // remote schemas fetched by the loader
  std::map<const jsonschema::Schema*, resolvedInfo> resolvedInfos;
  std::map<std::string, const jsonschema::Schema*> resolvedURIs;  // resource URI -> schema
};

// ---- port: resolver ----
// resolver holds the state of one Schema::Resolve call: the options and the
// cache of loaded schemas by URI, which is filled before references are
// resolved so that each URI is loaded once and reference cycles terminate.
struct resolver {
  ResolveOptions opts;
  std::map<std::string, Resolved*> loaded;
  // Every schema resource of a loaded document, under its absolute URI: the
  // document's root and each subschema with an $id (the theory's `registry`,
  // built by `collect`). A reference to a resource nested in a document that
  // was already loaded is found here and never sent to the loader.
  std::map<std::string, std::pair<Resolved*, const jsonschema::Schema*>> resources;
  // Loader failures by URI, so a deferred reference retried after the other
  // references were resolved never calls the loader twice for one URI.
  std::map<std::string, Error> failedLoads;
  std::vector<std::unique_ptr<Resolved>> owned;  // Resolveds of loaded schemas
  std::vector<SchemaPtr> loadedSchemas;          // keeps loaded schemas alive

  Error resolve(const jsonschema::Schema* s, const std::string& baseURI, Resolved** out);
  Error resolveRefs(Resolved* rs);
  Error resolveOneRef(Resolved* rs, const jsonschema::Schema* s, bool dynamic);
  Error resolveRef(Resolved* rs, const jsonschema::Schema* s, const std::string& ref,
                   const jsonschema::Schema** out, std::string* dynamicFragment);
};

// ---- port: resolveURIs ----
// resolveURIs sets the base of every schema in rs and the URI of every schema
// resource, and records anchors in their base. The loading URI names the root.
Error resolveURIs(Resolved* rs, const std::string& baseURI);

// Resolve prepares root for validation; the result shares ownership of root.
Error Resolve(SchemaPtr root, const ResolveOptions& opts, std::unique_ptr<Resolved>* out);

// resolveURI resolves ref against base (RFC 3986 §5.2 with dot removal).
std::string resolveURI(const std::string& base, const std::string& ref);

// percentDecode decodes the %XX escapes of a URI fragment; other bytes,
// including a '%' not followed by two hex digits, are kept.
std::string percentDecode(const std::string& seg);

}  // namespace jsonschema
}  // namespace moonds
