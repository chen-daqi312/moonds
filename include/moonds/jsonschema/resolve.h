// Schema resolution (internal/jsonschema/resolve.go): base URIs, $id, anchors,
// and $ref/$dynamicRef targets, computed once before validation.
#pragma once
#include <map>
#include <memory>
#include <regex>
#include <string>
#include <utility>
#include <vector>

#include "moonds/jsonschema/schema.h"

namespace moonds {
namespace jsonschema {

// Loader fetches the schema for an absolute URI that is not in the root tree.
using Loader = std::function<Error(const std::string& uri, SchemaPtr* out)>;

struct ResolveOptions {
  std::string BaseURI;     // base for a root without an absolute $id
  Loader loader;           // optional; remote refs fail without it
  bool ValidateDefaults = false;
};

// resolvedInfo is what resolution learned about one schema.
struct resolvedInfo {
  const Schema* s = nullptr;
  const Schema* parent = nullptr;
  const Schema* base = nullptr;       // the enclosing schema resource
  std::string uri;                    // set on resources (bases) only
  std::map<std::string, anchorInfo> anchors;  // on bases only
  const Schema* resolvedRef = nullptr;
  const Schema* resolvedDynamicRef = nullptr;  // lexical $dynamicRef target
  std::string dynamicRefAnchor;                // set when it acts dynamically
  bool hasPattern = false;
  std::regex pattern;
  std::vector<std::pair<std::regex, const Schema*>> patternProperties;
};

class Resolved {
 public:
  const Schema* root() const { return root_.get(); }
  const resolvedInfo* info(const Schema* s) const {
    auto it = resolvedInfos.find(s);
    return it == resolvedInfos.end() ? nullptr : &it->second;
  }

  // Defined in validate.cc (port of validate.go).
  Error Validate(const Value& instance) const;
  Error ApplyDefaults(Value* instance) const;
  Error validateDefaults() const;

  SchemaPtr root_;
  std::vector<SchemaPtr> loaded_;  // remote schemas fetched by the loader
  std::map<const Schema*, resolvedInfo> resolvedInfos;
  std::map<std::string, const Schema*> resolvedURIs;  // resource URI -> schema
};

// Resolve prepares root for validation. root must outlive the result, which
// shares ownership of it.
Error Resolve(SchemaPtr root, const ResolveOptions& opts, std::unique_ptr<Resolved>* out);

// resolveURI resolves ref against base (RFC 3986, simplified).
std::string resolveURI(const std::string& base, const std::string& ref);

}  // namespace jsonschema
}  // namespace moonds
