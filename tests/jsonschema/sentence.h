// One named group per specification sentence, shared by the unit ubd33b6f60c
// tests (AnchorResolution, JsonPointerNavigation, SchemaReferenceResolution).
#pragma once
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/json_pointer.h"
#include "moonds/jsonschema/resolve.h"
#include "moonds/jsonschema/validate.h"

namespace sentence {

using namespace moonds::jsonschema;

inline std::vector<std::pair<std::string, std::function<void()>>>& registry() {
  static std::vector<std::pair<std::string, std::function<void()>>> r;
  return r;
}
struct Register {
  Register(std::string name, std::function<void()> f) { registry().emplace_back(std::move(name), std::move(f)); }
};

inline SchemaPtr parse(const std::string& text) {
  auto s = std::make_shared<Schema>();
  Error e = s->UnmarshalJSON(MustParse(text));
  if (e) {
    std::fprintf(stderr, "parse %s: %s\n", text.c_str(), e.message.c_str());
    std::exit(1);
  }
  return s;
}

inline Error resolve(const SchemaPtr& s, std::unique_ptr<Resolved>* r, const std::string& base = "",
                     Loader l = nullptr) {
  ResolveOptions o;
  o.BaseURI = base;
  o.loader = std::move(l);
  return Resolve(s, o, r);
}

inline bool has(const Error& e, const std::string& sub) { return e && e.message.find(sub) != std::string::npos; }

// valid(schema, instance) for a schema that must resolve.
inline bool valid(const std::string& schema, const std::string& instance, const std::string& base = "") {
  std::unique_ptr<Resolved> r;
  Error e = resolve(parse(schema), &r, base);
  if (e) {
    std::fprintf(stderr, "resolve %s: %s\n", schema.c_str(), e.message.c_str());
    return false;
  }
  return !r->Validate(MustParse(instance));
}

inline int run(const char* name) {
  for (auto& [group, f] : registry()) {
    int before = g_failures;
    f();
    if (g_failures != before) std::fprintf(stderr, "group failed: %s\n", group.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish(name);
}

}  // namespace sentence
