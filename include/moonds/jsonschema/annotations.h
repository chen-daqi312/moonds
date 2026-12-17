// Port of internal/jsonschema/annotations.go: the record that validation
// threads through in-place applicators so that unevaluatedItems and
// unevaluatedProperties know which items and properties were evaluated.
#pragma once
#include <map>
#include <string>

namespace moonds {
namespace jsonschema {

// ---- port: merge ----
// merge adds t's keys to s and returns s; when s is nil (an empty map stands
// for a nil one) the result is a copy of t. It is a set union: keys already in
// s stay, every key of t is added, nothing else is.
template <typename K>
std::map<K, bool> merge(std::map<K, bool> s, const std::map<K, bool>& t) {
  if (s.empty()) {
    std::map<K, bool> c;
    for (const auto& kv : t) if (kv.second) c.emplace(kv.first, true);
    return c;
  }
  for (const auto& kv : t)
    if (kv.second) s[kv.first] = true;
  return s;
}

// ---- port: annotations ----
struct annotations {
  bool allItems = false;                          // all items were evaluated
  int endIndex = 0;                               // 1 + largest index evaluated by prefixItems
  std::map<int, bool> evaluatedIndexes;           // set of indexes evaluated by contains
  bool allProperties = false;                     // all properties were evaluated
  std::map<std::string, bool> evaluatedProperties;  // set of properties evaluated

  void noteIndex(int i);
  void noteEndIndex(int end);
  void noteProperty(const std::string& prop);
  void noteProperties(const std::map<std::string, bool>& props);
  void merge(const annotations* b);  // b == nullptr is Go's nil: no change
  void merge(const annotations& b) { merge(&b); }
};

}  // namespace jsonschema
}  // namespace moonds
