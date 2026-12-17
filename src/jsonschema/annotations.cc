// Port of internal/jsonschema/annotations.go.
#include "moonds/jsonschema/annotations.h"

#include <algorithm>
#include <utility>

namespace moonds {
namespace jsonschema {

// ---- port: annotations::noteIndex ----
// noteIndex marks exactly i as evaluated; other indexes are unchanged.
void annotations::noteIndex(int i) { evaluatedIndexes[i] = true; }

// ---- port: annotations::noteEndIndex ----
// noteEndIndex keeps endIndex as the maximum of its old value and end
// ("1 + largest index evaluated by prefixItems").
void annotations::noteEndIndex(int end) {
  if (end > endIndex) endIndex = end;
}

// ---- port: annotations::noteProperty ----
// noteProperty marks prop as evaluated.
void annotations::noteProperty(const std::string& prop) { evaluatedProperties[prop] = true; }

// ---- port: annotations::noteProperties ----
// noteProperties adds every property of props to the evaluated set.
void annotations::noteProperties(const std::map<std::string, bool>& props) {
  evaluatedProperties = jsonschema::merge(std::move(evaluatedProperties), props);
}

// ---- port: annotations::merge ----
// merge makes a the union of a and b: booleans are or-ed, endIndex is the
// maximum, the index and property sets are unioned. Merging nil leaves a
// unchanged.
void annotations::merge(const annotations* b) {
  if (b == nullptr) return;
  allItems = allItems || b->allItems;
  endIndex = std::max(endIndex, b->endIndex);
  evaluatedIndexes = jsonschema::merge(std::move(evaluatedIndexes), b->evaluatedIndexes);
  allProperties = allProperties || b->allProperties;
  evaluatedProperties = jsonschema::merge(std::move(evaluatedProperties), b->evaluatedProperties);
}

}  // namespace jsonschema
}  // namespace moonds
