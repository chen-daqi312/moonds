// Port of internal/util/util.go: generic helpers shared by the JSON Schema
// package (theory module StructFieldJsonInfo).
#pragma once

#include <algorithm>
#include <memory>
#include <optional>
#include <string>
#include <vector>

#include "moonds/iter/iter.h"

namespace moonds {
namespace util {

// ---- port: KeySlice ----
// KeySlice returns the keys of m, each exactly once (theory: keySlice,
// keySlice_length, mem_keySlice, keySlice_nodup). Works for std::map and
// std::unordered_map; the order is the map's iteration order.
template <class M>
std::vector<typename M::key_type> KeySlice(const M& m) {
  std::vector<typename M::key_type> r;
  r.reserve(m.size());
  for (const auto& kv : m) r.push_back(kv.first);
  return r;
}

// ---- port: Sorted ----
// Sorted returns an iterator over m's entries in ascending key order
// (theory: sortedKeys = mergeSort of keySlice; sortedKeys_sorted,
// sortedKeys_perm). The loop stops right after the first yield that returns
// false (theory: visit, visit_all, visit_prefix, visit_stop, visit_nil).
// The keys are taken when Sorted is called; values are read from m while
// iterating, so m must outlive the returned Seq2.
template <class M>
iter::Seq2<typename M::key_type, typename M::mapped_type> Sorted(const M& m) {
  auto keys = KeySlice(m);
  std::stable_sort(keys.begin(), keys.end());
  using K = typename M::key_type;
  using V = typename M::mapped_type;
  return [&m, keys = std::move(keys)](const std::function<bool(K, V)>& yield) {
    for (const auto& k : keys)
      if (!yield(k, m.at(k))) break;
  };
}

// ---- port: JSONInfo ----
// JSONInfo is the interpretation of a struct field's json tag: whether the
// field is omitted, its JSON name, and its settings (theory: JSONInfo
// {omitted, name, settings}). Settings is empty (nullopt) when the tag has
// nothing after its first comma; otherwise it holds each comma-separated
// setting, in order, e.g. {"omitempty", "omitzero"}.
struct JSONInfo {
  bool Omit = false;
  std::string Name;
  std::optional<std::vector<std::string>> Settings;

  // Setting reports whether s is one of the settings (Go: Settings[s]).
  bool Setting(const std::string& s) const {
    return Settings && std::find(Settings->begin(), Settings->end(), s) != Settings->end();
  }
  bool operator==(const JSONInfo& o) const {
    return Omit == o.Omit && Name == o.Name && Settings == o.Settings;
  }
};

// StructField is the part of reflect.StructField that encoding/json consults
// (theory: Field {name, exported, tag}). Tag is the value of the json tag, or
// nullopt when the field has no json tag (Go: Tag.Lookup("json") not ok).
struct StructField {
  std::string Name;
  bool Exported = true;
  std::optional<std::string> Tag;
};

// Cut is strings.Cut(s, sep) with a one-character separator (theory: cut):
// the text before the first sep, the text after it, and whether it was found.
// Without a sep the whole string is the part before it (cut_not_found).
struct CutResult {
  std::string before;
  std::string after;
  bool found = false;
};
CutResult Cut(const std::string& s, char sep);

// SplitComma is strings.Split(s, ",") (theory: splitComma): never empty; no
// element contains a comma (comma_not_mem_splitComma).
std::vector<std::string> SplitComma(const std::string& s);

// ---- port: FieldJSONInfo ----
// FieldJSONInfo interprets f's json tag the way encoding/json does
// (theory: fieldJSONInfo and its theorems):
//  * unexported: omitted, nothing else populated;
//  * exported, no tag: named by its Go name, no settings;
//  * tag cut at the first comma: "-" with no comma omits the field, "-,"
//    names it "-", an empty name keeps the Go name, and a non-empty rest
//    becomes the settings.
JSONInfo FieldJSONInfo(const StructField& f);

// ---- error values with a %w chain (theory: Err, unwrap) ----
// An error is a shared, immutable message plus the error it wraps; a null
// `error` is Go's nil. Error() is the full text ("outer: inner").
struct ErrorValue {
  std::string msg;
  std::shared_ptr<const ErrorValue> wrapped;
  std::string Error() const { return wrapped ? msg + ": " + wrapped->Error() : msg; }
};
using error = std::shared_ptr<const ErrorValue>;

// NewError is errors.New(msg): an error that wraps nothing.
error NewError(std::string msg);

// Unwrap is errors.Unwrap: the wrapped error, or nil.
inline error Unwrap(const error& e) { return e ? e->wrapped : nullptr; }

// ---- port: Wrapf ----
// Wrapf wraps *errp with the printf-formatted message when *errp is non-nil:
// *errp = fmt.Errorf("%s: %w", msg, *errp). A nil *errp stays nil
// (theory: wrapf_nil, wrapf_some, unwrap_wrapf, wrapf_isNone, wrapf_wrapf).
// Meant for deferred use, e.g. in a scope guard at function exit.
void Wrapf(error* errp, const char* format, ...)
#if defined(__GNUC__)
    __attribute__((format(printf, 2, 3)))
#endif
    ;

}  // namespace util
}  // namespace moonds
