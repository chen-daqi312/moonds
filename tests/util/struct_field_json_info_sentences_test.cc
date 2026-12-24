// Unit uc7d1330714, module StructFieldJsonInfo (internal/util/util.go): one
// group per sentence of its "Source semantics".
#include <algorithm>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

#include "../sentences.h"
#include "moonds/util/util.h"

using namespace moonds::util;

namespace {
sentences::Register s1("KeySlice returns every key of the map exactly once (any order).", [] {
  std::unordered_map<std::string, int> m = {{"b", 2}, {"a", 1}, {"c", 3}};
  std::vector<std::string> ks = KeySlice(m);
  SCHECK(ks.size() == m.size());
  for (const auto& kv : m) SCHECK(std::count(ks.begin(), ks.end(), kv.first) == 1);
  SCHECK(KeySlice(std::map<int, int>{}).empty());
});
sentences::Register s2("Sorted visits entries in ascending key order and stops right after the first false yield.", [] {
  std::unordered_map<std::string, int> m = {{"c", 3}, {"a", 1}, {"d", 4}, {"b", 2}};
  std::vector<std::string> all;
  Sorted(m)([&](std::string k, int v) { all.push_back(k + std::to_string(v)); return true; });
  SCHECK(all == (std::vector<std::string>{"a1", "b2", "c3", "d4"}));
  std::vector<std::string> some;
  Sorted(m)([&](std::string k, int) { some.push_back(k); return k != "b"; });
  SCHECK(some == (std::vector<std::string>{"a", "b"}));
  int calls = 0;
  Sorted(m)([&](std::string, int) { ++calls; return false; });
  SCHECK(calls == 1);
});
sentences::Register s3("FieldJSONInfo: unexported omitted; untagged by Go name; tag cut at first comma.", [] {
  SCHECK((FieldJSONInfo({"name", false, std::string("x,omitempty")}) == JSONInfo{true, "", std::nullopt}));
  SCHECK((FieldJSONInfo({"Name", true, std::nullopt}) == JSONInfo{false, "Name", std::nullopt}));
  SCHECK(FieldJSONInfo({"Name", true, std::string("-")}).Omit);
  JSONInfo dash = FieldJSONInfo({"Name", true, std::string("-,")});
  SCHECK(!dash.Omit && dash.Name == "-" && !dash.Settings);
  JSONInfo keep = FieldJSONInfo({"Name", true, std::string(",omitempty")});
  SCHECK(!keep.Omit && keep.Name == "Name" && keep.Setting("omitempty"));
  JSONInfo both = FieldJSONInfo({"Name", true, std::string("n,omitempty,omitzero")});
  SCHECK(both.Name == "n" && both.Settings == (std::vector<std::string>{"omitempty", "omitzero"}));
  SCHECK(!FieldJSONInfo({"Name", true, std::string("n")}).Settings);
});
sentences::Register s4("Wrapf leaves nil nil; otherwise prefixes the message and keeps the original via %w.", [] {
  error nil;
  Wrapf(&nil, "reading %s", "x");
  SCHECK(nil == nullptr);
  error base = NewError("boom");
  error e = base;
  Wrapf(&e, "reading %s line %d", "x", 3);
  SCHECK(e && e->Error() == "reading x line 3: boom");
  SCHECK(Unwrap(e) == base);
  Wrapf(&e, "outer");
  SCHECK(e->Error() == "outer: reading x line 3: boom" && Unwrap(Unwrap(e)) == base);
});
}  // namespace

int main() {
  return sentences::run("struct_field_json_info_sentences_test", 0
                        + 1
                        + 1
                        + 1
                        + 1
  );
}
