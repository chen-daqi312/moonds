// Tests for internal/util/util.go (theory module StructFieldJsonInfo).
// One named group per theorem; exits non-zero on any failed CHECK.
#include "moonds/util/util.h"

#include <algorithm>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

#include "../jsonschema/check.h"

using namespace moonds::util;

// § KeySlice
static void keySlice_length() {
  std::unordered_map<std::string, int> m{{"a", 1}, {"b", 2}, {"c", 3}};
  CHECK(KeySlice(m).size() == m.size());
  CHECK(KeySlice(std::map<int, int>{}).empty());
}
static void mem_keySlice() {
  std::unordered_map<std::string, int> m{{"x", 1}, {"y", 2}};
  auto ks = KeySlice(m);
  for (const auto& kv : m) CHECK(std::find(ks.begin(), ks.end(), kv.first) != ks.end());
  for (const auto& k : ks) CHECK(m.count(k) == 1);
}
static void keySlice_nodup() {
  std::unordered_map<int, int> m;
  for (int i = 0; i < 50; ++i) m[i * 7 % 50] = i;
  auto ks = KeySlice(m);
  std::sort(ks.begin(), ks.end());
  CHECK(std::adjacent_find(ks.begin(), ks.end()) == ks.end());
}

// § Sorted iteration
using SV = std::vector<std::pair<std::string, int>>;
static SV collect(const std::unordered_map<std::string, int>& m, int stopAfter = -1) {
  SV got;
  Sorted(m)([&](std::string k, int v) {
    got.emplace_back(k, v);
    return stopAfter < 0 || static_cast<int>(got.size()) < stopAfter;
  });
  return got;
}
static void sortedKeys_sorted() {
  std::unordered_map<std::string, int> m{{"d", 4}, {"a", 1}, {"c", 3}, {"b", 2}};
  SV got = collect(m);
  CHECK(std::is_sorted(got.begin(), got.end()));
  CHECK((got == SV{{"a", 1}, {"b", 2}, {"c", 3}, {"d", 4}}));
}
static void sortedKeys_perm() {
  std::unordered_map<std::string, int> m;
  for (int i = 0; i < 30; ++i) m["k" + std::to_string(i)] = i;
  SV got = collect(m);
  auto ks = KeySlice(m);
  std::vector<std::string> gk;
  for (const auto& kv : got) gk.push_back(kv.first);
  CHECK(std::is_permutation(gk.begin(), gk.end(), ks.begin(), ks.end()));
  for (const auto& kv : got) CHECK(m.at(kv.first) == kv.second);
}
static void visit_all() {
  std::map<int, int> m{{3, 30}, {1, 10}, {2, 20}};
  std::vector<int> ks;
  Sorted(m)([&](int k, int) { ks.push_back(k); return true; });
  CHECK((ks == std::vector<int>{1, 2, 3}));
}
static void visit_prefix() {
  std::unordered_map<std::string, int> m{{"a", 1}, {"b", 2}, {"c", 3}, {"d", 4}};
  SV all = collect(m);
  for (int n = 1; n <= 4; ++n) {
    SV got = collect(m, n);
    CHECK(got.size() <= all.size());
    CHECK(std::equal(got.begin(), got.end(), all.begin()));
  }
}
static void visit_stop() {
  std::unordered_map<std::string, int> m{{"a", 1}, {"b", 2}, {"c", 3}};
  int calls = 0;
  Sorted(m)([&](std::string, int) { ++calls; return false; });
  CHECK(calls == 1);
  SV got = collect(m, 2);  // yield returns false on the 2nd key
  CHECK((got == SV{{"a", 1}, {"b", 2}}));
}
static void visit_nil() {
  std::unordered_map<std::string, int> m;
  int calls = 0;
  Sorted(m)([&](std::string, int) { ++calls; return true; });
  CHECK(calls == 0);
}

// § FieldJSONInfo
using Strs = std::vector<std::string>;
static StructField tagged(const std::string& name, const std::string& tag) {
  return StructField{name, true, tag};
}
static void cut_not_found() {
  CutResult r = Cut("abc", ',');
  CHECK(!r.found && r.before == "abc" && r.after.empty());
  r = Cut("a,b,c", ',');
  CHECK(r.found && r.before == "a" && r.after == "b,c");
  r = Cut("", ',');
  CHECK(!r.found && r.before.empty());
}
static void fieldJSONInfo_unexported() {
  CHECK((FieldJSONInfo(StructField{"x", false, std::string("name,omitempty")}) ==
         JSONInfo{true, "", std::nullopt}));
  CHECK((FieldJSONInfo(StructField{"y", false, std::nullopt}) == JSONInfo{true, "", std::nullopt}));
}
static void fieldJSONInfo_untagged() {
  CHECK((FieldJSONInfo(StructField{"Count", true, std::nullopt}) ==
         JSONInfo{false, "Count", std::nullopt}));
}
static void fieldJSONInfo_dash() {
  CHECK((FieldJSONInfo(tagged("F", "-")) == JSONInfo{true, "", std::nullopt}));
}
static void fieldJSONInfo_dash_comma() {
  CHECK((FieldJSONInfo(tagged("F", "-,")) == JSONInfo{false, "-", std::nullopt}));
}
static void fieldJSONInfo_empty_name() {
  CHECK(FieldJSONInfo(tagged("F", ",omitempty")).Name == "F");
  CHECK(FieldJSONInfo(tagged("F", "")).Name == "F");
}
static void fieldJSONInfo_named() {
  CHECK(FieldJSONInfo(tagged("F", "id,omitempty")).Name == "id");
}
static void fieldJSONInfo_settings() {
  JSONInfo i = FieldJSONInfo(tagged("F", "x,omitempty,omitzero"));
  CHECK((i.Settings == Strs{"omitempty", "omitzero"}));
  CHECK(i.Setting("omitempty") && i.Setting("omitzero") && !i.Setting("string"));
}
static void fieldJSONInfo_no_settings() {
  CHECK(!FieldJSONInfo(tagged("F", "x")).Settings);
  CHECK(!FieldJSONInfo(tagged("F", "x")).Setting("omitempty"));
}
static const std::vector<StructField>& sampleFields() {
  static const std::vector<StructField> fs = {
      {"A", true, std::nullopt},  {"a", false, std::nullopt}, {"B", false, std::string("-")},
      {"C", true, std::string("-")}, {"D", true, std::string("-,")},
      {"E", true, std::string("")},  {"F", true, std::string(",")},
      {"G", true, std::string("g,omitempty")}, {"H", true, std::string("--")},
      {"I", true, std::string("-,omitempty")}, {"J", true, std::string("j,,x")}};
  return fs;
}
static void fieldJSONInfo_omit_iff() {
  for (const auto& f : sampleFields()) {
    bool expect = !f.Exported || (f.Tag && *f.Tag == "-");
    CHECK(FieldJSONInfo(f).Omit == expect);
  }
}
static void fieldJSONInfo_omit_no_settings() {
  for (const auto& f : sampleFields()) {
    JSONInfo i = FieldJSONInfo(f);
    if (i.Omit) CHECK(!i.Settings);
  }
}
static void comma_not_mem_splitComma() {
  for (std::string s : {"", ",", "a", "a,b", ",,", "omitempty,omitzero", "a,,b,"}) {
    Strs parts = SplitComma(s);
    CHECK(!parts.empty());
    for (const auto& p : parts) CHECK(p.find(',') == std::string::npos);
  }
  CHECK((SplitComma("a,,b,") == Strs{"a", "", "b", ""}));
  CHECK((SplitComma("") == Strs{""}));
}

// § Wrapf
static void wrapf_nil() {
  error e;
  Wrapf(&e, "reading %s", "file");
  CHECK(e == nullptr);
}
static void wrapf_some() {
  error base = NewError("boom");
  error e = base;
  Wrapf(&e, "step %d of %s", 3, "load");
  CHECK(e != nullptr);
  CHECK(e->msg == "step 3 of load");
  CHECK(e->Error() == "step 3 of load: boom");
}
static void unwrap_wrapf() {
  error base = NewError("boom");
  error e = base;
  Wrapf(&e, "ctx");
  CHECK(Unwrap(e) == base);   // the original error, not a copy
  CHECK(Unwrap(base) == nullptr);
  CHECK(Unwrap(nullptr) == nullptr);
}
static void wrapf_isNone() {
  error n, s = NewError("x");
  Wrapf(&n, "m");
  Wrapf(&s, "m");
  CHECK(n == nullptr);
  CHECK(s != nullptr);
}
static void wrapf_wrapf() {
  error base = NewError("e");
  error e = base;
  Wrapf(&e, "m1");
  Wrapf(&e, "m2");
  CHECK(e->Error() == "m2: m1: e");
  CHECK(Unwrap(e)->msg == "m1");
  CHECK(Unwrap(Unwrap(e)) == base);
}

int main() {
  keySlice_length();
  mem_keySlice();
  keySlice_nodup();
  sortedKeys_sorted();
  sortedKeys_perm();
  visit_all();
  visit_prefix();
  visit_stop();
  visit_nil();
  cut_not_found();
  fieldJSONInfo_unexported();
  fieldJSONInfo_untagged();
  fieldJSONInfo_dash();
  fieldJSONInfo_dash_comma();
  fieldJSONInfo_empty_name();
  fieldJSONInfo_named();
  fieldJSONInfo_settings();
  fieldJSONInfo_no_settings();
  fieldJSONInfo_omit_iff();
  fieldJSONInfo_omit_no_settings();
  comma_not_mem_splitComma();
  wrapf_nil();
  wrapf_some();
  unwrap_wrapf();
  wrapf_isNone();
  wrapf_wrapf();
  return finish("util_test");
}
