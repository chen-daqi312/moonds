// Unit u0fc05e2bc1: named groups for the theorems of theory module
// JsonValueEquality (internal/jsonschema/util.go: Equal, equalValue,
// hashValue, jsonNumber, jsonType, assert).
//
// This port's Value is the decoded JSON value (null, bool, number, string,
// array, object). Theorems about Go-only kinds that have no Value form
// (uint vs int, nil vs empty slice/map, structs, func, chan, complex,
// unparseable json.Number) are covered by the representable cases: every
// number is compared and hashed by its exact rational value, and kinds never
// compare equal across one another.
#include <stdexcept>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/util.h"

using namespace moonds::jsonschema;

static Value J(const char* s) { return MustParse(s); }
static std::string H(const Value& v) {
  std::string h;
  hashValue(&h, v);
  return h;
}
static const std::vector<const char*> kJSON = {
    "null", "true", "false", "0", "1", "1.0", "-2.5", "1e2", "100", "\"\"", "\"a\"", "\"1\"",
    "[]", "[[]]", "[1,2]", "[1.0,2.0]", "[2,1]", "{}", "{\"a\":1}", "{\"a\":1.0}", "{\"a\":2}",
    "{\"a\":1,\"b\":[true]}", "{\"b\":[true],\"a\":1}"};

static void equalV_refl() { for (auto s : kJSON) CHECK(Equal(J(s), J(s))); }
static void equalL_refl() { for (auto s : {"[]", "[[]]", "[1,[2,{\"x\":null}]]"}) CHECK(Equal(J(s), J(s))); }
static void equalO_refl() { for (auto s : {"{}", "{\"a\":{\"b\":[1]}}"}) CHECK(Equal(J(s), J(s))); }
static void equal_invalid_iff() { for (auto s : kJSON) CHECK(Equal(Value(nullptr), J(s)) == (std::string(s) == "null")); }
static void equal_num() {
  std::vector<const char*> nums = {"0", "1", "1.0", "-2.5", "1e2", "100", "0.1", "1e-1"};
  for (auto a : nums)
    for (auto b : nums) {
      bool ok1, ok2;
      Rat ra = jsonNumber(J(a), &ok1), rb = jsonNumber(J(b), &ok2);
      CHECK(ok1 && ok2);
      CHECK(Equal(J(a), J(b)) == (ra == rb));
    }
}
static void equal_int_float() {
  for (int i : {-3, 0, 7}) CHECK(Equal(Value(i), Value(static_cast<double>(i))));
}
static void equal_uint_int() { CHECK(Equal(Value(static_cast<int64_t>(5)), Value(5))); }
static void equal_jnum_parsed() {
  CHECK(Equal(J("5.00"), Value(5)) && Equal(J("5e0"), J("0.5e1")));
}
static void equal_bool_str() { for (bool b : {false, true}) for (auto s : {"", "true"}) CHECK(!Equal(Value(b), Value(s))); }
static void equal_num_str() { CHECK(!Equal(Value(1), Value("1"))); CHECK(!Equal(J("5.00"), J("\"5.00\""))); }
static void equal_arr_obj() { CHECK(!Equal(J("[]"), J("{}"))); CHECK(!Equal(J("[1]"), J("{\"0\":1}"))); }
static void equal_length_mismatch() { for (auto x : {"null", "1", "[]"}) CHECK(!Equal(J("[]"), J((std::string("[") + x + "]").c_str()))); }
static void equal_str() {
  for (auto s : {"", "a", "ab"})
    for (auto t : {"", "a", "ab"}) CHECK(Equal(Value(s), Value(t)) == (std::string(s) == t));
}
static void equal_bool() { for (bool a : {false, true}) for (bool b : {false, true}) CHECK(Equal(Value(a), Value(b)) == (a == b)); }
static void equal_obj_value() { CHECK(!Equal(J("{\"k\":1}"), J("{\"k\":2}"))); CHECK(!Equal(J("{\"k\":1}"), J("{\"k\":\"1\"}"))); }
static void lenL_of_equalL() {
  for (auto a : kJSON) for (auto b : kJSON) {
    Value x = J(a), y = J(b);
    if (x.is_array() && y.is_array() && Equal(x, y)) CHECK(x.as_array().size() == y.as_array().size());
  }
}
static void lenO_of_equalO() {
  for (auto a : kJSON) for (auto b : kJSON) {
    Value x = J(a), y = J(b);
    if (x.is_object() && y.is_object() && Equal(x, y)) CHECK(x.as_object().size() == y.as_object().size());
  }
}
static void hash_int_float() { for (int i : {-1, 0, 42}) CHECK(H(Value(i)) == H(Value(static_cast<double>(i)))); }
static void hash_num_eq() { CHECK(H(J("1e2")) == H(J("100"))); CHECK(H(J("0.10")) == H(J("1e-1"))); }
static void equal_num_eq() { CHECK(Equal(J("0.10"), J("1e-1"))); CHECK(!Equal(J("0.1"), J("0.11"))); }
static void hash_num_congr() {
  for (auto a : {"1", "1.0", "1e0", "2"}) for (auto b : {"1", "1.0", "1e0", "2"})
    if (Equal(J(a), J(b))) CHECK(H(J(a)) == H(J(b)));
}
static void hashV_congr() { for (auto a : kJSON) for (auto b : kJSON) if (Equal(J(a), J(b))) CHECK(H(J(a)) == H(J(b))); }
static void hashL_congr() { CHECK(H(J("[1,[2]]")) == H(J("[1.0,[2e0]]"))); }
static void hashO_congr() { CHECK(H(J("{\"a\":1,\"b\":2}")) == H(J("{\"b\":2.0,\"a\":1}"))); }
static void unequal_of_hash_ne() { for (auto a : kJSON) for (auto b : kJSON) if (H(J(a)) != H(J(b))) CHECK(!Equal(J(a), J(b))); }
static void hash_length_prefix() { CHECK(H(J("[]")) != H(J("[[]]"))); CHECK(H(J("[[],[]]")) != H(J("[[[]]]"))); }

static std::string T(const char* s) { bool ok = false; std::string t = jsonType(J(s), &ok); CHECK(ok); return t; }
static void jsonType_invalid() { CHECK(T("null") == "null"); }
static void jsonType_int() { CHECK(T("0") == "integer" && T("-7") == "integer"); }
static void jsonType_uint() { CHECK(jsonType(Value(static_cast<int64_t>(9))) == "integer"); }
static void jsonType_float_integral() { CHECK(T("1.0") == "integer" && T("1e2") == "integer"); }
static void jsonType_float_fractional() { CHECK(T("1.5") == "number" && T("1e-1") == "number"); }
static void jsonType_jnum() { CHECK(T("5.00") == "integer" && T("5.01") == "number"); }
static void jsonType_bool() { CHECK(T("true") == "boolean" && T("false") == "boolean"); }
static void jsonType_str() { CHECK(T("\"x\"") == "string"); }
static void jsonType_nil_slice() { CHECK(T("[]") == "array"); }
static void jsonType_obj() { CHECK(T("{}") == "object"); }
static void jsonType_range() {
  const std::vector<std::string> names = {"null", "boolean", "object", "array", "number", "string", "integer"};
  for (auto s : kJSON) {
    std::string t = jsonType(J(s));
    bool in = false;
    for (const auto& n : names) in = in || n == t;
    CHECK(in);
  }
}
static void assertOk_iff() {
  bool threw = false;
  try { moonds::jsonschema::assert(true, "x"); } catch (const std::logic_error&) { threw = true; }
  CHECK(!threw);
  try { moonds::jsonschema::assert(false, "x"); } catch (const std::logic_error&) { threw = true; }
  CHECK(threw);
}

int main() {
  equalV_refl(); equalL_refl(); equalO_refl(); equal_invalid_iff(); equal_num(); equal_int_float();
  equal_uint_int(); equal_jnum_parsed(); equal_bool_str(); equal_num_str(); equal_arr_obj();
  equal_length_mismatch(); equal_str(); equal_bool(); equal_obj_value(); lenL_of_equalL();
  lenO_of_equalO(); hash_int_float(); hash_num_eq(); equal_num_eq(); hash_num_congr();
  hashV_congr(); hashL_congr(); hashO_congr(); unequal_of_hash_ne(); hash_length_prefix();
  jsonType_invalid(); jsonType_int(); jsonType_uint(); jsonType_float_integral();
  jsonType_float_fractional(); jsonType_jnum(); jsonType_bool(); jsonType_str();
  jsonType_nil_slice(); jsonType_obj(); jsonType_range(); assertOk_iff();
  return finish("jsonschema_equality_props_test");
}
