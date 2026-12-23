// Tests for JsonValueEquality.lean (internal/jsonschema/util.go over Go
// values): one group per sentence of the module's "Source semantics".
#include "moonds/jsonschema/util.h"
#include "check.h"

#include <cmath>
#include <limits>
#include <stdexcept>
#include <string>

using namespace moonds::jsonschema;
using G = GoValue;

// Sentence 1: Equal is DeepEqual except numbers compare by value (1 == 1.0).
static void testNumbersByValue() {
  CHECK(Equal(G::Int(1), G::Float(1.0)));                // equal_int_float
  CHECK(Equal(G::Uint(7), G::Int(7)));                   // equal_uint_int
  CHECK(Equal(G::Int(-3), G::Float(-3.0)));
  CHECK(!Equal(G::Int(1), G::Float(1.5)));
  CHECK(Equal(G::Float(0.5), G::Float(0.5)) && !Equal(G::Float(0.1), G::Float(0.2)));
  CHECK(!Equal(G::Int(-1), G::Uint(1)));
  CHECK(Equal(G::Uint(18446744073709551615ull), G::Uint(18446744073709551615ull)));
  CHECK(Equal(G::Int(INT64_MIN), G::Int(INT64_MIN)));
  CHECK(Equal(G::Float(-0.0), G::Int(0)));
  bool ok = false;
  Rat r = jsonNumber(G::Float(0.75), &ok);
  CHECK(ok && r.sign == 1 && r.num == "3" && r.den == "4");
  r = jsonNumber(G::Int(INT64_MIN), &ok);
  CHECK(ok && r.sign == -1 && r.num == "9223372036854775808" && r.den == "1");
  jsonNumber(G::Float(std::numeric_limits<double>::infinity()), &ok);
  CHECK(!ok);
  jsonNumber(G::String("1"), &ok);
  CHECK(!ok);
}

// Sentence 2: invalid equals only invalid; different kinds unequal; nil slice
// differs from empty slice; slices element-wise; maps key-wise; structs need
// the same type and compare exported fields only.
static void testStructure() {
  CHECK(Equal(G::Invalid(), G::Invalid()));                         // equal_invalid_iff
  CHECK(!Equal(G::Invalid(), G::Int(0)) && !Equal(G::String(""), G::Invalid()));
  CHECK(!Equal(G::Bool(true), G::String("true")));                  // equal_bool_str
  CHECK(!Equal(G::Bool(false), G::Int(0)) && !Equal(G::Int(1), G::Bool(true)));
  CHECK(!Equal(G::Int(1), G::String("1")));                         // equal_num_str
  CHECK(!Equal(G::Slice({}), G::Map({})));                          // equal_arr_obj
  CHECK(!Equal(G::NilSlice(), G::Slice({})));                       // equal_nil_slice_empty
  CHECK(Equal(G::NilSlice(), G::NilSlice()));
  CHECK(!Equal(G::NilMap(), G::Map({})));                           // equal_nil_map_empty
  CHECK(Equal(G::NilMap(), G::NilMap()));
  CHECK(!Equal(G::Slice({}), G::Slice({G::Int(1)})));               // equal_length_mismatch
  CHECK(Equal(G::Slice({G::Int(1), G::String("a")}), G::Slice({G::Float(1), G::String("a")})));
  CHECK(!Equal(G::Slice({G::Int(1), G::Int(2)}), G::Slice({G::Int(2), G::Int(1)})));
  CHECK(Equal(G::String("ab"), G::String("ab")) && !Equal(G::String("a"), G::String("b")));
  CHECK(Equal(G::Bool(true), G::Bool(true)) && !Equal(G::Bool(true), G::Bool(false)));
  CHECK(!Equal(G::Map({{"k", G::Int(1)}}), G::Map({{"k", G::Int(2)}})));  // equal_obj_value
  CHECK(Equal(G::Map({{"a", G::Int(1)}, {"b", G::Int(2)}}), G::Map({{"b", G::Float(2)}, {"a", G::Uint(1)}})));
  CHECK(!Equal(G::Map({{"a", G::Int(1)}}), G::Map({{"b", G::Int(1)}})));
  CHECK(!Equal(G::Map({{"a", G::Int(1)}}), G::Map({{"a", G::Int(1)}, {"b", G::Int(1)}})));
  // equal_strct: same type, exported fields compared; unexported ignored.
  G s1 = G::Struct("T", {{"A", G::Int(1)}, {"b", G::String("x")}});
  G s2 = G::Struct("T", {{"A", G::Float(1)}, {"b", G::String("y")}});
  G s3 = G::Struct("T", {{"A", G::Int(2)}, {"b", G::String("x")}});
  CHECK(Equal(s1, s2) && !Equal(s1, s3));
  CHECK(!Equal(s1, G::Struct("U", {{"A", G::Int(1)}, {"b", G::String("x")}})));  // equal_strct_type
  CHECK(!Equal(G::Struct("T", {{"A", G::Int(1)}}), G::Map({{"A", G::Int(1)}})));  // equal_strct_obj
  // Go arrays are arrays too, but a different kind from slices.
  CHECK(Equal(G::Array({G::Int(1)}), G::Array({G::Float(1)})));
  CHECK(!Equal(G::Array({G::Int(1)}), G::Slice({G::Int(1)})));
  // equalV_refl on a nested value.
  G deep = G::Map({{"x", G::Slice({G::NilMap(), s1, G::Invalid()})}});
  CHECK(Equal(deep, deep));
}

// Sentence 3: jsonNumber succeeds for ints, uints, floats and parseable
// json.Numbers; a json.Number that does not parse is a Go string, compared
// as a string.
static void testJsonNumber() {
  bool ok = false;
  Rat r = jsonNumber(G::JsonNumber("1.50"), &ok);
  CHECK(ok && r.sign == 1 && r.num == "3" && r.den == "2");
  r = jsonNumber(G::JsonNumber("-12.5e-3"), &ok);  // -1/80
  CHECK(ok && r.sign == -1 && r.num == "1" && r.den == "80");
  r = jsonNumber(G::JsonNumber("0.000"), &ok);
  CHECK(ok && r.sign == 0 && r.num == "0" && r.den == "1");
  r = jsonNumber(G::JsonNumber("2E+3"), &ok);
  CHECK(ok && r.num == "2000" && r.den == "1");
  r = jsonNumber(G::JsonNumber("0.1"), &ok);
  CHECK(ok && r.num == "1" && r.den == "10");
  r = jsonNumber(G::JsonNumber("123456789012345678901234567890"), &ok);
  CHECK(ok && r.num == "123456789012345678901234567890" && r.den == "1");
  r = jsonNumber(G::JsonNumber("0e9999999"), &ok);
  CHECK(ok && r.sign == 0);
  jsonNumber(G::JsonNumber("1e9999999"), &ok);  // exponent too large: does not parse
  CHECK(!ok);
  jsonNumber(G::JsonNumber("abc"), &ok);
  CHECK(!ok);
  jsonNumber(G::JsonNumber(""), &ok);
  CHECK(!ok);
  jsonNumber(G::JsonNumber("1e"), &ok);
  CHECK(!ok);
  // equal_jnum_parsed: a parseable json.Number equals any number of its value.
  CHECK(Equal(G::JsonNumber("1.0"), G::Int(1)));
  CHECK(Equal(G::JsonNumber("0.5"), G::Float(0.5)));
  CHECK(Equal(G::JsonNumber("100"), G::JsonNumber("1e2")));
  // 0.1 as a float64 is not the decimal 0.1.
  CHECK(!Equal(G::JsonNumber("0.1"), G::Float(0.1)));
  // equal_jnum_unparsed_str / _int: an unparseable one is a string.
  CHECK(Equal(G::JsonNumber("1e9999999"), G::String("1e9999999")));
  CHECK(!Equal(G::JsonNumber("1e9999999"), G::Int(1)));
  CHECK(Equal(G::JsonNumber("x"), G::JsonNumber("x")));
  CHECK(!Equal(G::JsonNumber("1"), G::String("1")));  // a parsed one is a number
}

static std::string H(const G& v) {
  std::string h;
  hashValue(&h, v);
  return h;
}

// Sentence 4: hashValue writes Equal values identically: normalised numbers,
// length-prefixed arrays and maps, maps in sorted key order, structs as their
// exported field values only.
static void testHash() {
  CHECK(H(G::Int(1)) == H(G::Float(1.0)));                          // hash_int_float
  CHECK(H(G::Uint(5)) == H(G::Int(5)) && H(G::Int(5)) == H(G::JsonNumber("5.000")));
  CHECK(H(G::JsonNumber("1e9999999")) == H(G::String("1e9999999")));  // hash_jnum_unparsed
  CHECK(H(G::JsonNumber("1")) != H(G::String("1")));
  CHECK(H(G::Slice({})) != H(G::Slice({G::Slice({})})));             // hash_length_prefix
  CHECK(H(G::Map({{"a", G::Int(1)}, {"b", G::Int(2)}})) == H(G::Map({{"b", G::Float(2)}, {"a", G::Int(1)}})));
  CHECK(H(G::Struct("T", {{"K", G::Int(3)}})) == H(G::Int(3)));      // hash_strct
  CHECK(H(G::Struct("T", {{"K", G::Int(3)}, {"hidden", G::String("z")}})) == H(G::Int(3)));
  CHECK(H(G::Invalid()) != H(G::Bool(true)));
  CHECK(H(G::Bool(true)) != H(G::Bool(false)));
  CHECK(H(G::String("ab")) != H(G::String("a")) );
  // hashV_congr on a family of pairwise-Equal values.
  G vals[] = {
      G::Slice({G::Int(1), G::Map({{"x", G::Float(0.5)}})}),
      G::Slice({G::Float(1), G::Map({{"x", G::JsonNumber("0.50")}})}),
      G::Slice({G::Uint(1), G::Map({{"x", G::JsonNumber("5e-1")}})}),
  };
  for (const auto& a : vals)
    for (const auto& b : vals) CHECK(Equal(a, b) && H(a) == H(b));
  // unequal_of_hash_ne: different hashes imply unequal.
  G others[] = {G::Invalid(), G::Bool(false), G::Int(0), G::String(""), G::NilSlice(), G::Map({})};
  for (const auto& a : others)
    for (const auto& b : others)
      if (H(a) != H(b)) CHECK(!Equal(a, b));
}

template <class F>
static bool panics(F f, const char* msg) {
  try {
    f();
  } catch (const std::logic_error& e) {
    return std::string(e.what()) == msg;
  }
  return false;
}

// Sentence 5: equalValue compares functions only when both are nil and of the
// same type (different types unequal, else panic) and panics on other non-JSON
// kinds; hashValue panics on functions, channels and maps with non-string
// keys, and writes a complex number as its real then imaginary part.
static void testOtherKinds() {
  CHECK(!Equal(G::Func(1, true), G::Func(2, true)));                 // equalOther_func_types
  CHECK(!Equal(G::Func(1, false), G::Func(2, false)));
  CHECK(Equal(G::Func(7, true), G::Func(7, true)));                  // equalOther_func_nil
  CHECK(panics([] { Equal(G::Func(7, false), G::Func(7, true)); }, "cannot compare functions"));
  CHECK(panics([] { Equal(G::Func(7, true), G::Func(7, false)); }, "cannot compare functions"));
  CHECK(panics([] { Equal(G::Chan(), G::Chan()); }, "unsupported kind"));            // equalOther_chan
  CHECK(panics([] { Equal(G::Complex(1, 2), G::Complex(1, 2)); }, "unsupported kind"));  // _complex
  CHECK(panics([] { Equal(G::MapNonStringKey(), G::MapNonStringKey()); }, "unsupported kind"));
  CHECK(!Equal(G::Complex(1, 0), G::Float(1)));   // not a JSON number
  CHECK(!Equal(G::Func(1, true), G::Invalid()));
  CHECK(panics([] { H(G::Func(1, true)); }, "unsupported kind"));    // hashOther_func
  CHECK(panics([] { H(G::Chan()); }, "unsupported kind"));            // hashOther_chan
  CHECK(panics([] { H(G::MapNonStringKey()); }, "map with non-string key"));  // hashOther_map_key
  CHECK(panics([] { H(G::Slice({G::Int(1), G::Chan()})); }, "unsupported kind"));
  // hashOther_complex: real then imaginary, so swapping them changes the hash.
  CHECK(H(G::Complex(1, 2)) == H(G::Int(1)) + H(G::Int(2)));
  CHECK(H(G::Complex(1, 2)) != H(G::Complex(2, 1)));                 // hashOther_complex_order
}

// Sentence 6: jsonType classification.
static void testJsonType() {
  bool ok = false;
  CHECK(jsonType(G::Invalid(), &ok) == "null" && ok);              // jsonType_invalid
  CHECK(jsonType(G::Int(-4)) == "integer");                        // jsonType_int
  CHECK(jsonType(G::Uint(4)) == "integer");                        // jsonType_uint
  CHECK(jsonType(G::Float(3.0)) == "integer");                     // jsonType_float_integral
  CHECK(jsonType(G::Float(1e300)) == "integer");
  CHECK(jsonType(G::Float(3.5)) == "number");                      // jsonType_float_fractional
  CHECK(jsonType(G::JsonNumber("3")) == "string");                 // jsonType_jnum
  CHECK(jsonType(G::JsonNumber("1e9999999")) == "string");
  CHECK(jsonType(G::Bool(false)) == "boolean");                    // jsonType_bool
  CHECK(jsonType(G::String("s")) == "string");                     // jsonType_str
  CHECK(jsonType(G::NilSlice()) == "array" && jsonType(G::Slice({})) == "array");  // _nil_slice
  CHECK(jsonType(G::Array({G::Int(1)})) == "array");
  CHECK(jsonType(G::NilMap()) == "object" && jsonType(G::Map({})) == "object");    // jsonType_obj
  CHECK(jsonType(G::Struct("T", {})) == "object");                 // jsonType_strct
  CHECK(jsonType(G::Func(1, true), &ok).empty() && !ok);
  CHECK(jsonType(G::Chan(), &ok).empty() && !ok);
  CHECK(jsonType(G::Complex(1, 1), &ok).empty() && !ok);
  // jsonType_range: every JSON-kind value has one of the seven type names.
  const std::string names[] = {"null", "boolean", "object", "array", "number", "string", "integer"};
  G vals[] = {G::Invalid(), G::Bool(true), G::Int(1), G::Uint(1), G::Float(0.25), G::JsonNumber("x"),
              G::String(""), G::NilSlice(), G::Map({}), G::Struct("S", {})};
  for (const auto& v : vals) {
    std::string t = jsonType(v, &ok);
    bool in = false;
    for (const auto& n : names) in = in || n == t;
    CHECK(ok && in);
  }
  // assertOk_iff: assert panics exactly when the condition fails.
  CHECK(panics([] { moonds::jsonschema::assert(false, "m"); }, "assertion failed: m"));
  CHECK(!panics([] { moonds::jsonschema::assert(true, "m"); }, "assertion failed: m"));
}

int main() {
  testNumbersByValue();
  testStructure();
  testJsonNumber();
  testHash();
  testOtherKinds();
  testJsonType();
  return finish("jsonschema_go_value_equality_test");
}

