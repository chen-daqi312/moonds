// Tests for the util.go port (JsonValueEquality).
#include "moonds/jsonschema/util.h"
#include "moonds/jsonschema/validate.h"
#include "check.h"

#include <stdexcept>

using namespace moonds::jsonschema;

static Value J(const char* s) { return MustParse(s); }

// equalValue: numbers by value, kinds distinct, objects order-independent.
static void testEqualValue() {
  CHECK(equalValue(Value(1), Value(1.0)));
  CHECK(equalValue(J("[1,2]"), J("[1.0,2.0]")));
  // theory: numbers compare as exact rationals, json.Number("5.00") = 5;
  // the textual form of the number never matters, only its value.
  CHECK(equalValue(J("5.00"), Value(5)));
  CHECK(equalValue(J("5.00"), J("5")) && equalValue(J("5e0"), J("0.5e1")));
  CHECK(!equalValue(J("5.00"), J("\"5.00\"")));
  CHECK(!equalValue(Value(nullptr), Value(0)));
  CHECK(!equalValue(Value("0"), Value(0)));
  CHECK(!equalValue(Value(false), Value(0)));
  CHECK(equalValue(J("{\"a\":1,\"b\":[true]}"), J("{\"b\":[true],\"a\":1.0}")));
  CHECK(!equalValue(J("{\"a\":1}"), J("{\"a\":1,\"b\":2}")));
  CHECK(!equalValue(J("{\"a\":1,\"b\":2}"), J("{\"a\":1}")));
  CHECK(!equalValue(J("{\"a\":1}"), J("{\"b\":1}")));
  CHECK(!equalValue(J("[1,2]"), J("[2,1]")));
  CHECK(!equalValue(J("[1]"), J("[1,1]")));
  CHECK(equalValue(J("[]"), J("[]")) && !equalValue(J("[]"), J("{}")));
  CHECK(Equal(Value(0.5), Value(0.5)) && !Equal(Value(0.5), Value(0.25)));
}

// jsonType: null, integer for integral numbers, number otherwise, and the rest.
static void testJsonType() {
  bool ok = false;
  CHECK(jsonType(Value(nullptr), &ok) == "null" && ok);
  CHECK(jsonType(Value(3)) == "integer");
  CHECK(jsonType(Value(3.0)) == "integer");
  CHECK(jsonType(J("1e3")) == "integer");
  CHECK(jsonType(Value(3.5)) == "number");
  CHECK(jsonType(Value(true)) == "boolean");
  CHECK(jsonType(Value("x")) == "string");
  CHECK(jsonType(J("[]")) == "array");
  CHECK(jsonType(J("{}")) == "object");
  CHECK(TypeName(Value(2.0)) == "integer");
}

static bool isRat(const Rat& r, int sign, const char* num, const char* den) {
  return r.sign == sign && r.num == num && r.den == den;
}

// jsonNumber turns every numeric value into a normalised rational.
static void testJsonNumber() {
  bool ok = false;
  CHECK(isRat(jsonNumber(Value(1), &ok), 1, "1", "1") && ok);
  CHECK(jsonNumber(Value(1)) == jsonNumber(Value(1.0)));
  CHECK(isRat(jsonNumber(Value(0.5)), 1, "1", "2"));
  CHECK(isRat(jsonNumber(Value(-0.75)), -1, "3", "4"));
  CHECK(isRat(jsonNumber(Value(12)), 1, "12", "1"));
  CHECK(isRat(jsonNumber(J("1e20")), 1, "100000000000000000000", "1"));
  CHECK(isRat(jsonNumber(Value(0.0)), 0, "0", "1"));
  CHECK(jsonNumber(Value(-0.0)) == jsonNumber(Value(0)));
  CHECK(isRat(jsonNumber(Value(0.1)), 1, "3602879701896397", "36028797018963968"));
  CHECK(jsonNumber(Value(0.1)) != jsonNumber(Value(0.2)));
  CHECK(isRat(jsonNumber(Value("1"), &ok), 0, "0", "1") && !ok);
  CHECK(jsonNumber(J("1.7976931348623157e308")).num.size() == 309);
}

static std::string H(const Value& v) {
  std::string h;
  hashValue(&h, v);
  return h;
}

// hashValue writes the same bytes for Equal values (numbers by value, keys sorted).
static void testHashValue() {
  const char* vals[] = {"null", "true", "false", "0", "1", "1.0", "-1", "0.5", "\"1\"", "\"\"", "[]", "{}",
                        "[1,2]", "[1.0,2.0]", "[2,1]", "{\"a\":1,\"b\":2}", "{\"b\":2.0,\"a\":1}",
                        "{\"a\":[1]}", "{\"a\":[1.0]}", "[[]]", "[{}]", "[\"ab\"]", "[\"a\",\"b\"]"};
  for (const char* x : vals)
    for (const char* y : vals) {
      Value a = J(x), b = J(y);
      CHECK(equalValue(a, b) == (H(a) == H(b)));  // consistent with equality, and here also injective
    }
  CHECK(H(Value(1)) == H(Value(1.0)));
  CHECK(H(Value(-0.0)) == H(Value(0)));
  CHECK(H(J("5.00")) == H(Value(5)));  // theory: Equal values hash equally, json.Number("5.00") = 5
}

// assert panics exactly when its condition is false.
static void testAssert() {
  bool threw = false;
  try { moonds::jsonschema::assert(true, "fine"); } catch (const std::logic_error&) { threw = true; }
  CHECK(!threw);
  std::string msg;
  try { moonds::jsonschema::assert(false, "boom"); } catch (const std::logic_error& e) { msg = e.what(); }
  CHECK(msg == "assertion failed: boom");
}

static Error validateText(const char* schema, const char* instance) {
  auto s = std::make_shared<Schema>();
  if (Error e = s->UnmarshalJSON(J(schema))) return e;
  std::unique_ptr<Resolved> r;
  if (Error e = Resolve(s, ResolveOptions{}, &r)) return e;
  return r->Validate(J(instance));
}

// uniqueItems uses the hash that agrees with equality.
static void testUniqueItems() {
  const char* u = "{\"uniqueItems\":true}";
  CHECK(!validateText(u, "[1,2,3]"));
  CHECK(validateText(u, "[1,2,1.0]"));
  CHECK(validateText(u, "[{\"a\":1,\"b\":2},{\"b\":2,\"a\":1.0}]"));
  CHECK(!validateText(u, "[[1,2],[2,1]]"));
  CHECK(!validateText(u, "[0,false,null,\"0\",[],{}]"));
  Error e = validateText(u, "[\"x\",\"y\",\"x\"]");
  CHECK(e && e.message.find("array items 0 and 2 are equal") != std::string::npos);
}

int main() {
  testEqualValue();
  testJsonType();
  testJsonNumber();
  testHashValue();
  testAssert();
  testUniqueItems();
  return finish("jsonschema_util_test");
}
