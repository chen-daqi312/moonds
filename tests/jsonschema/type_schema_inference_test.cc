// Tests for unit u3ce9aa2bb5, module TypeSchemaInference
// (internal/jsonschema/infer.go: For, ForType, typeSchema). One Register
// group per sentence of the module (one per theorem docstring).
#include <array>
#include <complex>
#include <cstdio>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/infer.h"

using namespace moonds::jsonschema;

static std::vector<std::pair<std::string, std::function<void()>>>& registry() {
  static std::vector<std::pair<std::string, std::function<void()>>> r;
  return r;
}
struct Register {
  Register(std::string name, std::function<void()> f) { registry().emplace_back(std::move(name), std::move(f)); }
};

static SchemaPtr ok(const TypePtr& t) {
  SchemaPtr s;
  Error e = typeSchema(t, &s);
  CHECK(!e);
  CHECK(s != nullptr);
  if (!s) s = std::make_shared<Schema>();
  return s;
}
static bool fails(const TypePtr& t) {
  SchemaPtr s;
  return static_cast<bool>(typeSchema(t, &s));
}
// typed t: only Type set.
static bool isTyped(const SchemaPtr& s, const std::string& t) {
  return s->Type == t && s->Types.empty() && !s->Items && !s->AdditionalProperties &&
         !s->MinItems && !s->MaxItems && s->Properties.empty() && s->Required.empty();
}
static bool isEmpty(const SchemaPtr& s) { return isTyped(s, ""); }
static bool isFalse(const SchemaPtr& s) { return s && s->Not && isEmpty(s->Not); }

static TypePtr ptrTo(TypePtr e) { auto n = "*" + e->name; return makeType(Kind::Pointer, n, std::move(e)); }
static TypePtr sliceOf(TypePtr e) { auto n = "[]" + e->name; return makeType(Kind::Slice, n, std::move(e)); }
static TypePtr arrayOf(size_t n, TypePtr e) {
  auto name = "[" + std::to_string(n) + "]" + e->name;
  return makeType(Kind::Array, name, std::move(e), nullptr, n);
}
static TypePtr mapOf(TypePtr k, TypePtr v) {
  auto n = "map[" + k->name + "]" + v->name;
  return makeType(Kind::Map, n, std::move(v), std::move(k));
}
static TypePtr field1(const std::string& name, const std::string& tag, TypePtr t) {
  return StructOf("struct", {FieldType{name, tag, std::move(t), false}});
}
static const TypePtr kInt = makeType(Kind::Int, "int");
static const TypePtr kStr = makeType(Kind::String, "string");
static const TypePtr kFunc = makeType(Kind::Func, "func()");

// § Scalar kinds
static Register g01("bool has schema type `boolean`.", [] {
  CHECK(isTyped(ok(TypeFor<bool>()), "boolean"));
});
static Register g02("Every signed integer kind has schema type `integer`.", [] {
  for (Kind k : {Kind::Int, Kind::Int8, Kind::Int16, Kind::Int32, Kind::Int64})
    CHECK(isTyped(ok(makeType(k, "int")), "integer"));
});
static Register g03("Every unsigned integer kind has schema type `integer`.", [] {
  for (Kind k : {Kind::Uint, Kind::Uint8, Kind::Uint16, Kind::Uint32, Kind::Uint64})
    CHECK(isTyped(ok(makeType(k, "uint")), "integer"));
});
static Register g04("uintptr has schema type `integer`.", [] {
  CHECK(isTyped(ok(makeType(Kind::Uintptr, "uintptr")), "integer"));
});
static Register g05("Floating point kinds have schema type `number`.", [] {
  CHECK(isTyped(ok(TypeFor<float>()), "number"));
  CHECK(isTyped(ok(TypeFor<double>()), "number"));
});
static Register g06("string has schema type `string`.", [] {
  CHECK(isTyped(ok(TypeFor<std::string>()), "string"));
});
static Register g07("An interface is unrestricted: the empty schema.", [] {
  CHECK(isEmpty(ok(TypeFor<Value>())));
});

// § Unsupported kinds
static Register g08("Function types are unsupported.", [] { CHECK(fails(TypeFor<std::function<void()>>())); });
static Register g09("Complex numbers are unsupported.", [] {
  CHECK(fails(TypeFor<std::complex<float>>()));
  CHECK(fails(TypeFor<std::complex<double>>()));
});
static Register g10("Channels are unsupported.", [] { CHECK(fails(makeType(Kind::Chan, "chan int"))); });
static Register g11("Unsafe pointers are unsupported.", [] { CHECK(fails(TypeFor<void*>())); });
static Register g12("Maps whose key is not a string are unsupported.", [] {
  CHECK(fails(mapOf(kInt, kStr)));
  CHECK(fails(mapOf(TypeFor<bool>(), kStr)));
  CHECK(fails(mapOf(ptrTo(kStr), kStr)));  // only the string kind itself
});

// § Composite kinds
static Register g13("A map with string keys is an `object` whose additional properties follow the value type.", [] {
  auto s = ok(TypeFor<std::map<std::string, int>>());
  CHECK(s->Type == "object" && s->Types.empty());
  CHECK(s->AdditionalProperties && isTyped(s->AdditionalProperties, "integer"));
  CHECK(s->Properties.empty() && s->Required.empty());
});
static Register g14("A slice is an `array` whose items follow the element type.", [] {
  auto s = ok(TypeFor<std::vector<std::string>>());
  CHECK(s->Type == "array" && s->Items && isTyped(s->Items, "string"));
  CHECK(!s->MinItems && !s->MaxItems);
});
static Register g15("A Go array of length n requires exactly n items.", [] {
  for (size_t n : {size_t(0), size_t(1), size_t(3), size_t(17)}) {
    auto s = ok(arrayOf(n, kInt));
    CHECK(s->Type == "array" && s->Items && isTyped(s->Items, "integer"));
    CHECK(s->MinItems && *s->MinItems == static_cast<int64_t>(n));
    CHECK(s->MaxItems && *s->MaxItems == static_cast<int64_t>(n));
  }
  auto a = ok(TypeFor<std::array<bool, 4>>());
  CHECK(a->MinItems && *a->MinItems == 4 && a->MaxItems && *a->MaxItems == 4);
});
static Register g16("Errors in an element type propagate to the slice.", [] {
  CHECK(fails(sliceOf(kFunc)));
  CHECK(fails(arrayOf(2, kFunc)));
});
static Register g17("Errors in a map value type propagate to the map.", [] {
  CHECK(fails(mapOf(kStr, kFunc)));
});
static Register g18("A struct is an `object` that disallows additional properties.", [] {
  auto s = ok(field1("A", "", kInt));
  CHECK(s->Type == "object" && isFalse(s->AdditionalProperties));
});
static Register g19("A struct with no visible fields has no properties and no required names.", [] {
  auto e = ok(StructOf("struct", {}));
  CHECK(e->Properties.empty() && e->Required.empty() && isFalse(e->AdditionalProperties));
  auto h = ok(StructOf("struct", {FieldType{"hidden", "", kInt, false}, FieldType{"Skip", "-", kInt, false}}));
  CHECK(h->Properties.empty() && h->Required.empty());
});
static Register g20("A field without `omitempty`/`omitzero` is required.", [] {
  auto s = ok(field1("N", "n", kInt));
  CHECK(s->Required == std::vector<std::string>{"n"});
  CHECK(s->IsRequired("n"));
});
static Register g21("A field marked `omitempty` is optional.", [] {
  auto s = ok(field1("N", "n,omitempty", kInt));
  CHECK(s->Properties.count("n") == 1 && s->Required.empty());
});
static Register g22("A field marked `omitzero` is optional.", [] {
  auto s = ok(field1("N", "n,omitzero", kInt));
  CHECK(s->Properties.count("n") == 1 && s->Required.empty());
});
static Register g23("A field omitted from JSON is not a property, even if its type is unsupported.", [] {
  auto s = ok(field1("N", "-", kFunc));
  CHECK(s->Properties.empty() && s->Required.empty());
  auto u = ok(field1("n", "", kFunc));  // unexported
  CHECK(u->Properties.empty());
});
static Register g24("A field's property schema is the schema of its type.", [] {
  auto s = ok(field1("N", "n", sliceOf(kStr)));
  auto direct = ok(sliceOf(kStr));
  CHECK(s->Properties.count("n") == 1);
  auto p = s->Properties["n"];
  CHECK(p->Type == direct->Type && p->Items && isTyped(p->Items, "string"));
});
static Register g25("An unsupported field type makes the whole struct unsupported.", [] {
  CHECK(fails(field1("N", "n", kFunc)));
  CHECK(fails(StructOf("struct", {FieldType{"A", "", kInt, false}, FieldType{"B", "", kFunc, false}})));
});
static Register g26("Every required name is the name of a property.", [] {
  auto s = ok(StructOf("struct", {FieldType{"A", "", kInt, false}, FieldType{"B", "b,omitempty", kStr, false},
                                  FieldType{"C", "c", kStr, false}, FieldType{"d", "", kStr, false}}));
  CHECK(s->Required.size() == 2);
  for (const auto& r : s->Required) CHECK(s->Properties.count(r) == 1);
});
static Register g27("A pointer to a typed value also allows `null`, via `Types`.", [] {
  auto s = ok(ptrTo(kInt));
  CHECK(s->Type.empty() && (s->Types == std::vector<std::string>{"null", "integer"}));
  auto o = ok(TypeFor<std::optional<bool>>());
  CHECK(o->Types == (std::vector<std::string>{"null", "boolean"}));
});
static Register g28("Following several pointers is the same as following one.", [] {
  for (const TypePtr& t : {kInt, kStr, sliceOf(kInt)}) {
    auto one = ok(ptrTo(t)), two = ok(ptrTo(ptrTo(t)));
    CHECK(one->Type == two->Type && one->Types == two->Types);
  }
  CHECK(fails(ptrTo(ptrTo(kFunc))) == fails(ptrTo(kFunc)));
});
static Register g29("A pointer to an interface stays unrestricted: `null` is added only to typed schemas.", [] {
  CHECK(isEmpty(ok(ptrTo(TypeFor<Value>()))));
});
static Register g30("`addNull` keeps `Type` and `Types` mutually exclusive.", [] {
  for (const TypePtr& t : {kInt, kStr, sliceOf(kInt), TypeFor<Value>()}) {
    auto s = ok(ptrTo(t));
    CHECK(!(!s->Type.empty() && !s->Types.empty()));
  }
});
static Register g31("An inferred schema never sets both `Type` and `Types`.", [] {
  std::vector<TypePtr> ts = {kInt, kStr, sliceOf(ptrTo(kInt)), mapOf(kStr, ptrTo(kStr)),
                             field1("P", "", ptrTo(kInt)), ptrTo(arrayOf(2, kInt))};
  for (const auto& t : ts) {
    auto s = ok(t);
    CHECK(s->every([](const Schema* x) { return x->Type.empty() || x->Types.empty(); }));
    CHECK(!s->basicChecks());
  }
});
static Register g32("`For[T]` is `ForType` of `T`.", [] {
  SchemaPtr a, b, c;
  CHECK(!For<std::vector<int>>(&a));
  CHECK(!ForType(TypeFor<std::vector<int>>(), &b));
  CHECK(!typeSchema(TypeFor<std::vector<int>>(), &c));
  CHECK(a->Type == b->Type && b->Type == c->Type && a->Items->Type == b->Items->Type);
  SchemaPtr x, y;
  CHECK(static_cast<bool>(For<std::function<void()>>(&x)) && static_cast<bool>(ForType(kFunc, &y)));
});

int main() {
  for (auto& [name, f] : registry()) {
    int before = g_failures;
    f();
    if (g_failures != before) std::fprintf(stderr, "group failed: %s\n", name.c_str());
  }
  std::printf("%zu group(s)\n", registry().size());
  return finish("jsonschema_type_schema_inference_test");
}

