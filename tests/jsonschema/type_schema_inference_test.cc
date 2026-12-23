// Tests for unit u3ce9aa2bb5, module TypeSchemaInference
// (internal/jsonschema/infer.go: For, ForType, typeSchema). One Register
// group per sentence of the module (one per theorem docstring), and one per
// sentence of its "Source semantics" (unit u21db8ae5b0).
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

// § Source semantics (unit u21db8ae5b0): one group per sentence.
static const std::vector<Kind> kIntKinds = {Kind::Int,  Kind::Int8,   Kind::Int16,  Kind::Int32,  Kind::Int64,
                                            Kind::Uint, Kind::Uint8,  Kind::Uint16, Kind::Uint32, Kind::Uint64,
                                            Kind::Uintptr};
static Register src1(
    "bool -> boolean; every signed/unsigned integer kind and uintptr -> integer; float32/float64 -> number; "
    "string -> string; an interface is unrestricted.", [] {
  CHECK(isTyped(ok(TypeFor<bool>()), "boolean"));
  for (Kind k : kIntKinds) CHECK(isTyped(ok(makeType(k, "k")), "integer"));
  CHECK(isTyped(ok(TypeFor<float>()), "number"));
  CHECK(isTyped(ok(TypeFor<double>()), "number"));
  CHECK(isTyped(ok(TypeFor<std::string>()), "string"));
  CHECK(isEmpty(ok(TypeFor<Value>())));
});
static Register src2(
    "A map must have string keys and becomes an object whose additionalProperties is the value schema; slices "
    "and arrays become array with an items schema, and an array of length n also gets minItems = maxItems = n.", [] {
  SchemaPtr m = ok(TypeFor<std::map<std::string, double>>());
  CHECK(m->Type == "object" && m->AdditionalProperties && isTyped(m->AdditionalProperties, "number"));
  CHECK(fails(TypeFor<std::map<int, double>>()));
  CHECK(fails(mapOf(TypeFor<bool>(), kStr)));
  SchemaPtr s = ok(TypeFor<std::vector<std::string>>());
  CHECK(s->Type == "array" && s->Items && isTyped(s->Items, "string") && !s->MinItems && !s->MaxItems);
  SchemaPtr a = ok(TypeFor<std::array<bool, 3>>());
  CHECK(a->Type == "array" && a->Items && isTyped(a->Items, "boolean"));
  CHECK(a->MinItems && *a->MinItems == 3 && a->MaxItems && *a->MaxItems == 3);
  SchemaPtr z = ok(arrayOf(0, kInt));
  CHECK(z->MinItems && *z->MinItems == 0 && z->MaxItems && *z->MaxItems == 0);
});
static Register src3(
    "A struct becomes an object that forbids additional properties; its properties are its non-omitted fields "
    "under their JSON names, and every field not marked omitempty or omitzero is required, in declaration order.", [] {
  TypePtr st = StructOf("S", {FieldType{"Zeta", "", kInt, false},
                              FieldType{"Alpha", "alpha_name", kStr, false},
                              FieldType{"Skipped", "-", kFunc, false},
                              FieldType{"hidden", "", kFunc, false},
                              FieldType{"Opt", ",omitempty", kInt, false},
                              FieldType{"Zero", "zero,omitzero", kInt, false},
                              FieldType{"Mid", "", TypeFor<bool>(), false}});
  SchemaPtr s = ok(st);
  CHECK(s->Type == "object" && isFalse(s->AdditionalProperties));
  CHECK(s->Properties.size() == 5);
  CHECK(s->Properties.count("Zeta") && s->Properties.count("alpha_name") && s->Properties.count("Opt") &&
        s->Properties.count("zero") && s->Properties.count("Mid"));
  CHECK(!s->Properties.count("Alpha") && !s->Properties.count("Skipped") && !s->Properties.count("hidden"));
  CHECK(isTyped(s->Properties["alpha_name"], "string"));
  CHECK((s->Required == std::vector<std::string>{"Zeta", "alpha_name", "Mid"}));
});
static Register src4(
    "Pointers are followed; if any pointer was followed and the pointee has a single type, the result instead "
    "allows [\"null\", type] (so Type and Types stay exclusive).", [] {
  for (TypePtr t : {ptrTo(kInt), ptrTo(ptrTo(kInt)), ptrTo(ptrTo(ptrTo(kInt)))}) {
    SchemaPtr s = ok(t);
    CHECK(s->Type.empty() && (s->Types == std::vector<std::string>{"null", "integer"}));
  }
  SchemaPtr st = ok(ptrTo(field1("A", "", kInt)));
  CHECK(st->Type.empty() && (st->Types == std::vector<std::string>{"null", "object"}));
  CHECK(isFalse(st->AdditionalProperties) && (st->Required == std::vector<std::string>{"A"}));
  CHECK(isEmpty(ok(ptrTo(TypeFor<Value>()))));
  SchemaPtr in = ok(sliceOf(ptrTo(kStr)));  // the slice itself is not nullable
  CHECK(in->Type == "array" && in->Types.empty() && (in->Items->Types == std::vector<std::string>{"null", "string"}));
});
static Register src5(
    "Functions, complex numbers, channels and unsafe pointers are unsupported (error), and errors in "
    "element/field types propagate.", [] {
  for (TypePtr t : {kFunc, TypeFor<std::complex<float>>(), TypeFor<std::complex<double>>(),
                    makeType(Kind::Chan, "chan int"), TypeFor<void*>()}) {
    CHECK(fails(t));
    CHECK(fails(ptrTo(t)));
    CHECK(fails(sliceOf(t)));
    CHECK(fails(arrayOf(2, t)));
    CHECK(fails(mapOf(kStr, t)));
    CHECK(fails(field1("F", "", t)));
    CHECK(fails(sliceOf(field1("F", "", sliceOf(t)))));
  }
  SchemaPtr s;
  Error e = For<std::vector<std::function<void()>>>(&s);
  CHECK(static_cast<bool>(e) && e.message.find("computing element schema") != std::string::npos);
});

// ---- one case per theorem of TypeSchemaInference.lean (unit u15dc5e493f) ----
// § Scalar and unsupported kinds
static const Kind kSigned[] = {Kind::Int, Kind::Int8, Kind::Int16, Kind::Int32, Kind::Int64};
static const Kind kUnsigned[] = {Kind::Uint, Kind::Uint8, Kind::Uint16, Kind::Uint32, Kind::Uint64};
static Register typeSchema_bool("typeSchema_bool", [] { CHECK(isTyped(ok(TypeFor<bool>()), "boolean")); });
static Register typeSchema_int("typeSchema_int", [] {
  for (Kind k : kSigned) CHECK(isTyped(ok(makeType(k, "int")), "integer"));
});
static Register typeSchema_uint("typeSchema_uint", [] {
  for (Kind k : kUnsigned) CHECK(isTyped(ok(makeType(k, "uint")), "integer"));
});
static Register typeSchema_uintptr("typeSchema_uintptr", [] {
  CHECK(isTyped(ok(makeType(Kind::Uintptr, "uintptr")), "integer"));
});
static Register typeSchema_float("typeSchema_float", [] {
  CHECK(isTyped(ok(TypeFor<float>()), "number"));
  CHECK(isTyped(ok(TypeFor<double>()), "number"));
});
static Register typeSchema_string("typeSchema_string", [] { CHECK(isTyped(ok(kStr), "string")); });
static Register typeSchema_iface("typeSchema_iface", [] { CHECK(isEmpty(ok(TypeFor<Value>()))); });
static Register typeSchema_func("typeSchema_func", [] { CHECK(fails(kFunc)); });
static Register typeSchema_complex("typeSchema_complex", [] {
  CHECK(fails(TypeFor<std::complex<float>>()));
  CHECK(fails(TypeFor<std::complex<double>>()));
});
static Register typeSchema_chan("typeSchema_chan", [] { CHECK(fails(makeType(Kind::Chan, "chan int", kInt))); });
static Register typeSchema_unsafePtr("typeSchema_unsafePtr", [] { CHECK(fails(TypeFor<void*>())); });

// § Maps, slices, arrays and structs
static Register typeSchema_map_bad_key("typeSchema_map_bad_key", [] {
  CHECK(fails(mapOf(kInt, kStr)));
  CHECK(fails(mapOf(TypeFor<bool>(), kStr)));
});
static Register typeSchema_map("typeSchema_map", [] {
  SchemaPtr s = ok(mapOf(kStr, kInt));
  CHECK(s->Type == "object" && s->Types.empty() && !s->Items && !s->MinItems && !s->MaxItems);
  CHECK(s->AdditionalProperties && isTyped(s->AdditionalProperties, "integer"));
  CHECK(s->Properties.empty() && s->Required.empty());
});
static Register typeSchema_slice("typeSchema_slice", [] {
  SchemaPtr s = ok(sliceOf(kInt));
  CHECK(s->Type == "array" && s->Items && isTyped(s->Items, "integer"));
  CHECK(!s->MinItems && !s->MaxItems && !s->AdditionalProperties);
});
static Register typeSchema_array("typeSchema_array", [] {
  for (size_t n : {size_t(0), size_t(1), size_t(3)}) {
    SchemaPtr s = ok(arrayOf(n, kStr));
    CHECK(s->Type == "array" && s->Items && isTyped(s->Items, "string"));
    CHECK(s->MinItems && *s->MinItems == static_cast<int64_t>(n));
    CHECK(s->MaxItems && *s->MaxItems == static_cast<int64_t>(n));
  }
});
static Register typeSchema_slice_error("typeSchema_slice_error", [] {
  CHECK(fails(sliceOf(kFunc)));
  CHECK(fails(arrayOf(2, kFunc)));
});
static Register typeSchema_map_error("typeSchema_map_error", [] { CHECK(fails(mapOf(kStr, kFunc))); });
static Register typeSchema_struct("typeSchema_struct", [] {
  for (const TypePtr& t : {field1("A", "", kInt), field1("B", "b,omitempty", kStr), StructOf("struct", {})}) {
    SchemaPtr s = ok(t);
    CHECK(s->Type == "object" && isFalse(s->AdditionalProperties));
  }
});
static Register typeSchema_struct_empty("typeSchema_struct_empty", [] {
  SchemaPtr s = ok(StructOf("struct", {}));
  CHECK(s->Type == "object" && s->Types.empty() && isFalse(s->AdditionalProperties));
  CHECK(!s->Items && !s->MinItems && !s->MaxItems && s->Properties.empty() && s->Required.empty());
});
static Register typeSchema_struct_required("typeSchema_struct_required", [] {
  CHECK(ok(field1("A", "", kStr))->Required == std::vector<std::string>{"A"});
  CHECK(ok(field1("A", "n", kStr))->Required == std::vector<std::string>{"n"});
});
static Register typeSchema_struct_omitempty("typeSchema_struct_omitempty", [] {
  CHECK(ok(field1("A", "n,omitempty", kStr))->Required.empty());
});
static Register typeSchema_struct_omitzero("typeSchema_struct_omitzero", [] {
  CHECK(ok(field1("A", "n,omitzero", kStr))->Required.empty());
});
static Register typeSchema_struct_omitted("typeSchema_struct_omitted", [] {
  SchemaPtr s = ok(field1("A", "-", kFunc));
  CHECK(s->Type == "object" && isFalse(s->AdditionalProperties));
  CHECK(s->Properties.empty() && s->Required.empty());
});
static Register typeSchema_struct_prop("typeSchema_struct_prop", [] {
  SchemaPtr s = ok(field1("A", "n", TypeFor<bool>()));
  CHECK(s->Properties.size() == 1 && s->Properties.count("n") && isTyped(s->Properties["n"], "boolean"));
});
static Register typeSchema_struct_bad_field("typeSchema_struct_bad_field", [] { CHECK(fails(field1("A", "", kFunc))); });
static Register fieldsSchema_required_sub("fieldsSchema_required_sub", [] {
  TypePtr t = StructOf("struct", {FieldType{"A", "", kInt, false}, FieldType{"B", "b,omitempty", kStr, false},
                                  FieldType{"C", "-", kFunc, false}, FieldType{"D", "d,omitzero", kInt, false},
                                  FieldType{"E", ",string", kStr, false}});
  SchemaPtr s = ok(t);
  CHECK((s->Required == std::vector<std::string>{"A", "E"}));
  for (const std::string& r : s->Required) CHECK(s->Properties.count(r) == 1);
});

// § Pointers, Type/Types exclusivity and ForType
// same: equal on the inferred subset (theory IS).
static bool same(const SchemaPtr& a, const SchemaPtr& b) {
  if (!a || !b) return !a && !b;
  if (a->Type != b->Type || a->Types != b->Types || a->MinItems != b->MinItems || a->MaxItems != b->MaxItems ||
      a->Required != b->Required || a->Properties.size() != b->Properties.size())
    return false;
  if (!same(a->Items, b->Items) || !same(a->AdditionalProperties, b->AdditionalProperties) || !same(a->Not, b->Not))
    return false;
  for (const auto& [k, v] : a->Properties) {
    auto it = b->Properties.find(k);
    if (it == b->Properties.end() || !same(v, it->second)) return false;
  }
  return true;
}
// exclusive: Type and Types are never both set, at any depth.
static bool exclusive(const SchemaPtr& s) {
  if (!s) return true;
  if (!s->Type.empty() && !s->Types.empty()) return false;
  for (const auto& kv : s->Properties) if (!exclusive(kv.second)) return false;
  return exclusive(s->Items) && exclusive(s->AdditionalProperties) && exclusive(s->Not);
}
static std::vector<TypePtr> samples() {
  return {TypeFor<bool>(), kInt, kStr, TypeFor<double>(), TypeFor<Value>(), ptrTo(kInt), ptrTo(ptrTo(kStr)),
          ptrTo(TypeFor<Value>()), sliceOf(ptrTo(kInt)), arrayOf(2, kStr), mapOf(kStr, ptrTo(kInt)),
          ptrTo(sliceOf(kInt)), ptrTo(field1("A", "", ptrTo(kInt))), field1("A", "a,omitempty", sliceOf(kStr))};
}
static Register typeSchema_ptr_int("typeSchema_ptr_int", [] {
  for (Kind k : kSigned) {
    SchemaPtr s = ok(ptrTo(makeType(k, "int")));
    CHECK(s->Type.empty() && (s->Types == std::vector<std::string>{"null", "integer"}));
    CHECK(!s->Items && !s->AdditionalProperties && s->Properties.empty() && s->Required.empty());
  }
});
static Register typeSchema_ptr_ptr("typeSchema_ptr_ptr", [] {
  for (const TypePtr& t : samples()) CHECK(same(ok(ptrTo(ptrTo(t))), ok(ptrTo(t))));
  CHECK(fails(ptrTo(ptrTo(kFunc))) && fails(ptrTo(kFunc)));
});
static Register typeSchema_ptr_iface("typeSchema_ptr_iface", [] { CHECK(isEmpty(ok(ptrTo(TypeFor<Value>())))); });
static Register addNull_exclusive("addNull_exclusive", [] {
  // addNull applied to each exclusive schema shape: typed, untyped, object, array.
  for (const TypePtr& t : {kInt, TypeFor<Value>(), field1("A", "", kInt), sliceOf(kStr)}) {
    CHECK(exclusive(ok(t)));
    CHECK(exclusive(ok(ptrTo(t))));
  }
});
static Register typeSchema_exclusive("typeSchema_exclusive", [] {
  for (const TypePtr& t : samples()) CHECK(exclusive(ok(t)));
});
static Register forType_eq("forType_eq", [] {
  for (const TypePtr& t : samples()) {
    SchemaPtr a, b;
    CHECK(!ForType(t, &a) && !typeSchema(t, &b) && same(a, b));
  }
  for (const TypePtr& t : {kFunc, mapOf(kInt, kStr), sliceOf(kFunc)}) {
    SchemaPtr a;
    CHECK(static_cast<bool>(ForType(t, &a)) && fails(t));
  }
  SchemaPtr f;
  CHECK(!For<std::vector<int>>(&f) && same(f, ok(TypeFor<std::vector<int>>())));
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

