// Port of internal/jsonschema/infer.go: inferring a JSON Schema from a type.
// Go reflects on types; C++ has no reflection, so a Type value (the
// counterpart of reflect.Type) describes a C++ type. TypeFor<T>() builds it
// for built-in and standard-library types; a struct is described once by
// specializing TypeOf<S> with StructOf and FieldOf.
#pragma once
#include <array>
#include <complex>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <type_traits>
#include <unordered_map>
#include <vector>

#include "moonds/jsonschema/schema.h"

namespace moonds {
namespace jsonschema {

// Kind is reflect.Kind.
enum class Kind {
  Invalid, Bool, Int, Int8, Int16, Int32, Int64, Uint, Uint8, Uint16, Uint32, Uint64, Uintptr,
  Float32, Float64, Complex64, Complex128, Array, Chan, Func, Interface, Map, Pointer, Slice,
  String, Struct, UnsafePointer
};

struct Type;
using TypePtr = std::shared_ptr<const Type>;

// FieldType is reflect.StructField: the C++ field name, the value of its json
// tag ("name,omitempty", "-", or empty), its type, and whether it is embedded.
struct FieldType {
  std::string Name;
  std::string Tag;
  TypePtr Typ;
  bool Anonymous = false;
};

// Type is reflect.Type.
struct Type {
  Kind kind = Kind::Invalid;
  std::string name;   // as printed in errors
  TypePtr elem;       // Array, Pointer, Slice, Map (value)
  TypePtr key;        // Map
  size_t len = 0;     // Array
  std::vector<FieldType> fields;  // Struct
  std::string String() const { return name; }
};

inline TypePtr makeType(Kind k, std::string name, TypePtr elem = nullptr, TypePtr key = nullptr,
                        size_t len = 0) {
  auto t = std::make_shared<Type>();
  t->kind = k;
  t->name = std::move(name);
  t->elem = std::move(elem);
  t->key = std::move(key);
  t->len = len;
  return t;
}

// TypeOf<T>::get() describes T. Specialize it for your structs.
template <typename T, typename Enable = void>
struct TypeOf;

template <typename T>
TypePtr TypeFor() {
  return TypeOf<std::remove_cv_t<T>>::get();
}

// StructOf describes a struct type; FieldOf<F> describes one of its fields.
inline TypePtr StructOf(std::string name, std::vector<FieldType> fields) {
  auto t = std::make_shared<Type>();
  t->kind = Kind::Struct;
  t->name = std::move(name);
  t->fields = std::move(fields);
  return t;
}
template <typename F>
FieldType FieldOf(std::string name, std::string tag = "") {
  return FieldType{std::move(name), std::move(tag), TypeFor<F>(), false};
}

template <> struct TypeOf<bool> { static TypePtr get() { return makeType(Kind::Bool, "bool"); } };
template <typename T>
struct TypeOf<T, std::enable_if_t<std::is_integral<T>::value && !std::is_same<T, bool>::value>> {
  static TypePtr get() {
    const bool s = std::is_signed<T>::value;
    switch (sizeof(T)) {
      case 1: return makeType(s ? Kind::Int8 : Kind::Uint8, s ? "int8" : "uint8");
      case 2: return makeType(s ? Kind::Int16 : Kind::Uint16, s ? "int16" : "uint16");
      case 4: return makeType(s ? Kind::Int32 : Kind::Uint32, s ? "int32" : "uint32");
      default: return makeType(s ? Kind::Int64 : Kind::Uint64, s ? "int64" : "uint64");
    }
  }
};
template <> struct TypeOf<float> { static TypePtr get() { return makeType(Kind::Float32, "float32"); } };
template <> struct TypeOf<double> { static TypePtr get() { return makeType(Kind::Float64, "float64"); } };
template <> struct TypeOf<long double> { static TypePtr get() { return makeType(Kind::Float64, "float64"); } };
template <> struct TypeOf<std::complex<float>> {
  static TypePtr get() { return makeType(Kind::Complex64, "complex64"); }
};
template <> struct TypeOf<std::complex<double>> {
  static TypePtr get() { return makeType(Kind::Complex128, "complex128"); }
};
template <> struct TypeOf<std::string> { static TypePtr get() { return makeType(Kind::String, "string"); } };
// A JSON Value can hold anything: it is Go's any (an interface).
template <> struct TypeOf<Value> { static TypePtr get() { return makeType(Kind::Interface, "interface {}"); } };
template <> struct TypeOf<void*> {
  static TypePtr get() { return makeType(Kind::UnsafePointer, "unsafe.Pointer"); }
};
template <typename T> struct TypeOf<T*, std::enable_if_t<!std::is_void<T>::value>> {
  static TypePtr get() { auto e = TypeFor<T>(); return makeType(Kind::Pointer, "*" + e->name, e); }
};
template <typename T> struct TypeOf<std::optional<T>> {
  static TypePtr get() { auto e = TypeFor<T>(); return makeType(Kind::Pointer, "*" + e->name, e); }
};
template <typename T> struct TypeOf<std::shared_ptr<T>> {
  static TypePtr get() { auto e = TypeFor<T>(); return makeType(Kind::Pointer, "*" + e->name, e); }
};
template <typename T> struct TypeOf<std::unique_ptr<T>> {
  static TypePtr get() { auto e = TypeFor<T>(); return makeType(Kind::Pointer, "*" + e->name, e); }
};
template <typename T> struct TypeOf<std::vector<T>> {
  static TypePtr get() { auto e = TypeFor<T>(); return makeType(Kind::Slice, "[]" + e->name, e); }
};
template <typename T, size_t N> struct TypeOf<std::array<T, N>> {
  static TypePtr get() {
    auto e = TypeFor<T>();
    return makeType(Kind::Array, "[" + std::to_string(N) + "]" + e->name, e, nullptr, N);
  }
};
template <typename K, typename V> struct TypeOf<std::map<K, V>> {
  static TypePtr get() {
    auto k = TypeFor<K>(), v = TypeFor<V>();
    return makeType(Kind::Map, "map[" + k->name + "]" + v->name, v, k);
  }
};
template <typename K, typename V> struct TypeOf<std::unordered_map<K, V>> {
  static TypePtr get() { return TypeOf<std::map<K, V>>::get(); }
};
template <typename F> struct TypeOf<std::function<F>> {
  static TypePtr get() { return makeType(Kind::Func, "func"); }
};

// ---- port: typeSchema ----
// typeSchema returns a new schema for t.
Error typeSchema(const TypePtr& t, SchemaPtr* out);

// ---- port: ForType ----
// ForType is For for a Type value instead of a type parameter.
Error ForType(const TypePtr& t, SchemaPtr* out);

// ---- port: For ----
// For constructs a JSON schema object for the given type argument. It
// translates types as follows: strings to "string", integers to "integer",
// floating-point numbers to "number", bools to "boolean", any (Value) to the
// unrestricted schema, arrays and slices to "array" with items, maps with
// string keys to "object" with additionalProperties, structs to "object"
// with a property per visible field (required unless omitempty/omitzero) and
// no additional properties, and pointers to their element's schema that also
// allows null. Every other type is an error.
template <typename T>
Error For(SchemaPtr* out) {
  SchemaPtr s;
  if (Error e = typeSchema(TypeFor<T>(), &s)) return Error("For[" + TypeFor<T>()->String() + "]() failed: " + e.message);
  *out = s;
  return Error();
}

}  // namespace jsonschema
}  // namespace moonds
