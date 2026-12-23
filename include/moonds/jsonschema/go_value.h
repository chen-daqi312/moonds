// GoValue models the Go values (reflect.Value) that internal/jsonschema/util.go
// treats as JSON values: Equal, equalValue, hashValue, jsonNumber and jsonType
// take `any` in Go, so they see Go kinds that the parsed-JSON Value type does
// not have — ints vs uints vs floats, json.Number, nil vs empty slices and
// maps, structs (exported fields only), and kinds that are not JSON at all
// (functions, channels, complex numbers, maps with non-string keys).
//
// Theory (JsonValueEquality.lean): JVal {invalid, bool, num, str, arr isNil,
// obj isNil, strct type fields}; GoNum {int, uint, float, jnum}; OtherKind
// {func typeId isNil, chan, complex re im, mapNonStringKey}.
#pragma once
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace moonds {
namespace jsonschema {

class GoValue {
 public:
  enum class Kind {
    Invalid,     // nil interface (JVal.invalid)
    Bool,        // JVal.bool
    Int,         // GoNum.int    (int, int8 … int64)
    Uint,        // GoNum.uint   (uint, uint8 … uintptr)
    Float,       // GoNum.float  (float32, float64)
    JsonNumber,  // GoNum.jnum   (encoding/json.Number: Go string kind)
    String,      // JVal.str
    Slice,       // JVal.arr, may be nil
    Array,       // Go fixed-size array: a JSON array that is never nil
    Map,         // JVal.obj with string keys, may be nil
    Struct,      // JVal.strct
    Func,        // OtherKind.func
    Chan,        // OtherKind.chan
    Complex,     // OtherKind.complex
    MapNonStringKey,  // OtherKind.mapNonStringKey
  };

  using Entry = std::pair<std::string, GoValue>;

  GoValue() = default;  // Invalid

  static GoValue Invalid() { return GoValue(); }
  static GoValue Bool(bool b);
  static GoValue Int(int64_t i);
  static GoValue Uint(uint64_t u);
  static GoValue Float(double f);
  // A json.Number holding text (not necessarily a valid number).
  static GoValue JsonNumber(std::string text);
  static GoValue String(std::string s);
  static GoValue Slice(std::vector<GoValue> elems);
  static GoValue NilSlice();
  static GoValue Array(std::vector<GoValue> elems);
  // A map[string]T. Entries are kept in sorted key order (the canonical order
  // hashValue writes them in); a repeated key keeps its last value.
  static GoValue Map(std::vector<Entry> entries);
  static GoValue NilMap();
  // A struct of type typeName with its fields in declaration order, exported
  // and unexported alike; only exported fields take part in equality/hashing.
  static GoValue Struct(std::string typeName, std::vector<Entry> fields);
  // A func value of the type identified by typeId; isNil is a nil func.
  static GoValue Func(uint64_t typeId, bool isNil);
  static GoValue Chan();
  static GoValue Complex(double re, double im);
  static GoValue MapNonStringKey();

  Kind kind() const { return kind_; }
  bool boolValue() const { return b_; }
  int64_t intValue() const { return i_; }
  uint64_t uintValue() const { return u_; }
  double floatValue() const { return f_; }
  double imagValue() const { return im_; }
  // Text of a String, JsonNumber or the type name of a Struct.
  const std::string& text() const { return s_; }
  bool isNil() const { return nil_; }
  uint64_t funcType() const { return u_; }
  const std::vector<GoValue>& elems() const { return elems_; }
  const std::vector<std::string>& keys() const { return keys_; }

  // isExported is Go's token.IsExported on a field name: the first character is
  // an upper-case letter (ASCII here; names are given as UTF-8 bytes).
  static bool isExported(const std::string& name);

 private:
  Kind kind_ = Kind::Invalid;
  bool b_ = false;
  bool nil_ = false;
  int64_t i_ = 0;
  uint64_t u_ = 0;
  double f_ = 0;
  double im_ = 0;
  std::string s_;
  std::vector<std::string> keys_;  // Map keys / Struct field names, parallel to elems_
  std::vector<GoValue> elems_;
};

}  // namespace jsonschema
}  // namespace moonds

