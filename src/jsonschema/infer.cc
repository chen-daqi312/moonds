// Port of internal/jsonschema/infer.go.
#include "moonds/jsonschema/infer.h"

#include <cctype>

#include "moonds/util/util.h"

namespace moonds {
namespace jsonschema {

namespace {

// jsonInfo adapts a FieldType to util.FieldJSONInfo. A field is exported
// when it is named with an upper-case first letter (Go's rule); embedded
// fields are not flattened by this port, so they are treated as omitted.
// An empty Tag stands for a field without a json tag.
util::JSONInfo jsonInfo(const FieldType& f) {
  util::StructField sf;
  sf.Name = f.Name;
  sf.Exported = !f.Anonymous && !f.Name.empty() &&
                std::isupper(static_cast<unsigned char>(f.Name[0]));
  if (!f.Tag.empty()) sf.Tag = f.Tag;
  return util::FieldJSONInfo(sf);
}

}  // namespace

// ---- port: typeSchema ----
Error typeSchema(const TypePtr& tp, SchemaPtr* out) {
  TypePtr t = tp;
  if (!t) return Error("nil type is unsupported by jsonschema");
  // Follow pointers: the pointer is allowed to be an explicit JSON null.
  bool allowNull = false;
  while (t->kind == Kind::Pointer) {
    allowNull = true;
    t = t->elem;
  }
  auto s = std::make_shared<Schema>();
  switch (t->kind) {
    case Kind::Bool:
      s->Type = "boolean";
      break;
    case Kind::Int: case Kind::Int8: case Kind::Int16: case Kind::Int32: case Kind::Int64:
    case Kind::Uint: case Kind::Uint8: case Kind::Uint16: case Kind::Uint32: case Kind::Uint64:
    case Kind::Uintptr:
      s->Type = "integer";
      break;
    case Kind::Float32: case Kind::Float64:
      s->Type = "number";
      break;
    case Kind::Interface:
      break;  // unrestricted
    case Kind::String:
      s->Type = "string";
      break;
    case Kind::Slice: case Kind::Array: {
      s->Type = "array";
      if (Error e = typeSchema(t->elem, &s->Items)) return Error("computing element schema: " + e.message);
      if (t->kind == Kind::Array) {
        s->MinItems = Ptr<int64_t>(static_cast<int64_t>(t->len));
        s->MaxItems = Ptr<int64_t>(static_cast<int64_t>(t->len));
      }
      break;
    }
    case Kind::Map: {
      if (!t->key || t->key->kind != Kind::String)
        return Error("unsupported map key type " + (t->key ? t->key->String() : std::string("<nil>")));
      s->Type = "object";
      if (Error e = typeSchema(t->elem, &s->AdditionalProperties))
        return Error("computing map value schema: " + e.message);
      break;
    }
    case Kind::Struct: {
      s->Type = "object";
      // no additional properties are allowed
      s->AdditionalProperties = falseSchema();
      for (const FieldType& f : t->fields) {
        util::JSONInfo info = jsonInfo(f);
        if (info.Omit) continue;
        SchemaPtr fs;
        if (Error e = typeSchema(f.Typ, &fs))
          return Error("computing schema for field " + f.Name + ": " + e.message);
        s->Properties[info.Name] = fs;
        // Fields marked omitempty or omitzero are optional; all others are required.
        if (!info.Setting("omitempty") && !info.Setting("omitzero")) s->Required.push_back(info.Name);
      }
      break;
    }
    // Functions, channels, complex numbers and unsafe pointers have no JSON
    // encoding.
    case Kind::Func: case Kind::Chan: case Kind::Complex64: case Kind::Complex128:
    case Kind::UnsafePointer:
      return Error("type " + t->String() + " is unsupported by jsonschema");
    default:
      return Error("type " + t->String() + " is unsupported by jsonschema");
  }
  if (allowNull && !s->Type.empty()) {
    s->Types = {"null", s->Type};
    s->Type.clear();
  }
  *out = s;
  return Error();
}

// ---- port: ForType ----
Error ForType(const TypePtr& t, SchemaPtr* out) {
  SchemaPtr s;
  if (Error e = typeSchema(t, &s)) return Error("ForType(" + (t ? t->String() : std::string("<nil>")) + "): " + e.message);
  *out = s;
  return Error();
}

}  // namespace jsonschema
}  // namespace moonds
