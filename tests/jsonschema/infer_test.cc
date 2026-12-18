// Tests for the port of internal/jsonschema/infer.go (unit u1044db70e8,
// modules SchemaInference and InferenceTestCases): one group per sentence.
#include <array>
#include <complex>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/jsonschema/infer.h"
#include "moonds/jsonschema/resolve.h"
#include "moonds/jsonschema/util.h"
#include "moonds/jsonschema/validate.h"

using namespace moonds::jsonschema;

// struct {
//   F          int `json:"f"`
//   G          []float64
//   P          *bool
//   Skip       string `json:"-"`
//   NoSkip     string `json:",omitempty"`
//   unexported float64
//   unexported2 int `json:"No"`
// }
struct TaggedStruct {};
// TaggedStruct without P
struct TaggedNoPtr {};
// struct{ X, Y int }
struct NoSharing {};
// struct{ hidden int }
struct Hidden {};
// struct{ Cb func() }
struct WithFunc {};

namespace moonds {
namespace jsonschema {
template <> struct TypeOf<TaggedStruct> {
  static TypePtr get() {
    return StructOf("struct", {FieldOf<int>("F", "f"), FieldOf<std::vector<double>>("G"),
                               FieldOf<std::optional<bool>>("P"), FieldOf<std::string>("Skip", "-"),
                               FieldOf<std::string>("NoSkip", ",omitempty"), FieldOf<double>("unexported"),
                               FieldOf<int>("unexported2", "No")});
  }
};
template <> struct TypeOf<TaggedNoPtr> {
  static TypePtr get() {
    return StructOf("struct", {FieldOf<int>("F", "f"), FieldOf<std::vector<double>>("G"),
                               FieldOf<std::string>("Skip", "-"), FieldOf<std::string>("NoSkip", ",omitempty"),
                               FieldOf<double>("unexported"), FieldOf<int>("unexported2", "No")});
  }
};
template <> struct TypeOf<NoSharing> {
  static TypePtr get() { return StructOf("struct", {FieldOf<int>("X"), FieldOf<int>("Y")}); }
};
template <> struct TypeOf<Hidden> {
  static TypePtr get() { return StructOf("struct", {FieldOf<int>("hidden")}); }
};
template <> struct TypeOf<WithFunc> {
  static TypePtr get() { return StructOf("struct", {FieldOf<std::function<void()>>("Cb")}); }
};
}  // namespace jsonschema
}  // namespace moonds

static std::vector<std::function<void()>>& registry() {
  static std::vector<std::function<void()>> r;
  return r;
}
struct Register {
  explicit Register(std::function<void()> f) { registry().push_back(std::move(f)); }
};

static bool contains(const Error& e, const std::string& sub) {
  return e && e.message.find(sub) != std::string::npos;
}

// same reports whether two schemas have the same JSON encoding.
static bool same(const SchemaPtr& got, const std::string& want) {
  if (!got) return false;
  auto w = std::make_shared<Schema>();
  if (w->UnmarshalJSON(MustParse(want))) return false;
  Value a, b;
  if (got->MarshalJSON(&a) || w->MarshalJSON(&b)) return false;
  bool ok = Equal(a, b);
  if (!ok) std::fprintf(stderr, "got %s, want %s\n", a.dump().c_str(), b.dump().c_str());
  return ok;
}

template <typename T>
static SchemaPtr infer() {
  SchemaPtr s;
  Error e = ForType(TypeFor<T>(), &s);
  if (e) std::fprintf(stderr, "ForType: %s\n", e.message.c_str());
  return s;
}

template <typename T>
static Error inferErr() {
  SchemaPtr s;
  return ForType(TypeFor<T>(), &s);
}

// Primitive types map to JSON types: string, all integers, floats, bool;
// interface (any) is the unrestricted empty schema.
static Register primitives([] {
  CHECK(same(infer<std::string>(), R"({"type":"string"})"));
  CHECK(same(infer<int>(), R"({"type":"integer"})"));
  CHECK(same(infer<int16_t>(), R"({"type":"integer"})"));
  CHECK(same(infer<uint32_t>(), R"({"type":"integer"})"));
  CHECK(same(infer<int64_t>(), R"({"type":"integer"})"));
  CHECK(same(infer<uint8_t>(), R"({"type":"integer"})"));
  CHECK(same(infer<double>(), R"({"type":"number"})"));
  CHECK(same(infer<float>(), R"({"type":"number"})"));
  CHECK(same(infer<bool>(), R"({"type":"boolean"})"));
  CHECK(same(infer<Value>(), R"({})"));
});

// Slices/arrays are "array" with items = the element schema; arrays also pin
// minItems = maxItems = length.
static Register containers([] {
  CHECK(same(infer<std::vector<double>>(), R"({"type":"array","items":{"type":"number"}})"));
  CHECK(same(infer<std::vector<std::vector<std::string>>>(),
             R"({"type":"array","items":{"type":"array","items":{"type":"string"}}})"));
  CHECK(same(infer<std::array<bool, 3>>(),
             R"({"type":"array","items":{"type":"boolean"},"minItems":3,"maxItems":3})"));
  CHECK(same(infer<std::array<int, 0>>(), R"({"type":"array","items":{"type":"integer"},"minItems":0,"maxItems":0})"));
  SchemaPtr arr = infer<std::array<bool, 3>>();
  CHECK(arr->MinItems && *arr->MinItems == 3 && arr->MaxItems && *arr->MaxItems == 3);
});

// Maps need string keys (else "unsupported map key type"); they are "object"
// with additionalProperties = the value schema.
static Register maps([] {
  CHECK(same(infer<std::map<std::string, int>>(), R"({"type":"object","additionalProperties":{"type":"integer"}})"));
  CHECK(same(infer<std::map<std::string, Value>>(), R"({"type":"object","additionalProperties":{}})"));
  CHECK(same(infer<std::unordered_map<std::string, bool>>(),
             R"({"type":"object","additionalProperties":{"type":"boolean"}})"));
  CHECK(contains(inferErr<std::map<int, int>>(), "unsupported map key type"));
  CHECK(contains(inferErr<std::map<bool, std::string>>(), "unsupported map key type"));
});

// Structs are "object" with additionalProperties = falseSchema; each
// non-omitted field is a property under its JSON name; fields without
// omitempty/omitzero are required.
static Register structs([] {
  SchemaPtr s = infer<TaggedNoPtr>();
  CHECK(s != nullptr);
  CHECK(s->Type == "object");
  CHECK(s->AdditionalProperties && s->AdditionalProperties->Not && s->AdditionalProperties->Not->Type.empty());
  CHECK(s->Properties.size() == 3);
  CHECK(s->Properties.count("f") && s->Properties.count("G") && s->Properties.count("NoSkip"));
  CHECK(!s->Properties.count("Skip") && !s->Properties.count("No") && !s->Properties.count("unexported"));
  CHECK((s->Required == std::vector<std::string>{"f", "G"}));

  SchemaPtr ns = infer<NoSharing>();
  CHECK(same(ns, R"({"type":"object","additionalProperties":{"not":{}},
                     "properties":{"X":{"type":"integer"},"Y":{"type":"integer"}},"required":["X","Y"]})"));
  CHECK(ns->Properties["X"] != ns->Properties["Y"]);  // no sharing

  SchemaPtr h = infer<Hidden>();
  CHECK(same(h, R"({"type":"object","additionalProperties":{"not":{}}})"));
  CHECK(h->Properties.empty());

  // omitzero is optional too
  auto oz = StructOf("struct", {FieldOf<int>("A", "a,omitzero"), FieldOf<int>("B", "b,string,omitempty"),
                                 FieldOf<int>("C", "c")});
  SchemaPtr o;
  CHECK(!ForType(oz, &o));
  CHECK(o->Required == std::vector<std::string>{"c"});
  CHECK(o->Properties.size() == 3);
});

// Pointers are followed (any depth); if the pointee has a single Type it
// becomes Types: ["null", T], applied once, so **T = *T; *any stays
// unrestricted.
static Register pointers([] {
  CHECK(same(infer<std::optional<bool>>(), R"({"type":["null","boolean"]})"));
  CHECK(same(infer<int*>(), R"({"type":["null","integer"]})"));
  CHECK(same(infer<std::shared_ptr<std::optional<int>>>(), R"({"type":["null","integer"]})"));
  CHECK(same(infer<std::unique_ptr<std::string*>>(), R"({"type":["null","string"]})"));
  CHECK(same(infer<std::optional<Value>>(), R"({})"));
  SchemaPtr pb = infer<std::optional<bool>>();
  CHECK(pb->Type.empty() && (pb->Types == std::vector<std::string>{"null", "boolean"}));
  CHECK(same(infer<std::optional<std::vector<int>>>(), R"({"type":["null","array"],"items":{"type":"integer"}})"));
  // a struct field that is a pointer
  SchemaPtr s = infer<TaggedStruct>();
  CHECK(same(s->Properties["P"], R"({"type":["null","boolean"]})"));
  CHECK(s->Required == (std::vector<std::string>{"f", "G", "P"}));
});

// Functions, complex numbers and unsafe pointers are unsupported, and an error
// anywhere inside (element, value, field) makes the whole inference fail.
static Register unsupported([] {
  CHECK(contains(inferErr<std::function<int(int)>>(), "is unsupported by jsonschema"));
  CHECK(contains(inferErr<std::complex<double>>(), "is unsupported by jsonschema"));
  CHECK(contains(inferErr<std::complex<float>>(), "is unsupported by jsonschema"));
  CHECK(contains(inferErr<void*>(), "is unsupported by jsonschema"));
  CHECK(contains(inferErr<std::vector<std::function<void()>>>(), "computing element schema"));
  CHECK(contains(inferErr<std::array<std::complex<double>, 2>>(), "computing element schema"));
  CHECK(contains(inferErr<std::map<std::string, void*>>(), "computing map value schema"));
  CHECK(contains(inferErr<WithFunc>(), "is unsupported by jsonschema"));
  CHECK(contains(inferErr<std::optional<WithFunc>>(), "computing schema for field Cb"));
  SchemaPtr none;
  CHECK(ForType(TypeFor<std::function<void()>>(), &none) && none == nullptr);
});

// For[T] is ForType(reflect.TypeFor[T]()).
static Register forT([] {
  SchemaPtr a, b;
  CHECK(!For<TaggedStruct>(&a));
  CHECK(!ForType(TypeFor<TaggedStruct>(), &b));
  Value va, vb;
  CHECK(!a->MarshalJSON(&va) && !b->MarshalJSON(&vb) && Equal(va, vb));
  CHECK(a != b);  // a new schema every time
  SchemaPtr c;
  CHECK(!For<std::map<std::string, std::vector<int>>>(&c));
  CHECK(same(c, R"({"type":"object","additionalProperties":{"type":"array","items":{"type":"integer"}}})"));
  SchemaPtr d;
  Error e = For<std::function<void()>>(&d);
  CHECK(contains(e, "For[func]() failed") && contains(e, "is unsupported by jsonschema"));
});

// forType[T] returns For[T]() and panics on error.
template <typename T>
static SchemaPtr forType() {
  SchemaPtr s;
  if (Error e = For<T>(&s)) throw std::runtime_error(e.message);
  return s;
}

// TestForType: each table row compares the inferred schema with the wanted
// one, ignoring unexported fields.
static Register table([] {
  bool panicked = false;
  try { forType<std::function<void()>>(); } catch (const std::runtime_error&) { panicked = true; }
  CHECK(panicked);

  struct Row { const char* name; SchemaPtr got; const char* want; };
  std::vector<Row> rows = {
      {"string", forType<std::string>(), R"({"type":"string"})"},
      {"int", forType<int>(), R"({"type":"integer"})"},
      {"int16", forType<int16_t>(), R"({"type":"integer"})"},
      {"uint32", forType<int16_t>(), R"({"type":"integer"})"},  // as written in the source
      {"uint32 (intended)", forType<uint32_t>(), R"({"type":"integer"})"},
      {"float64", forType<double>(), R"({"type":"number"})"},
      {"bool", forType<bool>(), R"({"type":"boolean"})"},
      {"intmap", forType<std::map<std::string, int>>(), R"({"type":"object","additionalProperties":{"type":"integer"}})"},
      {"anymap", forType<std::map<std::string, Value>>(), R"({"type":"object","additionalProperties":{}})"},
      {"struct", forType<TaggedStruct>(),
       R"({"type":"object","additionalProperties":{"not":{}},
           "properties":{"f":{"type":"integer"},"G":{"type":"array","items":{"type":"number"}},
                         "P":{"type":["null","boolean"]},"NoSkip":{"type":"string"}},
           "required":["f","G","P"]})"},
      {"no sharing", forType<NoSharing>(),
       R"({"type":"object","additionalProperties":{"not":{}},
           "properties":{"X":{"type":"integer"},"Y":{"type":"integer"}},"required":["X","Y"]})"},
  };
  for (auto& r : rows) {
    bool ok = same(r.got, r.want);
    if (!ok) std::fprintf(stderr, "row %s\n", r.name);
    CHECK(ok);
  }
});

// These schemas should all resolve: every inferred schema passes basicChecks
// (never both Type and Types) and Resolve.
static Register resolvable([] {
  std::vector<SchemaPtr> all = {
      forType<std::string>(), forType<int>(), forType<int16_t>(), forType<uint32_t>(),
      forType<double>(), forType<bool>(), forType<Value>(), forType<std::optional<bool>>(),
      forType<std::optional<Value>>(), forType<std::vector<std::optional<int>>>(),
      forType<std::array<double, 2>>(), forType<std::map<std::string, int>>(),
      forType<std::map<std::string, Value>>(), forType<TaggedStruct>(), forType<NoSharing>(),
      forType<Hidden>(),
  };
  for (auto& s : all) {
    CHECK(!s->basicChecks());
    CHECK(!(!s->Type.empty() && !s->Types.empty()));
    std::unique_ptr<Resolved> rs;
    Error e = Resolve(s, ResolveOptions{}, &rs);
    if (e) std::fprintf(stderr, "resolve %s: %s\n", s->String().c_str(), e.message.c_str());
    CHECK(!e);
  }
  // and validate as the types promise
  SchemaPtr ns = forType<NoSharing>();
  std::unique_ptr<Resolved> rs;
  CHECK(!Resolve(ns, ResolveOptions{}, &rs));
  CHECK(!rs->Validate(MustParse(R"({"X":1,"Y":2})")));
  CHECK(rs->Validate(MustParse(R"({"X":1})")));
  CHECK(rs->Validate(MustParse(R"({"X":1,"Y":2,"Z":3})")));
  SchemaPtr pb = forType<std::optional<bool>>();
  std::unique_ptr<Resolved> rp;
  CHECK(!Resolve(pb, ResolveOptions{}, &rp));
  CHECK(!rp->Validate(MustParse("null")) && !rp->Validate(MustParse("true")));
  CHECK(rp->Validate(MustParse("1")));
});

int main() {
  for (auto& f : registry()) f();
  return finish("jsonschema_infer_test");
}
