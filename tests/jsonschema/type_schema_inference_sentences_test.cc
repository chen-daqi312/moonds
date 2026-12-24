// Unit uc7d1330714, module TypeSchemaInference (internal/jsonschema/infer.go):
// one group per sentence of its "Source semantics".
#include <array>
#include <complex>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "../sentences.h"
#include "moonds/jsonschema/infer.h"

using namespace moonds::jsonschema;

namespace {
[[maybe_unused]] SchemaPtr infer(const TypePtr& t) {
  SchemaPtr s;
  Error e = ForType(t, &s);
  SCHECK(!e && s);
  return s ? s : std::make_shared<Schema>();
}
[[maybe_unused]] bool fails(const TypePtr& t) {
  SchemaPtr s;
  return static_cast<bool>(ForType(t, &s));
}

sentences::Register s1("bool->boolean; integers and uintptr->integer; floats->number; string->string; interface unrestricted.", [] {
  SCHECK(infer(TypeFor<bool>())->Type == "boolean");
  for (const TypePtr& t : {TypeFor<int8_t>(), TypeFor<int16_t>(), TypeFor<int32_t>(), TypeFor<int64_t>(),
                           TypeFor<uint8_t>(), TypeFor<uint16_t>(), TypeFor<uint32_t>(), TypeFor<uint64_t>(),
                           makeType(Kind::Int, "int"), makeType(Kind::Uint, "uint"), makeType(Kind::Uintptr, "uintptr")})
    SCHECK(infer(t)->Type == "integer");
  SCHECK(infer(TypeFor<float>())->Type == "number" && infer(TypeFor<double>())->Type == "number");
  SCHECK(infer(TypeFor<std::string>())->Type == "string");
  SchemaPtr any = infer(TypeFor<Value>());
  SCHECK(any->Type.empty() && any->Types.empty() && !any->Not);
  SchemaPtr viaFor;
  SCHECK(!For<int>(&viaFor) && viaFor->Type == "integer");
});
sentences::Register s2("Maps with string keys -> object with additionalProperties; slices/arrays -> array; array[n] min=max=n.", [] {
  SchemaPtr m = infer(TypeFor<std::map<std::string, int>>());
  SCHECK(m->Type == "object" && m->AdditionalProperties && m->AdditionalProperties->Type == "integer");
  SCHECK(fails(TypeFor<std::map<int, int>>()));
  SchemaPtr sl = infer(TypeFor<std::vector<std::string>>());
  SCHECK(sl->Type == "array" && sl->Items && sl->Items->Type == "string" && !sl->MinItems && !sl->MaxItems);
  SchemaPtr ar = infer(TypeFor<std::array<bool, 3>>());
  SCHECK(ar->Type == "array" && ar->Items && ar->Items->Type == "boolean");
  SCHECK(ar->MinItems && *ar->MinItems == 3 && ar->MaxItems && *ar->MaxItems == 3);
});
sentences::Register s3("A struct -> object without additional properties; non-omitted fields by JSON name; required in order.", [] {
  TypePtr st = StructOf("S", {FieldOf<int>("A"), FieldOf<std::string>("B", "b,omitempty"), FieldOf<bool>("C", "-"),
                              FieldOf<double>("D", "dd"), FieldOf<int>("E", ",omitzero"), FieldOf<int>("f")});
  SchemaPtr s = infer(st);
  SCHECK(s->Type == "object");
  SCHECK(s->AdditionalProperties && s->AdditionalProperties->Not);  // falseSchema()
  SCHECK(s->Properties.size() == 4);
  SCHECK(s->Properties.count("A") && s->Properties.count("b") && s->Properties.count("dd") && s->Properties.count("E"));
  SCHECK(!s->Properties.count("C") && !s->Properties.count("f") && !s->Properties.count("B"));
  SCHECK(s->Required == (std::vector<std::string>{"A", "dd"}));
});
sentences::Register s4("Pointers are followed; a followed pointer to a single type allows [\"null\", type].", [] {
  SchemaPtr p = infer(TypeFor<int*>());
  SCHECK(p->Type.empty() && p->Types == (std::vector<std::string>{"null", "integer"}));
  SchemaPtr pp = infer(TypeFor<std::string**>());
  SCHECK(pp->Type.empty() && pp->Types == (std::vector<std::string>{"null", "string"}));
  SchemaPtr pa = infer(TypeFor<std::shared_ptr<Value>>());  // no single type: unrestricted
  SCHECK(pa->Type.empty() && pa->Types.empty());
  SCHECK(infer(TypeFor<int>())->Types.empty());
});
sentences::Register s5("Functions, complex numbers, channels and unsafe pointers are unsupported; nested errors propagate.", [] {
  SCHECK(fails(TypeFor<std::function<void()>>()));
  SCHECK(fails(TypeFor<std::complex<float>>()) && fails(TypeFor<std::complex<double>>()));
  SCHECK(fails(makeType(Kind::Chan, "chan int", TypeFor<int>())));
  SCHECK(fails(TypeFor<void*>()));
  SCHECK(fails(TypeFor<std::vector<std::complex<double>>>()));
  SCHECK(fails(TypeFor<std::map<std::string, std::function<void()>>>()));
  SCHECK(fails(StructOf("S", {FieldOf<std::complex<double>>("Z")})));
  SchemaPtr out;
  Error e = For<std::complex<double>>(&out);
  SCHECK(e && e.message.find("For[complex128]() failed") == 0);
});
}  // namespace

int main() {
  return sentences::run("type_schema_inference_sentences_test", 0
                        + 1
                        + 1
                        + 1
                        + 1
                        + 1
  );
}
