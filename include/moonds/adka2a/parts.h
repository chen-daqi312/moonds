// adka2a part conversion: genai.Part <-> a2a.Part. Function calls and
// responses travel as DataParts tagged with metadata "adk_type"; thoughts as
// TextParts tagged "adk_thought".
#pragma once

#include <functional>
#include <memory>
#include <string>

#include "moonds/a2a/a2a.h"
#include "moonds/genai/part.h"

namespace moonds {
namespace adka2a {

inline const char* const kMetaType = "adk_type";
inline const char* const kMetaThought = "adk_thought";
inline const char* const kTypeFunctionCall = "function_call";
inline const char* const kTypeFunctionResponse = "function_response";

// Custom converters: a nil result drops the part intentionally.
using GenAIPartConverter = std::function<std::shared_ptr<a2a::Part>(const genai::Part&)>;
using A2APartConverter = std::function<std::shared_ptr<genai::Part>(const a2a::Part&)>;

inline a2a::Part ToA2APart(const genai::Part& p) {
  if (p.FunctionCall) {
    auto d = jsonschema::Value::object();
    d.set("id", jsonschema::Value(p.FunctionCall->ID));
    d.set("name", jsonschema::Value(p.FunctionCall->Name));
    d.set("args", p.FunctionCall->Args);
    auto out = a2a::Part::DataPart(d);
    out.Meta[kMetaType] = jsonschema::Value(std::string(kTypeFunctionCall));
    return out;
  }
  if (p.FunctionResponse) {
    auto d = jsonschema::Value::object();
    d.set("id", jsonschema::Value(p.FunctionResponse->ID));
    d.set("name", jsonschema::Value(p.FunctionResponse->Name));
    d.set("response", p.FunctionResponse->Response);
    auto out = a2a::Part::DataPart(d);
    out.Meta[kMetaType] = jsonschema::Value(std::string(kTypeFunctionResponse));
    return out;
  }
  auto out = a2a::Part::TextPart(p.Text);
  if (p.Thought) out.Meta[kMetaThought] = jsonschema::Value(true);
  return out;
}

inline std::shared_ptr<genai::Part> ToGenAIPart(const a2a::Part& p) {
  auto out = std::make_shared<genai::Part>();
  auto typeIt = p.Meta.find(kMetaType);
  std::string type = typeIt != p.Meta.end() && typeIt->second.is_string() ? typeIt->second.as_string() : "";
  auto str = [&](const char* k) {
    const auto* v = p.Data.find(k);
    return v && v->is_string() ? v->as_string() : std::string();
  };
  if (p.kind == a2a::Part::Kind::Data && type == kTypeFunctionCall) {
    out->FunctionCall = std::make_shared<genai::FunctionCallPart>();
    out->FunctionCall->ID = str("id");
    out->FunctionCall->Name = str("name");
    if (const auto* a = p.Data.find("args")) out->FunctionCall->Args = *a;
  } else if (p.kind == a2a::Part::Kind::Data && type == kTypeFunctionResponse) {
    out->FunctionResponse = std::make_shared<genai::FunctionResponsePart>();
    out->FunctionResponse->ID = str("id");
    out->FunctionResponse->Name = str("name");
    if (const auto* r = p.Data.find("response")) out->FunctionResponse->Response = *r;
  } else if (p.kind == a2a::Part::Kind::Data) {
    out->Text = p.Data.dump();
  } else if (p.kind == a2a::Part::Kind::File) {
    out->Text = p.FileURI;
  } else {
    out->Text = p.Text;
    auto th = p.Meta.find(kMetaThought);
    out->Thought = th != p.Meta.end() && th->second.is_bool() && th->second.as_bool();
  }
  return out;
}

}  // namespace adka2a
}  // namespace moonds
