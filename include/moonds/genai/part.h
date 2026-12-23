// genai.Part and genai.Content with the part kinds the A2A layer converts:
// text (possibly a thought), function call and function response.
#pragma once

#include <memory>
#include <string>
#include <vector>

#include "moonds/jsonschema/json.h"

namespace moonds {
namespace genai {

struct FunctionCallPart {
  std::string ID;
  std::string Name;
  jsonschema::Value Args = jsonschema::Value::object();
};

struct FunctionResponsePart {
  std::string ID;
  std::string Name;
  jsonschema::Value Response = jsonschema::Value::object();
};

struct Part {
  std::string Text;
  bool Thought = false;
  std::shared_ptr<FunctionCallPart> FunctionCall;
  std::shared_ptr<FunctionResponsePart> FunctionResponse;

  static std::shared_ptr<Part> NewText(std::string t) {
    auto p = std::make_shared<Part>();
    p->Text = std::move(t);
    return p;
  }
};

// A content whose parts may be nil, as []*genai.Part may hold nil.
struct PartsContent {
  std::string Role;
  std::vector<std::shared_ptr<Part>> Parts;
};

}  // namespace genai
}  // namespace moonds
