// genai.Schema and genai.FunctionDeclaration (the subset the tools use).
#pragma once

#include <map>
#include <memory>
#include <string>
#include <vector>

namespace moonds {
namespace genai {

// genai.Type values are upper case ("OBJECT", "STRING", ...).
struct Schema {
  std::string Type;
  std::string Description;
  std::map<std::string, std::shared_ptr<Schema>> Properties;
  std::vector<std::string> Required;
};

struct FunctionDeclaration {
  std::string Name;
  std::string Description;
  std::shared_ptr<Schema> Parameters;
};

}  // namespace genai
}  // namespace moonds
