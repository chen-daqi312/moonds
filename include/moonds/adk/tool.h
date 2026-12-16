// Port of tool.go (light file): the Tool interface LLMRequest.AppendTools takes.
#pragma once

#include <string>

namespace moonds {
namespace adk {

class Tool {
 public:
  virtual ~Tool() = default;
  virtual std::string Name() const = 0;
  virtual std::string Description() const = 0;
};

}  // namespace adk
}  // namespace moonds
