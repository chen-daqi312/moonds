// session.Event as the A2A layer reads and writes it: author, isolation
// scope, content parts, response flags, error code and custom metadata.
#pragma once

#include <map>
#include <memory>
#include <string>
#include <vector>

#include "moonds/a2a/a2a.h"
#include "moonds/adk/event_action.h"
#include "moonds/genai/part.h"

namespace moonds {
namespace adk {

struct SessionEvent {
  std::string ID;
  std::string InvocationID;
  std::string Author;
  std::string Branch;
  std::string IsolationScope;
  std::shared_ptr<genai::PartsContent> Content;
  bool Partial = false;
  bool TurnComplete = false;
  std::string ErrorCode;
  std::string ErrorMessage;
  std::vector<std::string> LongRunningToolIDs;
  std::vector<EventAction> Actions;
  // Citation, grounding and usage metadata (null when absent).
  jsonschema::Value CitationMetadata;
  jsonschema::Value GroundingMetadata;
  jsonschema::Value UsageMetadata;
  a2a::Metadata CustomMetadata;
};

using SessionEventPtr = std::shared_ptr<SessionEvent>;

}  // namespace adk
}  // namespace moonds
