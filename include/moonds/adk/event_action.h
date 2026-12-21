// Port of event.go: EventAction, in its own header so tool.go's ToolContext
// can hold event actions without an include cycle (tool.h <- llm.h <- event.h).
#pragma once

#include <any>
#include <map>
#include <string>

namespace moonds {
namespace adk {

// type EventAction struct. Go zero values as defaults.
struct EventAction {
  // Only valid for function response events. If true, the model is not
  // called to summarize the function response.
  bool SkipSummarization = false;
  // If set, the event transfers to the specified agent.
  std::string TransferToAgent;
  // The agent is escalating to a higher level agent.
  bool Escalate = false;
  // Overrides the session state key by key.
  std::map<std::string, std::any> StateDelta;
};

}  // namespace adk
}  // namespace moonds
