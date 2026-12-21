// Port of tool.go: the Tool interface and the per-call ToolContext.
#pragma once

#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/base.h"
#include "moonds/adk/event_action.h"
#include "moonds/genai/types.h"

namespace moonds {
namespace adk {

struct InvocationContext;
struct LLMRequest;

// type ToolContext struct: belongs to one invocation and one function call.
struct ToolContext {
  // The invocation context of the tool call.
  adk::InvocationContext* InvocationContext = nullptr;
  // The function call id of the current tool call: the id the LLM returned
  // in the function call event, or the one ADK assigned when it returned
  // none. Maps the function response back to the original call.
  std::string FunctionCallID;
  // The event actions of the current tool call, in the order recorded.
  std::vector<EventAction> EventActions;

  // A fresh context for one call: no event actions yet.
  static ToolContext ForCall(adk::InvocationContext* ic, std::string callID) {
    ToolContext tc;
    tc.InvocationContext = ic;
    tc.FunctionCallID = std::move(callID);
    return tc;
  }
  // Records an action of this call; the ids are unchanged.
  void Record(EventAction a) { EventActions.push_back(std::move(a)); }
};

// "If LLM didn't return an id, ADK will assign one": the i-th call without an
// id (counting from `start`) gets gen(i); ids the LLM supplied are never
// rewritten; names and order are unchanged.
inline std::vector<genai::FunctionCall> AssignFunctionCallIDs(std::vector<genai::FunctionCall> calls,
                                                              const std::function<std::string(std::size_t)>& gen,
                                                              std::size_t start = 0) {
  for (std::size_t i = 0; i < calls.size(); ++i)
    if (calls[i].id.empty()) calls[i].id = gen(start + i);
  return calls;
}

// The response a tool produces for a call carries the call's id.
inline genai::FunctionResponse RespondTo(const genai::FunctionCall& c, std::string result) {
  return genai::FunctionResponse{c.id, c.name, std::move(result)};
}

// Maps a function response back to the original call by id: the first call
// with that id, nullopt when none matches. Ids within one LLM response must
// be unique, or a later call with a duplicated id is shadowed.
inline std::optional<genai::FunctionCall> ResolveCall(const std::vector<genai::FunctionCall>& calls,
                                                      const genai::FunctionResponse& r) {
  for (const auto& c : calls)
    if (c.id == r.id) return c;
  return std::nullopt;
}

// Whether the ids of one LLM response are pairwise distinct.
inline bool UniqueCallIDs(const std::vector<genai::FunctionCall>& calls) {
  for (std::size_t i = 0; i < calls.size(); ++i)
    for (std::size_t j = i + 1; j < calls.size(); ++j)
      if (calls[i].id == calls[j].id) return false;
  return true;
}

// type Tool interface { Name; Description; ProcessRequest }.
class Tool {
 public:
  virtual ~Tool() = default;
  virtual std::string Name() const = 0;
  virtual std::string Description() const = 0;
  // ProcessRequest preprocesses the outgoing LLM request for this tool (e.g.
  // adds the tool's declaration) or fails with an error; on error the
  // request must be left unchanged.
  virtual Err ProcessRequest(Context& ctx, ToolContext* tc, LLMRequest* req) = 0;
};

}  // namespace adk
}  // namespace moonds
