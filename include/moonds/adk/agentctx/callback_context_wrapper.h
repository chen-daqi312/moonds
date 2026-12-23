// Port of agent/callback_context_wrapper.go: an agent.Context for callback
// positions. Node methods that make no sense in a callback log
// "<M>() is not supported for callback context" and return nil/zero; every
// other method delegates to the embedded context.
#pragma once

#include <string>
#include <utility>

#include "moonds/adk/agentctx/delegating.h"

namespace moonds {
namespace adk {
namespace agentctx {

class CallbackContextWrapper : public DelegatingContext {
 public:
  static std::shared_ptr<CallbackContextWrapper> Wrap(AgentContextPtr ctx) {
    return std::make_shared<CallbackContextWrapper>(std::move(ctx));
  }
  using DelegatingContext::DelegatingContext;

  std::pair<AgentContextPtr, CancelFunc> WithAgentCancel() override {
    unsupported("WithAgentCancel");
    return {nullptr, nullptr};
  }
  std::pair<AgentContextPtr, CancelFunc> WithAgentTimeout(Duration) override {
    unsupported("WithAgentTimeout");
    return {nullptr, nullptr};
  }
  InvocationCtx* InvocationContext() const override {
    unsupported("InvocationContext");
    return nullptr;
  }
  agentctx::SubScheduler* SubScheduler() const override {
    unsupported("SubScheduler");
    return nullptr;
  }
  adk::Agent* Agent() const override {
    unsupported("Agent");
    return nullptr;
  }
  void EndInvocation() override { unsupported("EndInvocation"); }
  Result<std::vector<std::string>> SearchMemory(const std::string&) override {
    return Result<std::vector<std::string>>::Fail(GoError{Message("SearchMemory")});
  }
  const agentctx::ToolConfirmation* ToolConfirmation() const override {
    unsupported("ToolConfirmation");
    return nullptr;
  }
  std::vector<std::string> OutputForAncestors() const override {
    unsupported("OutputForAncestors");
    return {};
  }

  static std::string Message(const std::string& method) {
    return method + "() is not supported for callback context";
  }

 private:
  static void unsupported(const std::string& method) { Logf(Message(method)); }
};

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
