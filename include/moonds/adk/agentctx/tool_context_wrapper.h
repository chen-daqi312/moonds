// Port of agent/tool_context_wrapper.go: an agent.Context for tool positions.
// Node methods a tool must not use log "<M>() is not supported for tool
// context" and return nil; tool-call and common methods delegate. Unlike the
// callback wrapper, WithAgentCancel, SearchMemory and ToolConfirmation are
// supported here.
#pragma once

#include <string>
#include <utility>

#include "moonds/adk/agentctx/delegating.h"

namespace moonds {
namespace adk {
namespace agentctx {

class ToolContextWrapper : public DelegatingContext {
 public:
  static std::shared_ptr<ToolContextWrapper> Wrap(AgentContextPtr ctx) {
    return std::make_shared<ToolContextWrapper>(std::move(ctx));
  }
  using DelegatingContext::DelegatingContext;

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
  AgentContextPtr WithBranch(const std::string&) override {
    unsupported("WithBranch");
    return nullptr;
  }
  AgentContextPtr WithContext(CtxPtr) override {
    unsupported("WithContext");
    return nullptr;
  }
  AgentContextPtr WithAgentContext(CtxPtr) override {
    unsupported("WithAgentContext");
    return nullptr;
  }

  static std::string Message(const std::string& method) { return method + "() is not supported for tool context"; }

 private:
  static void unsupported(const std::string& method) { Logf(Message(method)); }
};

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
