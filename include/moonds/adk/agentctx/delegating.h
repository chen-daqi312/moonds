// A Context that embeds another agent.Context: every method forwards to the
// embedded context (Go method promotion). The callback and tool wrappers
// derive from it and override only the methods they refuse.
#pragma once

#include <memory>
#include <string>
#include <utility>

#include "moonds/adk/agentctx/context.h"

namespace moonds {
namespace adk {
namespace agentctx {

class DelegatingContext : public AgentContext {
 public:
  explicit DelegatingContext(AgentContextPtr inner) : inner_(std::move(inner)) {}
  const AgentContextPtr& Embedded() const noexcept { return inner_; }

  std::string AgentName() const override { return in().AgentName(); }
  std::string AppName() const override { return in().AppName(); }
  agentctx::Artifacts* Artifacts() const override { return in().Artifacts(); }
  std::string Branch() const override { return in().Branch(); }
  std::string InvocationID() const override { return in().InvocationID(); }
  agentctx::ReadonlyState* ReadonlyState() const override { return in().ReadonlyState(); }
  std::string SessionID() const override { return in().SessionID(); }
  agentctx::State* State() const override { return in().State(); }
  std::shared_ptr<genai::Content> UserContent() const override { return in().UserContent(); }
  std::string UserID() const override { return in().UserID(); }
  // Value fails closed: a nil embedded context answers nil instead of
  // dereferencing (it is reached from http.RoundTripper code).
  std::any Value(const std::any& key) const override { return inner_ ? inner_->Value(key) : std::any{}; }
  std::optional<Clock::time_point> Deadline() const override { return in().Deadline(); }
  bool Done() const override { return in().Done(); }
  adk::Err Err() const override { return in().Err(); }
  AgentContextPtr WithDelta(const CommonContextDelta* d) override { return in().WithDelta(d); }
  AgentContextPtr WithICDelta(const InvocationContextDelta* d) override { return in().WithICDelta(d); }
  std::pair<AgentContextPtr, CancelFunc> WithAgentCancel() override { return in().WithAgentCancel(); }
  std::pair<AgentContextPtr, CancelFunc> WithAgentTimeout(Duration t) override { return in().WithAgentTimeout(t); }
  InvocationCtx* InvocationContext() const override { return in().InvocationContext(); }
  agentctx::SubScheduler* SubScheduler() const override { return in().SubScheduler(); }
  adk::Agent* Agent() const override { return in().Agent(); }
  void EndInvocation() override { in().EndInvocation(); }
  Result<std::vector<std::string>> SearchMemory(const std::string& q) override { return in().SearchMemory(q); }
  const agentctx::ToolConfirmation* ToolConfirmation() const override { return in().ToolConfirmation(); }
  std::vector<std::string> OutputForAncestors() const override { return in().OutputForAncestors(); }
  EventActions* Actions() const override { return in().Actions(); }
  std::string FunctionCallID() const override { return in().FunctionCallID(); }
  adk::Err RequestConfirmation(const std::string& hint, std::any payload) override {
    return in().RequestConfirmation(hint, std::move(payload));
  }
  AgentContextPtr WithBranch(const std::string& b) override { return in().WithBranch(b); }
  AgentContextPtr WithContext(CtxPtr c) override { return in().WithContext(std::move(c)); }
  AgentContextPtr WithAgentContext(CtxPtr c) override { return in().WithAgentContext(std::move(c)); }

 protected:
  AgentContext& in() const {
    if (!inner_) GoPanic("context wrapper: nil embedded context");
    return *inner_;
  }
  AgentContextPtr inner_;
};

// Value on a possibly-nil wrapper: nil wrapper → nil, without dereferencing.
inline std::any ValueOf(const AgentContext* c, const std::any& key) { return c ? c->Value(key) : std::any{}; }

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
