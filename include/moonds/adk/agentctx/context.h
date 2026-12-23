// Port of agent.Context (agent/context.go at HEAD) and
// agent/common_context_delta.go: the context handed to agents, callbacks and
// tools, the CommonContextDelta/InvocationContextDelta patches WithDelta
// applies, and NodeContext, the context a node runs with.
#pragma once

#include <any>
#include <chrono>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/adkcontext.h"
#include "moonds/adk/agentctx/invocation.h"

namespace moonds {
namespace adk {
namespace agentctx {

// type CommonContextDelta struct: optional patches; each set field replaces
// the corresponding field of the derived context.
struct CommonContextDelta {
  std::optional<StateMap> ResumeInputs;
  std::optional<agentctx::InvocationContextDelta> InvocationContextDelta;
  std::optional<std::string> Path;
  std::optional<std::string> RunID;
  std::optional<std::shared_ptr<agentctx::SubScheduler>> SubScheduler;
  std::optional<std::vector<std::string>> OutputForAncestors;
};

class AgentContext;
using AgentContextPtr = std::shared_ptr<AgentContext>;

// type Context interface (agent package). 14 common methods, the 2 delta
// methods, 9 agent-node methods and 6 tool-call methods.
class AgentContext {
 public:
  virtual ~AgentContext() = default;
  // common
  virtual std::string AgentName() const = 0;
  virtual std::string AppName() const = 0;
  virtual agentctx::Artifacts* Artifacts() const = 0;
  virtual std::string Branch() const = 0;
  virtual std::string InvocationID() const = 0;
  virtual agentctx::ReadonlyState* ReadonlyState() const = 0;
  virtual std::string SessionID() const = 0;
  virtual agentctx::State* State() const = 0;
  virtual std::shared_ptr<genai::Content> UserContent() const = 0;
  virtual std::string UserID() const = 0;
  virtual std::any Value(const std::any& key) const = 0;
  virtual std::optional<Clock::time_point> Deadline() const = 0;
  virtual bool Done() const = 0;
  virtual adk::Err Err() const = 0;
  // deltas
  virtual AgentContextPtr WithDelta(const CommonContextDelta* d) = 0;
  virtual AgentContextPtr WithICDelta(const agentctx::InvocationContextDelta* d) = 0;
  // agent node
  virtual std::pair<AgentContextPtr, CancelFunc> WithAgentCancel() = 0;
  virtual std::pair<AgentContextPtr, CancelFunc> WithAgentTimeout(Duration timeout) = 0;
  virtual InvocationCtx* InvocationContext() const = 0;
  virtual agentctx::SubScheduler* SubScheduler() const = 0;
  virtual adk::Agent* Agent() const = 0;
  virtual void EndInvocation() = 0;
  virtual Result<std::vector<std::string>> SearchMemory(const std::string& query) = 0;
  virtual const agentctx::ToolConfirmation* ToolConfirmation() const = 0;
  virtual std::vector<std::string> OutputForAncestors() const = 0;
  // tool call
  virtual EventActions* Actions() const = 0;
  virtual std::string FunctionCallID() const = 0;
  virtual adk::Err RequestConfirmation(const std::string& hint, std::any payload) = 0;
  virtual AgentContextPtr WithBranch(const std::string& branch) = 0;
  virtual AgentContextPtr WithContext(CtxPtr ctx) = 0;
  virtual AgentContextPtr WithAgentContext(CtxPtr ctx) = 0;
};

// withICDelta(ic, d): nil ic → nil; nil d → ic unchanged (an empty delta is
// free); otherwise ic.WithDelta(d). An override (a decorator) that returns
// nil would make most accessors (Agent, Branch, Session, UserID) panic, so
// the previous invocation is kept — losing the delta — and an error logged.
inline std::shared_ptr<InvocationCtx> withICDelta(const std::shared_ptr<InvocationCtx>& ic,
                                                  const InvocationContextDelta* d) {
  if (!ic) return nullptr;
  if (!d) return ic;
  auto next = ic->WithDelta(d);
  if (!next) {
    Logf("ERROR: InvocationContext.WithDelta returned nil; keeping the previous invocation context");
    return ic;
  }
  return next;
}

// The context a node runs with. Every accessor reads its invocation; a nil
// invocation panics there, as the Go field dereference does.
class NodeContext : public AgentContext, public std::enable_shared_from_this<NodeContext>, adkcontext::Marker {
 public:
  static std::shared_ptr<NodeContext> New(std::shared_ptr<InvocationCtx> ic, std::shared_ptr<EventActions> actions = nullptr,
                                          std::string functionCallID = "",
                                          std::shared_ptr<agentctx::ToolConfirmation> confirmation = nullptr) {
    auto n = std::shared_ptr<NodeContext>(new NodeContext());
    n->ic_ = std::move(ic);
    n->actions_ = std::move(actions);
    n->callID_ = std::move(functionCallID);
    n->confirmation_ = std::move(confirmation);
    return n;
  }
  const std::shared_ptr<InvocationCtx>& Invocation() const noexcept { return ic_; }

  std::string AgentName() const override { return inv().Agent() ? inv().Agent()->Name() : ""; }
  std::string AppName() const override { return sess() ? sess()->AppName : ""; }
  agentctx::Artifacts* Artifacts() const override { return inv().Artifacts(); }
  std::string Branch() const override { return inv().Branch(); }
  std::string InvocationID() const override { return inv().InvocationID(); }
  agentctx::ReadonlyState* ReadonlyState() const override { return sess() ? sess()->State.get() : nullptr; }
  std::string SessionID() const override { return sess() ? sess()->ID : ""; }
  agentctx::State* State() const override { return sess() ? sess()->State.get() : nullptr; }
  std::shared_ptr<genai::Content> UserContent() const override { return inv().UserContent(); }
  std::string UserID() const override { return sess() ? sess()->UserID : ""; }
  // The terminal answerer of adkcontext.IdentityKey: the identity of this
  // node's invocation. Every other key goes to the underlying context.
  std::any Value(const std::any& key) const override {
    if (const auto* k = std::any_cast<adkcontext::CtxKey>(&key); k && *k == adkcontext::IdentityKey)
      return adkcontext::Identity{InvocationID(), AgentName(), AppName(), UserID(), SessionID(), Branch()};
    return inv().Context()->Value(key);
  }
  std::optional<Clock::time_point> Deadline() const override { return inv().Context()->Deadline(); }
  bool Done() const override { return inv().Context()->Done(); }
  adk::Err Err() const override { return inv().Context()->Err(); }

  // WithDelta(nil) returns this context unchanged. Otherwise a copy: the
  // invocation delta goes through withICDelta, then each set node field
  // replaces the copy's. Without an invocation delta or node fields the copy
  // shares this context's invocation object, so EndInvocation on any sibling
  // ends the parent and all siblings (#1135).
  AgentContextPtr WithDelta(const CommonContextDelta* d) override {
    if (!d) return shared_from_this();
    auto c = clone();
    if (d->InvocationContextDelta) c->ic_ = withICDelta(c->ic_, &*d->InvocationContextDelta);
    if (c->ic_ && (d->ResumeInputs || d->Path || d->RunID || d->SubScheduler || d->OutputForAncestors))
      c->ic_ = c->ic_->WithNode(d->ResumeInputs ? &*d->ResumeInputs : nullptr, d->Path ? &*d->Path : nullptr,
                                d->RunID ? &*d->RunID : nullptr, d->SubScheduler ? &*d->SubScheduler : nullptr,
                                d->OutputForAncestors ? &*d->OutputForAncestors : nullptr);
    return c;
  }
  AgentContextPtr WithICDelta(const InvocationContextDelta* d) override {
    auto c = clone();
    c->ic_ = withICDelta(c->ic_, d);
    return c;
  }
  std::pair<AgentContextPtr, CancelFunc> WithAgentCancel() override {
    auto [ic, cancel] = inv().WithAgentCancel();
    auto c = clone();
    c->ic_ = ic;
    return {c, cancel};
  }
  std::pair<AgentContextPtr, CancelFunc> WithAgentTimeout(Duration timeout) override {
    auto [ic, cancel] = inv().WithAgentTimeout(timeout);
    auto c = clone();
    c->ic_ = ic;
    return {c, cancel};
  }
  InvocationCtx* InvocationContext() const override { return ic_.get(); }
  agentctx::SubScheduler* SubScheduler() const override { return inv().SubScheduler(); }
  adk::Agent* Agent() const override { return inv().Agent(); }
  void EndInvocation() override { inv().EndInvocation(); }
  Result<std::vector<std::string>> SearchMemory(const std::string& query) override {
    if (!inv().Memory()) return Result<std::vector<std::string>>::Fail(GoError{"memory service is not set"});
    Context gctx{Done()};
    return inv().Memory()->Search(gctx, query);
  }
  const agentctx::ToolConfirmation* ToolConfirmation() const override { return confirmation_.get(); }
  std::vector<std::string> OutputForAncestors() const override { return inv().OutputForAncestors(); }
  EventActions* Actions() const override { return actions_.get(); }
  std::string FunctionCallID() const override { return callID_; }
  adk::Err RequestConfirmation(const std::string& hint, std::any payload) override {
    return inv().RequestConfirmation(callID_, hint, std::move(payload));
  }
  AgentContextPtr WithBranch(const std::string& branch) override {
    InvocationContextDelta d;
    d.Branch = branch;
    return WithICDelta(&d);
  }
  AgentContextPtr WithContext(CtxPtr ctx) override {
    auto c = clone();
    c->ic_ = inv().WithAgentContext(std::move(ctx));
    return c;
  }
  AgentContextPtr WithAgentContext(CtxPtr ctx) override { return WithContext(std::move(ctx)); }

 private:
  NodeContext() = default;
  std::shared_ptr<NodeContext> clone() const {
    auto c = std::shared_ptr<NodeContext>(new NodeContext());
    c->ic_ = ic_;
    c->actions_ = actions_;
    c->callID_ = callID_;
    c->confirmation_ = confirmation_;
    return c;
  }
  InvocationCtx& inv() const {
    if (!ic_) GoPanic("agent context: nil invocation context");
    return *ic_;
  }
  const std::shared_ptr<SessionView>& sess() const { return inv().Session(); }

  std::shared_ptr<InvocationCtx> ic_;
  std::shared_ptr<EventActions> actions_;
  std::string callID_;
  std::shared_ptr<agentctx::ToolConfirmation> confirmation_;
};

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
