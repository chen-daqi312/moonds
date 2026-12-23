// Port of agent/context.go (HEAD): the InvocationContext of one invocation.
//
// invocation ⊃ agent calls ⊃ steps ⊃ [call_llm, call_tool]: an invocation
// starts with a user message and ends with a final response (runner.Run); an
// agent call is one agent.Run; a step calls the LLM once and the tools it
// requested. The context is copied shallowly by its With* methods: copies
// share the invocation's end flag and confirmation queue, so ending the
// invocation through any copy ends it for all of them.
#pragma once

#include <any>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/agent.h"
#include "moonds/adk/agentctx/ctx.h"
#include "moonds/adk/agentctx/types.h"
#include "moonds/genai/types.h"

namespace moonds {
namespace adk {
namespace agentctx {

// Path of a dynamic node activation: "<parent_path>/<child_name>@<run_id>".
// Top-level (static) nodes have the empty path.
inline std::string DynamicPath(const std::string& parentPath, const std::string& child, const std::string& runID) {
  return parentPath + "/" + child + "@" + runID;
}

// Branch "agent1.agent2.agent3" from the ancestry, left to right; the empty
// ancestry (a top-level agent before it names itself) is "".
inline std::string JoinBranch(const std::vector<std::string>& ancestors) {
  std::string b;
  for (const auto& a : ancestors) b = b.empty() ? a : b + "." + a;
  return b;
}

// IsolationScope as an event filter: "" is unscoped (every event passes);
// otherwise only events whose scope equals it.
template <class E, class ScopeOf>
std::vector<E> FilterByIsolationScope(const std::vector<E>& events, const std::string& scope, ScopeOf scopeOf) {
  if (scope.empty()) return events;
  std::vector<E> kept;
  for (const auto& e : events)
    if (scopeOf(e) == scope) kept.push_back(e);
  return kept;
}

// Step accounting of one agent call: every LLM call opens a step; a
// function-response summarisation is an LLM call and so its own step; tool
// calls belong to the step whose LLM call requested them.
struct StepLedger {
  struct Step {
    int llmCalls = 0;
    int toolCalls = 0;
  };
  std::vector<Step> steps;
  void LLMCall() { steps.push_back(Step{1, 0}); }
  void ToolCall() {
    if (steps.empty()) GoPanic("tool call before any LLM call");
    ++steps.back().toolCalls;
  }
};

struct InvocationContextDelta;

class InvocationCtx {
 public:
  struct Config {
    CtxPtr Context;
    adk::Agent* Agent = nullptr;
    std::shared_ptr<agentctx::Artifacts> Artifacts;
    std::shared_ptr<agentctx::Memory> Memory;
    std::shared_ptr<SessionView> Session;
    std::string InvocationID;
    std::string Branch;
    std::string IsolationScope;
    std::shared_ptr<genai::Content> UserContent;
    std::shared_ptr<AgentRunConfig> RunConfig;
    StateMap ResumeInputs;
    std::string Path;
    std::string RunID;
    std::shared_ptr<agentctx::SubScheduler> SubScheduler;
    std::vector<std::string> OutputForAncestors;
  };

  static std::shared_ptr<InvocationCtx> New(Config c) {
    if (!c.Context) c.Context = Ctx::Background();
    return std::shared_ptr<InvocationCtx>(new InvocationCtx(std::move(c), std::make_shared<Shared>()));
  }
  virtual ~InvocationCtx() = default;

  const CtxPtr& Context() const noexcept { return c_.Context; }
  // Agent(): the current agent.
  adk::Agent* Agent() const noexcept { return c_.Agent; }
  // Artifacts(): the session's artifacts.
  agentctx::Artifacts* Artifacts() const noexcept { return c_.Artifacts.get(); }
  // Memory(): memory scoped to the current user_id.
  agentctx::Memory* Memory() const noexcept { return c_.Memory.get(); }
  // Session(): the current session.
  const std::shared_ptr<SessionView>& Session() const noexcept { return c_.Session; }
  const std::string& InvocationID() const noexcept { return c_.InvocationID; }
  // Branch(): "agent1.agent2.agent3", used to isolate parallel sub-agents.
  const std::string& Branch() const noexcept { return c_.Branch; }
  // IsolationScope(): the event filter; "" means unscoped.
  const std::string& IsolationScope() const noexcept { return c_.IsolationScope; }
  // UserContent(): the content that started this invocation.
  const std::shared_ptr<genai::Content>& UserContent() const noexcept { return c_.UserContent; }
  const std::shared_ptr<AgentRunConfig>& RunConfig() const noexcept { return c_.RunConfig; }

  // EndInvocation() stops the current invocation (every copy sees it).
  void EndInvocation() {
    std::lock_guard<std::mutex> lk(sh_->mu);
    sh_->ended = true;
  }
  bool Ended() const {
    std::lock_guard<std::mutex> lk(sh_->mu);
    return sh_->ended;
  }

  // RequestConfirmation(hint, payload) for the tool call callID: nil means
  // the request was enqueued — NOT that it was approved — and the tool's
  // execution pauses until a decision arrives. An error means the request
  // could not be initiated (no call to attach it to, or the invocation
  // already ended); nothing is enqueued then.
  Err RequestConfirmation(const std::string& callID, const std::string& hint, std::any payload) {
    if (callID.empty()) return GoError{"RequestConfirmation: no function call to confirm"};
    std::lock_guard<std::mutex> lk(sh_->mu);
    if (sh_->ended) return GoError{"RequestConfirmation: invocation has ended"};
    sh_->pending.push_back(ConfirmationRequest{callID, hint, std::move(payload)});
    return std::nullopt;
  }
  std::vector<ConfirmationRequest> PendingConfirmations() const {
    std::lock_guard<std::mutex> lk(sh_->mu);
    return sh_->pending;
  }
  // Whether the tool call callID is paused on a confirmation request.
  bool Paused(const std::string& callID) const {
    std::lock_guard<std::mutex> lk(sh_->mu);
    for (const auto& r : sh_->pending)
      if (r.FunctionCallID == callID) return true;
    return false;
  }

  // ResumedInput(interruptID): (payload, true) when this activation resumes
  // the interrupt; (nil, false) on a fresh turn.
  std::pair<std::any, bool> ResumedInput(const std::string& interruptID) const {
    auto it = c_.ResumeInputs.find(interruptID);
    if (it == c_.ResumeInputs.end()) return {std::any{}, false};
    return {it->second, true};
  }
  // Path(): "" top-level; "<parent>/<child>@<runID>" for dynamic nodes.
  const std::string& Path() const noexcept { return c_.Path; }
  // RunID(): "" top-level; auto or user supplied for dynamic nodes.
  const std::string& RunID() const noexcept { return c_.RunID; }
  // SubScheduler(): non-nil only for dynamic-node activations.
  agentctx::SubScheduler* SubScheduler() const noexcept { return c_.SubScheduler.get(); }
  // OutputForAncestors(): the delegating ancestors' paths; empty top-level.
  const std::vector<std::string>& OutputForAncestors() const noexcept { return c_.OutputForAncestors; }

  // WithAgentContext(ctx): a shallow copy on a new underlying context.
  std::shared_ptr<InvocationCtx> WithAgentContext(CtxPtr ctx) const {
    auto c = copy();
    c->c_.Context = std::move(ctx);
    return c;
  }
  // WithAgentTimeout(d): a shallow copy whose context times out after d,
  // and the func that cancels it early.
  std::pair<std::shared_ptr<InvocationCtx>, CancelFunc> WithAgentTimeout(Duration d) const {
    auto [ctx, cancel] = Ctx::WithTimeout(c_.Context, d);
    return {WithAgentContext(ctx), cancel};
  }
  // WithAgentCancel(): a shallow copy whose context the returned func cancels.
  std::pair<std::shared_ptr<InvocationCtx>, CancelFunc> WithAgentCancel() const {
    auto [ctx, cancel] = Ctx::WithCancel(c_.Context);
    return {WithAgentContext(ctx), cancel};
  }

  // WithDelta(d): a shallow copy with the delta applied (common_context_delta.h).
  virtual std::shared_ptr<InvocationCtx> WithDelta(const InvocationContextDelta* d) const;

  // Node-level patches, applied by CommonContextDelta.
  std::shared_ptr<InvocationCtx> WithNode(const StateMap* resume, const std::string* path, const std::string* runID,
                                          const std::shared_ptr<agentctx::SubScheduler>* sub,
                                          const std::vector<std::string>* out) const {
    auto c = copy();
    if (resume) c->c_.ResumeInputs = *resume;
    if (path) c->c_.Path = *path;
    if (runID) c->c_.RunID = *runID;
    if (sub) c->c_.SubScheduler = *sub;
    if (out) c->c_.OutputForAncestors = *out;
    return c;
  }
  // Whether two contexts are copies of the same invocation.
  bool SameInvocation(const InvocationCtx& o) const noexcept { return sh_ == o.sh_; }

 protected:
  struct Shared {
    std::mutex mu;
    bool ended = false;
    std::vector<ConfirmationRequest> pending;
  };
  InvocationCtx(Config c, std::shared_ptr<Shared> sh) : c_(std::move(c)), sh_(std::move(sh)) {}
  InvocationCtx(const InvocationCtx&) = default;
  virtual std::shared_ptr<InvocationCtx> copy() const { return std::shared_ptr<InvocationCtx>(new InvocationCtx(*this)); }

  Config c_;
  std::shared_ptr<Shared> sh_;
};

// type InvocationContextDelta struct: each set field replaces the
// corresponding field of the copy; an unset field keeps it.
struct InvocationContextDelta {
  std::optional<CtxPtr> Context;
  std::optional<std::shared_ptr<genai::Content>> UserContent;
  std::optional<adk::Agent*> Agent;
  std::optional<std::string> Branch;
  std::optional<std::string> IsolationScope;
};

inline std::shared_ptr<InvocationCtx> InvocationCtx::WithDelta(const InvocationContextDelta* d) const {
  auto c = copy();
  if (!d) return c;
  if (d->Context) c->c_.Context = *d->Context;
  if (d->UserContent) c->c_.UserContent = *d->UserContent;
  if (d->Agent) c->c_.Agent = *d->Agent;
  if (d->Branch) c->c_.Branch = *d->Branch;
  if (d->IsolationScope) c->c_.IsolationScope = *d->IsolationScope;
  return c;
}

}  // namespace agentctx
}  // namespace adk
}  // namespace moonds
