// internal/runner/runner.go design notes, made executable: the three ways out
// of the validation import cycle, tracer setup before session creation, and
// the newInvocationContext(ctx, session, msg, cfg) wiring.
#pragma once
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/llm_agent.h"
#include "moonds/adk/runner/runner.h"

namespace moonds {
namespace adk {
namespace runner {

// Option 1 ("move Runner to a separate package"): the layering in runner.h
// (runner -> adk, agent; agent -> adk) is checked acyclic at compile time.
constexpr bool Option1CutsCycle() noexcept { return LayeringAcyclic() && !Reaches(Pkg::kAgent, Pkg::kRunner); }

// Option 2 ("require Agent.Validate"): the check lives with the agent.
class Validator {
 public:
  virtual ~Validator() = default;
  virtual Err Validate(const AgentRunConfig& cfg) const = 0;
};
// The check an LLM-capable agent runs: CFC needs an LLM agent.
inline Err ValidateRunConfig(const Agent* a, const AgentRunConfig& cfg) {
  if (cfg.SupportCFC && !dynamic_cast<const LLMAgent*>(a)) return MakeErr("support_cfc requires Agent to be LLMAgent");
  return std::nullopt;
}
inline Err Option2Validate(const Agent* a, const AgentRunConfig& cfg) {
  if (auto* v = dynamic_cast<const Validator*>(a)) return v->Validate(cfg);
  return ValidateRunConfig(a, cfg);
}

// Option 3 ("wait until Agent.Run is called"): a bad cfg is caught lazily,
// when the agent runs, not when the runner is built.
class LazyCheckedAgent final : public Agent {
 public:
  explicit LazyCheckedAgent(Agent* inner) : inner_(inner) {}
  std::string Name() const override { return inner_->Name(); }
  std::string Description() const override { return inner_->Description(); }
  Result<EventStream> Run(Context& ctx, InvocationContext* ic) override {
    ++checks_;
    if (ic && ic->RunConfig)
      if (Err e = ValidateRunConfig(inner_, *ic->RunConfig)) return Result<EventStream>::Fail(*e);
    return inner_->Run(ctx, ic);
  }
  int Checks() const noexcept { return checks_; }

 private:
  Agent* inner_;
  int checks_ = 0;
};

// "TODO: setup tracer": a tracer attached to the run context before the
// session is created. It records what happened on that context, in order.
struct Tracer {
  std::vector<std::string> Spans;
};
struct TracedContext {
  Context Ctx;
  std::shared_ptr<runner::Tracer> Tracer;  // nil until attached
};
inline TracedContext AttachTracer(const Context& ctx, std::shared_ptr<runner::Tracer> t) {
  if (t) t->Spans.push_back("attach");
  return TracedContext{ctx, std::move(t)};
}

// newInvocationContext(ctx, session, msg, cfg): binds exactly these four.
struct PlannedCtx {
  Context Ctx;
  std::shared_ptr<adk::Session> Session;
  std::shared_ptr<genai::Content> Msg;
  std::shared_ptr<AgentRunConfig> Cfg;
};
inline PlannedCtx MkCtx(const Context& ctx, std::shared_ptr<adk::Session> s, std::shared_ptr<genai::Content> msg,
                        std::shared_ptr<AgentRunConfig> cfg) {
  return PlannedCtx{ctx, std::move(s), std::move(msg), std::move(cfg)};
}

// The planned Run with the tracer in place: attach, then create the session
// (its error returned as is), then wire the invocation context.
inline Result<PlannedCtx> RunTraced(const Runner& r, const Context& ctx, std::shared_ptr<Tracer> tracer,
                                    const std::string& userID, std::shared_ptr<genai::Content> msg,
                                    std::shared_ptr<AgentRunConfig> cfg) {
  TracedContext tc = AttachTracer(ctx, tracer);
  if (tc.Tracer) tc.Tracer->Spans.push_back("create_session");
  auto created = r.SessionService->Create(tc.Ctx, SessionCreateRequest{r.AppName, userID, "", std::nullopt});
  if (!created.ok()) return Result<PlannedCtx>::Fail(*created.error());
  if (tc.Tracer) tc.Tracer->Spans.push_back("new_invocation_context");
  return Result<PlannedCtx>::Ok(MkCtx(tc.Ctx, created.value(), std::move(msg), std::move(cfg)));
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds
