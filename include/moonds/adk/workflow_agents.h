// Workflow agents (agent/workflowagents): SequentialAgent, LoopAgent and
// ParallelAgent run their sub-agents and forward the sub-agents' events.
#pragma once

#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/llm_agent.h"

namespace moonds {
namespace adk {

namespace detail {
// Runs `sub` with a copy of `ic` whose Agent is `sub` (and whose Branch is
// `branch`) and forwards its events to yield. Returns false when the consumer
// stopped or an error was yielded.
inline bool ForwardRun(Agent* sub, Context ctx, InvocationContext ic, const std::string& branch,
                       const std::function<bool(std::shared_ptr<Event>, Err)>& yield, bool* escalated) {
  ic.Agent = sub;
  ic.Branch = branch;
  auto r = sub->Run(ctx, &ic);
  if (!r.ok()) {
    yield(nullptr, r.error());
    return false;
  }
  bool go = true;
  r.value()([&](std::shared_ptr<Event> e, Err err) {
    if (err) {
      yield(nullptr, std::move(err));
      go = false;
      return false;
    }
    if (escalated && e)
      for (const auto& a : e->Actions)
        if (a.Escalate) *escalated = true;
    if (!yield(std::move(e), std::nullopt)) {
      go = false;
      return false;
    }
    return true;
  });
  return go;
}
}  // namespace detail

// SequentialAgent runs its sub-agents once each, in order.
class SequentialAgent : public TreeAgent {
 public:
  SequentialAgent(std::string name, std::string desc, std::vector<std::shared_ptr<Agent>> subs)
      : TreeAgent(std::move(name), std::move(desc)) {
    for (auto& s : subs) AddSubAgent(std::move(s));
  }
  Result<EventStream> Run(Context& ctx, InvocationContext* parentCtx) override {
    if (ctx.cancelled) return Result<EventStream>::Fail(GoError{"context canceled"});
    InvocationContext ic = parentCtx ? *parentCtx : InvocationContext{};
    Context c = ctx;
    auto subs = SubAgents();
    return Result<EventStream>::Ok([subs, ic, c](const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
      for (const auto& s : subs)
        if (!detail::ForwardRun(s.get(), c, ic, ic.Branch, yield, nullptr)) return;
    });
  }
};

// LoopAgent runs its sub-agents in order, repeatedly, until a sub-agent's
// event escalates or MaxIterations rounds ran (0 = no limit).
class LoopAgent : public TreeAgent {
 public:
  LoopAgent(std::string name, std::string desc, std::vector<std::shared_ptr<Agent>> subs, unsigned maxIterations)
      : TreeAgent(std::move(name), std::move(desc)), max_(maxIterations) {
    for (auto& s : subs) AddSubAgent(std::move(s));
  }
  unsigned MaxIterations() const noexcept { return max_; }
  Result<EventStream> Run(Context& ctx, InvocationContext* parentCtx) override {
    if (ctx.cancelled) return Result<EventStream>::Fail(GoError{"context canceled"});
    InvocationContext ic = parentCtx ? *parentCtx : InvocationContext{};
    Context c = ctx;
    auto subs = SubAgents();
    unsigned max = max_;
    return Result<EventStream>::Ok([subs, ic, c, max](const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
      if (subs.empty()) return;
      for (unsigned i = 0; max == 0 || i < max; ++i) {
        for (const auto& s : subs) {
          bool esc = false;
          if (!detail::ForwardRun(s.get(), c, ic, ic.Branch, yield, &esc)) return;
          if (esc) return;
        }
      }
    });
  }

 private:
  unsigned max_;
};

// ParallelAgent runs every sub-agent on its own branch
// ("<branch>.<sub name>"), so sub-agents do not see each other's history.
// Events are forwarded sub-agent by sub-agent, in sub-agent order.
class ParallelAgent : public TreeAgent {
 public:
  ParallelAgent(std::string name, std::string desc, std::vector<std::shared_ptr<Agent>> subs)
      : TreeAgent(std::move(name), std::move(desc)) {
    for (auto& s : subs) AddSubAgent(std::move(s));
  }
  Result<EventStream> Run(Context& ctx, InvocationContext* parentCtx) override {
    if (ctx.cancelled) return Result<EventStream>::Fail(GoError{"context canceled"});
    InvocationContext ic = parentCtx ? *parentCtx : InvocationContext{};
    Context c = ctx;
    auto subs = SubAgents();
    std::string self = Name();
    return Result<EventStream>::Ok([subs, ic, c, self](const std::function<bool(std::shared_ptr<Event>, Err)>& yield) {
      std::string mine = ChildBranch(ic.Branch, self);
      for (const auto& s : subs)
        if (!detail::ForwardRun(s.get(), c, ic, ChildBranch(mine, s->Name()), yield, nullptr)) return;
    });
  }
};

}  // namespace adk
}  // namespace moonds
