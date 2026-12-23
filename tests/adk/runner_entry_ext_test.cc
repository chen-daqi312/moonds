// Unit uc77548bb9c, module RunnerEntryExt (internal/runner/runner.go notes).
#include <memory>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/inmemory_session.h"
#include "moonds/adk/runner/runner_entry_ext.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
struct Plain : TreeAgent {
  int runs = 0;
  Plain() : TreeAgent("plain", "") {}
  Result<EventStream> Run(Context&, InvocationContext*) override {
    ++runs;
    return Result<EventStream>::Ok(EventStream{});
  }
};
struct Strict : Plain, Validator {
  Err Validate(const AgentRunConfig& c) const override {
    return c.MaxLLMCalls > 3 ? MakeErr("too many calls") : std::nullopt;
  }
};
}  // namespace

int main() {
  // Circular dependency: the layering is a DAG and agent does not reach runner.
  static_assert(Option1CutsCycle(), "option 1 must cut the cycle");
  CHECK(Imports(Pkg::kRunner, Pkg::kAgent) && !Imports(Pkg::kAgent, Pkg::kRunner) && !Reaches(Pkg::kAdk, Pkg::kAdk));

  AgentRunConfig cfc;
  cfc.SupportCFC = true;
  Plain plain;
  auto llm = LLMAgent::New(LLMAgentConfig{"l", "", nullptr, "", {}, {}, false, false});
  // Option 2: Agent.Validate.
  CHECK(Option2Validate(&plain, cfc)->msg == "support_cfc requires Agent to be LLMAgent");
  CHECK(!Option2Validate(llm.get(), cfc) && !Option2Validate(&plain, AgentRunConfig{}));
  Strict strict;
  AgentRunConfig many;
  many.MaxLLMCalls = 9;
  CHECK(Option2Validate(&strict, many)->msg == "too many calls" && !Option2Validate(&strict, cfc));

  // Option 3: lazy, at Run time.
  {
    LazyCheckedAgent lazy(&plain);
    CHECK(lazy.Checks() == 0 && lazy.Name() == "plain");
    Context ctx;
    InvocationContext ic;
    ic.RunConfig = std::make_shared<AgentRunConfig>(cfc);
    auto bad = lazy.Run(ctx, &ic);
    CHECK(!bad.ok() && lazy.Checks() == 1 && plain.runs == 0);
    ic.RunConfig = std::make_shared<AgentRunConfig>();
    CHECK(lazy.Run(ctx, &ic).ok() && plain.runs == 1);
  }

  // Tracer attached before the session is created; mkCtx binds the four args.
  {
    CounterUuidSource ids;
    InMemorySessionService mem(ids);
    Runner r{"app", &plain, &mem};
    auto t = std::make_shared<Tracer>();
    auto msg = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
    auto cfg = std::make_shared<AgentRunConfig>();
    Context ctx;
    auto out = RunTraced(r, ctx, t, "u", msg, cfg);
    CHECK(out.ok() && t->Spans == std::vector<std::string>({"attach", "create_session", "new_invocation_context"}));
    CHECK(out.value().Session && out.value().Session->UserID == "u" && out.value().Msg == msg && out.value().Cfg == cfg);
    Context dead;
    dead.cancelled = true;
    auto t2 = std::make_shared<Tracer>();
    auto failed = RunTraced(r, dead, t2, "u", msg, cfg);
    CHECK(!failed.ok() && t2->Spans == std::vector<std::string>({"attach", "create_session"}));
    // The stub never attaches one.
    CHECK(!AttachTracer(ctx, nullptr).Tracer);
  }
  CHECK_EXIT("adk_runner_entry_ext_test");
}
