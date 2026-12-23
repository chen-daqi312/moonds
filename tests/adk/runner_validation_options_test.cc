// Unit u644fec5566, module RunnerEntryExt (internal/runner/runner.go): the three
// design alternatives for validating cfg against the agent, and the stub.
#include <memory>
#include <string>

#include "check.h"
#include "moonds/adk/runner/runner_entry_ext.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
struct Plain : TreeAgent {
  Plain() : TreeAgent("plain", "") {}
  int runs = 0;
  Result<EventStream> Run(Context&, InvocationContext*) override {
    ++runs;
    return Result<EventStream>::Ok(EventStream{});
  }
};
// An agent that brings its own Validate (option 2): it accepts CFC.
// Counts Create calls; anything else is unused here.
struct CountingStore : SessionService {
  int creates = 0;
  Result<std::shared_ptr<Session>> Create(Context&, const SessionCreateRequest& r) override {
    ++creates;
    return Result<std::shared_ptr<Session>>::Ok(std::make_shared<Session>("s", r.AppName, r.UserID, this));
  }
  Result<std::shared_ptr<Session>> Get(Context&, const SessionGetRequest&) override {
    return Result<std::shared_ptr<Session>>::Fail(GoError{"unused"});
  }
  Result<std::vector<std::shared_ptr<Session>>> List(Context&, const SessionListRequest&) override {
    return Result<std::vector<std::shared_ptr<Session>>>::Ok({});
  }
  Err Delete(Context&, const SessionDeleteRequest&) override { return std::nullopt; }
  Err AppendEvent(Context&, const SessionAppendEventRequest&) override { return std::nullopt; }
};
struct SelfValidating : TreeAgent, Validator {
  SelfValidating() : TreeAgent("self", "") {}
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStream{}); }
  Err Validate(const AgentRunConfig&) const override { return std::nullopt; }
};
}  // namespace

int main() {
  AgentRunConfig cfc;
  cfc.SupportCFC = true;
  AgentRunConfig plainCfg;
  Plain plain;
  SelfValidating self;
  auto llm = LLMAgent::New(LLMAgentConfig{"llm", "", nullptr, "", {}, {}, false, false});

  // The three options are distinct.
  CHECK(ValidationOption::kSeparatePackage != ValidationOption::kAgentValidate);
  CHECK(ValidationOption::kAgentValidate != ValidationOption::kLazyAtRun);
  CHECK(ValidationOption::kLazyAtRun != ValidationOption::kSeparatePackage);

  // Option 1: the runner checks the type itself, up front.
  auto p1 = PlanValidation(ValidationOption::kSeparatePackage, &plain, cfc);
  CHECK(p1.Error && p1.Error->msg == "support_cfc requires Agent to be LLMAgent" && !p1.Lazy);
  CHECK(!PlanValidation(ValidationOption::kSeparatePackage, llm.get(), cfc).Error);
  CHECK(!PlanValidation(ValidationOption::kSeparatePackage, &plain, plainCfg).Error);
  // Option 2: the agent's own Validate decides; without one the default check applies.
  CHECK(!PlanValidation(ValidationOption::kAgentValidate, &self, cfc).Error);
  CHECK(PlanValidation(ValidationOption::kAgentValidate, &plain, cfc).Error);
  // Option 3: nothing reported up front; the bad cfg surfaces when Run is called.
  auto p3 = PlanValidation(ValidationOption::kLazyAtRun, &plain, cfc);
  CHECK(!p3.Error && p3.Lazy && p3.Lazy->Name() == "plain");
  {
    Context ctx;
    InvocationContext ic;
    ic.RunConfig = std::make_shared<AgentRunConfig>(cfc);
    auto out = p3.Lazy->Run(ctx, &ic);
    CHECK(!out.ok() && plain.runs == 0);
    ic.RunConfig = std::make_shared<AgentRunConfig>(plainCfg);
    CHECK(p3.Lazy->Run(ctx, &ic).ok() && plain.runs == 1);
  }
  // The stub: Run panics before the tracer is attached or a session is created.
  {
    CountingStore store;
    Runner r;
    r.AppName = "app";
    r.Agent = &plain;
    r.SessionService = &store;
    Context ctx;
    auto tracer = std::make_shared<Tracer>();
    CHECK_PANICS(RunStubTraced(r, ctx, tracer, "u", "s", nullptr, nullptr), "unimplemened");
    CHECK(tracer->Spans.empty() && store.creates == 0);
    // The planned flow, by contrast, attaches first and then creates.
    auto planned = RunTraced(r, ctx, tracer, "u", nullptr, nullptr);
    CHECK(planned.ok() && store.creates == 1);
    CHECK(tracer->Spans == std::vector<std::string>({"attach", "create_session", "new_invocation_context"}));
  }
  CHECK_EXIT("adk_runner_validation_options_test");
}
