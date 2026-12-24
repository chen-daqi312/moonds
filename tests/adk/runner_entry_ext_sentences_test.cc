// Unit uc7d1330714, module RunnerEntryExt (internal/runner/runner.go notes):
// one group per sentence of its "Source semantics".
#include <memory>
#include <string>
#include <vector>

#include "../sentences.h"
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
[[maybe_unused]] AgentRunConfig cfcConfig() {
  AgentRunConfig c;
  c.SupportCFC = true;
  return c;
}

sentences::Register s1("Checking directly in runner is circular; the dependency graph must stay acyclic.", [] {
  static_assert(LayeringAcyclic(), "layering is a DAG");
  static_assert(HasCycle(DirectCheckImports, PkgNode::kRunner, PkgNode::kAgent), "direct check is circular");
  static_assert(!HasCycle(CommitImports, PkgNode::kRunner, PkgNode::kAgent), "the commit has no cycle");
  SCHECK(Imports(Pkg::kRunner, Pkg::kAgent) && Imports(Pkg::kAgent, Pkg::kAdk));
  SCHECK(!Imports(Pkg::kAgent, Pkg::kRunner) && !Reaches(Pkg::kAgent, Pkg::kRunner));
  SCHECK(DirectCheckImports(PkgNode::kAgent, PkgNode::kRunner) && !CommitImports(PkgNode::kAgent, PkgNode::kRunner));
});
sentences::Register s2("Move Runner to a separate package (runner imports adk, agent; agent imports adk).", [] {
  static_assert(Option1CutsCycle(), "option 1 cuts the cycle");
  SCHECK(Opt1Imports(PkgNode::kRunnerSep, PkgNode::kAdk) && Opt1Imports(PkgNode::kRunnerSep, PkgNode::kAgent));
  SCHECK(Opt1Imports(PkgNode::kAgent, PkgNode::kAdk) && !Opt1Imports(PkgNode::kAgent, PkgNode::kRunnerSep));
  SCHECK(!HasCycle(Opt1Imports, PkgNode::kRunnerSep, PkgNode::kAgent));
  Plain plain;
  ValidationPlan p = PlanValidation(ValidationOption::kSeparatePackage, &plain, cfcConfig());
  SCHECK(p.Error && p.Error->msg == "support_cfc requires Agent to be LLMAgent" && !p.Lazy);
  SCHECK(!PlanValidation(ValidationOption::kSeparatePackage, &plain, AgentRunConfig{}).Error);
});
struct Strict : Plain, Validator {
  Err Validate(const AgentRunConfig& c) const override {
    return c.MaxLLMCalls > 3 ? MakeErr("too many calls") : std::nullopt;
  }
};
sentences::Register s3("Require Agent.Validate: the check stays inside the agent.", [] {
  Strict strict;
  AgentRunConfig many;
  many.MaxLLMCalls = 9;
  SCHECK(Option2Validate(&strict, many)->msg == "too many calls");
  SCHECK(!Option2Validate(&strict, cfcConfig()));  // the agent's own rule decides
  Plain plain;
  SCHECK(Option2Validate(&plain, cfcConfig())->msg == "support_cfc requires Agent to be LLMAgent");
  auto llm = LLMAgent::New(LLMAgentConfig{"l", "", nullptr, "", {}, {}, false, false});
  SCHECK(!Option2Validate(llm.get(), cfcConfig()));
  SCHECK(PlanValidation(ValidationOption::kAgentValidate, &strict, many).Error->msg == "too many calls");
});
sentences::Register s4("Wait until Agent.Run is called: a bad cfg is caught lazily.", [] {
  Plain plain;
  ValidationPlan p = PlanValidation(ValidationOption::kLazyAtRun, &plain, cfcConfig());
  SCHECK(!p.Error && p.Lazy);  // nothing reported up front
  auto* lazy = dynamic_cast<LazyCheckedAgent*>(p.Lazy.get());
  SCHECK(lazy && lazy->Checks() == 0);
  Context ctx;
  InvocationContext ic;
  ic.RunConfig = std::make_shared<AgentRunConfig>(cfcConfig());
  SCHECK(!p.Lazy->Run(ctx, &ic).ok() && plain.runs == 0 && lazy->Checks() == 1);
  ic.RunConfig = std::make_shared<AgentRunConfig>();
  SCHECK(p.Lazy->Run(ctx, &ic).ok() && plain.runs == 1);
});
sentences::Register s5("TODO: setup tracer: attached before the session is created; the stub never attaches it.", [] {
  CounterUuidSource ids;
  InMemorySessionService mem(ids);
  Plain plain;
  Runner r{"app", &plain, &mem};
  auto msg = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  auto cfg = std::make_shared<AgentRunConfig>();
  Context ctx;
  auto t = std::make_shared<Tracer>();
  SCHECK(RunTraced(r, ctx, t, "u", msg, cfg).ok());
  SCHECK(t->Spans.size() == 3 && t->Spans[0] == "attach" && t->Spans[1] == "create_session");
  SCHECK(!AttachTracer(ctx, nullptr).Tracer);
  auto stubTracer = std::make_shared<Tracer>();
  bool panicked = false;
  try {
    (void)RunStubTraced(r, ctx, stubTracer, "u", "s", msg, cfg);
  } catch (const Panic&) {
    panicked = true;
  }
  SCHECK(panicked && stubTracer->Spans.empty());
});
sentences::Register s6("newInvocationContext(ctx, session, msg, cfg) binds exactly those four; the stub never calls it.", [] {
  CounterUuidSource ids;
  InMemorySessionService mem(ids);
  Plain plain;
  Runner r{"app", &plain, &mem};
  auto msg = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  auto cfg = std::make_shared<AgentRunConfig>();
  auto session = std::make_shared<adk::Session>();
  Context ctx;
  PlannedCtx pc = MkCtx(ctx, session, msg, cfg);
  SCHECK(pc.Session == session && pc.Msg == msg && pc.Cfg == cfg);
  auto out = RunTraced(r, ctx, nullptr, "u", msg, cfg);
  SCHECK(out.ok() && out.value().Session && out.value().Session->UserID == "u");
  SCHECK(out.value().Msg == msg && out.value().Cfg == cfg);
  auto t = std::make_shared<Tracer>();
  bool panicked = false;
  try {
    (void)RunStubTraced(r, ctx, t, "u", "s", msg, cfg);
  } catch (const Panic&) {
    panicked = true;
  }
  SCHECK(panicked);
  for (const std::string& s : t->Spans) SCHECK(s != "new_invocation_context");
  SCHECK(plain.runs == 0);
});
}  // namespace

int main() {
  return sentences::run("runner_entry_ext_sentences_test", 0
                        + 1
                        + 1
                        + 1
                        + 1
                        + 1
                        + 1
  );
}
