// unit u468a200690, module InvocationContext (agent/context.go at HEAD): the
// invocation → agent call → step hierarchy and every interface method.
// One CHECK group per sentence of the module's semantics.
#include <chrono>
#include <string>
#include <thread>
#include <vector>

#include "check.h"
#include "moonds/adk/agentctx/invocation.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::agentctx;

namespace {
struct A : Agent {
  std::string Name() const override { return "a"; }
  std::string Description() const override { return ""; }
  Result<EventStream> Run(Context&, adk::InvocationContext*) override { return Result<EventStream>::Fail(GoError{"x"}); }
};
struct Mem : Memory {
  std::string user;
  Result<std::vector<std::string>> Search(Context&, const std::string& q) override {
    return Result<std::vector<std::string>>::Ok({user + ":" + q});
  }
};
struct Sched : SubScheduler {};
struct Ev {
  std::string scope;
  int n;
};
}  // namespace

int main() {
  // Hierarchy: each LLM call is a step; tools belong to that step; a
  // function-response summarisation is a separate step.
  StepLedger call;
  call.LLMCall();
  call.ToolCall();
  call.ToolCall();
  call.LLMCall();  // summarise the function responses
  CHECK(call.steps.size() == 2);
  CHECK(call.steps[0].llmCalls == 1 && call.steps[0].toolCalls == 2);
  CHECK(call.steps[1].llmCalls == 1 && call.steps[1].toolCalls == 0);
  CHECK_PANICS(StepLedger{}.ToolCall(), "tool call before any LLM call");

  A agent;
  auto mem = std::make_shared<Mem>();
  mem->user = "u1";
  auto sess = std::make_shared<SessionView>();
  sess->ID = "s1";
  sess->AppName = "app";
  sess->UserID = "u1";
  auto arts = std::make_shared<InMemoryArtifacts>();
  auto user = std::make_shared<genai::Content>(genai::Content{"user", {"hi"}});
  auto rc = std::make_shared<AgentRunConfig>();
  InvocationCtx::Config cfg;
  cfg.Agent = &agent;
  cfg.Artifacts = arts;
  cfg.Memory = mem;
  cfg.Session = sess;
  cfg.InvocationID = "e-1";
  cfg.Branch = JoinBranch({"root", "child"});
  cfg.UserContent = user;
  cfg.RunConfig = rc;
  auto ic = InvocationCtx::New(cfg);

  // Accessors return the current agent, artifacts, memory, session, id,
  // user content and run config.
  CHECK(ic->Agent() == &agent && ic->Artifacts() == arts.get() && ic->Session() == sess);
  CHECK(ic->InvocationID() == "e-1" && ic->UserContent() == user && ic->RunConfig() == rc);
  Context gctx{};
  CHECK(ic->Memory()->Search(gctx, "q").value()[0] == "u1:q");  // scoped to the user

  // Branch: "" for a top-level agent, "parent.child" nested, left to right.
  CHECK(JoinBranch({}).empty());
  CHECK(ic->Branch() == "root.child");
  CHECK(JoinBranch({"a1", "a2", "a3"}) == "a1.a2.a3");

  // IsolationScope: "" is unscoped; non-empty filters to matching events.
  std::vector<Ev> evs{{"", 1}, {"x", 2}, {"y", 3}};
  auto scopeOf = [](const Ev& e) { return e.scope; };
  CHECK(ic->IsolationScope().empty());
  CHECK(FilterByIsolationScope(evs, ic->IsolationScope(), scopeOf).size() == 3);
  auto onlyX = FilterByIsolationScope(evs, "x", scopeOf);
  CHECK(onlyX.size() == 1 && onlyX[0].n == 2);

  // Path/RunID/SubScheduler/OutputForAncestors are empty for top-level nodes.
  CHECK(ic->Path().empty() && ic->RunID().empty() && ic->SubScheduler() == nullptr && ic->OutputForAncestors().empty());
  // Dynamic node: "<parent>/<child>@<runID>", non-empty RunID, a scheduler.
  std::string path = DynamicPath("/wf", "worker", "r7");
  std::string run = "r7";
  std::shared_ptr<SubScheduler> sched = std::make_shared<Sched>();
  std::vector<std::string> anc{"/wf"};
  auto dyn = ic->WithNode(nullptr, &path, &run, &sched, &anc);
  CHECK(dyn->Path() == "/wf/worker@r7" && !dyn->RunID().empty() && dyn->SubScheduler() == sched.get());
  CHECK(dyn->OutputForAncestors() == anc);

  // RequestConfirmation: nil means enqueued, not approved; the tool pauses.
  CHECK(!ic->RequestConfirmation("call-1", "delete file?", std::string("rm a")));
  auto pend = ic->PendingConfirmations();
  CHECK(pend.size() == 1 && pend[0].Hint == "delete file?" && ic->Paused("call-1"));
  CHECK(!ic->Paused("call-2"));
  // An error means initiation failed, and nothing was enqueued.
  CHECK(ic->RequestConfirmation("", "h", {}).has_value());
  CHECK(ic->PendingConfirmations().size() == 1);

  // ResumedInput: (payload, true) when resuming; (nil, false) on a fresh turn.
  CHECK(!ic->ResumedInput("int-1").second && !ic->ResumedInput("int-1").first.has_value());
  StateMap resume{{"int-1", std::string("yes")}};
  auto resumed = ic->WithNode(&resume, nullptr, nullptr, nullptr, nullptr);
  auto r = resumed->ResumedInput("int-1");
  CHECK(r.second && std::any_cast<std::string>(r.first) == "yes");

  // WithAgentContext: a shallow copy with a new underlying context.
  auto base = Ctx::Background();
  auto [child, cancel] = Ctx::WithCancel(base);
  auto wc = ic->WithAgentContext(child);
  CHECK(wc->Context() == child && wc->InvocationID() == ic->InvocationID() && wc != ic);
  CHECK(ic->Context() != child);
  cancel();
  CHECK(wc->Context()->Done() && !ic->Context()->Done());
  // WithAgentCancel: a copy plus a cancel function for its context.
  auto [cc, ccancel] = ic->WithAgentCancel();
  CHECK(!cc->Context()->Done());
  ccancel();
  CHECK(cc->Context()->Err() == Err(kCanceled) && !ic->Context()->Done());
  // WithAgentTimeout: a copy plus a cancel; it expires after the timeout.
  auto [tc, tcancel] = ic->WithAgentTimeout(std::chrono::milliseconds(5));
  CHECK(tc->Context()->Deadline().has_value());
  std::this_thread::sleep_for(std::chrono::milliseconds(20));
  CHECK(tc->Context()->Err() == Err(kDeadlineExceeded));
  tcancel();

  // WithDelta: a shallow copy with the delta applied.
  InvocationContextDelta d;
  d.Branch = std::string("root.other");
  auto wd = ic->WithDelta(&d);
  CHECK(wd->Branch() == "root.other" && ic->Branch() == "root.child" && wd->Agent() == &agent);

  // EndInvocation stops the invocation, for every shallow copy.
  CHECK(!ic->Ended() && !wd->Ended());
  wd->EndInvocation();
  CHECK(ic->Ended() && wc->Ended() && dyn->Ended());
  // ...after which no confirmation can be initiated.
  CHECK(ic->RequestConfirmation("call-9", "h", {}).has_value());
  CHECK_EXIT("invocation_context_iface");
}
