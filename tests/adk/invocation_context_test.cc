// Unit ub30ffd1448, module AgentInvocationContext (agent.go): one group per
// sentence of the module's "Source semantics".
#include <string>
#include "check.h"
#include "moonds/adk/agent.h"
using namespace moonds::adk;

struct NamedAgent : Agent {
  std::string Name() const override { return "root"; }
  std::string Description() const override { return "root agent"; }
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStreamOf({})); }
};

int main() {
  // 1. NewInvocationContext: "e-"+uuid id, cancel bound, agent NOT stored,
  //    every other field zero; the returned context is the bound one.
  {
    CounterUuidSource ids(7);
    CounterUuidSource ref(7);
    NamedAgent root;
    Context parent{false};
    auto [ctx, ic] = NewInvocationContext(parent, &root, ids);
    CHECK(ic.InvocationID == "e-" + ref.NewString());
    CHECK(ic.InvocationID.size() == 2 + 36);
    CHECK(ic.Agent == nullptr && ic.Branch.empty() && !ic.UserContent && !ic.RunConfig);
    CHECK(ic.SessionService == nullptr && !ic.Session && !ic.EndInvocation);
    CHECK(static_cast<bool>(ic.cancel));
    CHECK(ctx && !ctx->Done() && !ctx->Cause());
    auto [ctx2, ic2] = NewInvocationContext(parent, &root, ids);
    CHECK(ic2.InvocationID != ic.InvocationID && ctx2 != ctx);
    // A child of a cancelled parent starts cancelled.
    Context dead{true};
    auto [ctx3, ic3] = NewInvocationContext(dead, &root, ids);
    CHECK(ctx3->Done() && ctx3->Cause() == MakeErr("context canceled"));
    // The default-source overload also yields "e-"+36 chars.
    auto [ctx4, ic4] = NewInvocationContext(parent, &root);
    CHECK(ic4.InvocationID.rfind("e-", 0) == 0 && ic4.InvocationID.size() == 38);
    (void)ctx4;
    (void)ic3;
  }
  // 2. End(err): cancels with err; first cause kept; nil -> Canceled; no
  //    other field changes; zero value (no cancel func) panics.
  {
    CounterUuidSource ids;
    Context parent{false};
    auto [ctx, ic] = NewInvocationContext(parent, nullptr, ids);
    std::string id = ic.InvocationID;
    ic.End(MakeErr("tool asked to stop"));
    CHECK(ctx->Done() && ctx->Cause() == MakeErr("tool asked to stop"));
    ic.End(MakeErr("second"));
    CHECK(ctx->Cause() == MakeErr("tool asked to stop"));
    ic.End(std::nullopt);
    CHECK(ctx->Cause() == MakeErr("tool asked to stop"));
    CHECK(ic.InvocationID == id && ic.Agent == nullptr && ic.Branch.empty() && !ic.EndInvocation);
    CHECK(ctx->AsContext().cancelled);
    auto [c2, ic2] = NewInvocationContext(parent, nullptr, ids);
    ic2.End(std::nullopt);
    CHECK(c2->Done() && c2->Cause() == MakeErr("context canceled"));
    InvocationContext zero;
    CHECK_PANICS(zero.End(std::nullopt), "invocation context: nil cancel func");
  }
  // 3. Branches: a child extends its parent by one name; an agent sees only
  //    prefix branches; peers are isolated.
  {
    std::string a1 = ChildBranch("", "agent_1");
    std::string a2 = ChildBranch(a1, "agent_2");
    std::string a3 = ChildBranch(a2, "agent_3");
    CHECK(a3 == "agent_1.agent_2.agent_3");
    CHECK(SeesHistoryOf(a3, a1) && SeesHistoryOf(a3, a2) && SeesHistoryOf(a3, a3) && SeesHistoryOf(a3, ""));
    std::string p1 = ChildBranch(a1, "peer_a"), p2 = ChildBranch(a1, "peer_b");
    CHECK(!SeesHistoryOf(p1, p2) && !SeesHistoryOf(p2, p1));
    CHECK(!SeesHistoryOf(a1, a2));  // a parent does not see its child's history
    CHECK(!SeesHistoryOf(ChildBranch(a1, "agent"), ChildBranch(a1, "agent_2")));  // segment, not string, prefix
  }
  // 4. Agent call / step / invocation.
  {
    InvocationContext ic;
    auto seq = [](std::vector<StepEnd> plan) {
      return [plan](int i) { return plan[static_cast<std::size_t>(i)]; };
    };
    StepEnd cont{}, fin{StepEndKind::kFinal, ""}, tr{StepEndKind::kTransfer, "b"};
    auto r1 = RunAgentCall(ic, seq({cont, cont, fin, cont}), 4);
    CHECK(r1.size() == 3 && r1.back().kind == StepEndKind::kFinal);
    auto r2 = RunAgentCall(ic, seq({cont, tr, cont}), 3);
    CHECK(r2.size() == 2 && r2.back().transferTo == "b");
    // End via the EndInvocation flag set during step 1.
    InvocationContext ic2;
    auto r3 = RunAgentCall(ic2, [&](int i) { if (i == 1) ic2.EndInvocation = true; return cont; }, 10);
    CHECK(r3.size() == 2 && r3.back().kind == StepEndKind::kEndInvocation);
    // End via InvocationContext::End on the bound context.
    CounterUuidSource ids;
    auto [bctx, ic3] = NewInvocationContext(Context{false}, nullptr, ids);
    auto r4 = RunAgentCall(ic3, [&](int i) { if (i == 2) ic3.End(MakeErr("done")); return cont; }, 10, bctx.get());
    CHECK(r4.size() == 3 && r4.back().kind == StepEndKind::kEndInvocation);
    for (std::size_t i = 0; i + 1 < r4.size(); ++i) CHECK(!r4[i].Stops());
    // A step: one LLM call, then the requested tools in order.
    InvocationContext s1;
    int llm = 0;
    std::vector<std::string> called;
    int ran = RunStep(s1, [&] { ++llm; return std::vector<std::string>{"t1", "t2", "t3"}; },
                      [&](const std::string& t) { called.push_back(t); });
    CHECK(llm == 1 && ran == 3 && called == (std::vector<std::string>{"t1", "t2", "t3"}));
    called.clear();
    llm = 0;
    CHECK(RunStep(s1, [&] { ++llm; return std::vector<std::string>{}; }, [&](const std::string& t) { called.push_back(t); }) == 0);
    CHECK(llm == 1 && called.empty());
    // end_invocation set by the second tool: the third never runs.
    InvocationContext s2;
    ran = RunStep(s2, [&] { return std::vector<std::string>{"a", "b", "c"}; },
                  [&](const std::string& t) { called.push_back(t); if (t == "b") s2.EndInvocation = true; });
    CHECK(ran == 2 && called == (std::vector<std::string>{"a", "b"}));
    // end_invocation set during the LLM call: no tool runs.
    InvocationContext s3;
    called.clear();
    ran = RunStep(s3, [&] { s3.EndInvocation = true; return std::vector<std::string>{"x"}; },
                  [&](const std::string& t) { called.push_back(t); });
    CHECK(ran == 0 && called.empty());
    // Invocation: agent calls until no transfer is requested.
    auto next = [](const std::string& a) -> std::optional<std::string> {
      if (a == "root") return std::string("billing");
      if (a == "billing") return std::string("refunds");
      return std::nullopt;
    };
    CHECK(RunInvocation("root", next, 10) == (std::vector<std::string>{"root", "billing", "refunds"}));
    CHECK(RunInvocation("refunds", next, 10) == (std::vector<std::string>{"refunds"}));
    CHECK(RunInvocation("root", next, 1) == (std::vector<std::string>{"root"}));
  }
  // 5. StreamingMode: exactly three distinct wire values.
  {
    CHECK(StreamingModeNone.str() == "none" && StreamingModeSSE.str() == "sse" && StreamingModeBidi.str() == "bidi");
    CHECK(StreamingModeNone != StreamingModeSSE && StreamingModeSSE != StreamingModeBidi && StreamingModeNone != StreamingModeBidi);
    for (auto k : {StreamingModeKind::kNone, StreamingModeKind::kSse, StreamingModeKind::kBidi})
      CHECK(ParseStreamingMode(ToGo(k)) == k);
    CHECK(!ParseStreamingMode(StreamingMode()) && !ParseStreamingMode(StreamingMode("SSE")));
    AgentRunConfig zero;
    CHECK(zero.StreamingMode == StreamingMode() && !zero.SupportCFC && !zero.SaveInputBlobsAsArtifacts && zero.MaxLLMCalls == 0);
  }
  CHECK_EXIT("adk_invocation_context_test");
}
