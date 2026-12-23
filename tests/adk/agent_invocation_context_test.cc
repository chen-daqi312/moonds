// unit u468a200690, module AgentInvocationContext (agent.go): the invocation
// → agent call → step structure, branches, NewInvocationContext/End, the
// streaming modes and AgentRunConfig. One CHECK group per sentence.
#include <optional>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/agent.h"
#include "moonds/adk/agent_run_config.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
struct DeclaredAgent : Agent {
  std::string n, d;
  DeclaredAgent(std::string a, std::string b) : n(std::move(a)), d(std::move(b)) {}
  std::string Name() const override { return n; }
  std::string Description() const override { return d; }
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Fail(GoError{"no"}); }
};
struct SeqUuid : UuidSource {
  int i = 0;
  std::string NewString() override { return "uuid-" + std::to_string(i++); }
};
StepEnd S(StepEndKind k, std::string t = "") { return StepEnd{k, std::move(t)}; }
}  // namespace

int main() {
  // An invocation runs agent calls one after another while each call
  // transfers; it stops at the first call that does not transfer.
  auto chain = RunInvocation(
      "root", [](const std::string& a) -> std::optional<std::string> {
        if (a == "root") return std::string("billing");
        if (a == "billing") return std::string("refunds");
        return std::nullopt;
      },
      10);
  CHECK((chain == std::vector<std::string>{"root", "billing", "refunds"}));
  // It runs at least one call.
  CHECK(RunInvocation("solo", [](const std::string&) { return std::optional<std::string>{}; }, 10).size() == 1);

  // An LLM agent call runs steps until a final response, a transfer or End.
  InvocationContext ic;
  std::vector<StepEnd> plan{S(StepEndKind::kContinue), S(StepEndKind::kContinue), S(StepEndKind::kFinal),
                            S(StepEndKind::kContinue)};
  auto ran = RunAgentCall(ic, [&](int i) { return plan[i]; }, 4);
  CHECK(ran.size() == 3 && ran.back().kind == StepEndKind::kFinal);
  std::vector<StepEnd> tplan{S(StepEndKind::kTransfer, "peer"), S(StepEndKind::kFinal)};
  ran = RunAgentCall(ic, [&](int i) { return tplan[i]; }, 2);
  CHECK(ran.size() == 1 && ran[0].transferTo == "peer");
  // End from a tool/callback (cancelling the bound context) stops the call.
  {
    auto [bound, ic2] = NewInvocationContext(Context{}, nullptr);
    int steps = 0;
    auto r = RunAgentCall(ic2, [&](int) {
          if (++steps == 2) ic2.End(GoError{"stop"});
          return S(StepEndKind::kContinue);
        },
        10, bound.get());
    CHECK(r.size() == 2 && r.back().kind == StepEndKind::kEndInvocation);
  }
  // No step before the last one terminated.
  for (std::size_t i = 0; i + 1 < ran.size(); ++i) CHECK(!ran[i].Stops());

  // A step calls the LLM exactly once and calls tools only if requested.
  int llm = 0;
  std::vector<std::string> called;
  int tools = RunStep(ic, [&] { ++llm; return std::vector<std::string>{}; },
                      [&](const std::string& t) { called.push_back(t); });
  CHECK(llm == 1 && tools == 0 && called.empty());
  llm = 0;
  tools = RunStep(ic, [&] { ++llm; return std::vector<std::string>{"a", "b"}; },
                  [&](const std::string& t) { called.push_back(t); });
  CHECK(llm == 1 && tools == 2 && (called == std::vector<std::string>{"a", "b"}));

  // A branch agent_1.agent_2.agent_3 lists the ancestry path.
  std::string b = ChildBranch(ChildBranch(ChildBranch("", "agent_1"), "agent_2"), "agent_3");
  CHECK(b == "agent_1.agent_2.agent_3");
  // A child branch sees its ancestors' history,
  // and peers never see each other's.
  CHECK(SeesHistoryOf("agent_1.agent_2", "agent_1"));
  CHECK(!SeesHistoryOf("agent_1.x", "agent_1.y"));
  CHECK(!SeesHistoryOf("agent_1.y", "agent_1.x"));

  // NewInvocationContext: InvocationID = "e-" + uuid; distinct uuids give
  // distinct ids; starts uncancelled; ignores its agent argument.
  SeqUuid u;
  DeclaredAgent a("a", "first"), other("b", "second");
  auto [c1, ic1] = NewInvocationContext(Context{}, &a, u);
  auto [c2, ic2] = NewInvocationContext(Context{}, &other, u);
  CHECK(ic1.InvocationID == "e-uuid-0" && ic2.InvocationID == "e-uuid-1");
  CHECK(ic1.InvocationID != ic2.InvocationID);
  CHECK(!c1->Done() && !c1->Cause());
  CHECK(ic1.Agent == nullptr && ic2.Agent == nullptr && ic1.Branch.empty());

  // End(err) cancels with cause err; only the first cause is kept; End does
  // not alter the invocation id or the branch.
  ic1.Branch = "a";
  ic1.End(GoError{"first"});
  ic1.End(GoError{"second"});
  CHECK(c1->Done() && c1->Cause() == Err(GoError{"first"}));
  CHECK(ic1.InvocationID == "e-uuid-0" && ic1.Branch == "a");

  // StreamingMode has three distinct wire values.
  CHECK(StreamingModeNone.str() == "none" && StreamingModeSSE.str() == "sse" && StreamingModeBidi.str() == "bidi");
  CHECK(StreamingModeNone != StreamingModeSSE && StreamingModeSSE != StreamingModeBidi &&
        StreamingModeNone != StreamingModeBidi);

  // The zero AgentRunConfig: no LLM call limit, no CFC, no streaming.
  AgentRunConfig zero;
  CHECK(!LLMCallLimitSet(zero) && zero.MaxLLMCalls == 0);
  CHECK(!zero.SupportCFC);
  CHECK(EffectiveStreamingMode(zero) == StreamingModeNone);
  AgentRunConfig sse;
  sse.StreamingMode = StreamingModeSSE;
  CHECK(EffectiveStreamingMode(sse) == StreamingModeSSE);

  // Name() and Description() return what the agent was declared with.
  CHECK(a.Name() == "a" && a.Description() == "first");
  CHECK_EXIT("agent_invocation_context");
}
