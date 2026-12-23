// Unit u644fec5566, module RunnerAgentNode (runner/agent_node.go): empty-id
// function responses, the generic body's HITL pause and the mode-aware LLM body.
#include <memory>
#include <set>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/runner/agent_node.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
std::shared_ptr<Event> Ev(const std::string& id, std::vector<std::string> lr = {}) {
  auto e = std::make_shared<Event>();
  e->ID = id;
  e->LongRunningToolIDs = std::move(lr);
  return e;
}
// a, interrupt(call-9), c: the interrupting event sits in the middle.
EventStream Three() { return EventStreamOf({{Ev("a"), std::nullopt}, {Ev("i", {"call-9"}), std::nullopt}, {Ev("c"), std::nullopt}}); }
std::vector<std::string> Ids(const EventStream& s) {
  std::vector<std::string> out;
  s([&](std::shared_ptr<Event> e, Err) {
    out.push_back(e ? e->ID : "<nil>");
    return true;
  });
  return out;
}
struct Gen : TreeAgent {
  Gen() : TreeAgent("gen", "") {}
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(Three()); }
};
struct Llm : LLMAgent {
  using LLMAgent::LLMAgent;
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(Three()); }
};
std::shared_ptr<NodePart> FR(const std::string& id) {
  auto p = std::make_shared<NodePart>();
  p->FunctionResponse = std::make_shared<genai::FunctionResponse>(genai::FunctionResponse{id, "tool", "ok"});
  return p;
}
}  // namespace

int main() {
  // answeredInterrupts: an FR with an empty id is skipped even if "" were recorded.
  std::vector<std::shared_ptr<Event>> session{Ev("lr", {"", "call-1"})};
  NodeContent emptyOnly{"user", {FR("")}};
  CHECK(AnsweredInterrupts(&session, &emptyOnly).empty());
  NodeContent mixed{"user", {FR(""), FR("call-1")}};
  CHECK(AnsweredInterrupts(&session, &mixed) == std::set<std::string>{"call-1"});

  // runGenericAgentBody: verbatim up to and including the interrupt, then paused.
  auto flag = std::make_shared<bool>(false);
  CHECK(Ids(RunGenericAgentBody(Three(), flag)) == std::vector<std::string>({"a", "i"}) && *flag);
  auto clean = std::make_shared<bool>(false);
  CHECK(Ids(RunGenericAgentBody(EventStreamOf({{Ev("x"), std::nullopt}, {Ev("y"), std::nullopt}}), clean)) ==
            std::vector<std::string>({"x", "y"}) &&
        !*clean);
  // An error is forwarded verbatim and does not count as an interrupt.
  auto errFlag = std::make_shared<bool>(false);
  std::vector<bool> errs;
  RunGenericAgentBody(EventStreamOf({{nullptr, MakeErr("boom")}, {Ev("z"), std::nullopt}}), errFlag)(
      [&](std::shared_ptr<Event>, Err e) {
        errs.push_back(e.has_value());
        return true;
      });
  CHECK(errs == std::vector<bool>({true, false}) && !*errFlag);
  // The consumer stopping early is honoured.
  int seen = 0;
  RunGenericAgentBody(Three(), nullptr)([&](std::shared_ptr<Event>, Err) { return ++seen < 1; });
  CHECK(seen == 1);

  // runLlmAgentBody: chat forwards everything, task pauses on HITL, single_turn yields one event.
  auto f1 = std::make_shared<bool>(false), f2 = std::make_shared<bool>(false), f3 = std::make_shared<bool>(false);
  CHECK(Ids(RunLlmAgentBody(Three(), LlmAgentMode::kChat, f1)) == std::vector<std::string>({"a", "i", "c"}) && !*f1);
  CHECK(Ids(RunLlmAgentBody(Three(), LlmAgentMode::kTask, f2)) == std::vector<std::string>({"a", "i"}) && *f2);
  CHECK(Ids(RunLlmAgentBody(Three(), LlmAgentMode::kSingleTurn, f3)) == std::vector<std::string>({"a"}) && !*f3);

  // runAgentNodeBody dispatches: generic agents pause at the interrupt...
  NodeContext parent;
  {
    Gen g;
    Context ctx;
    AgentNodeActivation act;
    auto out = RunAgentNodeBody(ctx, NewAgentNode(&g), parent, nullptr, nullptr, NodeInput{std::string("go")}, &act);
    CHECK(out.ok() && act.Body == AgentBodyKind::kGeneric);
    CHECK(Ids(out.value()) == std::vector<std::string>({"a", "i"}) && *act.Interrupted);
  }
  // ...LLM agents follow the requested mode.
  for (auto mode : {LlmAgentMode::kChat, LlmAgentMode::kTask, LlmAgentMode::kSingleTurn}) {
    Llm l(LLMAgentConfig{"l", "", nullptr, "", {}, {}, false, false});
    Context ctx;
    AgentNodeActivation act;
    auto out = RunAgentNodeBody(ctx, NewAgentNode(&l), parent, nullptr, nullptr, NodeInput{}, &act, mode);
    CHECK(out.ok() && act.Body == AgentBodyKind::kLlm && act.Mode == mode);
    auto ids = Ids(out.value());
    if (mode == LlmAgentMode::kChat) CHECK(ids.size() == 3 && !*act.Interrupted);
    if (mode == LlmAgentMode::kTask) CHECK(ids.size() == 2 && *act.Interrupted);
    if (mode == LlmAgentMode::kSingleTurn) CHECK(ids.size() == 1);
  }
  CHECK_EXIT("adk_runner_agent_node_modes_test");
}
