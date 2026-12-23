// Unit uc77548bb9c, module RunnerAgentNode (runner/agent_node.go).
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "check.h"
#include "moonds/adk/runner/agent_node.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adk::runner;

namespace {
// Records the user content it was run with and yields two events.
struct Recorder : TreeAgent {
  explicit Recorder(std::string n) : TreeAgent(std::move(n), "") {}
  std::shared_ptr<genai::Content> got;
  int runs = 0;
  Result<EventStream> Run(Context&, InvocationContext* ic) override {
    ++runs;
    got = ic->UserContent;
    auto a = std::make_shared<Event>(), b = std::make_shared<Event>();
    a->ID = "a";
    b->ID = "b";
    return Result<EventStream>::Ok(EventStreamOf({{a, std::nullopt}, {b, std::nullopt}}));
  }
};
struct QuietLlm : LLMAgent {
  using LLMAgent::LLMAgent;
  Result<EventStream> Run(Context&, InvocationContext*) override { return Result<EventStream>::Ok(EventStream{}); }
};
std::shared_ptr<NodePart> FR(const std::string& id) {
  auto p = std::make_shared<NodePart>();
  p->FunctionResponse = std::make_shared<genai::FunctionResponse>(genai::FunctionResponse{id, "tool", "ok-" + id});
  return p;
}
std::vector<std::string> Ids(const EventStream& s) {
  std::vector<std::string> out;
  s([&](std::shared_ptr<Event> e, Err) {
    out.push_back(e->ID);
    return true;
  });
  return out;
}
}  // namespace

int main() {
  // § newAgentNode.
  Recorder generic("gen");
  auto llm = LLMAgent::New(LLMAgentConfig{"llm", "", nullptr, "", {}, {}, false, false});
  auto gn = NewAgentNode(&generic), ln = NewAgentNode(llm.get());
  CHECK(gn.Name == "gen" && ln.Name == "llm" && gn.Agent == &generic);
  CHECK(gn.EmitsOwnSpan && ln.EmitsOwnSpan);
  CHECK(ln.RerunOnResume == std::optional<bool>(true) && !gn.RerunOnResume.has_value());
  CHECK(!RerunsOnResume(gn, false) && RerunsOnResume(gn, true) && RerunsOnResume(ln, false));

  // § answeredInterrupts.
  auto lr = std::make_shared<Event>();
  lr->LongRunningToolIDs = {"call-1", "call-2"};
  std::vector<std::shared_ptr<Event>> session{std::make_shared<Event>(), lr};
  NodeContent answer{"user", {FR("call-1"), nullptr, std::make_shared<NodePart>(NodePart{"txt", nullptr}), FR("other")}};
  CHECK(AnsweredInterrupts(nullptr, &answer).empty());
  NodeContent textOnly{"user", {std::make_shared<NodePart>(NodePart{"hi", nullptr})}};
  CHECK(AnsweredInterrupts(&session, &textOnly).empty());
  CHECK(AnsweredInterrupts(&session, &answer) == std::set<std::string>{"call-1"});

  // § resumeUserContent.
  auto kept = ResumeUserContent(&answer, {"call-1"});
  CHECK(kept && kept->Role == "user" && kept->Parts.size() == 1 && kept->Parts[0]->FunctionResponse->id == "call-1");
  CHECK(ResumeUserContent(&answer, {"nope"}) == nullptr);
  CHECK(ResumeUserContent(&textOnly, {"call-1"}) == nullptr);

  // § newAgentContext.
  NodeContext parent;
  parent.Agent = llm.get();
  parent.Path = "root/x";
  parent.RunID = "r1";
  parent.OutputForAncestors = {"o"};
  parent.SubScheduler = std::make_shared<int>(7);
  auto uc = UserText("q");
  auto child = NewAgentContext(parent, &generic, uc);
  CHECK(child.Agent == &generic && child.UserContent == uc);
  CHECK(child.Path.empty() && child.RunID.empty() && child.OutputForAncestors.empty());
  CHECK(child.SubScheduler == parent.SubScheduler && parent.Path == "root/x");

  // § inputToUserContent.
  CHECK(InputToNodeContent(NodeInput{}) == nullptr);
  CHECK(InputToNodeContent(NodeInput{uc}) == uc);
  CHECK(InputToNodeContent(NodeInput{std::string()}) == nullptr);
  auto s = InputToNodeContent(NodeInput{std::string("hello")});
  CHECK(s && s->Role == "user" && s->Parts.size() == 1 && s->Parts[0]->Text == "hello");
  auto j = InputToNodeContent(NodeInput{JSONValue{[] { return std::optional<std::string>("{\"a\":1}"); }}});
  CHECK(j && j->Role == "user" && j->Parts[0]->Text == "{\"a\":1}");
  CHECK(InputToNodeContent(NodeInput{JSONValue{[] { return std::optional<std::string>(); }}}) == nullptr);

  // § runAgentNodeBody: non-resume feeds the input; generic body forwards verbatim.
  {
    Context ctx;
    AgentNodeActivation act;
    auto out = RunAgentNodeBody(ctx, gn, parent, &session, &textOnly, NodeInput{std::string("go")}, &act);
    CHECK(out.ok() && Ids(out.value()) == std::vector<std::string>({"a", "b"}));
    CHECK(!act.Resume && act.Body == AgentBodyKind::kGeneric);
    CHECK(std::get<std::string>(act.NodeInputValue) == "go");
    CHECK(generic.got && generic.got->parts == std::vector<std::string>{"go"});
    CHECK(act.Context.Agent == &generic && act.Context.Path.empty() && act.Context.SubScheduler == parent.SubScheduler);
  }
  // Resume: input dropped (nil), only the answering parts reach the agent.
  {
    Context ctx;
    AgentNodeActivation act;
    auto out = RunAgentNodeBody(ctx, gn, parent, &session, &answer, NodeInput{std::string("original")}, &act);
    CHECK(out.ok() && act.Resume && act.Resolved == std::set<std::string>{"call-1"});
    CHECK(std::holds_alternative<std::monostate>(act.NodeInputValue));
    CHECK(generic.got && generic.got->parts == std::vector<std::string>{"ok-call-1"});
  }
  // LLM agents take the LLM body.
  {
    QuietLlm l(LLMAgentConfig{"l", "", nullptr, "", {}, {}, false, false});
    AgentNodeActivation act;
    Context ctx;
    auto out = RunAgentNodeBody(ctx, NewAgentNode(&l), parent, nullptr, nullptr, NodeInput{}, &act);
    CHECK(out.ok() && act.Body == AgentBodyKind::kLlm && !act.Resume);
  }
  CHECK_EXIT("adk_runner_agent_node_body_test");
}
