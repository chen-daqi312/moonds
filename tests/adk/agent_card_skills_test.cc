// AgentCardSkills (server/adka2a/v2/agent_card.go): one group per sentence.
#include "moonds/adka2a/agent_card.h"

#include "check.h"

using namespace moonds;
using namespace moonds::adk;
using namespace moonds::adka2a;

namespace {
struct T : Tool {
  std::string n, d;
  T(std::string n_, std::string d_) : n(std::move(n_)), d(std::move(d_)) {}
  std::string Name() const override { return n; }
  std::string Description() const override { return d; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest*) override { return std::nullopt; }
};
}  // namespace

int main() {
  // LLM agent: primary + one per tool.
  auto llm = LLMAgent::New({"helper", "answers", nullptr, "", {std::make_shared<T>("search", ""), std::make_shared<T>("calc", "math")}, {}, false, false});
  auto s = BuildAgentSkills(llm.get());
  CHECK(s.size() == 3);
  CHECK(s[0].ID == "helper" && s[0].Name == "model" && s[0].Tags == std::vector<std::string>{"llm"});
  CHECK(s[1].ID == "helper-search" && s[1].Name == "search" && s[1].Description == "Tool: search");
  CHECK((s[1].Tags == std::vector<std::string>{"llm", "tools"}));
  CHECK(s[2].Description == "math");
  // Non-LLM with sub-agents: primary + orchestration, then sub-agent skills.
  auto quiet = LLMAgent::New({"quiet", "", nullptr, "", {}, {}, false, false});
  auto seq = std::make_shared<SequentialAgent>("pipe", "", std::vector<std::shared_ptr<Agent>>{llm, quiet});
  auto ss = BuildAgentSkills(seq.get());
  CHECK(ss[0].ID == "pipe" && ss[0].Name == "sequential_workflow" && ss[0].Tags == std::vector<std::string>{"sequential_workflow"});
  CHECK(ss[1].ID == "pipe-sub-agents" && ss[1].Name == "sub-agents");
  CHECK(ss[1].Description == "Orchestrates: answers; No description");
  CHECK((ss[1].Tags == std::vector<std::string>{"sequential_workflow", "orchestration"}));
  CHECK(ss[2].ID == "helper_helper" && ss[2].Name == "helper: model");
  CHECK((ss[2].Tags == std::vector<std::string>{"sub_agent:helper", "llm"}));
  CHECK(ss.size() == 2 + 3 + 1);
  // Descriptions.
  CHECK(BuildAgentDescription(seq.get()) ==
        "First, this agent will answers. Finally, this agent will execute the quiet agent.");
  auto seq2 = std::make_shared<SequentialAgent>("p2", "Does work.", std::vector<std::shared_ptr<Agent>>{});
  CHECK(BuildAgentDescription(seq2.get()) == "Does work.");
  auto empty = std::make_shared<SequentialAgent>("p3", "", std::vector<std::shared_ptr<Agent>>{});
  CHECK(BuildAgentDescription(empty.get()) == "A sequential workflow agent");
  auto a1 = LLMAgent::New({"a1", "x", nullptr, "", {}, {}, false, false});
  auto a2 = LLMAgent::New({"a2", "y", nullptr, "", {}, {}, false, false});
  LoopAgent loop("loop", "", {a1, a2}, 0);
  CHECK(BuildAgentDescription(&loop) == "This agent will x and y in a loop (max unlimited iterations).");
  auto b1 = LLMAgent::New({"b1", "x", nullptr, "", {}, {}, false, false});
  auto b2 = LLMAgent::New({"b2", "y", nullptr, "", {}, {}, false, false});
  ParallelAgent par("par", "", {b1, b2});
  CHECK(BuildAgentDescription(&par) == "This agent will x and y simultaneously.");
  CHECK_EXIT("adk_agent_card_skills_test");
}
