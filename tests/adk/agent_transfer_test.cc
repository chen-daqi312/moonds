// AgentTransferTool (agent/agent_transfer.go): one group per sentence.
#include "moonds/adk/agent_transfer.h"

#include <algorithm>

#include "check.h"

using namespace moonds;
using namespace moonds::adk;

static bool Has(const std::vector<Agent*>& v, const Agent* a) { return std::find(v.begin(), v.end(), a) != v.end(); }

int main() {
  // SingleFlow: both disallowed, no sub-agents → no targets.
  auto single = LLMAgent::New({"single", "", nullptr, "", {}, {}, true, true});
  CHECK(IsSingleFlow(*single));
  CHECK(TransferTargets(*single).empty());
  // Tree: root(auto) → {a, b}; a → {c}.
  auto c = LLMAgent::New({"c", "leaf", nullptr, "", {}, {}, false, false});
  auto a = LLMAgent::New({"a", "first", nullptr, "", {}, {c}, false, false});
  auto b = LLMAgent::New({"b", "second", nullptr, "", {}, {}, false, false});
  auto root = LLMAgent::New({"root", "", nullptr, "", {}, {a, b}, false, false});
  CHECK(!IsSingleFlow(*root));
  // 1. parent → sub-agent.
  CHECK(Has(TransferTargets(*root), a.get()) && Has(TransferTargets(*root), b.get()));
  CHECK(Has(TransferTargets(*a), c.get()));
  // 2. sub-agent → parent unless disallowed.
  CHECK(Has(TransferTargets(*a), root.get()));
  auto noParent = LLMAgent::New({"np", "", nullptr, "", {}, {}, true, false});
  auto r2 = LLMAgent::New({"r2", "", nullptr, "", {}, {noParent}, false, false});
  CHECK(!Has(TransferTargets(*noParent), r2.get()));
  // 3. peers only with parent AutoFlow and peers allowed.
  CHECK(Has(TransferTargets(*a), b.get()));
  CHECK(!Has(TransferTargets(*a), a.get()));
  auto p1 = LLMAgent::New({"p1", "", nullptr, "", {}, {}, false, true});
  auto p2 = LLMAgent::New({"p2", "", nullptr, "", {}, {}, false, false});
  auto r3 = LLMAgent::New({"r3", "", nullptr, "", {}, {p1, p2}, false, false});
  CHECK(!Has(TransferTargets(*p1), p2.get()));
  CHECK(Has(TransferTargets(*p2), p1.get()));
  // Run requires a non-empty agent_name.
  TransferToAgentTool tool;
  CHECK(tool.Name() == "transfer_to_agent");
  CHECK(*tool.Run(nullptr, std::nullopt).error() == GoError{"missing argument"});
  CHECK(*tool.Run(nullptr, std::map<std::string, std::string>{}).error() == GoError{"empty agent_name: map[]"});
  CHECK(*tool.Run(nullptr, std::map<std::string, std::string>{{"agent_name", ""}}).error() ==
        GoError{"empty agent_name: map[agent_name:]"});
  ToolContext tc = ToolContext::ForCall(nullptr, "call-1");
  auto ok = tool.Run(&tc, std::map<std::string, std::string>{{"agent_name", "b"}});
  CHECK(ok.ok() && ok.value() == "b");
  CHECK(tc.EventActions.size() == 1 && tc.EventActions[0].TransferToAgent == "b");
  // ProcessRequest appends the tool and keeps existing ones.
  LLMRequest req;
  req.GenerateConfig = std::make_shared<genai::GenerateContentConfig>();
  req.GenerateConfig->tools = {"other"};
  Context ctx;
  CHECK(!tool.ProcessRequest(ctx, nullptr, &req));
  CHECK((req.GenerateConfig->tools == std::vector<std::string>{"other", "transfer_to_agent"}));
  // Prompt: parent nil when disallowed, actual parent otherwise.
  CHECK(PromptParentField(*noParent) == nullptr);
  CHECK(PromptParentField(*a) == root.get());
  CHECK(TransferInstruction(*a).find("Your parent agent is root") != std::string::npos);
  CHECK(TransferInstruction(*noParent).find("Your parent agent") == std::string::npos);
  // Schema: Required ["agent_name"].
  CHECK(TransferToAgentTool::Schema().dump().find("\"required\":[\"agent_name\"]") != std::string::npos);
  (void)r3;
  CHECK_EXIT("adk_agent_transfer_test");
}
