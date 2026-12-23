// LLMAgent (agent/llm_agent.go): Name, Description, Run and the agent tree.
#include "moonds/adk/llm_agent.h"

#include "check.h"

using namespace moonds;
using namespace moonds::adk;

namespace {
class FakeModel : public Model {
 public:
  std::vector<std::string> seenTools;
  std::string seenInstruction;
  bool seenStream = false;
  std::string Name() const override { return "fake"; }
  Result<LLMResponseStream> GenerateContent(Context&, LLMRequest* req, bool stream) override {
    seenStream = stream;
    if (req->GenerateConfig) {
      seenTools = req->GenerateConfig->tools;
      seenInstruction = req->GenerateConfig->system_instruction;
    }
    auto a = std::make_shared<LLMResponse>();
    a->Partial = true;
    auto b = std::make_shared<LLMResponse>();
    b->TurnComplete = true;
    return Result<LLMResponseStream>::Ok(LLMResponseStream::FromPairs({{a, std::nullopt}, {b, std::nullopt}}));
  }
};
class DeclTool : public Tool {
 public:
  std::string Name() const override { return "lookup"; }
  std::string Description() const override { return "looks up"; }
  Err ProcessRequest(Context&, ToolContext*, LLMRequest* req) override {
    req->GenerateConfig->tools.push_back(Name());
    return std::nullopt;
  }
};
}  // namespace

int main() {
  FakeModel m;
  auto child = LLMAgent::New({"child", "helps", &m, "", {}, {}, false, false});
  auto root = LLMAgent::New({"root", "the root", &m, "be nice", {std::make_shared<DeclTool>()}, {child}, false, false});
  // Name / Description.
  CHECK(root->Name() == "root");
  CHECK(root->Description() == "the root");
  // Tree: the sub-agent's parent is the adopter.
  CHECK(SubAgentsOf(root.get()).size() == 1);
  CHECK(ParentOf(child.get()) == root.get());
  CHECK(ParentOf(root.get()) == nullptr);
  // Run: one event per model response, authored by the agent.
  Context ctx;
  InvocationContext ic;
  ic.InvocationID = "inv-1";
  ic.Branch = "root";
  auto res = root->Run(ctx, &ic);
  CHECK(res.ok());
  auto drained = Drain(res.value());
  CHECK(!drained.second);
  CHECK(drained.first.size() == 2);
  for (auto& e : drained.first) {
    CHECK(e->Author == "root");
    CHECK(e->InvocationID == "inv-1");
    CHECK(e->Branch == "root");
  }
  CHECK(drained.first[1]->LLMResponse->TurnComplete);
  CHECK(m.seenTools == std::vector<std::string>{"lookup"});
  CHECK(m.seenInstruction == "be nice");
  CHECK(!m.seenStream);
  // Without a model, Run fails.
  auto nomodel = LLMAgent::New({"x", "", nullptr, "", {}, {}, false, false});
  CHECK(!nomodel->Run(ctx, &ic).ok());
  // A cancelled context fails.
  Context cancelled{true};
  CHECK(!root->Run(cancelled, &ic).ok());
  CHECK_EXIT("adk_llm_agent_test");
}
