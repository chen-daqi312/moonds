// Unit uf506b4edf5, module ConfigurableAgent (internal/configurable/configurable.go).
#include "check.h"
#include "moonds/adk/configurable/configurable.h"
using namespace moonds; using namespace moonds::adk;
namespace cf=moonds::adk::configurable; namespace la=moonds::adk::llmagent;
namespace {
std::shared_ptr<la::LLMAgent> Mk(const std::string& n)
{ la::Config c; c.Name=n; return la::New(c).value(); }
cf::llmAgentYAMLConfig Base() {
  cf::llmAgentYAMLConfig y;
  y.AgentClass="LlmAgent";
  y.Name="root";
  y.Description="desc";
  y.Model="gemini-2.5-flash";
  return y;
}
}
int main() {
  cf::codeConfig code{"fn",{{{"k","v"}}}};
  CHECK(code.Name=="fn" && code.Params.size()==1);
  cf::agentRefConfig bp{"a.yaml",std::nullopt}, bc{"",code};
  CHECK(!bp.ConfigPath.empty() && bc.Code.has_value());
  cf::ToolConfig tc{"search",{}}; CHECK(tc.Name=="search");
  auto y=Base(); y.AdditionalProperties["unk"]="kept";
  CHECK(y.AgentClass=="LlmAgent" && y.AdditionalProperties.at("unk")=="kept");
  cf::baseAgentConfig& b=y; CHECK(b.Name=="root");
  cf::Registry reg;
  auto bad=Base(); bad.Model="gpt-4o";
  auto r=cf::toLLMAgentConfig(bad,reg);
  CHECK(!r.ok() && r.error()->msg=="model gpt-4o is not supported");
  CHECK(cf::isGeminiModel("projects/p/models/gemini-pro") && !cf::isGeminiModel("claude"));
  reg.NewGeminiModel=[](const std::string&){ return Err{GoError{"no creds"}}; };
  r=cf::toLLMAgentConfig(Base(),reg);
  CHECK(!r.ok() && r.error()->msg=="failed to create model: no creds");
  reg.NewGeminiModel=[](const std::string&){ return Err{}; };
  int br=0;
  reg.LoadAgentConfig=[](const std::string& p){ return Result<std::shared_ptr<la::LLMAgent>>::Ok(Mk(p=="a.yaml"?"ffile":"other")); };
  reg.Agents["mk"]=[](const std::vector<cf::Args>&){ return Result<std::shared_ptr<la::LLMAgent>>::Ok(Mk("fcode")); };
  reg.Tools["search"]="google_search";
  reg.Toolsets["files"]={"read","write"};
  reg.BeforeCallbacks["log"]=[&br](agent::CallbackContext&){ ++br; return agent::CallbackResult{}; };
  reg.AfterCallbacks["post"]=[](agent::CallbackContext&){ return agent::CallbackResult{}; };
  auto full=Base(); full.Instruction="be nice";
  full.SubAgents={{"a.yaml",std::nullopt},{"",cf::codeConfig{"mk",{}}}};
  full.Tools={{"search",{}},{"files",{}}};
  full.BeforeAgentCallbacks={{"log",{}}};
  full.AfterAgentCallbacks={{"post",{}}};
  full.DisallowTransferToPeers=true; full.GenerateContentConfig="{\"t\":0}";
  r=cf::toLLMAgentConfig(full,reg); CHECK(r.ok());
  const la::Config& c=r.value();
  CHECK(c.Name=="root" && c.Description=="desc" && c.Instruction=="be nice");
  CHECK(c.SubAgents.size()==2 && c.SubAgents[0]->Name()=="ffile" && c.SubAgents[1]->Name()=="fcode");
  CHECK(c.Tools==(std::vector<std::string>{"google_search","read","write"}));
  CHECK(c.BeforeAgentCallbacks.size()==1 && c.AfterAgentCallbacks.size()==1);
  agent::CallbackContext cc; c.BeforeAgentCallbacks[0](cc); CHECK(br==1);
  CHECK(c.DisallowTransferToPeers && !c.DisallowTransferToParent);
  CHECK(c.GenerateContentConfig && *c.GenerateContentConfig=="{\"t\":0}");
  CHECK(la::New(c).ok());
  auto e1=Base(); e1.SubAgents={{"",std::nullopt}}; CHECK(!cf::toLLMAgentConfig(e1,reg).ok());
  auto e2=Base(); e2.Tools={{"nope",{}}};
  CHECK(cf::toLLMAgentConfig(e2,reg).error()->msg=="tool nope not found");
  auto e3=Base(); e3.BeforeAgentCallbacks={{"post",{}}};
  CHECK(cf::toLLMAgentConfig(e3,reg).error()->msg=="callback post is not a BeforeAgentCallback");
  auto e4=Base(); e4.AfterAgentCallbacks={{"log",{}}};
  CHECK(cf::toLLMAgentConfig(e4,reg).error()->msg=="callback log is not an AfterAgentCallback");
  CHECK_EXIT("configurable_agent");
}
