// Unit uf506b4edf5, module LLMAgentConfig (agent/llmagent/llmagent.go).
#include "check.h"
#include "moonds/adk/llmagent/llmagent.h"
using namespace moonds; using namespace moonds::adk;
namespace la = moonds::adk::llmagent;
namespace {
std::shared_ptr<la::LLMAgent> Mk(const std::string& n, la::Mode m=la::ModeChat,
    std::vector<std::shared_ptr<la::LLMAgent>> s={}) {
  la::Config c; c.Name=n; c.AgentMode=m; c.SubAgents=std::move(s); return la::New(c).value();
}
}
int main() {
  CHECK(la::Config{}.AgentMode==la::ModeChat);
  CHECK(la::ModeChat!=la::ModeTask && la::ModeChat!=la::ModeSingleTurn && la::ModeTask!=la::ModeSingleTurn);
  CHECK(!la::New(la::Config{}).ok());
  la::Config u; u.Name="user"; CHECK(!la::New(u).ok());
  auto a=Mk("a");
  CHECK(a->AgentTypeField()==la::AgentType::TypeLLMAgent && a->RevealedAgentType()==la::AgentType::TypeLLMAgent);
  auto st=Mk("st",la::ModeSingleTurn),tk=Mk("tk",la::ModeTask),ch=Mk("ch");
  CHECK(tk->TaskTools()==std::vector<la::InjectedTool>{{"finish_task",""}});
  CHECK(st->TaskTools().empty() && ch->TaskTools().empty());
  auto p=Mk("p",la::ModeChat,{st,tk,ch});
  CHECK(p->TaskTools()==(std::vector<la::InjectedTool>{{"single_turn","st"},{"task","tk"}}));
  CHECK(st->Parent()==p.get() && ch->Parent()==p.get());
  la::Config bad; bad.Name="p"; bad.SubAgents={nullptr}; CHECK(!la::New(bad).ok());
  la::Config ic; ic.Name="i"; ic.Instruction="Hi {user_name}, p={p?}. {not a key}";
  auto ia=la::New(ic).value();
  auto r=ia->ResolveInstruction({{"user_name","Ann"}});
  CHECK(r.ok() && r.value()=="Hi Ann, p=. {not a key}");
  CHECK(!la::New([]{la::Config c;c.Name="x";c.Instruction="{need}";return c;}()).value()->ResolveInstruction({}).ok());
  ic.InstructionProviderFn=[](const la::State&){ return Result<std::string>::Ok("from provider"); };
  CHECK(la::New(ic).value()->ResolveInstruction({}).value()=="from provider");
  la::Config lc; lc.Name="leaf"; lc.GlobalInstruction="LEAF";
  auto lf=la::New(lc).value();
  la::Config rc; rc.Name="root"; rc.GlobalInstruction="Be {tone}."; rc.SubAgents={lf};
  auto ro=la::New(rc).value();
  CHECK(ro->ResolveGlobalInstruction({{"tone","brief"}}).value()=="Be brief.");
  CHECK(lf->ResolveGlobalInstruction({{"tone","brief"}}).value()=="Be brief.");
  rc.GlobalInstructionProviderFn=[](const la::State&){ return Result<std::string>::Ok("G"); };
  rc.SubAgents={la::New(lc).value()}; auto r2=la::New(rc).value();
  CHECK(r2->Cfg().SubAgents[0]->ResolveGlobalInstruction({}).value()=="G");
  la::Config os; os.Name="o"; os.Tools={"search"};
  CHECK(la::New(os).value()->RequestTools()==std::vector<std::string>{"search"});
  os.OutputSchema=R"({"type":"object"})";
  CHECK(la::New(os).value()->RequestTools()==(std::vector<std::string>{"search","set_model_response"}));
  la::State s; CHECK(!=a->StoreOutput(s,"x") && s.empty());
  os.OutputKey="answer";
  CHECK(la::New(os).value()->StoreOutput(s,"42") && s.at("answer")=="42");
  la::Config cb; cb.Name="cb";
  cb.BeforeAgentCallbacks.push_back([](agent::CallbackContext&){ return agent::CallbackResult{}; });
  auto cba=la::New(cb).value();
  cb.BeforeAgentCallbacks.push_back([](agent::CallbackContext&){ return agent::CallbackResult{}; });
  CHECK(cba->Cfg().BeforeAgentCallbacks.size()==1);
  CHECK(!a->SingleTurnSeesHistory());
  la::Config in; in.Name="in"; in.Include=la::IncludeContents::Default;
  CHECK(la::New(in).value()->SingleTurnSeesHistory());
  CHECK_EXIT("llmagent_config");
}
