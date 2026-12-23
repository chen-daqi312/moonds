// Port of agent/llmagent/llmagent.go (HEAD 9171bd6b): Mode, Config, New,
// installTaskTools, instruction templates, GlobalInstruction scoping,
// OutputSchema/OutputKey/IncludeContents.
#pragma once
#include <cctype>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>
#include "moonds/adk/agent_new.h"
#include "moonds/adk/base.h"
namespace moonds { namespace adk { namespace llmagent {
enum class Mode { Chat, Task, SingleTurn };
inline constexpr Mode ModeChat=Mode::Chat;
inline constexpr Mode ModeTask=Mode::Task;
inline constexpr Mode ModeSingleTurn=Mode::SingleTurn;
enum class IncludeContents { Unset, Default, None };
enum class AgentType { Unknown, TypeLLMAgent };
using State = std::map<std::string,std::string>;
using InstructionProvider = std::function<Result<std::string>(const State&)>;
inline const std::string FinishTaskTool="finish_task";
inline const std::string SingleTurnToolKind="single_turn";
inline const std::string TaskToolKind="task";
inline const std::string SetModelResponseTool="set_model_response";
class LLMAgent;
struct Config {
  std::string Name,Description,Model,Instruction,GlobalInstruction,OutputKey;
  std::vector<std::shared_ptr<LLMAgent>> SubAgents;
  Mode AgentMode=ModeChat;
  InstructionProvider InstructionProviderFn,GlobalInstructionProviderFn;
  std::optional<std::string> OutputSchema,GenerateContentConfig;
  IncludeContents Include=IncludeContents::Unset;
  std::vector<std::string> Tools;
  bool DisallowTransferToParent=false,DisallowTransferToPeers=false;
  std::vector<agent::BeforeAgentCallback> BeforeAgentCallbacks;
  std::vector<agent::AfterAgentCallback>  AfterAgentCallbacks;
};
struct InjectedTool {
  std::string Kind,Target;
  bool operator==(const InjectedTool& o) const { return Kind==o.Kind&&Target==o.Target; }
};
inline Result<std::string> injectState(const std::string& tmpl, const State& st) {
  std::string out; size_t i=0;
  while (i<tmpl.size()) {
    if (tmpl[i]=='{') {
      size_t cl=tmpl.find('}',i+1);
      if (cl!=std::string::npos) {
        std::string key=tmpl.substr(i+1,cl-i-1);
        bool opt=!key.empty()&&key.back()=='?'; if(opt)key.pop_back();
        bool id=!key.empty();
        for(char c:key) if(!std::isalnum((unsigned char)c)&&c!='_'&&c!=':') id=false;
        if(id){ auto it=st.find(key);
          if(it!=st.end()) out+=it->second;
          else if(!opt) return Result<std::string>::Fail(GoError{"context variable not found: `"+key+"`"});
          i=cl+1; continue; } } }
    out+=tmpl[i++]; }
  return Result<std::string>::Ok(out);
}
class LLMAgent {
 public:
  const Config& Cfg() const { return cfg_; }
  std::string Name() const { return cfg_.Name; }
  AgentType AgentTypeField() const { return at_; }
  AgentType RevealedAgentType() const { return it_; }
  const std::vector<InjectedTool>& TaskTools() const { return tt_; }
  LLMAgent* Parent() const { return par_; }
  const LLMAgent* Root() const { const LLMAgent* r=this; while(r->par_) r=r->par_; return r; }
  Result<std::string> ResolveInstruction(const State& st) const {
    if(cfg_.InstructionProviderFn) return cfg_.InstructionProviderFn(st);
    return injectState(cfg_.Instruction,st); }
  Result<std::string> ResolveGlobalInstruction(const State& st) const {
    const Config& rc=Root()->cfg_;
    if(rc.GlobalInstructionProviderFn) return rc.GlobalInstructionProviderFn(st);
    return injectState(rc.GlobalInstruction,st); }
  std::vector<std::string> RequestTools() const {
    std::vector<std::string> t=cfg_.Tools;
    for(const auto& i:tt_) t.push_back(i.Kind==FinishTaskTool?i.Kind:i.Kind+":"+i.Target);
    if(cfg_.OutputSchema) t.push_back(SetModelResponseTool);
    return t;
  }
  bool StoreOutput(State& st, const std::string& o) const {
    if(cfg_.OutputKey.empty()) return false;
    st[cfg_.OutputKey]=o;
    return true;
  }
  bool SingleTurnSeesHistory() const { return cfg_.Include==IncludeContents::Default; }
 private:
  friend Result<std::shared_ptr<LLMAgent>> New(const Config&);
  friend Err installTaskTools(LLMAgent&);
  Config cfg_; AgentType at_=AgentType::Unknown,it_=AgentType::Unknown;
  std::vector<InjectedTool> tt_; LLMAgent* par_=nullptr;
};
inline Err installTaskTools(LLMAgent& a) {
  std::vector<InjectedTool> t;
  if(a.cfg_.AgentMode==ModeTask) t.push_back({FinishTaskTool,""});
  for(const auto& s : a.cfg_.SubAgents) {
    if(!s) return GoError{"agent \""+a.cfg_.Name+"\": nil sub-agent"};
    switch(s->cfg_.AgentMode) {
      case Mode::SingleTurn: t.push_back({SingleTurnToolKind,s->Name()}); break;
      case Mode::Task:       t.push_back({TaskToolKind,s->Name()}); break;
      case Mode::Chat: break; } }
  a.tt_=std::move(t); return std::nullopt;
}
inline Result<std::shared_ptr<LLMAgent>> New(const Config& cfg) {
  if(cfg.Name.empty()) return Result<std::shared_ptr<LLMAgent>>::Fail(GoError{"agent name must not be empty"});
  if(cfg.Name=="user") return Result<std::shared_ptr<LLMAgent>>::Fail(GoError{"agent name \"user\" is reserved for end-user input"});
  auto a=std::shared_ptr<LLMAgent>(new LLMAgent());
  a->cfg_=cfg;
  a->cfg_.BeforeAgentCallbacks=std::vector<agent::BeforeAgentCallback>(cfg.BeforeAgentCallbacks);
  a->cfg_.AfterAgentCallbacks=std::vector<agent::AfterAgentCallback>(cfg.AfterAgentCallbacks);
  a->at_=a->it_=AgentType::TypeLLMAgent;
  if(auto e=installTaskTools(*a)) return Result<std::shared_ptr<LLMAgent>>::Fail(*e);
  for(const auto& s:a->cfg_.SubAgents) s->par_=a.get();
  return Result<std::shared_ptr<LLMAgent>>::Ok(a);
}
} } }
