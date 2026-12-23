// Port of internal/configurable/configurable.go (HEAD 9171bd6b):
// config structs and toLLMAgentConfig (Gemini guard, model error wrap,
// sub-agent/tool/toolset/callback resolution with type-checking).
#pragma once
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>
#include "moonds/adk/base.h"
#include "moonds/adk/llmagent/llmagent.h"
namespace moonds { namespace adk { namespace configurable {
using Args = std::map<std::string,std::string>;
struct codeConfig { std::string Name; std::vector<Args> Params; };
struct agentRefConfig { std::string ConfigPath; std::optional<codeConfig> Code; };
struct ToolConfig { std::string Name; Args ArgsMap; };
struct baseAgentConfig {
  std::string AgentClass,Name,Description,ConfigPath;
  std::vector<agentRefConfig> SubAgents;
  std::vector<codeConfig> BeforeAgentCallbacks,AfterAgentCallbacks;
  std::map<std::string,std::string> AdditionalProperties;
};
struct llmAgentYAMLConfig : baseAgentConfig {
  std::string Model,Instruction;
  std::vector<ToolConfig> Tools;
  bool DisallowTransferToPeers=false,DisallowTransferToParent=false;
  std::optional<std::string> GenerateContentConfig;
};
struct Registry {
  std::function<Err(const std::string&)> NewGeminiModel=[](const std::string&){ return Err{}; };
  std::function<Result<std::shared_ptr<llmagent::LLMAgent>>(const std::string&)> LoadAgentConfig;
  std::map<std::string,std::function<Result<std::shared_ptr<llmagent::LLMAgent>>(const std::vector<Args>&)>> Agents;
  std::map<std::string,std::string> Tools;
  std::map<std::string,std::vector<std::string>> Toolsets;
  std::map<std::string,agent::BeforeAgentCallback> BeforeCallbacks;
  std::map<std::string,agent::AfterAgentCallback> AfterCallbacks;
};
inline bool isGeminiModel(const std::string& m) {
  auto s=m; auto sl=s.rfind('/'); if(sl!=std::string::npos) s=s.substr(sl+1);
  return s.rfind("gemini",0)==0;
}
inline Result<llmagent::Config> toLLMAgentConfig(
    const llmAgentYAMLConfig& y, const Registry& reg) {
  using R=Result<llmagent::Config>;
  if(!isGeminiModel(y.Model)) return R::Fail(GoError{"model "+y.Model+" is not supported"});
  if(auto e=reg.NewGeminiModel(y.Model)) return R::Fail(GoError{"failed to create model: "+e->msg});
  llmagent::Config c;
  c.Name=y.Name; c.Description=y.Description; c.Model=y.Model;
  c.Instruction=y.Instruction; c.DisallowTransferToPeers=y.DisallowTransferToPeers;
  c.DisallowTransferToParent=y.DisallowTransferToParent; c.GenerateContentConfig=y.GenerateContentConfig;
  for(const auto& ref:y.SubAgents) {
    Result<std::shared_ptr<llmagent::LLMAgent>> sub=Result<std::shared_ptr<llmagent::LLMAgent>>::Fail(GoError{""});
    if(!ref.ConfigPath.empty()) {
      if(!reg.LoadAgentConfig) return R::Fail(GoError{"cannot load sub-agent "+ref.ConfigPath+": no loader"});
      sub=reg.LoadAgentConfig(ref.ConfigPath);
    } else if(ref.Code) {
      auto it=reg.Agents.find(ref.Code->Name);
      if(it==reg.Agents.end()) return R::Fail(GoError{"sub-agent "+ref.Code->Name+" not found"});
      sub=it->second(ref.Code->Params);
    } else return R::Fail(GoError{"sub-agent of "+y.Name+" has neither config_path nor code"});
    if(!sub.ok()) return R::Fail(GoError{"failed to resolve sub-agent: "+sub.error()->msg});
    c.SubAgents.push_back(sub.value());
  }
  for(const auto& t:y.Tools) {
    if(auto it=reg.Tools.find(t.Name);it!=reg.Tools.end()) c.Tools.push_back(it->second);
    else if(auto ts=reg.Toolsets.find(t.Name);ts!=reg.Toolsets.end())
      c.Tools.insert(c.Tools.end(),ts->second.begin(),ts->second.end());
    else return R::Fail(GoError{"tool "+t.Name+" not found"});
  }
  for(const auto& cb:y.BeforeAgentCallbacks) {
    auto it=reg.BeforeCallbacks.find(cb.Name);
    if(it==reg.BeforeCallbacks.end()) {
      if(reg.AfterCallbacks.count(cb.Name)) return R::Fail(GoError{"callback "+cb.Name+" is not a BeforeAgentCallback"});
      return R::Fail(GoError{"callback "+cb.Name+" not found"});
    } c.BeforeAgentCallbacks.push_back(it->second);
  }
  for(const auto& cb:y.AfterAgentCallbacks) {
    auto it=reg.AfterCallbacks.find(cb.Name);
    if(it==reg.AfterCallbacks.end()) {
      if(reg.BeforeCallbacks.count(cb.Name)) return R::Fail(GoError{"callback "+cb.Name+" is not an AfterAgentCallback"});
      return R::Fail(GoError{"callback "+cb.Name+" not found"});
    } c.AfterAgentCallbacks.push_back(it->second);
  }
  return R::Ok(std::move(c));
}
} } }
