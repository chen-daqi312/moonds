// runner_uc77.h — unit uc77548bb9c additions to the runner layer.
#pragma once
#include <any>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <unordered_set>
#include <vector>
#include "moonds/adk/agent.h"
#include "moonds/adk/event.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/adk/runner/runner.h"
#include "moonds/genai/types.h"
namespace moonds { namespace adk { namespace runner {
// Runner.lean: RunOptions — WithStateDelta, WithYieldUserMessage.
struct RunOptions { std::map<std::string,std::any> stateDelta; bool yieldUserMessage=false; };
using RunOption=std::function<void(RunOptions&)>;
inline RunOption WithStateDelta(std::map<std::string,std::any> d){return [d=std::move(d)](RunOptions&o){o.stateDelta=d;};}
inline RunOption WithYieldUserMessage(){return [](RunOptions&o){o.yieldUserMessage=true;};}
inline RunOptions ApplyRunOptions(const std::vector<RunOption>&opts){RunOptions o;for(const auto&fn:opts)fn(o);return o;}
// RunnerRunNode.lean: isLlmAgent, buildRunnerNode.
inline bool IsLlmAgent(const adk::Agent*a){return dynamic_cast<const adk::LLMAgent*>(a)!=nullptr;}
inline Result<std::string> BuildRunnerNode(const adk::Agent*a){if(!a)return Result<std::string>::Fail(GoError{"node runtime: agent cannot be nil"});return Result<std::string>::Ok(a->Name());}
// RunnerAgentNode.lean: inputToUserContent, answeredInterrupts.
inline std::shared_ptr<genai::Content> InputToUserContent(std::nullptr_t){return nullptr;}
inline std::shared_ptr<genai::Content> InputToUserContent(const std::string&s){if(s.empty())return nullptr;return std::make_shared<genai::Content>(genai::Content{"user",{s}});}
inline std::shared_ptr<genai::Content> InputToUserContent(std::shared_ptr<genai::Content>c){return c;}
inline std::vector<std::string> AnsweredInterrupts(const std::vector<std::shared_ptr<Event>>&evs,const std::vector<genai::FunctionResponse>&frs){if(evs.empty()||frs.empty())return{};std::unordered_set<std::string>lr;for(const auto&e:evs)for(const auto&id:e->LongRunningToolIDs)lr.insert(id);std::vector<std::string>r;for(const auto&fr:frs)if(!fr.id.empty()&&lr.count(fr.id))r.push_back(fr.id);return r;}
}}}
