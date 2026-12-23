// Port of agent/agent_transfer.go: the transfer_to_agent tool and the
// AutoFlow / SingleFlow transfer targets of an LLMAgent.
#pragma once

#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "moonds/adk/llm_agent.h"
#include "moonds/jsonschema/json.h"

namespace moonds {
namespace adk {

// SingleFlow: transfer to parent and to peers disallowed and no sub-agents,
// so the agent has no transfer target at all.
inline bool IsSingleFlow(const LLMAgent& a) {
  return a.DisallowTransferToParent() && a.DisallowTransferToPeers() && a.SubAgents().empty();
}

// Whether `a` runs with AutoFlow: an LLMAgent that is not SingleFlow.
inline bool UsesAutoFlow(const Agent* a) {
  auto* l = dynamic_cast<const LLMAgent*>(a);
  return l && !IsSingleFlow(*l);
}

// transferTarget: the agents `a` may transfer to, in this order:
//  1. its sub-agents (always);
//  2. its parent, unless DisallowTransferToParent;
//  3. its peers (the parent's other sub-agents), only when the parent uses
//     AutoFlow and DisallowTransferToPeers is false.
inline std::vector<Agent*> TransferTargets(const LLMAgent& a) {
  std::vector<Agent*> t;
  for (const auto& s : a.SubAgents()) t.push_back(s.get());
  Agent* parent = a.ParentAgent();
  if (!a.DisallowTransferToParent() && parent) t.push_back(parent);
  if (!a.DisallowTransferToPeers() && parent && UsesAutoFlow(parent)) {
    for (const auto& peer : SubAgentsOf(parent))
      if (peer.get() != &a) t.push_back(peer.get());
  }
  return t;
}

// The parent the transfer prompt shows: nil when transfer to the parent is
// disallowed, the actual parent otherwise.
inline Agent* PromptParentField(const LLMAgent& a) {
  return a.DisallowTransferToParent() ? nullptr : a.ParentAgent();
}

// The transfer instruction appended to the system instruction: every target
// with its description, and the parent line only when PromptParentField is set.
inline std::string TransferInstruction(const LLMAgent& a) {
  std::string s = "You have a list of other agents to transfer to:\n";
  for (Agent* t : TransferTargets(a)) {
    if (t == a.ParentAgent()) continue;
    s += "\nAgent name: " + t->Name() + "\nAgent description: " + t->Description() + "\n";
  }
  s += "\nIf you are the best to answer the question according to your description, you can answer it.\n"
       "If another agent is better for answering the question according to its description, call "
       "`transfer_to_agent` function to transfer the question to that agent.\n";
  if (Agent* p = PromptParentField(a))
    s += "\nYour parent agent is " + p->Name() +
         ". If neither the other agents nor you are best for answering the question according to the "
         "descriptions, transfer to your parent agent.\n";
  return s;
}

// The arguments of a function call; nullopt is a nil map (no arguments).
using ToolArgs = std::optional<std::map<std::string, std::string>>;

// fmt's %v of a map[string]any: "map[k1:v1 k2:v2]" with keys sorted.
inline std::string GoMapString(const std::map<std::string, std::string>& m) {
  std::string s = "map[";
  bool first = true;
  for (const auto& kv : m) {
    if (!first) s += " ";
    first = false;
    s += kv.first + ":" + kv.second;
  }
  return s + "]";
}

// type transferToAgentTool struct.
class TransferToAgentTool : public Tool {
 public:
  static constexpr const char* kName = "transfer_to_agent";
  std::string Name() const override { return kName; }
  std::string Description() const override {
    return "Transfer the question to another agent. This tool hands off control to another agent when it's "
           "more suitable to answer the user's question according to the agent's description.";
  }
  // ProcessRequest appends the tool to the LLM request's tools, keeping the
  // tools already declared.
  Err ProcessRequest(Context&, ToolContext*, LLMRequest* req) override {
    if (!req) return MakeErr("transfer_to_agent: nil request");
    if (!req->GenerateConfig) req->GenerateConfig = std::make_shared<genai::GenerateContentConfig>();
    req->GenerateConfig->tools.push_back(Name());
    return std::nullopt;
  }
  // The declaration's parameter schema: object with string agent_name,
  // Required: ["agent_name"].
  static jsonschema::Value Schema() {
    auto prop = jsonschema::Value::object();
    prop.set("type", jsonschema::Value(std::string("string")));
    prop.set("description", jsonschema::Value(std::string("the agent name to transfer to")));
    auto props = jsonschema::Value::object();
    props.set("agent_name", prop);
    auto req = jsonschema::Value::array();
    req.as_array().push_back(jsonschema::Value(std::string("agent_name")));
    auto s = jsonschema::Value::object();
    s.set("type", jsonschema::Value(std::string("object")));
    s.set("properties", props);
    s.set("required", req);
    return s;
  }
  // Run: no arguments → "missing argument"; empty or absent agent_name →
  // "empty agent_name: <args>"; otherwise records TransferToAgent = name on
  // the call's event actions and returns the name.
  Result<std::string> Run(ToolContext* tc, const ToolArgs& args) const {
    if (!args) return Result<std::string>::Fail(GoError{"missing argument"});
    auto it = args->find("agent_name");
    if (it == args->end() || it->second.empty())
      return Result<std::string>::Fail(GoError{"empty agent_name: " + GoMapString(*args)});
    if (tc) {
      EventAction act;
      act.TransferToAgent = it->second;
      tc->Record(std::move(act));
    }
    return Result<std::string>::Ok(it->second);
  }
};

}  // namespace adk
}  // namespace moonds
