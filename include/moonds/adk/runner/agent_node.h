// Port of runner/agent_node.go: newAgentNode, runAgentNodeBody,
// answeredInterrupts, resumeUserContent, newAgentContext, inputToUserContent.
#pragma once
#include <functional>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

#include "moonds/adk/agent.h"
#include "moonds/adk/event.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/genai/types.h"

namespace moonds {
namespace adk {
namespace runner {

// genai.Part / genai.Content as the node runtime sees them: a part carries
// text or a function response.
struct NodePart {
  std::string Text;
  std::shared_ptr<genai::FunctionResponse> FunctionResponse;
};
struct NodeContent {
  std::string Role;
  std::vector<std::shared_ptr<NodePart>> Parts;
};

// workflow.Node wrapping an agent.
struct AgentNode {
  std::string Name;
  adk::Agent* Agent = nullptr;
  // The agent's Run already emits a span, so the engine must not add one.
  bool EmitsOwnSpan = false;
  // Set only for LLM agents; otherwise the engine default applies.
  std::optional<bool> RerunOnResume;
};

// newAgentNode wraps any agent as a dynamic workflow node named a.Name().
inline AgentNode NewAgentNode(adk::Agent* a) {
  AgentNode n;
  n.Name = a->Name();
  n.Agent = a;
  n.EmitsOwnSpan = true;
  if (dynamic_cast<const LLMAgent*>(a)) n.RerunOnResume = true;
  return n;
}

// The node's effective rerun-on-resume policy given the engine default.
inline bool RerunsOnResume(const AgentNode& n, bool engineDefault) { return n.RerunOnResume.value_or(engineDefault); }

// answeredInterrupts: ids of the function responses in userContent that
// answer a long-running call recorded in the session. Nil session -> nil.
inline std::set<std::string> AnsweredInterrupts(const std::vector<std::shared_ptr<Event>>* session,
                                                const NodeContent* userContent) {
  if (!session || !userContent) return {};
  std::vector<std::string> frIDs;
  for (const auto& p : userContent->Parts)
    if (p && p->FunctionResponse) frIDs.push_back(p->FunctionResponse->id);
  if (frIDs.empty()) return {};
  std::set<std::string> longRunning;
  for (const auto& e : *session)
    if (e) longRunning.insert(e->LongRunningToolIDs.begin(), e->LongRunningToolIDs.end());
  std::set<std::string> out;
  for (const auto& id : frIDs)
    if (longRunning.count(id)) out.insert(id);
  return out;
}

// resumeUserContent keeps only the parts whose function response id is in
// resolved; nil when nothing survives. The role is kept.
inline std::shared_ptr<NodeContent> ResumeUserContent(const NodeContent* uc, const std::set<std::string>& resolved) {
  if (!uc) return nullptr;
  auto out = std::make_shared<NodeContent>();
  out->Role = uc->Role;
  for (const auto& p : uc->Parts) {
    if (!p || !p->FunctionResponse) continue;
    if (resolved.count(p->FunctionResponse->id)) out->Parts.push_back(p);
  }
  if (out->Parts.empty()) return nullptr;
  return out;
}

// The workflow node context an agent runs under.
struct NodeContext {
  adk::Agent* Agent = nullptr;
  std::shared_ptr<NodeContent> UserContent;
  std::string Path;
  std::string RunID;
  std::vector<std::string> OutputForAncestors;
  std::shared_ptr<void> SubScheduler;
};

// The fields a WithDelta may override; anything absent is carried over.
// SubScheduler is deliberately not part of a delta.
struct NodeContextDelta {
  std::optional<adk::Agent*> Agent;
  std::optional<std::shared_ptr<NodeContent>> UserContent;
  std::optional<std::string> Path;
  std::optional<std::string> RunID;
  std::optional<std::vector<std::string>> OutputForAncestors;
};

inline NodeContext WithDelta(const NodeContext& parent, const NodeContextDelta& d) {
  NodeContext c = parent;
  if (d.Agent) c.Agent = *d.Agent;
  if (d.UserContent) c.UserContent = *d.UserContent;
  if (d.Path) c.Path = *d.Path;
  if (d.RunID) c.RunID = *d.RunID;
  if (d.OutputForAncestors) c.OutputForAncestors = *d.OutputForAncestors;
  return c;
}

// newAgentContext: Agent and UserContent overridden; Path, RunID and
// OutputForAncestors reset; SubScheduler carried over.
inline NodeContext NewAgentContext(const NodeContext& parent, adk::Agent* a, std::shared_ptr<NodeContent> uc) {
  NodeContextDelta d;
  d.Agent = a;
  d.UserContent = std::move(uc);
  d.Path = std::string();
  d.RunID = std::string();
  d.OutputForAncestors = std::vector<std::string>();
  return WithDelta(parent, d);
}

// Any other node input: a value with its json.Marshal (nullopt on error).
struct JSONValue {
  std::function<std::optional<std::string>()> Marshal;
};
// A node input: nil, *genai.Content, string or any other value.
using NodeInput = std::variant<std::monostate, std::shared_ptr<NodeContent>, std::string, JSONValue>;

inline std::shared_ptr<NodeContent> UserText(std::string s) {
  auto c = std::make_shared<NodeContent>();
  c->Role = "user";
  c->Parts.push_back(std::make_shared<NodePart>(NodePart{std::move(s), nullptr}));
  return c;
}

// inputToUserContent.
inline std::shared_ptr<NodeContent> InputToNodeContent(const NodeInput& in) {
  if (std::holds_alternative<std::monostate>(in)) return nullptr;
  if (auto* c = std::get_if<std::shared_ptr<NodeContent>>(&in)) return *c;
  if (auto* s = std::get_if<std::string>(&in)) return s->empty() ? nullptr : UserText(*s);
  const auto& v = std::get<JSONValue>(in);
  auto js = v.Marshal ? v.Marshal() : std::nullopt;
  if (!js) return nullptr;
  return UserText(*js);
}

enum class AgentBodyKind { kLlm, kGeneric };

// What runAgentNodeBody decided for one activation.
struct AgentNodeActivation {
  bool Resume = false;
  std::set<std::string> Resolved;
  AgentBodyKind Body = AgentBodyKind::kGeneric;
  NodeInput NodeInputValue;
  NodeContext Context;
};

// The genai content the agent receives (text of each node part).
inline std::shared_ptr<genai::Content> ToGenai(const std::shared_ptr<NodeContent>& c) {
  if (!c) return nullptr;
  auto g = std::make_shared<genai::Content>();
  g->role = c->Role;
  for (const auto& p : c->Parts)
    if (p) g->parts.push_back(p->FunctionResponse ? p->FunctionResponse->response : p->Text);
  return g;
}

// runAgentNodeBody: resume when the user content answers a recorded
// long-running call. On resume the original input is NOT fed again (that
// would loop) and only the answering parts reach the agent. LLM agents take
// the LLM body, every other agent the generic body, which forwards the
// agent's events verbatim.
inline Result<EventStream> RunAgentNodeBody(Context& ctx, const AgentNode& node, const NodeContext& parent,
                                            const std::vector<std::shared_ptr<Event>>* session,
                                            const NodeContent* userContent, NodeInput input,
                                            AgentNodeActivation* trace = nullptr) {
  AgentNodeActivation act;
  act.Resolved = AnsweredInterrupts(session, userContent);
  act.Resume = !act.Resolved.empty();
  act.Body = dynamic_cast<const LLMAgent*>(node.Agent) ? AgentBodyKind::kLlm : AgentBodyKind::kGeneric;
  std::shared_ptr<NodeContent> uc;
  if (act.Resume) {
    act.NodeInputValue = std::monostate{};
    uc = ResumeUserContent(userContent, act.Resolved);
  } else {
    act.NodeInputValue = std::move(input);
    uc = InputToNodeContent(act.NodeInputValue);
  }
  act.Context = NewAgentContext(parent, node.Agent, uc);
  InvocationContext ic;
  ic.Agent = node.Agent;
  ic.Branch = node.Name;
  ic.UserContent = ToGenai(uc);
  auto out = node.Agent->Run(ctx, &ic);
  if (trace) *trace = std::move(act);
  return out;
}

}  // namespace runner
}  // namespace adk
}  // namespace moonds
