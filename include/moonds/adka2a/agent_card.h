// Port of server/adka2a/v2/agent_card.go: BuildAgentSkills and the helpers
// that describe an ADK agent tree as A2A agent-card skills.
#pragma once

#include <string>
#include <vector>

#include "moonds/a2a/a2a.h"
#include "moonds/adk/llm_agent.h"
#include "moonds/adk/workflow_agents.h"

namespace moonds {
namespace adka2a {

using adk::Agent;

// The type name and tag of a non-LLM agent.
inline std::string AgentTypeName(const Agent* a) {
  if (dynamic_cast<const adk::SequentialAgent*>(a)) return "sequential_workflow";
  if (dynamic_cast<const adk::ParallelAgent*>(a)) return "parallel_workflow";
  if (dynamic_cast<const adk::LoopAgent*>(a)) return "loop_workflow";
  return "custom_agent";
}

inline std::string DefaultAgentDescription(const Agent* a) {
  if (dynamic_cast<const adk::LLMAgent*>(a)) return "An LLM-based agent";
  if (dynamic_cast<const adk::SequentialAgent*>(a)) return "A sequential workflow agent";
  if (dynamic_cast<const adk::ParallelAgent*>(a)) return "A parallel workflow agent";
  if (dynamic_cast<const adk::LoopAgent*>(a)) return "A loop workflow agent";
  return "A custom agent";
}

namespace detail {
inline std::string SubDesc(const Agent* s) {
  std::string d = s->Description();
  return d.empty() ? "execute the " + s->Name() + " agent" : d;
}
inline std::string Join(const std::vector<std::string>& v, const std::string& sep) {
  std::string out;
  for (std::size_t i = 0; i < v.size(); ++i) out += (i ? sep : "") + v[i];
  return out;
}
}  // namespace detail

// "First, this agent will <d1>. Then, this agent will <d2>. Finally, ...".
inline std::string BuildSequentialAgentDescription(const Agent* a) {
  const auto& subs = adk::SubAgentsOf(a);
  std::vector<std::string> parts;
  for (std::size_t i = 0; i < subs.size(); ++i) {
    std::string d = detail::SubDesc(subs[i].get());
    if (i == 0) parts.push_back("First, this agent will " + d + ".");
    else if (i + 1 == subs.size()) parts.push_back("Finally, this agent will " + d + ".");
    else parts.push_back("Then, this agent will " + d + ".");
  }
  return detail::Join(parts, " ");
}

namespace detail {
inline std::string Enumerate(const Agent* a) {
  const auto& subs = adk::SubAgentsOf(a);
  std::string s;
  for (std::size_t i = 0; i < subs.size(); ++i) {
    std::string d = SubDesc(subs[i].get());
    if (i == 0) s = "This agent will " + d;
    else if (i + 1 == subs.size()) s += " and " + d;
    else s += ", " + d;
  }
  return s;
}
}  // namespace detail

inline std::string BuildParallelAgentDescription(const Agent* a) {
  if (adk::SubAgentsOf(a).empty()) return "";
  return detail::Enumerate(a) + " simultaneously.";
}

inline std::string BuildLoopAgentDescription(const adk::LoopAgent* a) {
  if (adk::SubAgentsOf(a).empty()) return "";
  std::string max = a->MaxIterations() ? std::to_string(a->MaxIterations()) : "unlimited";
  return detail::Enumerate(a) + " in a loop (max " + max + " iterations).";
}

// buildAgentDescription: the agent's own description (if any), then the
// type-specific description, joined with " "; the default when both are empty.
inline std::string BuildAgentDescription(const Agent* a) {
  std::vector<std::string> parts;
  if (!a->Description().empty()) parts.push_back(a->Description());
  if (!adk::SubAgentsOf(a).empty()) {
    std::string t;
    if (auto* l = dynamic_cast<const adk::LoopAgent*>(a)) t = BuildLoopAgentDescription(l);
    else if (dynamic_cast<const adk::ParallelAgent*>(a)) t = BuildParallelAgentDescription(a);
    else if (dynamic_cast<const adk::SequentialAgent*>(a)) t = BuildSequentialAgentDescription(a);
    if (!t.empty()) parts.push_back(t);
  }
  if (parts.empty()) return DefaultAgentDescription(a);
  return detail::Join(parts, " ");
}

// buildLLMAgentSkills: {ID: name, Name: "model", Tags: ["llm"]}, then one
// skill per tool {ID: "agent-tool", Name: tool, Tags: ["llm","tools"]}.
inline std::vector<a2a::AgentSkill> BuildLLMAgentSkills(const adk::LLMAgent* a) {
  std::vector<a2a::AgentSkill> out;
  out.push_back({a->Name(), "model", BuildAgentDescription(a), {"llm"}, {}});
  for (const auto& t : a->Tools()) {
    if (!t) continue;
    std::string d = t->Description();
    if (d.empty()) d = "Tool: " + t->Name();
    out.push_back({a->Name() + "-" + t->Name(), t->Name(), d, {"llm", "tools"}, {}});
  }
  return out;
}

// buildNonLLMAgentSkills: {ID: name, Name: type, Tags: [type]}, plus an
// orchestration skill when there are sub-agents.
inline std::vector<a2a::AgentSkill> BuildNonLLMAgentSkills(const Agent* a) {
  std::string type = AgentTypeName(a);
  std::vector<a2a::AgentSkill> out;
  out.push_back({a->Name(), type, BuildAgentDescription(a), {type}, {}});
  const auto& subs = adk::SubAgentsOf(a);
  if (!subs.empty()) {
    std::vector<std::string> descs;
    for (const auto& s : subs) descs.push_back(s->Description().empty() ? "No description" : s->Description());
    out.push_back({a->Name() + "-sub-agents", "sub-agents", "Orchestrates: " + detail::Join(descs, "; "),
                   {type, "orchestration"}, {}});
  }
  return out;
}

inline std::vector<a2a::AgentSkill> BuildPrimarySkills(const Agent* a) {
  if (auto* l = dynamic_cast<const adk::LLMAgent*>(a)) return BuildLLMAgentSkills(l);
  return BuildNonLLMAgentSkills(a);
}

// buildSubAgentSkills: each sub-agent's primary skills, renamed
// "sub_<id>" / "sub: <name>" and tagged "sub_agent:sub" first.
inline std::vector<a2a::AgentSkill> BuildSubAgentSkills(const Agent* a) {
  std::vector<a2a::AgentSkill> out;
  for (const auto& s : adk::SubAgentsOf(a)) {
    for (auto sk : BuildPrimarySkills(s.get())) {
      sk.ID = s->Name() + "_" + sk.ID;
      sk.Name = s->Name() + ": " + sk.Name;
      sk.Tags.insert(sk.Tags.begin(), "sub_agent:" + s->Name());
      out.push_back(std::move(sk));
    }
  }
  return out;
}

// BuildAgentSkills = buildPrimarySkills(agent) ++ buildSubAgentSkills(agent).
inline std::vector<a2a::AgentSkill> BuildAgentSkills(const Agent* a) {
  auto out = BuildPrimarySkills(a);
  for (auto& s : BuildSubAgentSkills(a)) out.push_back(std::move(s));
  return out;
}

}  // namespace adka2a
}  // namespace moonds
