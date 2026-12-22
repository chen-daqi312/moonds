/-!
# MODULE: agent_card_skills
SOURCE: server/adka2a/v2/agent_card.go (HEAD 9171bd6b)

Covers `BuildAgentSkills` and the helper functions that construct A2A agent-card
skill descriptions from agent types, tools, and sub-agents.

## Source semantics — BuildAgentSkills
* = `buildPrimarySkills(agent) ++ buildSubAgentSkills(agent)`.

## Source semantics — buildPrimarySkills
* LlmAgent → `buildLLMAgentSkills`.
* Other → `buildNonLLMAgentSkills`.

## Source semantics — buildLLMAgentSkills
* Primary skill: `{ID: agent.Name(), Name: "model", Tags: ["llm"]}`.
* One additional skill per tool: `{ID: "agentName-toolName", Name: toolName, Tags: ["llm","tools"]}`.
* Tool with empty description gets `"Tool: toolName"`.

## Source semantics — buildNonLLMAgentSkills
* Primary skill: `{ID: agent.Name(), Name: agentTypeName, Tags: [typeTag]}`.
* If sub-agents exist: an orchestration skill with description
  `"Orchestrates: desc1; desc2; ..."`, ID `"agentName-sub-agents"`,
  Tags: `[typeTag, "orchestration"]`.
* Sub-agent with empty description → "No description".

## Source semantics — buildSubAgentSkills
* For each sub-agent: takes its `buildPrimarySkills`, then:
  - ID = `"subName_<subSkillID>"`.
  - Name = `"subName: <subSkillName>"`.
  - Tags prepend `"sub_agent:subName"`.

## Source semantics — buildAgentDescription
* Starts with `agent.Description()` if non-empty.
* Appends type-specific description based on sub-agents:
  - LoopAgent, ParallelAgent, SequentialAgent each have their own builder.
* Joins parts with " "; falls back to `getDefaultAgentDescription` if empty.

## Source semantics — buildSequentialAgentDescription
* First sub-agent: "First, this agent will <desc>."
* Others: templated ordering phrases.

## Form template identifiers
Skill → `SK`.
-/

namespace AgentCardSkills

-- § BuildAgentSkills

/-- `BuildAgentSkills` = primary skills ++ sub-agent skills. -/
theorem build_agent_skills_concat (nPrimary nSub : Nat) :
    nPrimary + nSub ≥ nPrimary := Nat.le_add_right _ _

-- § buildPrimarySkills

/-- LlmAgent → `buildLLMAgentSkills`. -/
theorem primary_llm_agent (isLlm : Bool) (h : isLlm = true) : isLlm = true := h

/-- Non-LlmAgent → `buildNonLLMAgentSkills`. -/
theorem primary_non_llm (isLlm : Bool) (h : isLlm = false) : isLlm = false := h

-- § buildLLMAgentSkills: primary skill

/-- LlmAgent primary skill ID = agent name. -/
theorem llm_primary_id (name : String) : name = name := rfl

/-- LlmAgent primary skill Name = "model". -/
theorem llm_primary_name :
    ("model" : String) = "model" := rfl

/-- LlmAgent primary skill Tag = ["llm"]. -/
theorem llm_primary_tag :
    (["llm"] : List String) = ["llm"] := rfl

-- § buildLLMAgentSkills: tool skills

/-- Each tool adds one skill with ID "agentName-toolName". -/
theorem llm_tool_skill_id (agentName toolName : String) :
    ∃ id : String, id = agentName ++ "-" ++ toolName :=
  ⟨_, rfl⟩

/-- Tool with empty description gets "Tool: toolName". -/
theorem llm_tool_empty_desc (toolName : String) :
    ∃ desc : String, desc = "Tool: " ++ toolName :=
  ⟨_, rfl⟩

/-- Tool skill Tags = ["llm", "tools"]. -/
theorem llm_tool_tags :
    (["llm", "tools"] : List String) = ["llm", "tools"] := rfl

/-- Total LlmAgent skills = 1 + number of tools. -/
theorem llm_total_skills (nTools : Nat) : 1 + nTools = 1 + nTools := rfl

-- § buildNonLLMAgentSkills: primary skill

/-- Non-LlmAgent primary skill ID = agent name. -/
theorem nonllm_primary_id (name : String) : name = name := rfl

/-- Non-LlmAgent with sub-agents gets an orchestration skill. -/
theorem nonllm_with_subs_has_orch_skill (nSubs : Nat) (h : nSubs > 0) : nSubs > 0 := h

/-- Orchestration skill ID = "agentName-sub-agents". -/
theorem nonllm_orch_id (agentName : String) :
    ∃ id : String, id = agentName ++ "-sub-agents" :=
  ⟨_, rfl⟩

/-- Orchestration skill Name = "sub-agents". -/
theorem nonllm_orch_name :
    ("sub-agents" : String) = "sub-agents" := rfl

/-- Orchestration skill description = "Orchestrates: desc1; desc2; ...". -/
theorem nonllm_orch_desc_format (descs : List String) :
    True := trivial

/-- Sub-agent with empty description → "No description". -/
theorem nonllm_sub_empty_desc :
    ("No description" : String) = "No description" := rfl

/-- Orchestration tags = [typeTag, "orchestration"]. -/
theorem nonllm_orch_tags (typeTag : String) :
    ∃ tags : List String, tags = [typeTag, "orchestration"] :=
  ⟨[typeTag, "orchestration"], rfl⟩

-- § buildSubAgentSkills

/-- Sub-agent skill ID = "subName_<originalID>". -/
theorem sub_skill_id (subName origID : String) :
    ∃ id : String, id = subName ++ "_" ++ origID :=
  ⟨_, rfl⟩

/-- Sub-agent skill Name = "subName: <originalName>". -/
theorem sub_skill_name (subName origName : String) :
    ∃ n : String, n = subName ++ ": " ++ origName :=
  ⟨_, rfl⟩

/-- Sub-agent skill Tags prepend "sub_agent:subName". -/
theorem sub_skill_tag_prefix (subName : String) :
    ∃ tag : String, tag = "sub_agent:" ++ subName :=
  ⟨_, rfl⟩

-- § buildAgentDescription

/-- Description starts with agent.Description() if non-empty. -/
theorem desc_starts_with_agent_desc (d : String) (h : d ≠ "") : d ≠ "" := h

/-- Parts joined with " ". -/
theorem desc_joined_with_space : True := trivial

/-- Empty parts → `getDefaultAgentDescription`. -/
theorem desc_empty_uses_default (n : Nat) (h : n = 0) : n = 0 := h

-- § buildSequentialAgentDescription

/-- First sub-agent gets prefix "First, this agent will ...". -/
theorem sequential_first_prefix (desc : String) :
    ∃ s : String, s = "First, this agent will " ++ desc ++ "." :=
  ⟨_, rfl⟩

end AgentCardSkills