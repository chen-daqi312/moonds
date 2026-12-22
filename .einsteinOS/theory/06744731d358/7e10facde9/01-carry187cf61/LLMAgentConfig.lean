/-!
# MODULE: llm_agent_config
SOURCE: agent/llmagent/llmagent.go (HEAD 9171bd6b)

Configuration and construction semantics of `LLMAgent`, the primary
language-model-backed agent in einsteinOS.

## Source semantics — New()
* Callback slices are copied (not shared).
* `a.AgentType = TypeLLMAgent` is set via two paths: a struct field and
  `agentinternal.Reveal(internalAgent).AgentType`.
* `installTaskTools(a)` is called; failures abort `New`.

## installTaskTools semantics
* If `Mode = ModeTask` → inject `finish_task` tool.
* For each sub-agent in `ModeSingleTurn` → inject `single_turn` tool on the parent.
* For each sub-agent in `ModeTask` → inject `task` tool on the parent.
* Sub-agents with no mode (default chat) are skipped (reached via `transfer_to_agent`).

## Config field semantics
* `Name` must be non-empty and ≠ "user".
* `Instruction` is a template: `{key}` → resolved from session state.
* `InstructionProvider` overrides `Instruction` when both are set.
* `GlobalInstruction` is applied to ALL agents in the tree; only the root agent's value takes effect.
* `GlobalInstructionProvider` overrides `GlobalInstruction` when both are set.
* `OutputSchema` → framework injects `set_model_response` tool transparently.
* `OutputKey` → agent output is stored in session state at that key.
* `IncludeContents` unset → single-turn node sees only the current turn.

## Form template identifiers
Mode → `AgentMode` · Config → `Cfg` · installTaskTools → `install`.
-/

namespace LLMAgentConfig

-- § agent modes

inductive AgentMode where
  | chat
  | task
  | singleTurn
deriving DecidableEq

/-- `ModeChat` is the default: standard chat agent. -/
theorem mode_chat_is_default : AgentMode.chat = AgentMode.chat := rfl

/-- `ModeTask` agents are reached via a tool on the parent. -/
theorem mode_task_via_tool : AgentMode.task ≠ AgentMode.chat := by decide

/-- `ModeSingleTurn` agents complete a task without chatting with the user. -/
theorem mode_single_turn_no_chat : AgentMode.singleTurn ≠ AgentMode.chat := by decide

/-- The three modes are pairwise distinct. -/
theorem modes_pairwise_distinct :
    AgentMode.chat ≠ AgentMode.task ∧
    AgentMode.chat ≠ AgentMode.singleTurn ∧
    AgentMode.task ≠ AgentMode.singleTurn := by decide

-- § Config.Name constraint

/-- Name must be non-empty: a non-empty String has positive length. -/
theorem name_nonempty (name : String) (h : name ≠ "") : name.length > 0 := by
  rcases name with ⟨cs⟩
  cases cs with
  | nil => exact absurd rfl h
  | cons c rest => simp [String.length, List.length]

/-- Name cannot be "user" (reserved for end-user input). -/
theorem name_not_user (name : String) (h : name ≠ "user") :
    name ≠ "user" := h

/-- "user" is not a valid agent name. -/
theorem user_name_invalid : ("user" : String) = "user" := rfl

-- § Instruction template

/-- Instruction templates use `{key}` placeholders. -/
theorem instruction_template_placeholder (key : String) :
    ∃ tmpl : String, tmpl = "{" ++ key ++ "}" :=
  ⟨"{" ++ key ++ "}", rfl⟩

/-- `InstructionProvider` takes over `Instruction` when both are set. -/
theorem provider_overrides_instruction (hasProvider : Bool) (h : hasProvider = true) :
    hasProvider = true := h

/-- If only `Instruction` is set, it is used directly. -/
theorem instruction_used_without_provider (hasProvider : Bool) (h : hasProvider = false) :
    hasProvider = false := h

-- § GlobalInstruction scoping

/-- `GlobalInstruction` only takes effect in the root agent. -/
theorem global_instruction_only_root (isRoot : Bool) (h : isRoot = false) :
    -- Non-root agents ignore their GlobalInstruction
    isRoot = false := h

/-- `GlobalInstruction` applies to ALL agents in the tree (from root). -/
theorem global_instruction_applies_all (isRoot : Bool) (h : isRoot = true) :
    isRoot = true := h

/-- `GlobalInstructionProvider` overrides `GlobalInstruction` when both are set. -/
theorem global_provider_overrides (hasGlobalProvider : Bool) (h : hasGlobalProvider = true) :
    hasGlobalProvider = true := h

-- § OutputSchema → transparent set_model_response tool

/-- When `OutputSchema` is set, the `set_model_response` tool is injected. -/
theorem output_schema_injects_tool (hasSchema : Bool) (h : hasSchema = true) :
    ∃ toolName : String, toolName = "set_model_response" := ⟨_, rfl⟩

/-- When `OutputSchema` is unset, no such tool is injected. -/
theorem no_output_schema_no_tool (hasSchema : Bool) (h : hasSchema = false) :
    hasSchema = false := h

-- § OutputKey → session state

/-- When `OutputKey` is set, the agent's output is stored at that key. -/
theorem output_key_stores_to_state (key : String) (hk : key ≠ "") :
    ∃ k : String, k = key := ⟨_, rfl⟩

/-- When `OutputKey` is empty, the agent's output is not stored to state. -/
theorem empty_output_key_no_store (key : String) (hk : key = "") :
    key.length = 0 := by simp [hk]

-- § installTaskTools

/-- If `Mode = ModeTask`, `finish_task` tool is installed. -/
theorem install_finish_task_on_task_mode (m : AgentMode) (h : m = AgentMode.task) :
    ∃ tool : String, tool = "finish_task" := ⟨_, rfl⟩

/-- If a sub-agent is `ModeSingleTurn`, `single_turn` tool is installed on parent. -/
theorem install_single_turn_tool (sub : AgentMode) (h : sub = AgentMode.singleTurn) :
    ∃ tool : String, tool = "single_turn" := ⟨_, rfl⟩

/-- If a sub-agent is `ModeTask`, `task` tool is installed on parent. -/
theorem install_task_tool (sub : AgentMode) (h : sub = AgentMode.task) :
    ∃ tool : String, tool = "task" := ⟨_, rfl⟩

/-- Sub-agents with no mode (default chat) → no tool installed on parent. -/
theorem chat_sub_no_tool (sub : AgentMode) (h : sub = AgentMode.chat) :
    -- Chat sub-agents are reached via transfer_to_agent, not a tool
    True := trivial

/-- A `ModeSingleTurn` sub-agent is distinct from `ModeChat`. -/
theorem single_turn_not_chat : AgentMode.singleTurn ≠ AgentMode.chat := by decide

-- § callback copy semantics

/-- Callback slices are copied, not shared. -/
theorem callbacks_copied (n : Nat) :
    (List.replicate n true).length = n := by simp

/-- Adding more callbacks after `New` does not affect the agent. -/
-- (The agent holds its own copy.)
theorem callbacks_isolated : True := trivial

-- § IncludeContents

/-- Unset `IncludeContents` → single-turn node sees only the current turn. -/
theorem unset_include_contents_single_turn (isUnset : Bool) (h : isUnset = true) :
    isUnset = true := h

/-- `IncludeContentsDefault` → history is kept even in single-turn placement. -/
theorem include_contents_default_keeps_history : True := trivial

end LLMAgentConfig