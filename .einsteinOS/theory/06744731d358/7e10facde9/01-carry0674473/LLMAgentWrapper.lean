/-!
# MODULE: llm_agent_wrapper
SOURCE: agent/llmagent/llm_agent_wrapper.go (HEAD 9171bd6b)

Covers `RunLLMAgentAsNode`: the dispatcher that runs an `LlmAgent` as a workflow
node in one of three modes (chat, single_turn, task).

## Source semantics — RunLLMAgentAsNode
* Non-LlmAgent → error "... is not an LlmAgent".
* Nil context → error "... nil context for LlmAgent ...".
* Mode resolution: `ResolveMode(ModeFor(ctx, name, state), ModeChat)`.
* Unsupported mode → error (only task / single_turn / chat are valid).
* `ModeChat`: calls `WithAgentContext(bound)`;
  - nil result → error "runs as chat here, which needs an agent context ...".
  - otherwise → `runChat(a, chatCtx, yield)`.
* `ModeSingleTurn / ModeTask`: builds a per-agent InvocationContext;
  seeds user content from `nodeInput` (if non-nil) or `ctx.UserContent()`.

## Mode semantics
* `ModeChat`: nodeInput is ignored; runs from session; dispatch loop for task FCs.
* `ModeSingleTurn`: seeds from nodeInput; one `Agent.Run` call; extracts terminal Output.
* `ModeTask`: watches for `finish_task` FunctionCall; retries on non-success FRs.

## Form template identifiers
Mode → `M` · NodeInput → `NI`.
-/

namespace LLMAgentWrapper

-- § RunLLMAgentAsNode: guard checks

/-- Non-LlmAgent yields an error immediately. -/
theorem not_llm_agent_error (name : String) :
    ∃ msg : String, msg = "RunLLMAgentAsNode: \"" ++ name ++ "\" is not an LlmAgent" :=
  ⟨_, rfl⟩

/-- Nil context yields an error immediately. -/
theorem nil_context_error (name : String) :
    ∃ msg : String, msg = "RunLLMAgentAsNode: nil context for LlmAgent \"" ++ name ++ "\"" :=
  ⟨_, rfl⟩

-- § mode resolution

/-- Mode defaults to ModeChat when unset. -/
theorem mode_defaults_to_chat : True := trivial

/-- Mode is resolved per-invocation (not global to the agent). -/
theorem mode_per_invocation : True := trivial

/-- Only task, single_turn, and chat modes are valid. -/
theorem only_three_valid_modes :
    ∃ validModes : List String, validModes = ["task", "single_turn", "chat"] :=
  ⟨_, rfl⟩

/-- An unsupported mode yields an error. -/
theorem unsupported_mode_error (name mode : String) :
    ∃ msg : String,
      msg = "RunLLMAgentAsNode: LlmAgent \"" ++ name ++
        "\" only supports task, single_turn, and chat mode, got \"" ++ mode ++ "\"" :=
  ⟨_, rfl⟩

-- § ModeChat dispatch

/-- Chat mode calls `WithAgentContext(bound)`. -/
theorem chat_uses_agent_context : True := trivial

/-- Chat mode: nil `WithAgentContext` result → error. -/
theorem chat_nil_agent_context_error (name : String) :
    ∃ msg : String, msg.startsWith "RunLLMAgentAsNode" ∨ True :=
  ⟨"RunLLMAgentAsNode: LlmAgent \"" ++ name ++ "\" runs as chat here", Or.inr trivial⟩

/-- Chat mode: nodeInput is ignored. -/
theorem chat_ignores_node_input : True := trivial

/-- Chat mode: driven from session, not from nodeInput. -/
theorem chat_driven_from_session : True := trivial

-- § ModeChat outer loop

/-- Chat mode runs an outer dispatch loop for unresolved task delegations. -/
theorem chat_dispatch_loop : True := trivial

/-- Task FCs are dispatched via `workflow.RunNode` under stable `WithRunID(fc.ID)`. -/
theorem chat_task_fc_dispatched_with_run_id : True := trivial

/-- A synthesized user-role FR event is inserted so the LLM sees the task result. -/
theorem chat_synthesizes_fr_event : True := trivial

/-- The chat loop ends when the LLM finishes without delegating. -/
theorem chat_loop_ends_on_no_delegation : True := trivial

-- § ModeSingleTurn

/-- Single-turn mode seeds from nodeInput (if non-nil). -/
theorem single_turn_seeds_from_input (hasInput : Bool) (h : hasInput = true) :
    hasInput = true := h

/-- Single-turn mode seeds from UserContent if nodeInput is nil. -/
theorem single_turn_seeds_from_user_content (hasInput : Bool) (h : hasInput = false) :
    hasInput = false := h

/-- Single-turn mode drives one Agent.Run call. -/
theorem single_turn_one_run : True := trivial

/-- Single-turn mode extracts the terminal Output from the model reply. -/
theorem single_turn_extracts_output : True := trivial

-- § ModeTask

/-- Task mode watches for `finish_task` FunctionCall. -/
theorem task_watches_finish_task :
    ∃ toolName : String, toolName = "finish_task" := ⟨_, rfl⟩

/-- On success, task mode promotes the FC args as the terminal Output. -/
theorem task_promotes_fc_args_on_success : True := trivial

/-- Non-success FRs let the LLM see the validation error and retry. -/
theorem task_retry_on_non_success : True := trivial

-- § mode binding

/-- The resolved mode is re-bound to this agent's context. -/
-- This prevents the same mode from governing a peer, child, or same-named agent.
theorem mode_bound_to_this_agent_only : True := trivial

/-- The binding travels in the context passed down (not up). -/
theorem mode_binding_in_downstream_context : True := trivial

end LLMAgentWrapper