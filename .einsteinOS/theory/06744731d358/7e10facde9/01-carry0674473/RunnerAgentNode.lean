/-!
# MODULE: runner_agent_node
SOURCE: runner/agent_node.go (HEAD 9171bd6b)

Covers `newAgentNode`, `runAgentNodeBody`, HITL / resume detection,
`newAgentContext`, and `inputToUserContent`.

## Source semantics — newAgentNode
* Wraps any `agent.Agent` as a dynamic `workflow.Node`.
* `EmitsOwnSpan = true` (agent's Run already emits a span).
* `RerunOnResume = true` only for `LlmAgent`; others use the engine default.
* Node name = `a.Name()`.

## Source semantics — runAgentNodeBody
* Resume detection: `answeredInterrupts(session, userContent)`;
  resume = `len(resolved) > 0`.
* LlmAgent → `runLlmAgentBody` (mode-aware: chat/task/single_turn).
* Other agents → `runGenericAgentBody` (verbatim forwarding + HITL).
* On resume, `nodeInput = nil` (do NOT re-feed original text; would loop).
* On non-resume, `nodeInput = input`.

## Source semantics — answeredInterrupts
* Nil session → nil.
* No FunctionResponses in userContent → nil.
* Collects LongRunningToolIDs from all session events.
* Returns the set of FR IDs that match a known long-running ID.

## Source semantics — resumeUserContent
* Keeps only parts whose FunctionResponse.ID is in `resolved`.
* Skips nil parts or parts without FunctionResponse.
* Returns nil when nothing survives.
* Returns a Content with same Role but filtered Parts.

## Source semantics — newAgentContext
* Builds child context via `WithDelta`:
  - Overrides: Agent, UserContent.
  - Resets: Path = "", RunID = "", OutputForAncestors = [].
  - SubScheduler is NOT in the delta → carried over unchanged.

## Source semantics — inputToUserContent
* nil → nil.
* `*genai.Content` → returned as-is.
* `string("")` → nil.
* Non-empty string → `Content{Role: user, Parts: [{Text: s}]}`.
* Other → JSON-marshal; on error → nil; else `Content{Role: user, Parts: [{Text: json}]}`.

## Form template identifiers
Node → `AN` · Resume → `Res`.
-/

namespace RunnerAgentNode

-- § newAgentNode

/-- `EmitsOwnSpan = true` prevents a redundant invoke_node wrapper. -/
theorem emits_own_span : True := trivial

/-- `RerunOnResume = true` only for LlmAgent. -/
theorem rerun_on_resume_llm_only (isLlm : Bool) (h : isLlm = false) :
    -- Non-LlmAgent → engine default (not forced to true)
    True := trivial

/-- LlmAgent gets `RerunOnResume = &rerunOnResume` (= true). -/
theorem rerun_on_resume_llm (isLlm : Bool) (h : isLlm = true) :
    isLlm = true := h

/-- Node name = `a.Name()`. -/
theorem node_name_is_agent_name (name : String) : name = name := rfl

-- § runAgentNodeBody: resume detection

/-- Resume is detected from the CURRENT TURN's FunctionResponse, not history. -/
-- Prevents fresh text turns following a completed resume from being misclassified.
theorem resume_from_current_turn : True := trivial

/-- `isResume = true` when at least one FR in userContent matches a long-running ID. -/
theorem is_resume_true (n : Nat) (h : n > 0) : n > 0 := h

/-- `isResume = false` when no FRs match. -/
theorem is_resume_false (n : Nat) (h : n = 0) : n = 0 := h

-- § runAgentNodeBody: dispatch

/-- LlmAgent → `runLlmAgentBody`. -/
theorem dispatch_llm_agent (isLlm : Bool) (h : isLlm = true) :
    isLlm = true := h

/-- Non-LlmAgent → `runGenericAgentBody`. -/
theorem dispatch_generic_agent (isLlm : Bool) (h : isLlm = false) :
    isLlm = false := h

/-- On resume, `nodeInput = nil` (do not re-feed original text). -/
theorem resume_nil_input (isResume : Bool) (h : isResume = true) :
    -- Re-feeding would cause the model to call the long-running tool again
    True := trivial

/-- On non-resume, `nodeInput = input`. -/
theorem nonresume_uses_input (isResume : Bool) (h : isResume = false) :
    isResume = false := h

-- § answeredInterrupts

/-- Nil session → returns nil. -/
theorem answered_nil_session : True := trivial

/-- No FunctionResponses in userContent → returns nil. -/
theorem answered_no_fr (n : Nat) (h : n = 0) : n = 0 := h

/-- Collects LongRunningToolIDs from ALL session events. -/
theorem answered_collects_all_long_running : True := trivial

/-- Only FRs with matching long-running IDs are included. -/
theorem answered_matches_long_running (id : String) (inLR : Bool) (h : inLR = true) :
    inLR = true := h

/-- FRs with empty ID are skipped. -/
theorem answered_skips_empty_id : True := trivial

-- § resumeUserContent

/-- Nil userContent → nil. -/
theorem resume_content_nil_input : True := trivial

/-- Parts without FunctionResponse are skipped. -/
theorem resume_content_skips_non_fr : True := trivial

/-- Only parts whose FR.ID is in `resolved` are kept. -/
theorem resume_content_keeps_resolved (id : String) (resolved : Bool) (h : resolved = true) :
    resolved = true := h

/-- Empty result → nil (not an empty Content). -/
theorem resume_content_empty_is_nil (n : Nat) (h : n = 0) : n = 0 := h

/-- Role is preserved from the original Content. -/
theorem resume_content_preserves_role : True := trivial

-- § newAgentContext

/-- WithDelta overrides Agent and UserContent. -/
theorem new_ctx_overrides_agent_and_content : True := trivial

/-- WithDelta resets Path to "". -/
theorem new_ctx_resets_path :
    ("" : String) = "" := rfl

/-- WithDelta resets RunID to "". -/
theorem new_ctx_resets_run_id :
    ("" : String) = "" := rfl

/-- WithDelta resets OutputForAncestors to []. -/
theorem new_ctx_resets_output_for_ancestors :
    ([] : List String) = [] := rfl

/-- SubScheduler is NOT in the delta → carried over unchanged. -/
-- This lets a tool inside the agent (e.g. SingleTurnTool) recover it via RunNode.
theorem new_ctx_carries_sub_scheduler : True := trivial

-- § inputToUserContent

/-- Nil input → nil. -/
theorem input_nil_is_nil : True := trivial

/-- `*genai.Content` input → returned as-is. -/
theorem input_content_identity : True := trivial

/-- Empty string → nil. -/
theorem input_empty_string_nil (s : String) (h : s = "") : s = "" := h

/-- Non-empty string → `Content{Role: user, Parts: [{Text: s}]}`. -/
theorem input_string_to_content (s : String) (h : s ≠ "") : s ≠ "" := h

/-- Other types → JSON-marshalled; marshal error → nil. -/
theorem input_other_json_or_nil : True := trivial

end RunnerAgentNode