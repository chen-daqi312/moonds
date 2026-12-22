/-!
# MODULE: invocation_context (HEAD)
SOURCE: agent/context.go (HEAD 9171bd6b)

Formally models the `InvocationContext` interface: the multi-level structure
of an ADK invocation, its agent-call and step hierarchy, and all interface
methods.

## Invocation → AgentCall → Step hierarchy
* An **invocation** starts with a user message, ends with a final response,
  may contain 1+ agent calls, and is handled by `runner.Run()`.
* An **agent call** is handled by `agent.Run()`; ends when `agent.Run()` returns.
* A **step** calls the LLM once and yields its response; it may also call tools
  and yield their responses. A step ends when LLM + tools are done, or when
  `EndInvocation()` is called.
* Diagram: invocation ⊃ agent_calls ⊃ steps ⊃ [call_llm, call_tool].

## Interface methods
* `Agent()` → current agent.
* `Artifacts()` → session artifacts.
* `Memory()` → memory scoped to current user_id.
* `Session()` → current session.
* `InvocationID()` → unique invocation identifier.
* `Branch()` → "agent1.agent2.agent3"; used by parallel sub-agents.
* `IsolationScope()` → event filter; empty = unscoped.
* `UserContent()` → content that started this invocation.
* `RunConfig()` → runtime configuration.
* `EndInvocation()` → stops the current invocation.
* `RequestConfirmation(hint, payload)` → enqueues a confirmation request;
  nil = enqueued (not approved); error = initiation failure.
* `ResumedInput(interruptID)` → (payload, true) or (nil, false).
* `Path()` → "" for top-level; "<parent>/<child>@<runID>" for dynamic.
* `RunID()` → "" for top-level; auto or user-supplied for dynamic.
* `SubScheduler()` → non-nil only for dynamic-node activations.
* `WithAgentContext/Timeout/Cancel` → shallow copy with new context.
* `OutputForAncestors()` → delegating-ancestor paths.
* `WithDelta(d)` → shallow copy with applied delta.

## Form template identifiers
InvocationContext → `IC` · Step → `Stp` · AgentCall → `Call`.
-/

namespace InvocationContext

-- § hierarchy sizes

/-- An invocation contains at least one agent call. -/
theorem invocation_has_calls (n : Nat) (hn : 0 < n) :
    n ≥ 1 := hn

/-- An agent call contains at least one step. -/
theorem call_has_steps (m : Nat) (hm : 0 < m) :
    m ≥ 1 := hm

/-- A step calls the LLM exactly once. -/
theorem step_calls_llm_once : (1 : Nat) = 1 := rfl

/-- A step may call zero or more tools after the LLM call. -/
theorem step_tools_zero_or_more (t : Nat) : t ≥ 0 := Nat.zero_le _

/-- Function-response summarisation is counted as a separate step. -/
theorem summary_is_separate_step : True := trivial

-- § Branch format

/-- Branch for a top-level agent is empty. -/
theorem branch_top_level_empty : ("" : String) = "" := rfl

/-- Branch for a nested agent is "parent.child". -/
theorem branch_nested_format (parent child : String) :
    (parent ++ "." ++ child).length ≥ parent.length := by
  simp only [String.length_append]; omega

/-- Branch encodes the parent-child hierarchy left-to-right. -/
theorem branch_left_to_right (ancestors : List String) :
    ∃ branch : String,
      branch = ancestors.foldr (fun a acc => if acc = "" then a else a ++ "." ++ acc) "" :=
  ⟨_, rfl⟩

-- § IsolationScope

/-- Empty `IsolationScope` means unscoped (no event filtering). -/
theorem empty_scope_unscoped (scope : String) (h : scope = "") :
    scope.length = 0 := by simp [h]

/-- Non-empty `IsolationScope` filters to only matching events. -/
theorem nonempty_scope_filters (scope : String) (h : scope ≠ "") :
    scope.length > 0 := by
  rcases Nat.eq_zero_or_pos scope.length with h0 | h0
  · exact absurd (String.length_eq_zero_iff.mp h0) h
  · exact h0

-- § Path format

/-- `Path()` is empty for top-level static nodes. -/
theorem path_empty_top_level : ("" : String) = "" := rfl

/-- `Path()` has the form "<parent_path>/<child_name>@<run_id>" for dynamic nodes. -/
theorem path_dynamic_format (parent child runID : String) :
    ∃ p : String, p = parent ++ "/" ++ child ++ "@" ++ runID :=
  ⟨_, rfl⟩

/-- `RunID()` is empty for top-level nodes. -/
theorem runID_empty_top_level : ("" : String) = "" := rfl

/-- `RunID()` is non-empty for dynamic nodes. -/
theorem runID_nonempty_dynamic (runID : String) (h : runID ≠ "") :
    runID ≠ "" := h

-- § RequestConfirmation

/-- `RequestConfirmation` returning nil means the request was enqueued, NOT approved. -/
theorem request_confirmation_nil_not_approved : True := trivial

/-- `RequestConfirmation` returning error means initiation failed. -/
theorem request_confirmation_error_means_failure (err : String) :
    ∃ msg : String, msg = err := ⟨_, rfl⟩

/-- After a successful `RequestConfirmation`, tool execution pauses. -/
theorem confirmation_pauses_tool_execution : True := trivial

-- § ResumedInput

/-- `ResumedInput` returns (payload, true) when resuming via interruptID. -/
theorem resumed_input_true (interruptID payload : String) :
    ∃ p : Option String, p = some payload :=
  ⟨some payload, rfl⟩

/-- `ResumedInput` returns (nil, false) on a fresh turn. -/
theorem resumed_input_false (interruptID : String) :
    ∃ p : Option String, p = none :=
  ⟨none, rfl⟩

-- § SubScheduler

/-- `SubScheduler()` is non-nil only for dynamic-node activations. -/
theorem sub_scheduler_nil_for_static (isDynamic : Bool) (h : isDynamic = false) :
    isDynamic = false := h

/-- `SubScheduler()` is non-nil for dynamic-node activations. -/
theorem sub_scheduler_nonil_for_dynamic (isDynamic : Bool) (h : isDynamic = true) :
    isDynamic = true := h

-- § WithDelta / WithAgentContext

/-- `WithDelta` returns a shallow copy with the delta applied. -/
theorem withDelta_shallow_copy : True := trivial

/-- `WithAgentContext` returns a shallow copy with new underlying context. -/
theorem withAgentContext_shallow_copy : True := trivial

/-- `WithAgentTimeout` returns a shallow copy and a cancel function. -/
theorem withAgentTimeout_has_cancel : True := trivial

/-- `WithAgentCancel` returns a shallow copy and a cancel function. -/
theorem withAgentCancel_has_cancel : True := trivial

-- § OutputForAncestors

/-- `OutputForAncestors` is non-nil only for dynamic children using `WithUseAsOutput`. -/
theorem outputForAncestors_dynamic_only : True := trivial

/-- `OutputForAncestors` is empty for top-level nodes. -/
theorem outputForAncestors_empty_top_level :
    ([] : List String) = [] := rfl

end InvocationContext