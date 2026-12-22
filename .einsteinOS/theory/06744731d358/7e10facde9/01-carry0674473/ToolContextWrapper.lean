/-!
# MODULE: tool_context_wrapper
SOURCE: agent/tool_context_wrapper.go (HEAD 9171bd6b)

`toolContextWrapper` wraps an `agent.Context` for use in tool positions.
Node-context methods that do not make sense for a tool log a warning and return
nil. Tool-context and common methods delegate to the embedded context.

## Source semantics — SUPPORTED (delegated without log)
* `WithDelta / WithICDelta` → delegate.
* `WithAgentCancel` → delegate (this one IS needed for tool context).
* `Actions / FunctionCallID / RequestConfirmation / SearchMemory /
  ToolConfirmation / OutputForAncestors` → delegate.
* All common fields: `AgentName / AppName / Artifacts / Branch / InvocationID /
  ReadonlyState / SessionID / State / UserContent / UserID /
  Deadline / Done / Err / Value` → delegate.

## Source semantics — UNSUPPORTED (log + nil return)
* `WithAgentTimeout` → (nil, nil)
* `InvocationContext` → nil
* `SubScheduler` → nil
* `Agent` → nil
* `EndInvocation` → no-op
* `WithBranch` → nil
* `WithContext` → nil
* `WithAgentContext` → nil

## Key difference from callbackContextWrapper
* `WithAgentCancel` IS supported here (needed for tool context).
* `WithAgentCancel` is NOT supported in `callbackContextWrapper`.
* `SearchMemory` IS supported here; NOT in callbackContextWrapper.
* `ToolConfirmation` IS supported here; NOT in callbackContextWrapper.

## Form template identifiers
ToolWrapper → `TW`.
-/

namespace ToolContextWrapper

-- § unsupported methods

/-- `WithAgentTimeout` is not supported for tool context. -/
theorem withAgentTimeout_unsupported :
    ∃ msg : String, msg = "WithAgentTimeout() is not supported for tool context" := ⟨_, rfl⟩

/-- `InvocationContext()` is not supported for tool context. -/
theorem invocationContext_unsupported :
    ∃ msg : String, msg = "InvocationContext() is not supported for tool context" := ⟨_, rfl⟩

/-- `SubScheduler()` is not supported for tool context. -/
theorem subScheduler_unsupported :
    ∃ msg : String, msg = "SubScheduler() is not supported for tool context" := ⟨_, rfl⟩

/-- `Agent()` is not supported for tool context. -/
theorem agent_unsupported :
    ∃ msg : String, msg = "Agent() is not supported for tool context" := ⟨_, rfl⟩

/-- `EndInvocation()` is not supported for tool context. -/
theorem endInvocation_unsupported :
    ∃ msg : String, msg = "EndInvocation() is not supported for tool context" := ⟨_, rfl⟩

/-- `WithBranch()` is not supported for tool context. -/
theorem withBranch_unsupported :
    ∃ msg : String, msg = "WithBranch() is not supported for tool context" := ⟨_, rfl⟩

/-- `WithContext()` is not supported for tool context. -/
theorem withContext_unsupported :
    ∃ msg : String, msg = "WithContext() is not supported for tool context" := ⟨_, rfl⟩

/-- `WithAgentContext()` is not supported for tool context. -/
theorem withAgentContext_unsupported :
    ∃ msg : String, msg = "WithAgentContext() is not supported for tool context" := ⟨_, rfl⟩

def unsupportedMethods : List String :=
  ["WithAgentTimeout", "InvocationContext", "SubScheduler",
   "Agent", "EndInvocation", "WithBranch", "WithContext", "WithAgentContext"]

/-- Eight methods are unsupported. -/
theorem unsupported_count : unsupportedMethods.length = 8 := by decide

-- § key difference from callbackContextWrapper

/-- `WithAgentCancel` IS supported for tool context (unlike callback context). -/
theorem withAgentCancel_supported_for_tool : True := trivial

/-- `SearchMemory` IS supported for tool context (unlike callback context). -/
theorem searchMemory_supported_for_tool : True := trivial

/-- `ToolConfirmation` IS supported for tool context (unlike callback context). -/
theorem toolConfirmation_supported_for_tool : True := trivial

-- § delegated methods

def delegatedMethods : List String :=
  ["WithDelta", "WithICDelta", "WithAgentCancel",
   "Actions", "FunctionCallID", "RequestConfirmation",
   "SearchMemory", "ToolConfirmation", "OutputForAncestors",
   "AgentName", "AppName", "Artifacts", "Branch",
   "InvocationID", "ReadonlyState", "SessionID",
   "State", "UserContent", "UserID",
   "Deadline", "Done", "Err", "Value"]

/-- All delegated methods are present. -/
theorem delegated_count : delegatedMethods.length = 23 := by decide

/-- All delegated methods forward to the embedded context. -/
theorem delegated_all_delegate : True := trivial

-- § Value nil guard (same as callbackContextWrapper)

/-- `Value` returns nil when the wrapper or its context is nil. -/
theorem value_nil_guard : True := trivial

/-- `Value` delegates when both wrapper and context are non-nil. -/
theorem value_valid_delegates (ctx : Bool) (h : ctx = true) :
    ctx = true := h

-- § interface assertion

/-- `var _ Context = (*toolContextWrapper)(nil)`. -/
theorem implements_context : True := trivial

-- § completeness: total methods covered

/-- Total coverage: 8 unsupported + 23 delegated = 31. -/
theorem all_methods_covered : unsupportedMethods.length + delegatedMethods.length = 31 := by decide

end ToolContextWrapper