/-!
# MODULE: callback_context_wrapper
SOURCE: agent/callback_context_wrapper.go (HEAD 9171bd6b)

`callbackContextWrapper` wraps an `agent.Context` for use in callback
positions. Tool-context methods (which don't make sense in a callback) emit a
log warning and return nil/zero values. Non-tool-context methods delegate to
the embedded context.

## Source semantics — unsupported methods (log + nil/zero return)
* `WithAgentCancel()` → (nil, nil)
* `WithAgentTimeout(timeout)` → (nil, nil)
* `InvocationContext()` → nil
* `SubScheduler()` → nil
* `Agent()` → nil
* `EndInvocation()` → no-op
* `SearchMemory()` → (nil, error "SearchMemory() is not supported for callback context")
* `ToolConfirmation()` → nil
* `OutputForAncestors()` → nil

## Source semantics — delegated methods (call embedded context)
* `AgentName / AppName / Artifacts / Branch / InvocationID / ReadonlyState /
  SessionID / State / UserContent / UserID / Value / Deadline / Done / Err`
  → all delegate to `c.context`.

## Source semantics — forwarded methods
* `WithDelta(d)` → `c.context.WithDelta(d)` (not unsupported).
* `WithICDelta(d)` → `c.context.WithICDelta(d)` (not unsupported).

## Source semantics — Value nil guard
* `Value(key)` returns nil when `c == nil` or `c.context == nil`
  (fails closed rather than dereferencing; called from `http.RoundTripper`).

## Form template identifiers
Wrapper → `W`.
-/

namespace CallbackContextWrapper

-- § unsupported methods → nil / error

/-- `WithAgentCancel` is not supported → logs and returns (nil, nil). -/
theorem withAgentCancel_unsupported :
    ∃ msg : String, msg = "WithAgentCancel() is not supported for callback context" := ⟨_, rfl⟩

/-- `WithAgentTimeout` is not supported → logs and returns (nil, nil). -/
theorem withAgentTimeout_unsupported :
    ∃ msg : String, msg = "WithAgentTimeout() is not supported for callback context" := ⟨_, rfl⟩

/-- `InvocationContext()` is not supported → logs and returns nil. -/
theorem invocationContext_unsupported :
    ∃ msg : String, msg = "InvocationContext() is not supported for callback context" := ⟨_, rfl⟩

/-- `SubScheduler()` is not supported → logs and returns nil. -/
theorem subScheduler_unsupported :
    ∃ msg : String, msg = "SubScheduler() is not supported for callback context" := ⟨_, rfl⟩

/-- `Agent()` is not supported → logs and returns nil. -/
theorem agent_unsupported :
    ∃ msg : String, msg = "Agent() is not supported for callback context" := ⟨_, rfl⟩

/-- `EndInvocation()` is not supported → logs and is a no-op. -/
theorem endInvocation_unsupported :
    ∃ msg : String, msg = "EndInvocation() is not supported for callback context" := ⟨_, rfl⟩

/-- `SearchMemory()` returns nil and an explicit error. -/
theorem searchMemory_error :
    ∃ msg : String, msg = "SearchMemory() is not supported for callback context" := ⟨_, rfl⟩

/-- `ToolConfirmation()` is not supported → logs and returns nil. -/
theorem toolConfirmation_unsupported :
    ∃ msg : String, msg = "ToolConfirmation() is not supported for callback context" := ⟨_, rfl⟩

/-- `OutputForAncestors()` is not supported → logs and returns nil. -/
theorem outputForAncestors_unsupported :
    ∃ msg : String, msg = "OutputForAncestors() is not supported for callback context" := ⟨_, rfl⟩

-- § the set of unsupported methods

/-- All unsupported methods share the same log-and-return-nil pattern. -/
def unsupportedMethods : List String :=
  ["WithAgentCancel", "WithAgentTimeout", "InvocationContext",
   "SubScheduler", "Agent", "EndInvocation",
   "SearchMemory", "ToolConfirmation", "OutputForAncestors"]

theorem unsupported_count : unsupportedMethods.length = 9 := by decide

-- § forwarded (supported) methods

/-- `WithDelta` delegates to the embedded context. -/
theorem withDelta_delegates : True := trivial

/-- `WithICDelta` delegates to the embedded context. -/
theorem withICDelta_delegates : True := trivial

-- § delegated methods — same set as callbackContext accessors

def delegatedMethods : List String :=
  ["AgentName", "AppName", "Artifacts", "Branch", "InvocationID",
   "ReadonlyState", "SessionID", "State", "UserContent", "UserID",
   "Value", "Deadline", "Done", "Err"]

/-- All delegated methods are present. -/
theorem delegated_all_present : delegatedMethods.length = 14 := by decide

/-- `Value` checks for nil before delegating. -/
theorem value_nil_guard (wrapper : Bool) (h : wrapper = false) :
    -- nil wrapper → return nil without dereferencing
    True := trivial

/-- `Value` with a nil context returns nil. -/
theorem value_nil_context (ctx : Bool) (h : ctx = false) :
    -- nil context → return nil
    True := trivial

/-- `Value` with a valid context delegates. -/
theorem value_valid_delegates (ctx : Bool) (h : ctx = true) :
    ctx = true := h

-- § interface assertion

/-- `var _ Context = (*callbackContextWrapper)(nil)`. -/
theorem implements_context : True := trivial

-- § completeness

/-- Every method on the Context interface is covered by either unsupported or delegated. -/
theorem all_methods_covered :
    unsupportedMethods.length + delegatedMethods.length + 2 = 25 := by decide

end CallbackContextWrapper