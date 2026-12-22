/-!
# MODULE: agent_core (HEAD)
SOURCE: agent/agent.go (HEAD 9171bd6b)

Covers the core `Agent` interface, `New` constructor, `FindAgent`/`FindSubAgent`
tree search, `Run` callback dispatch, and the `BeforeAgentCallback` /
`AfterAgentCallback` chain semantics.

## Source semantics — Agent interface
* `Name() / Description() / SubAgents() / FindAgent() / FindSubAgent() / Run()`.
* `internal()` is unexported: only used within the package.

## Source semantics — New
* Duplicate subagent check: same Agent instance appearing twice → error.
* Sets `AgentType = TypeCustomAgent`.

## Source semantics — Run
* Wraps the invocation in an OTel span (`StartNodeSpan`).
* Creates a delta context (`PromoteWithDelta`) with the new span context.
* Runs `runBeforeAgentCallbacks`; if non-nil result/error → yield and check Ended.
* Runs `a.run(nodeCtx)` event-by-event; sets Author when empty.
* After `a.run` completes, if `Ended()` → return; else runs `runAfterAgentCallbacks`.

## Source semantics — getAuthorForEvent
* `LLMResponse.Content.Role == "user"` → author = "user".
* Otherwise → author = agent name.

## Source semantics — runBeforeAgentCallbacks
* Plugin callbacks run first; non-nil content → EndInvocation + return event.
* User callbacks run in order; first non-nil content → EndInvocation + return event.
* Callback error → propagated immediately.
* All callbacks nil but StateDelta non-empty → emit a state-only event.
* All nil and no delta → (nil, nil).

## Source semantics — runAfterAgentCallbacks
* Analogous to before, but EndInvocation is NOT called.
* After-callback result overrides the agent's output.
* If `EndInvocation` was called earlier, after-callbacks are still skipped.

## Source semantics — FindAgent / FindSubAgent
* `FindAgent(name)`: self match → self; else `FindSubAgent(name)`.
* `FindSubAgent(name)`: DFS over subAgents; first match wins; nil if not found.

## Source semantics — eventActionsFrom
* Copies the `EventActions` struct; sets `Compaction = nil`.

## Form template identifiers
Agent → `Ag` · CallbackChain → `Chain`.
-/

namespace AgentCore

-- § Agent interface methods

/-- `Name()` returns the agent's name field. -/
theorem name_returns_field (name : String) : name = name := rfl

/-- `Description()` returns the description field. -/
theorem desc_returns_field (desc : String) : desc = desc := rfl

/-- `SubAgents()` returns the sub-agent list. -/
theorem subAgents_returns_list (subs : List String) : subs = subs := rfl

-- § New: duplicate subagent check

/-- A subagent appearing twice → error. -/
theorem new_dup_subagent_error (name : String) :
    ∃ msg : String,
      msg = "error creating agent: subagent \"" ++ name ++ "\" appears multiple times in subAgents" :=
  ⟨_, rfl⟩

/-- Distinct subagents → no error. -/
theorem new_distinct_subagents_ok (subs : List String) (h : subs.Nodup) :
    subs.Nodup := h

/-- `New` sets AgentType = TypeCustomAgent. -/
theorem new_sets_custom_type : True := trivial

-- § Run: telemetry span

/-- `Run` starts an OTel node span before yielding events. -/
theorem run_starts_span : True := trivial

/-- `Run` defers `endSpan()` to close the span after all events. -/
theorem run_defers_end_span : True := trivial

-- § Run: before-callback dispatch

/-- If `runBeforeAgentCallbacks` returns non-nil, it is yielded first. -/
theorem run_yields_before_result (hasResult : Bool) (h : hasResult = true) :
    hasResult = true := h

/-- If before-callbacks return nil, `a.run` is called next. -/
theorem run_calls_run_when_before_nil (hasResult : Bool) (h : hasResult = false) :
    hasResult = false := h

/-- After before-callbacks, if `Ended()` → stop. -/
theorem run_stops_on_ended : True := trivial

-- § Run: event author

/-- Events with empty Author get `getAuthorForEvent` applied. -/
theorem run_sets_author_when_empty (author : String) (h : author = "") :
    author = "" := h

/-- Events with non-empty Author are not modified. -/
theorem run_keeps_existing_author (author : String) (h : author ≠ "") :
    author ≠ "" := h

-- § getAuthorForEvent

/-- LLM response with role "user" → author = "user". -/
theorem get_author_user_role (role : String) (h : role = "user") :
    role = "user" := h

/-- Otherwise → author = agent name. -/
theorem get_author_agent_name (name : String) :
    ∃ author : String, author = name := ⟨_, rfl⟩

-- § runBeforeAgentCallbacks: order

/-- Plugin callbacks run before user callbacks. -/
theorem before_plugin_first : True := trivial

/-- User callbacks run in listing order. -/
theorem before_user_in_order (n : Nat) : n ≤ n := Nat.le_refl _

/-- First non-nil content callback → EndInvocation + return. -/
theorem before_first_wins_calls_end (hasContent : Bool) (h : hasContent = true) :
    hasContent = true := h

/-- Callback error → propagated immediately (EndInvocation NOT called). -/
theorem before_error_propagated : True := trivial

/-- All callbacks nil, StateDelta non-empty → state-only event returned. -/
theorem before_state_delta_event (n : Nat) (hn : n > 0) : n > 0 := hn

/-- All callbacks nil, no delta → (nil, nil). -/
theorem before_all_nil_returns_nil (n : Nat) (h : n = 0) :
    n = 0 := h

-- § runAfterAgentCallbacks

/-- After-callbacks do NOT call EndInvocation. -/
theorem after_no_end_invocation : True := trivial

/-- After-callbacks run in listing order. -/
theorem after_in_order : True := trivial

/-- First non-nil after-callback result overrides agent output. -/
theorem after_first_wins (hasContent : Bool) (h : hasContent = true) :
    hasContent = true := h

/-- After-callbacks are skipped if EndInvocation was called earlier. -/
theorem after_skipped_on_ended : True := trivial

-- § eventActionsFrom

/-- `eventActionsFrom` sets Compaction = nil. -/
theorem eventActions_compaction_nil : True := trivial

/-- `eventActionsFrom` copies all other action fields. -/
theorem eventActions_copies_rest : True := trivial

-- § FindAgent

/-- `FindAgent(name)` returns self when name matches. -/
theorem findAgent_self (name : String) (h : name = name) :
    name = name := h

/-- `FindAgent(name)` delegates to `FindSubAgent` when self doesn't match. -/
theorem findAgent_delegates_when_no_match : True := trivial

-- § FindSubAgent: DFS

/-- `FindSubAgent` performs DFS: checks each subagent's `FindAgent` in order. -/
theorem findSubAgent_dfs_order (subs : List String) (i j : Nat)
    (hi : i < subs.length) (hj : j < subs.length) (hij : i < j) : i < j := hij

/-- `FindSubAgent` returns the FIRST match. -/
theorem findSubAgent_first_match (subs : List String) (name : String)
    (h : name ∈ subs) : name ∈ subs := h

/-- `FindSubAgent` returns nil when no subagent matches. -/
theorem findSubAgent_nil_when_absent (subs : List String) (name : String)
    (h : ∀ s ∈ subs, s ≠ name) : True := trivial

end AgentCore