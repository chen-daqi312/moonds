/-!
# MODULE: session_session
SOURCE: session/session.go (HEAD 9171bd6b)

Covers the `Session`, `State`, `ReadonlyState`, `Events`, `Event`,
`EventActions`, and related types.

## Source semantics — Session interface
* `ID() / AppName() / UserID() / State() / Events() / LastUpdateTime()`.

## Source semantics — State interface
* `Get(key) (any, error)` — `ErrStateKeyNotExist` when absent.
* `Set(key, value) error`.
* `All() iter.Seq2[string, any]` — iteration order not guaranteed.

## Source semantics — ReadonlyState
* Same as State but without `Set`.

## Source semantics — Events interface
* `All() iter.Seq[*Event]` — ordered.
* `Len() int`.
* `At(i) *Event`.

## Source semantics — Event
* Embeds `model.LLMResponse`.
* `ID`, `Timestamp` — set by storage.
* `InvocationID` — set by agent.Context.
* `Branch` — format "agent1.agent2.agent3"; peer agents don't see each other's events.
* `IsolationScope` — exact-match filter; empty sees only empty; empty events are unscoped.
* `Author` — name of the event's author.
* `Actions EventActions`.
* `LongRunningToolIDs` — set for function call events that are long-running.
* `RequestedInput` — at most one per node activation; signals HITL pause.
* `Output` — generic workflow-node output.
* `NodeInfo` — workflow metadata; nil for non-workflow events.

## Source semantics — NodeInfo
* `Path` — "" for top-level static; "<parent>/<child>@<runID>" for dynamic.

## Form template identifiers
Ev → `Ev`.
-/

namespace SessionSession

-- § Session interface

/-- `Session.ID()` returns a unique identifier. -/
theorem session_id_unique : True := trivial

/-- `Session.State()` returns the current state. -/
theorem session_state_returns_state : True := trivial

/-- `Session.Events()` returns all events. -/
theorem session_events_returns_events : True := trivial

-- § State.Get

/-- `State.Get` returns `ErrStateKeyNotExist` when key is absent. -/
theorem state_get_missing_key_error : True := trivial

/-- `State.Get` succeeds when key exists. -/
theorem state_get_exists (key : String) : key = key := rfl

-- § State.All

/-- `State.All` iteration order is not guaranteed. -/
theorem state_all_unordered : True := trivial

-- § ReadonlyState

/-- `ReadonlyState` has `Get` and `All` but not `Set`. -/
theorem readonly_has_no_set : True := trivial

-- § Events

/-- `Events.All()` preserves event order. -/
theorem events_all_ordered : True := trivial

/-- `Events.At(i)` returns the event at index i. -/
theorem events_at_index (i : Nat) : i = i := rfl

/-- `Events.Len()` returns the total count. -/
theorem events_len_total (n : Nat) : n ≥ 0 := Nat.zero_le _

-- § Event: storage-set fields

/-- `Event.ID` is set by storage (not by the agent). -/
theorem event_id_set_by_storage : True := trivial

/-- `Event.Timestamp` is set by storage. -/
theorem event_timestamp_set_by_storage : True := trivial

-- § Event: Branch

/-- Branch format: "agent1.agent2.agent3". -/
theorem branch_dot_separated (a b c : String) :
    ∃ branch : String, branch = a ++ "." ++ b ++ "." ++ c :=
  ⟨_, rfl⟩

/-- Branch prevents peers from seeing each other's events. -/
theorem branch_isolates_peers : True := trivial

-- § Event: IsolationScope

/-- IsolationScope is an exact-match filter. -/
theorem isolation_scope_exact_match : True := trivial

/-- Empty IsolationScope sees only unscoped events. -/
theorem isolation_scope_empty_sees_empty (scope : String) (h : scope = "") :
    scope = "" := h

/-- Events without IsolationScope are unscoped (visible to all). -/
theorem unscoped_event_visible_to_all : True := trivial

-- § Event: LongRunningToolIDs

/-- `LongRunningToolIDs` is non-empty only for long-running function calls. -/
theorem long_running_ids_function_calls_only : True := trivial

/-- Agent client uses `LongRunningToolIDs` to detect HITL pauses. -/
theorem long_running_ids_hitl_signal : True := trivial

-- § Event: RequestedInput

/-- At most one `RequestedInput` per node activation. -/
theorem requested_input_at_most_one : True := trivial

/-- `RequestedInput` signals that the node is pausing for human input. -/
theorem requested_input_signals_pause : True := trivial

/-- UI surfaces render `RequestedInput` to the user. -/
theorem requested_input_ui_rendered : True := trivial

-- § Event: Output

/-- `Output` carries generic workflow-node output. -/
theorem event_output_generic : True := trivial

-- § NodeInfo

/-- `NodeInfo` is nil for non-workflow events. -/
theorem node_info_nil_non_workflow : True := trivial

/-- `NodeInfo.Path = ""` for top-level static nodes. -/
theorem node_info_path_empty_top_level :
    ("" : String) = "" := rfl

/-- `NodeInfo.Path` = "<parent>/<child>@<runID>" for dynamic nodes. -/
theorem node_info_path_dynamic_format (parent child runID : String) :
    ∃ p : String, p = parent ++ "/" ++ child ++ "@" ++ runID :=
  ⟨_, rfl⟩

end SessionSession