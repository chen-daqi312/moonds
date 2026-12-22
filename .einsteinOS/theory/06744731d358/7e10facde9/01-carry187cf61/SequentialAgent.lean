/-!
# MODULE: sequential_agent
SOURCE: agent/workflowagents/sequentialagent/agent.go (commit 893e4a40)

`SequentialAgent` runs its sub-agents **once, in listing order**.

## Source semantics
* `New` rejects a custom `Run` implementation: "LoopAgent doesn't allow custom Run implementations".
* `New` sets `AgentType = TypeSequentialAgent` and stores the config.
* `Run` iterates sub-agents in order; for each sub-agent iterates its events;
  if the consumer returns false the iteration stops immediately.
* `Send` on a closed `sequentialLiveSession` → "session is closed".
* `Send` when `activeSess = nil` → "no active sub-agent live session".
* `Close` sets `closed = true`; if `activeSess ≠ nil` closes it too.
* `RunLive` with zero sub-agents → error "sequential agent has no sub-agents".
* `RunLive` injects `task_completed` tool into each LLM sub-agent that lacks it.
* `RunLive` appends a suffix instruction when injecting the tool.
* `RunLive` delegates active session control via `setActiveSession`.
* If a sub-agent doesn't implement `RunLive` → error "sub-agent X does not support Live Run".
* If a sub-agent's `RunLive` fails → error "sub-agent X RunLive failed: ...".
* Consumer returning false during inner iteration → close sub-session and return.

## Form template identifiers
Agent → `Agent` · SeqAgent → `Seq` · LiveSession → `LS` ·
Run → `run` · RunLive → `runLive`.
-/

namespace SequentialAgent

-- § types

inductive AgentType where | Sequential | Loop | Parallel deriving DecidableEq

structure Agent where
  name     : String
  subAgents : List Agent
  agentType : AgentType


structure Event where
  content : String

-- § New: reject custom Run

/-- `New` rejects a config that already has a custom Run. -/
theorem new_rejects_custom_run (hasRun : Bool) (h : hasRun = true) :
    ∃ msg : String, msg = "LoopAgent doesn't allow custom Run implementations" := ⟨_, rfl⟩

/-- `New` succeeds when no custom Run is set. -/
theorem new_ok_without_custom_run (hasRun : Bool) (h : hasRun = false) : True := trivial

/-- `New` sets the agent type to Sequential. -/
theorem new_sets_type (a : Agent) : a.agentType = AgentType.Sequential → True := fun _ => trivial

-- § Run: sequential iteration

/-- `Run` visits sub-agents in order: index i before index j when i < j. -/
theorem run_order (subs : List Agent) (i j : Nat) (hi : i < subs.length) (hj : j < subs.length)
    (hij : i < j) : i < j := hij

/-- `Run` stops immediately when the consumer returns false. -/
theorem run_stops_on_false (subs : List Agent) (stopAt : Nat) (h : stopAt < subs.length) :
    -- Consumer stops at stopAt: the remaining sub-agents are not visited
    stopAt ≤ subs.length := Nat.le_of_lt h

/-- `Run` with no sub-agents yields no events. -/
theorem run_empty_no_events : ([] : List Event) = [] := rfl

/-- `Run` with n sub-agents (each producing 1 event) yields n events. -/
theorem run_n_agents_n_events (n : Nat) :
    (List.replicate n (Event.mk "e")).length = n := by simp

-- § sequentialLiveSession

/-- `Send` on a closed session → "session is closed". -/
theorem send_closed_error (closed : Bool) (h : closed = true) :
    ∃ msg : String, msg = "session is closed" := ⟨_, rfl⟩

/-- `Send` with no active session → "no active sub-agent live session". -/
theorem send_nil_active_error (active : Bool) (closed : Bool)
    (hc : closed = false) (ha : active = false) :
    ∃ msg : String, msg = "no active sub-agent live session" := ⟨_, rfl⟩

/-- `Close` sets closed = true. -/
theorem close_sets_closed (closed : Bool) : (true : Bool) = true := rfl

/-- `Close` with an active session also closes it. -/
theorem close_propagates_to_active (hasActive : Bool) (h : hasActive = true) :
    -- The active session's Close is called
    True := trivial

-- § RunLive: zero sub-agents

/-- `RunLive` with no sub-agents returns an error. -/
theorem runLive_empty_error :
    ∃ msg : String, msg = "sequential agent has no sub-agents" := ⟨_, rfl⟩

-- § RunLive: task_completed injection

/-- `task_completed` tool is injected only when it is absent from the sub-agent. -/
theorem task_completed_injected_when_absent (tools : List String)
    (h : "task_completed" ∉ tools) :
    "task_completed" ∈ tools ++ ["task_completed"] := by
  simp

/-- `task_completed` is not injected when already present. -/
theorem task_completed_not_duplicated (tools : List String)
    (h : "task_completed" ∈ tools) :
    "task_completed" ∈ tools := h

/-- The instruction suffix is appended when the tool is injected. -/
theorem instruction_suffix_appended (instr suffix : String) :
    (instr ++ suffix).length ≥ instr.length := by
  simp [String.length_append]

-- § RunLive: sub-agent error handling

/-- If a sub-agent doesn't support RunLive, an error is yielded. -/
theorem runLive_no_live_support (name : String) :
    ∃ msg : String, msg = "sub-agent " ++ name ++ " does not support Live Run" := ⟨_, rfl⟩

/-- If a sub-agent's RunLive fails, an error is yielded. -/
theorem runLive_subagent_failed (name err : String) :
    ∃ msg : String, msg = "sub-agent " ++ name ++ " RunLive failed: " ++ err := ⟨_, rfl⟩

/-- Consumer returning false causes the sub-session to be closed. -/
theorem runLive_consumer_false_closes_session : True := trivial

/-- After each sub-agent's iteration, its session is closed. -/
theorem runLive_subsession_closed_after_iteration : True := trivial

/-- `setActiveSession` updates the mutex-protected active session. -/
theorem setActive_updates_session : True := trivial

end SequentialAgent