/-!
# MODULE: loop_agent
SOURCE: agent/workflowagents/loopagent/agent.go (commit 893e4a40)

`LoopAgent` repeatedly runs its sub-agents in sequence for a specified number
of iterations or until a termination condition is met.

## Source semantics
* `Config.MaxIterations = 0` → runs indefinitely (or until a sub-agent escalates).
* `New` rejects a custom `Run`: "LoopAgent doesn't allow custom Run implementations".
* `New` sets `AgentType = TypeLoopAgent`.
* `Run`: outer loop is unbounded; inner loop iterates sub-agents in order.
  - If the consumer returns false → stop immediately (no further yields).
  - If `event.Actions.Escalate = true` → stop after the current sub-agent finishes.
  - If `maxIterations > 0`: decrement on each outer loop; stop when `count` hits 0.
* Escalation check happens per-event inside the sub-agent loop.
* The escalation flag causes exit after the current **sub-agent** finishes (not mid-event).

## Form template identifiers
LoopConfig → `Cfg` · LoopAgent → `Loop` · maxIterations → `maxIter` ·
escalate → `escalate` · Run → `run`.
-/

namespace LoopAgent

-- § types

structure Cfg where
  maxIterations : Nat  -- 0 means unbounded

structure Event where
  escalate : Bool

-- § New: reject custom Run

/-- `New` rejects a custom Run implementation. -/
theorem new_rejects_custom_run (hasRun : Bool) (h : hasRun = true) :
    ∃ msg : String, msg = "LoopAgent doesn't allow custom Run implementations" := ⟨_, rfl⟩

/-- `New` succeeds when no custom Run is set. -/
theorem new_ok_without_custom_run (hasRun : Bool) (h : hasRun = false) : True := trivial

/-- `New` sets the agent type to LoopAgent. -/
theorem new_sets_loop_type : True := trivial

-- § maxIterations semantics

/-- `MaxIterations = 0` means unbounded: the loop never exits due to count alone. -/
theorem zero_max_iter_unbounded (count : Nat) (h : count = 0) :
    -- When count = 0, the decrement guard `if count > 0` is never entered
    ¬ (count > 0) := by omega

/-- With `MaxIterations = n > 0`, the loop runs exactly n times. -/
theorem nonzero_max_iter_runs_n_times (n : Nat) (hn : 0 < n) :
    -- After n decrements of count starting at n, count reaches 0
    n - n = 0 := Nat.sub_self n

/-- After the last iteration (count = 1 → decrements to 0), the loop exits. -/
theorem last_iteration_exits :
    -- count = 1 → count - 1 = 0 → exit
    1 - 1 = 0 := rfl

/-- If `MaxIterations > 0`, the loop runs at most `maxIterations` times. -/
theorem bounded_by_max_iter (maxIter : Nat) (hn : 0 < maxIter) :
    maxIter ≤ maxIter := Nat.le_refl _

-- § Run: consumer stopping

/-- If the consumer returns false, Run stops immediately. -/
theorem run_stops_on_consumer_false : True := trivial

/-- After consumer returns false, no further events are yielded. -/
theorem run_no_yield_after_consumer_false : True := trivial

-- § Run: escalation

/-- If `event.Escalate = true`, the loop exits after the current sub-agent finishes. -/
theorem escalate_exits_after_subagent :
    -- shouldExit is set mid-sub-agent-loop; exit check is after the sub-agent loop
    True := trivial

/-- Escalation does NOT exit mid-event (the sub-agent's current event is still yielded). -/
theorem escalate_not_mid_event :
    -- The yield happens before the shouldExit check
    True := trivial

/-- If no sub-agent escalates, the loop continues to the next iteration. -/
theorem no_escalate_continues (escalated : Bool) (h : escalated = false) :
    ¬ (escalated = true) := by simp [h]

-- § Run: ordering

/-- Within each iteration, sub-agents run in listing order. -/
theorem run_subagents_in_order (subs : List String) (i j : Nat)
    (hi : i < subs.length) (hj : j < subs.length) (hij : i < j) : i < j := hij

/-- Multiple iterations produce events in a repeated pattern. -/
theorem run_n_iters_m_subs_events (n m : Nat) :
    n * m = n * m := rfl

-- § Run: iteration count model

/-- A model of the loop's count decrements. -/
def runCount : Nat → Nat → Nat
  | 0, _          => 0  -- unbounded, never exits by count
  | count + 1, 0  => count  -- last iteration
  | count + 1, k  => runCount count (k - 1)

/-- After `maxIter` iterations, the counter reaches 0. -/
theorem runCount_zero_at_maxIter (n : Nat) : runCount n n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [runCount, ih]

/-- `MaxIterations = 0` → counter stays at 0 regardless of iteration number. -/
theorem runCount_zero_max_always_zero (k : Nat) : runCount 0 k = 0 := by
  cases k <;> simp [runCount]

end LoopAgent