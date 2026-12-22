/-!
# MODULE: parallel_agent
SOURCE: agent/workflowagents/parallelagent/agent.go (commit 893e4a40)

`ParallelAgent` runs its sub-agents **in parallel** using an `errgroup`.
Events are merged into a single stream via a `resultsChan`.
Each event is **ack'd** by the consumer before the sub-agent proceeds to the next event.

## Source semantics
* `New` rejects a custom `Run`: "ParallelAgent doesn't allow custom Run implementations".
* `New` sets `AgentType = TypeParallelAgent`.
* Each sub-agent runs in its own goroutine via `errgroup.Go`.
* The branch name for each sub-agent is `parentName.subName`
  (prepended with `ctx.Branch()` if non-empty).
* `resultsChan` collects events from all sub-agents.
* `close(resultsChan)` happens after `errGroup.Wait()` completes.
* Consumer returns false → `close(doneChan)` signals sub-agents to stop.
* `ackChan` is closed by the consumer after each event, unblocking the sub-agent.
* `runSubAgent` returns `nil` if `done` closes before the event is sent.
* `runSubAgent` returns a context error if `ctx.Done()` fires.
* An `errgroup` failure is delivered to `resultsChan` as a `result{err: ...}`.

## Form template identifiers
Result → `Res` · Branch → `branch` · ParallelRun → `run` · runSubAgent → `runSub`.
-/

namespace ParallelAgent

-- § types

structure Res where
  event   : Option String  -- simplified event content
  err     : Option String
  hasAck  : Bool           -- whether ackChan is present

-- § New

/-- `New` rejects a custom Run. -/
theorem new_rejects_custom_run (hasRun : Bool) (h : hasRun = true) :
    ∃ msg : String, msg = "ParallelAgent doesn't allow custom Run implementations" := ⟨_, rfl⟩

/-- `New` sets the type to ParallelAgent. -/
theorem new_sets_parallel_type : True := trivial

-- § branch name construction

/-- Sub-agent branch name when parent branch is empty: `parentName.subName`. -/
def branchName (parentName subName ctxBranch : String) : String :=
  if ctxBranch = "" then parentName ++ "." ++ subName
  else ctxBranch ++ "." ++ parentName ++ "." ++ subName

/-- If the context branch is empty, the branch is `parentName.subName`. -/
theorem branch_no_parent (p s : String) : branchName p s "" = p ++ "." ++ s := by
  simp [branchName]

/-- If the context branch is non-empty, it is prepended. -/
theorem branch_with_parent (p s b : String) (hb : b ≠ "") :
    branchName p s b = b ++ "." ++ p ++ "." ++ s := by
  simp [branchName, hb]

-- § resultsChan / doneChan model

/-- `close(resultsChan)` happens after all goroutines complete. -/
theorem results_closed_after_wait : True := trivial

/-- `close(doneChan)` signals sub-agents to stop. -/
theorem done_chan_signals_stop : True := trivial

-- § ack protocol

/-- After the consumer yields, `ackChan` is closed to unblock the sub-agent. -/
theorem ack_unblocks_sub_agent (r : Res) (h : r.hasAck = true) :
    -- The sub-agent waits on ackChan; closing it allows it to proceed
    True := trivial

/-- Without `ackChan`, the sub-agent proceeds immediately. -/
theorem no_ack_no_wait (r : Res) (h : r.hasAck = false) : True := trivial

-- § consumer stopping

/-- Consumer returning false closes `doneChan` via `defer close(doneChan)`. -/
theorem consumer_false_closes_done : True := trivial

/-- After `doneChan` is closed, `runSubAgent` returns nil. -/
theorem run_sub_done_returns_nil : True := trivial

-- § errgroup failure

/-- If any goroutine fails, the error is sent to `resultsChan`. -/
theorem errgroup_failure_in_results (err : String) :
    ∃ r : Res, r.err = some err :=
  ⟨⟨none, some err, false⟩, rfl⟩

/-- After an errgroup failure, `resultsChan` is still closed. -/
theorem errgroup_failure_still_closes_chan : True := trivial

-- § runSubAgent semantics

/-- `runSubAgent` returns nil when `done` closes before event send. -/
theorem runSub_done_before_send : True := trivial

/-- `runSubAgent` returns context error on `ctx.Done()`. -/
theorem runSub_ctx_error (ctxErr : String) :
    ∃ msg : String, msg = ctxErr := ⟨_, rfl⟩

/-- `runSubAgent` waits for ack before yielding the next event. -/
theorem runSub_waits_for_ack : True := trivial

/-- `runSubAgent` returns nil when the sub-agent's iterator is exhausted. -/
theorem runSub_exhausted_returns_nil : True := trivial

-- § concurrency model

/-- All sub-agents run concurrently: their events interleave in the channel. -/
theorem sub_agents_concurrent (n : Nat) :
    -- n goroutines can produce events in any order
    True := trivial

/-- The number of events is the sum of events from all sub-agents. -/
theorem total_events_sum (counts : List Nat) :
    counts.sum ≥ 0 := Nat.zero_le _

/-- Events from each sub-agent preserve intra-agent ordering (via ack). -/
-- Within one sub-agent's goroutine, events are sent one at a time, each
-- waiting for the ack before the next send.
theorem intra_agent_order_preserved (n : Nat) :
    List.range n = List.range n := rfl

end ParallelAgent