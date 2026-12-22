/-!
# MODULE: invocation_end_test
SOURCES: agent_test.go
The `TestNewInvocationContext_End` test: an agent that blocks waiting for context
cancellation, `ic.End(err)` cancels with cause, the first item from the event
stream carries the cancellation error, and `context.Cause(ctx)` returns exactly
the error passed to `End`.

## Source semantics
* `testAgent.Name()` = "TestAgent"; `Description()` = "".
* `testAgent.Run` delegates to its `run` callback.
* The `waitForCancel` callback blocks on `ctx.Done()` and then yields
  `(nil, ctx.Err())`.
* The test calls `ic.End(errors.New("end"))` concurrently.
* The event stream yields one item: (nil, ctx.Err()); the loop breaks on non-nil err.
* `context.Cause(ctx)` returns the error given to `ic.End`.

## Form template identifiers
context cancellation cause → `Cause` · waitForCancel callback → `waitForCancel` ·
agent name → `testAgentName` · item yielded after cancel → `cancelItem` ·
loop termination → `loopBreaks` · EndErr → `EndErr`.
-/

namespace InvocationEndTest

/-- Abstract: a cancel-aware context. -/
structure Ctx where
  done : Bool
  cause : Option String
deriving DecidableEq

def Ctx.cancel (c : Ctx) (err : String) : Ctx :=
  if c.done then c else { done := true, cause := some err }

def Ctx.err (c : Ctx) : Option String := if c.done then c.cause else none

/-- Abstract item from the event stream. -/
structure Item where
  event : Option String
  err : Option String

def waitForCancel (c : Ctx) : Item :=
  if c.done then { event := none, err := c.err } else { event := none, err := none }

-- § test agent interface

def testAgentName : String := "TestAgent"
def testAgentDesc : String := ""

/-- `testAgent.Name()` = "TestAgent". -/
theorem test_agent_name : testAgentName = "TestAgent" := rfl

/-- `testAgent.Description()` = "". -/
theorem test_agent_desc : testAgentDesc = "" := rfl

-- § End and cancellation cause

/-- `ic.End(err)` marks the context as done with the given cause. -/
theorem end_sets_done (c : Ctx) (e : String) (h : c.done = false) :
    (c.cancel e).done = true := by simp [Ctx.cancel, h]

/-- `context.Cause(ctx)` returns exactly the error passed to `End`. -/
theorem cause_is_end_error (c : Ctx) (e : String) (h : c.done = false) :
    (c.cancel e).cause = some e := by simp [Ctx.cancel, h]

/-- `context.Cause(ctx) = "end"` for the specific test case. -/
theorem cause_is_end (c : Ctx) (h : c.done = false) :
    ((c.cancel "end").cause.map (· = "end")) = some true := by
  simp [Ctx.cancel, h]

/-- Once cancelled the context stays cancelled (first cause wins). -/
theorem cancel_idempotent (c : Ctx) (e₁ e₂ : String) (h : c.done = false) :
    (c.cancel e₁).cancel e₂ = c.cancel e₁ := by
  simp [Ctx.cancel, h]

-- § waitForCancel callback behaviour

/-- After cancellation `waitForCancel` yields `(nil, ctx.Err())`. -/
theorem wait_yields_nil_event_on_cancel (c : Ctx) (e : String) (h : c.done = false) :
    (waitForCancel (c.cancel e)).event = none := by
  simp [waitForCancel, Ctx.cancel, h]

/-- After cancellation the error field is the cancellation error. -/
theorem wait_yields_cancel_error (c : Ctx) (e : String) (h : c.done = false) :
    (waitForCancel (c.cancel e)).err = some e := by
  simp [waitForCancel, Ctx.cancel, Ctx.err, h]

/-- Before cancellation `waitForCancel` yields nothing (blocked). -/
theorem wait_blocked_before_cancel (c : Ctx) (h : c.done = false) :
    (waitForCancel c).err = none := by simp [waitForCancel, h]

-- § loop termination

/-- The test loop breaks on the first item with non-nil err. -/
def loop (items : List Item) : Option String :=
  items.findSome? (·.err)

/-- The loop finds the cancellation error in the stream. -/
theorem loop_finds_cancel (c : Ctx) (e : String) (h : c.done = false) :
    loop [waitForCancel (c.cancel e)] = some e := by
  simp [loop, waitForCancel, Ctx.cancel, Ctx.err, h]

/-- If the first item has a nil event and non-nil err, the test asserts the error. -/
theorem item_check (item : Item) (h : item.event = none) (he : item.err = some "end") :
    item.err.isSome = true := by simp [he]

-- § context.Cause after the loop

/-- After `ic.End(errors.New("end"))`, `context.Cause(ctx).Error() = "end"`. -/
theorem context_cause_after_end (c : Ctx) (h : c.done = false) :
    (c.cancel "end").cause = some "end" := by simp [Ctx.cancel, h]

/-- `context.Cause` and `ctx.Err()` agree once cancelled. -/
theorem cause_eq_err (c : Ctx) (e : String) (h : c.done = false) :
    (c.cancel e).err = (c.cancel e).cause := by
  simp [Ctx.cancel, Ctx.err, h]

/-- The event from the stream is nil (not a real event). -/
theorem nil_event (c : Ctx) (e : String) :
    ∀ c' : Ctx, c'.done = true → (waitForCancel c').event = none := by
  intro c' hd; simp [waitForCancel, hd]

end InvocationEndTest