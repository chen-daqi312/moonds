/-!
# MODULE: agent_invocation_context
SOURCES: agent.go
Agent interface, the per-invocation context (id, branch, bound cancellable context),
streaming modes and run configuration, and the invocation → agent call → step
hierarchy described in the source comments.

## Source semantics
* `NewInvocationContext` derives a cancel-with-cause context from the parent and returns
  it together with an `InvocationContext` whose `InvocationID` is `"e-" ++ uuid` and whose
  only other set field is the cancel function. (Faithful to the source: the `agent`
  argument is NOT stored; every other field is left at its zero value.)
* `End(err)` cancels the bound context with cause `err`; Go's `CancelCauseFunc` keeps the
  first cause, and a `nil` cause becomes `context.Canceled`.
* A branch `agent_1.agent_2.agent_3` is a path; a child branch extends its parent by one
  name. An agent sees history from branches that are prefixes of its own, so peers are
  isolated from each other.
* An LLM agent call runs steps until a final response, a transfer, or `End`. A step calls
  the LLM exactly once, then the tools if requested; a step stops as soon as
  `end_invocation` is set. An invocation runs agent calls until no transfer is requested.
* `StreamingMode` has exactly three distinct wire values: "none", "sse", "bidi".

## Form template identifiers
Agent → AgentIface; InvocationContext → InvocationCtx; NewInvocationContext → newInvocationCtx;
InvocationContext.End → InvocationCtx.endWith; context.WithCancelCause → Ctx.cancel;
StreamingMode → StreamingMode; AgentRunConfig → AgentRunConfig; Branch → Branch (List String);
LLM agent call → runSteps; step → stepEvents / runStepActions; invocation → invoke.
-/

namespace EinsteinOS.Adk.AgentInvocation

/-- Go `error`, abstracted as its message. -/
abbrev Err := String
/-- The cause Go installs when a context is cancelled with a `nil` cause. -/
def canceledErr : Err := "context canceled"
/-- `genai.Content`, abstracted. -/
abbrev Content := String

-- § Agent interface

/-- The `Agent` interface: a name, a description and a `Run` method producing an event
stream or an error (the stream is abstracted by its element type `ev`). -/
structure AgentIface (ev : Type) where
  name : String
  description : String
  run : Unit → Except Err (List ev)

/-- "Run runs the agent with the invocation context": the result of `Run` is exactly what
the agent's `run` produces — either a stream or an error, never both. -/
theorem agent_run_stream_or_error {ev} (a : AgentIface ev) :
    (∃ s, a.run () = .ok s) ∨ (∃ e, a.run () = .error e) := by
  cases h : a.run () with
  | ok s => exact .inl ⟨s, rfl⟩
  | error e => exact .inr ⟨e, rfl⟩

-- § Cancellable context (context.WithCancelCause)

/-- A context: `cause = none` while live, `some e` once cancelled. -/
structure Ctx where
  cause : Option Err
  deriving DecidableEq, Repr

/-- `CancelCauseFunc`: the first cancellation wins; a `nil` cause becomes `Canceled`. -/
def Ctx.cancel (c : Ctx) (e : Option Err) : Ctx :=
  match c.cause with
  | none => ⟨some (e.getD canceledErr)⟩
  | some _ => c

/-- `ctx.Done()` is closed. -/
def Ctx.done (c : Ctx) : Bool := c.cause.isSome

/-- `WithCancelCause(parent)`: a child that inherits a cancellation already present. -/
def Ctx.withCancelCause (parent : Ctx) : Ctx := ⟨parent.cause⟩

/-- Cancelling a context always leaves it done. -/
theorem cancel_done (c : Ctx) (e : Option Err) : (c.cancel e).done = true := by
  unfold Ctx.cancel Ctx.done; cases h : c.cause <;> simp [h]

/-- Only the first cause is recorded: a second cancellation is a no-op. -/
theorem cancel_idempotent (c : Ctx) (e₁ e₂ : Option Err) :
    (c.cancel e₁).cancel e₂ = c.cancel e₁ := by
  unfold Ctx.cancel; cases h : c.cause <;> simp [h]

/-- A child of a live parent starts live. -/
theorem withCancelCause_live (p : Ctx) (h : p.cause = none) :
    (Ctx.withCancelCause p).done = false := by
  simp [Ctx.withCancelCause, Ctx.done, h]

-- § Streaming mode and run configuration

/-- `StreamingMode`. -/
inductive StreamingMode | none | sse | bidi
  deriving DecidableEq, Repr

/-- The Go string value of each mode. -/
def StreamingMode.wire : StreamingMode → String
  | .none => "none" | .sse => "sse" | .bidi => "bidi"

/-- `StreamingModeNone StreamingMode = "none"`. -/
theorem streamingModeNone_wire : StreamingMode.none.wire = "none" := rfl
/-- `StreamingModeSSE StreamingMode = "sse"`. -/
theorem streamingModeSSE_wire : StreamingMode.sse.wire = "sse" := rfl
/-- `StreamingModeBidi StreamingMode = "bidi"`. -/
theorem streamingModeBidi_wire : StreamingMode.bidi.wire = "bidi" := rfl

/-- The three wire values are pairwise distinct, so a mode round-trips through its string. -/
theorem streamingMode_wire_injective (a b : StreamingMode) (h : a.wire = b.wire) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [StreamingMode.wire] at h)

/-- `AgentRunConfig`: "the runtime related configuration" (speech/transcription configs
abstracted to options of strings). -/
structure AgentRunConfig where
  speechConfig : Option String := none
  outputAudioTranscriptionConfig : Option String := none
  responseModalities : List String := []
  streamingMode : StreamingMode := .none
  saveInputBlobsAsArtifacts : Bool := false
  supportCFC : Bool := false
  maxLLMCalls : Int := 0

/-- The Go zero value of `AgentRunConfig` has streaming mode `""`, modelled as `none`, and
every flag off. -/
theorem agentRunConfig_zero :
    ({} : AgentRunConfig).streamingMode = .none ∧ ({} : AgentRunConfig).supportCFC = false ∧
    ({} : AgentRunConfig).saveInputBlobsAsArtifacts = false ∧ ({} : AgentRunConfig).maxLLMCalls = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- § Branches

/-- A branch `agent_1.agent_2.agent_3` as its path of agent names. -/
abbrev Branch := List String

/-- The dotted textual form of a branch. -/
def Branch.render (b : Branch) : String := ".".intercalate b

/-- "agent_1 is the parent of agent_2": the child branch extends the parent by one name. -/
def Branch.child (b : Branch) (name : String) : Branch := b ++ [name]

/-- The format is `agent_1.agent_2.agent_3`. -/
theorem branch_render_example :
    Branch.render ["agent_1", "agent_2", "agent_3"] = "agent_1.agent_2.agent_3" := by decide

/-- Every ancestor branch is a prefix of its descendant. -/
theorem branch_parent_prefix (b : Branch) (n : String) : b <+: b.child n :=
  List.prefix_append b [n]

/-- An agent sees the history recorded on branch `src` iff `src` is a prefix of its own. -/
def visible (src viewer : Branch) : Prop := src <+: viewer

/-- "Branch is used when multiple sub-agents shouldn't see their peer agents' conversation
history": two distinct sub-agents of the same parent cannot see each other's history. -/
theorem peers_isolated (p : Branch) (a b : String) (h : a ≠ b) :
    ¬ visible (p.child a) (p.child b) := by
  intro hp
  have := List.IsPrefix.eq_of_length hp (by simp [Branch.child])
  simp [Branch.child] at this
  exact h this

/-- A sub-agent still sees its parent's history. -/
theorem child_sees_parent (p : Branch) (a : String) : visible p (p.child a) :=
  branch_parent_prefix p a

-- § InvocationContext

/-- `InvocationContext`; pointer fields are options, `session` is abstracted by its id. -/
structure InvocationCtx where
  invocationID : String
  branch : Branch := []
  agent : Option String := none
  userContent : Option Content := none
  runConfig : Option AgentRunConfig := none
  session : Option String := none
  hasSessionService : Bool := false
  ctx : Ctx

/-- `NewInvocationContext(ctx, agent)` with the given fresh uuid: returns the derived
context and the invocation context bound to it. -/
def newInvocationCtx (uuid : String) (parent : Ctx) (_agent : String) : Ctx × InvocationCtx :=
  let c := Ctx.withCancelCause parent
  (c, { invocationID := "e-" ++ uuid, ctx := c })

/-- "The id of this invocation context set by runner": it is `"e-"` followed by a uuid. -/
theorem new_id_format (u : String) (p : Ctx) (a : String) :
    (newInvocationCtx u p a).2.invocationID = "e-" ++ u := rfl

/-- The invocation id is never empty. -/
theorem new_id_nonempty (u : String) (p : Ctx) (a : String) :
    (newInvocationCtx u p a).2.invocationID ≠ "" := by
  intro h
  have := congrArg String.length h
  simp [newInvocationCtx, String.length_append] at this

/-- Distinct uuids give distinct invocation ids. -/
theorem new_id_injective (u v : String) (p : Ctx) (a : String)
    (h : (newInvocationCtx u p a).2.invocationID = (newInvocationCtx v p a).2.invocationID) :
    u = v := (String.append_right_inj "e-").mp h

/-- "returns context.Context that is bound to the invocation context". -/
theorem new_ctx_bound (u : String) (p : Ctx) (a : String) :
    (newInvocationCtx u p a).1 = (newInvocationCtx u p a).2.ctx := rfl

/-- Faithful to the source: the `agent` argument is not recorded, and every field other than
the id and the cancel binding is at its zero value. -/
theorem new_fields_zero (u : String) (p : Ctx) (a : String) :
    let ic := (newInvocationCtx u p a).2
    ic.agent = none ∧ ic.branch = [] ∧ ic.userContent = none ∧ ic.runConfig = none ∧
    ic.session = none ∧ ic.hasSessionService = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `End(err)`. -/
def InvocationCtx.endWith (ic : InvocationCtx) (e : Option Err) : InvocationCtx :=
  { ic with ctx := ic.ctx.cancel e }

/-- "End ends the invocation and cancels the context.Context bound to it". -/
theorem end_cancels (ic : InvocationCtx) (e : Option Err) : (ic.endWith e).ctx.done = true :=
  cancel_done _ _

/-- On a live invocation, `End(err)` records `err` as the cancellation cause. -/
theorem end_records_cause (ic : InvocationCtx) (e : Err) (h : ic.ctx.cause = none) :
    (ic.endWith (some e)).ctx.cause = some e := by
  simp [InvocationCtx.endWith, Ctx.cancel, h]

/-- `End(nil)` on a live invocation cancels with `context.Canceled`. -/
theorem end_nil_canceled (ic : InvocationCtx) (h : ic.ctx.cause = none) :
    (ic.endWith none).ctx.cause = some canceledErr := by
  simp [InvocationCtx.endWith, Ctx.cancel, h]

/-- Ending twice keeps the first cause. -/
theorem end_twice (ic : InvocationCtx) (e₁ e₂ : Option Err) :
    (ic.endWith e₁).endWith e₂ = ic.endWith e₁ := by
  simp [InvocationCtx.endWith, cancel_idempotent]

/-- Readonly fields: `End` changes nothing but the bound context. -/
theorem end_readonly (ic : InvocationCtx) (e : Option Err) :
    (ic.endWith e).invocationID = ic.invocationID ∧ (ic.endWith e).agent = ic.agent ∧
    (ic.endWith e).userContent = ic.userContent ∧ (ic.endWith e).session = ic.session ∧
    (ic.endWith e).branch = ic.branch := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- § Agent call: steps until final / transfer / End

/-- How a step finishes. -/
inductive StepEnd
  | final
  | transfer («to» : String)
  | endInvocation
  | continue
  deriving DecidableEq, Repr

/-- The three ways an LLM agent call stops. -/
def StepEnd.stops : StepEnd → Bool
  | .continue => false
  | _ => true

/-- "An LLM agent runs steps in a loop until …": the steps actually executed. -/
def runSteps : List StepEnd → List StepEnd
  | [] => []
  | s :: rest => if s.stops then [s] else s :: runSteps rest

/-- The executed steps are a prefix of the planned ones (steps run in order). -/
theorem runSteps_prefix (l : List StepEnd) : runSteps l <+: l := by
  induction l with
  | nil => exact List.nil_prefix
  | cons s rest ih =>
    unfold runSteps
    split
    · exact ⟨rest, rfl⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

/-- Every executed step except the last continued the loop. -/
theorem runSteps_continue_before (l : List StepEnd) :
    ∀ s ∈ (runSteps l).dropLast, s.stops = false := by
  induction l with
  | nil => simp [runSteps]
  | cons s rest ih =>
    unfold runSteps
    split
    · simp
    · rename_i hs
      intro x hx
      cases hr : runSteps rest with
      | nil => simp [hr] at hx
      | cons y ys =>
        rw [hr] at hx ih
        simp at hx
        rcases hx with rfl | hx
        · simpa using hs
        · exact ih x (by simpa [List.dropLast] using hx)

/-- "until 1. A final response is generated": a final step stops the loop. -/
theorem final_stops (rest : List StepEnd) : runSteps (.final :: rest) = [.final] := rfl

/-- "2. The agent transfers to another agent": a transfer stops the loop. -/
theorem transfer_stops (a : String) (rest : List StepEnd) :
    runSteps (.transfer a :: rest) = [.transfer a] := rfl

/-- "3. The InvocationContext.End is called by any callbacks or tools": stops the loop. -/
theorem end_stops (rest : List StepEnd) :
    runSteps (.endInvocation :: rest) = [.endInvocation] := rfl

-- § Step: one LLM call, then tools

/-- What happens inside a step. -/
inductive StepEvent
  | llm (resp : String)
  | tool (call : String)
  deriving DecidableEq, Repr

/-- Number of LLM calls in a trace. -/
def llmCalls : List StepEvent → Nat
  | [] => 0
  | .llm _ :: r => llmCalls r + 1
  | .tool _ :: r => llmCalls r

theorem llmCalls_append (a b : List StepEvent) : llmCalls (a ++ b) = llmCalls a + llmCalls b := by
  induction a with
  | nil => simp [llmCalls]
  | cons x xs ih => cases x <;> simp [llmCalls, ih] <;> omega

theorem llmCalls_tools (cs : List String) : llmCalls (cs.map StepEvent.tool) = 0 := by
  induction cs <;> simp [llmCalls, *]

/-- A step: the LLM response and the tool calls it requests (possibly none). -/
def stepEvents (resp : String) (requested : List String) : List StepEvent :=
  .llm resp :: requested.map .tool

/-- "A step 1. Calls the LLM only once and yields its response." -/
theorem step_one_llm_call (r : String) (cs : List String) : llmCalls (stepEvents r cs) = 1 := by
  simp [stepEvents, llmCalls, llmCalls_tools]

/-- The LLM call comes first in the step. -/
theorem step_llm_first (r : String) (cs : List String) : (stepEvents r cs).head? = some (.llm r) := rfl

/-- "2. Calls the tools and yields their responses if requested": exactly the requested tools,
in order, and none when none are requested. -/
theorem step_tools_if_requested (r : String) (cs : List String) :
    (stepEvents r cs).tail = cs.map .tool ∧ (cs = [] → stepEvents r cs = [.llm r]) := by
  constructor
  · rfl
  · intro h; simp [stepEvents, h]

/-- "The summarization of the function response is considered another step, since it is
another llm call": over any sequence of steps, LLM calls and steps are in bijection. -/
theorem steps_eq_llm_calls (steps : List (String × List String)) :
    llmCalls (steps.flatMap fun s => stepEvents s.1 s.2) = steps.length := by
  induction steps with
  | nil => simp [llmCalls]
  | cons s ss ih => simp [List.flatMap_cons, llmCalls_append, step_one_llm_call, ih]; omega

/-- An action within a step, with whether it set `end_invocation`. -/
structure StepAction where
  ev : StepEvent
  endInvocation : Bool

/-- "A step ends when it's done calling llm and tools, or if the end_invocation is set to true
at any time": run actions up to and including the first that sets the flag. -/
def runStepActions : List StepAction → List StepAction
  | [] => []
  | a :: r => if a.endInvocation then [a] else a :: runStepActions r

/-- With the flag never set, the step runs all its actions. -/
theorem step_runs_all (l : List StepAction) (h : ∀ a ∈ l, a.endInvocation = false) :
    runStepActions l = l := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp at h
    simp [runStepActions, h.1, ih h.2]

/-- Once the flag is set, nothing after it runs. -/
theorem step_stops_at_end (pre post : List StepAction) (a : StepAction)
    (hpre : ∀ x ∈ pre, x.endInvocation = false) (ha : a.endInvocation = true) :
    runStepActions (pre ++ a :: post) = pre ++ [a] := by
  induction pre with
  | nil => simp [runStepActions, ha]
  | cons x xs ih =>
    simp at hpre
    simp [runStepActions, hpre.1, ih hpre.2]

-- § Invocation: agent calls until no transfer

/-- "An invocation runs an agent until it does not request to transfer to another agent":
`next a` is the transfer requested by agent `a`'s call (if any); `fuel` bounds the chain. -/
def invoke (next : String → Option String) : Nat → String → List String
  | 0, a => [a]
  | n + 1, a =>
    match next a with
    | none => [a]
    | some b => a :: invoke next n b

/-- "Starts with a user message …": the first agent call is the root agent's. -/
theorem invoke_head (next : String → Option String) (n : Nat) (a : String) :
    (invoke next n a).head? = some a := by
  cases n <;> simp [invoke]; split <;> simp

/-- "Can contain one or multiple agent calls": never zero. -/
theorem invoke_nonempty (next : String → Option String) (n : Nat) (a : String) :
    invoke next n a ≠ [] := by
  cases n <;> simp [invoke]; split <;> simp

/-- An agent that does not transfer ends the invocation with its own call. -/
theorem invoke_no_transfer (next : String → Option String) (n : Nat) (a : String)
    (h : next a = none) : invoke next n a = [a] := by
  cases n <;> simp [invoke, h]

/-- A transfer hands the invocation to the target agent as the next agent call. -/
theorem invoke_transfer (next : String → Option String) (n : Nat) (a b : String)
    (h : next a = some b) : invoke next (n + 1) a = a :: invoke next n b := by
  simp [invoke, h]

end EinsteinOS.Adk.AgentInvocation