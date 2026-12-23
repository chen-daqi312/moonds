/-!
# MODULE: agent_invocation_context
SOURCES: agent.go
The `Agent` interface, the `InvocationContext` that carries one invocation
(user message → final response) through agent calls and LLM steps, the branch
naming scheme, cancellation via `End`, `StreamingMode` and `AgentRunConfig`.

## Source semantics
* An invocation runs agent calls one after another while each call transfers to
  another agent; it stops at the first call that does not transfer.
* An LLM agent call runs steps until a final response, a transfer, or `End`.
* A step calls the LLM exactly once and calls tools only if they were requested.
* A branch `a1.a2.a3` lists the ancestry path; peers never see each other's history.
* `NewInvocationContext` assigns `InvocationID = "e-" ++ uuid`, binds a cancel
  function, starts uncancelled and (in this commit) ignores its `agent` argument.
* `End(err)` cancels with cause `err`; like `context.WithCancelCause`, only the
  first cause is kept.
* `StreamingMode` has three distinct wire values "none", "sse", "bidi".

## Form template identifiers
Agent → `Agent` · InvocationContext → `InvocationContext` ·
step outcome → `StepOutcome` · LLM step loop → `runSteps` ·
agent call result → `CallResult` · invocation loop → `runInvocation` ·
Branch → `Branch` (List of agent names) · child branch → `Branch.child` ·
branch string → `Branch.render` · NewInvocationContext → `newInvocationContext` ·
End → `InvocationContext.end_` · cancel cause → `cancelCause` ·
StreamingMode → `StreamingMode` (`wire`) · AgentRunConfig → `AgentRunConfig`.
-/

namespace AgentInvocationContext

structure Agent where
  name : String
  description : String

-- § invocation structure

inductive StepOutcome where
  | final
  | transfer (target : String)
  | ended
  | cont
deriving DecidableEq

def StepOutcome.terminal : StepOutcome → Bool
  | .cont => false
  | _ => true

/-- A step: LLM calls made, tool calls made, whether tools were requested. -/
structure Step where
  llmCalls : Nat
  toolsRequested : Bool
  toolCalls : Nat
  outcome : StepOutcome

def Step.wellFormed (s : Step) : Prop :=
  s.llmCalls = 1 ∧ (s.toolsRequested = false → s.toolCalls = 0)

/-- The LLM agent call loop: run steps until a terminating outcome. -/
def runSteps : List StepOutcome → List StepOutcome
  | [] => []
  | o :: os => if o.terminal then [o] else o :: runSteps os

/-- One agent call either transfers to a named agent or finishes. -/
inductive CallResult where
  | transferTo (agent : String)
  | done
deriving DecidableEq

def CallResult.transfers : CallResult → Bool
  | .transferTo _ => true
  | .done => false

/-- The invocation loop: keep running agent calls while they transfer. -/
def runInvocation : List CallResult → List CallResult
  | [] => []
  | c :: cs => if c.transfers then c :: runInvocation cs else [c]

/-- A step that calls the LLM once and no tools is well formed when no tools were requested. -/
theorem step_llm_once (o : StepOutcome) :
    (Step.mk 1 false 0 o).wellFormed := ⟨rfl, fun _ => rfl⟩

/-- A well-formed step calls the LLM only once. -/
theorem step_single_llm_call (s : Step) (h : s.wellFormed) : s.llmCalls = 1 := h.1

/-- A well-formed step calls tools only if they were requested. -/
theorem step_tools_only_if_requested (s : Step) (h : s.wellFormed) (hn : 0 < s.toolCalls) :
    s.toolsRequested = true := by
  cases hr : s.toolsRequested
  · have := h.2 hr; omega
  · rfl

/-- The step loop only ever runs a prefix of the available steps. -/
theorem runSteps_prefix (os : List StepOutcome) : runSteps os <+: os := by
  induction os with
  | nil => exact List.nil_prefix
  | cons o os ih =>
    simp only [runSteps]
    split
    · exact ⟨os, rfl⟩
    · exact List.prefix_cons_inj o |>.mpr ih

/-- The step loop stops at the first final response, transfer or `End`:
no executed step before the last one terminated. -/
theorem runSteps_no_early_stop (os : List StepOutcome) :
    ∀ o ∈ (runSteps os).dropLast, o.terminal = false := by
  induction os with
  | nil => simp [runSteps]
  | cons o os ih =>
    intro x hx
    simp only [runSteps] at hx
    split at hx
    · simp at hx
    · rename_i h
      cases hr : runSteps os with
      | nil => simp [hr] at hx
      | cons a l =>
        rw [hr] at hx ih
        simp [List.dropLast] at hx
        rcases hx with hx | hx
        · rw [hx]; simpa using h
        · exact ih x hx

/-- A final response ends the LLM agent call immediately. -/
theorem final_ends_call (os : List StepOutcome) : runSteps (.final :: os) = [.final] := rfl

/-- A transfer ends the LLM agent call immediately. -/
theorem transfer_ends_call (t : String) (os : List StepOutcome) :
    runSteps (.transfer t :: os) = [.transfer t] := rfl

/-- `End` called by a callback or tool ends the LLM agent call immediately. -/
theorem end_ends_call (os : List StepOutcome) : runSteps (.ended :: os) = [.ended] := rfl

/-- An invocation runs at least one agent call when one is available. -/
theorem invocation_nonempty (c : CallResult) (cs : List CallResult) :
    runInvocation (c :: cs) ≠ [] := by
  simp only [runInvocation]; split <;> simp

/-- An invocation can contain several agent calls: transfers chain them. -/
theorem invocation_chains (a : String) (cs : List CallResult) :
    runInvocation (.transferTo a :: cs) = .transferTo a :: runInvocation cs := rfl

/-- An invocation stops at the first agent call that does not transfer. -/
theorem invocation_stops (cs : List CallResult) : runInvocation (.done :: cs) = [.done] := rfl

/-- Every agent call in an invocation except the last one transferred. -/
theorem invocation_transfers_before_last (cs : List CallResult) :
    ∀ c ∈ (runInvocation cs).dropLast, c.transfers = true := by
  induction cs with
  | nil => simp [runInvocation]
  | cons c cs ih =>
    intro x hx
    simp only [runInvocation] at hx
    split at hx
    · rename_i h
      cases hr : runInvocation cs with
      | nil => simp [hr] at hx
      | cons a l =>
        rw [hr] at hx ih
        simp [List.dropLast] at hx
        rcases hx with hx | hx
        · rw [hx]; exact h
        · exact ih x hx
    · simp at hx

-- § branches

abbrev Branch := List String

def Branch.child (b : Branch) (a : String) : Branch := b ++ [a]

def Branch.render (b : Branch) : String := String.intercalate "." b

/-- Branch format `agent_1.agent_2.agent_3`. -/
theorem branch_format :
    Branch.render (Branch.child (Branch.child (Branch.child [] "agent_1") "agent_2") "agent_3")
      = "agent_1.agent_2.agent_3" := by decide

/-- The parent is a prefix of the child branch (agent_1 is the parent of agent_2). -/
theorem parent_prefix (b : Branch) (a : String) : b <+: Branch.child b a := ⟨[a], rfl⟩

/-- Dropping the last segment of a child branch gives back the parent branch. -/
theorem child_parent (b : Branch) (a : String) : (Branch.child b a).dropLast = b := by
  simp [Branch.child]

/-- Peer sub-agents' branches are not ancestors of each other, so they don't see
each other's history. -/
theorem peers_isolated (b : Branch) (x y : String) (h : x ≠ y) :
    ¬ Branch.child b x <+: Branch.child b y := by
  intro hp
  have := hp.eq_of_length (by simp [Branch.child])
  simp_all [Branch.child]

-- § invocation context lifecycle

structure AgentRunConfig where
  responseModalities : List String := []
  streamingMode : String := "none"
  saveInputBlobsAsArtifacts : Bool := false
  supportCFC : Bool := false
  maxLLMCalls : Int := 0

structure InvocationContext where
  invocationID : String
  branch : Branch
  agent : Option Agent
  userContent : Option String
  runConfig : Option AgentRunConfig
  session : Option String
  cancelCause : Option (Option String)  -- `none`: live; `some e`: cancelled with cause e

def newInvocationContext (_agent : Agent) (uuid : String) : InvocationContext :=
  { invocationID := "e-" ++ uuid, branch := [], agent := none, userContent := none,
    runConfig := none, session := none, cancelCause := none }

def InvocationContext.end_ (ic : InvocationContext) (err : Option String) : InvocationContext :=
  match ic.cancelCause with
  | none => { ic with cancelCause := some err }
  | some _ => ic

/-- The invocation id set by `NewInvocationContext` is `"e-"` followed by a UUID. -/
theorem id_prefix (a : Agent) (u : String) :
    (newInvocationContext a u).invocationID.toList = ['e', '-'] ++ u.toList := by
  simp [newInvocationContext]

/-- Distinct UUIDs give distinct invocation ids. -/
theorem id_injective (a : Agent) (u v : String)
    (h : (newInvocationContext a u).invocationID = (newInvocationContext a v).invocationID) :
    u = v := by
  have := congrArg String.toList h
  simp [newInvocationContext] at this
  exact String.ext this

/-- A fresh invocation context has a live (uncancelled) bound context. -/
theorem new_not_cancelled (a : Agent) (u : String) :
    (newInvocationContext a u).cancelCause = none := rfl

/-- In this commit `NewInvocationContext` does not record the given agent. -/
theorem new_ignores_agent (a b : Agent) (u : String) :
    newInvocationContext a u = newInvocationContext b u := rfl

/-- `End` cancels the bound context. -/
theorem end_cancels (ic : InvocationContext) (e : Option String) :
    (ic.end_ e).cancelCause.isSome := by
  unfold InvocationContext.end_; split <;> simp_all

/-- `End` on a live context records `err` as the cancellation cause. -/
theorem end_cause (ic : InvocationContext) (h : ic.cancelCause = none) (e : Option String) :
    (ic.end_ e).cancelCause = some e := by
  simp [InvocationContext.end_, h]

/-- Only the first cause is kept: a second `End` changes nothing. -/
theorem end_first_cause_wins (ic : InvocationContext) (e₁ e₂ : Option String) :
    (ic.end_ e₁).end_ e₂ = ic.end_ e₁ := by
  cases h : ic.cancelCause <;> simp [InvocationContext.end_, h]

/-- `End` does not alter the invocation id or branch. -/
theorem end_preserves_id (ic : InvocationContext) (e : Option String) :
    (ic.end_ e).invocationID = ic.invocationID ∧ (ic.end_ e).branch = ic.branch := by
  unfold InvocationContext.end_; split <;> simp

-- § streaming mode and run config

inductive StreamingMode where
  | none | sse | bidi
deriving DecidableEq

def StreamingMode.wire : StreamingMode → String
  | .none => "none"
  | .sse => "sse"
  | .bidi => "bidi"

/-- The three streaming modes have the wire values "none", "sse", "bidi". -/
theorem streaming_wire :
    StreamingMode.none.wire = "none" ∧ StreamingMode.sse.wire = "sse" ∧
    StreamingMode.bidi.wire = "bidi" := ⟨rfl, rfl, rfl⟩

/-- Distinct streaming modes have distinct wire values. -/
theorem streaming_wire_injective (a b : StreamingMode) (h : a.wire = b.wire) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [StreamingMode.wire] at h)

/-- The zero `AgentRunConfig` has no LLM call limit set, no CFC and no streaming. -/
theorem default_run_config :
    ({} : AgentRunConfig).maxLLMCalls = 0 ∧ ({} : AgentRunConfig).supportCFC = false ∧
    ({} : AgentRunConfig).streamingMode = StreamingMode.none.wire := ⟨rfl, rfl, rfl⟩

/-- `Name()` and `Description()` return what the agent was declared with. -/
theorem agent_accessors (n d : String) :
    (Agent.mk n d).name = n ∧ (Agent.mk n d).description = d := ⟨rfl, rfl⟩

end AgentInvocationContext