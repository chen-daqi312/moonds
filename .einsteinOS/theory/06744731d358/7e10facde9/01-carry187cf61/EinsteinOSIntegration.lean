/-!
# MODULE: einsteinos_integration
SOURCES: agent.go, event.go, session.go, internal/runner/runner.go, tool.go, llm.go
Cross-module integration properties: how `Runner`, `Agent`, `Session`,
`Event`, `Tool` and `LLMRequest` compose into a coherent pipeline.

## Source semantics
* `runner.Run` → creates session → builds `InvocationContext` → calls `agent.Run`
  → yields `EventStream` → events are appended to the session.
* An `EventStream` is a prefix of everything the agent could produce.
* Every event is tagged with the invocation id of the context that produced it.
* A tool's `ProcessRequest` runs before the LLM call in each step.
* `ToolContext.FunctionCallID` connects each tool response to its LLM-side call.
* `StateDelta` from event actions accumulates across events in FIFO order.
* The session holds the full history; `NumRecentEvents` limits what `Get` returns
  without discarding the stored history.

## Form template identifiers
Pipeline step → `PipelineStep` · event sequence → `EventSeq` ·
invocation tag → `taggedWith` · state accumulation → `foldDeltas` ·
tool-to-llm id link → `idLink` · history / recent split → `histRecent`.
-/

namespace EinsteinOSIntegration

-- Minimal shared types
structure Event where
  id : String
  invocationID : String
  author : String
  stateDelta : List (String × String)

structure Session where
  id : String
  events : List Event

inductive PipelineStep where
  | createSession
  | buildContext
  | runAgent
  | appendEvent
  | done
deriving DecidableEq

/-- The pipeline is ordered: createSession < buildContext < runAgent < appendEvent. -/
def stepOrder : PipelineStep → Nat
  | .createSession => 0
  | .buildContext  => 1
  | .runAgent      => 2
  | .appendEvent   => 3
  | .done          => 4

-- § event tagging

def taggedWith (invID : String) (evs : List Event) : Bool :=
  evs.all (fun e => e.invocationID == invID)

/-- All events produced by one invocation carry that invocation's id. -/
theorem events_tagged (invID : String) (evs : List Event)
    (h : ∀ e ∈ evs, e.invocationID = invID) : taggedWith invID evs = true := by
  simp only [taggedWith, List.all_eq_true]
  intro e he
  simpa using h e he

/-- An empty event sequence is trivially tagged with any invocation id. -/
theorem empty_tagged (invID : String) : taggedWith invID [] = true := rfl

/-- Events from two different invocations cannot both be tagged with one id (unless same id). -/
theorem tags_disjoint (id1 id2 : String) (h : id1 ≠ id2)
    (e1 e2 : Event) (h1 : e1.invocationID = id1) (h2 : e2.invocationID = id2) :
    e1.invocationID ≠ e2.invocationID := by rw [h1, h2]; exact h

-- § event stream is a prefix

/-- The consumer of an EventStream sees a prefix of what the agent produced. -/
def isPrefix {α} (sub full : List α) : Prop := sub <+: full

/-- A stream that stops early is still a prefix of the full stream. -/
theorem stream_prefix_delivered {α} (full : List α) (n : Nat) (h : n ≤ full.length) :
    full.take n <+: full := List.take_prefix n full


/-- If `a` and `b` are both prefixes of `full` and `a` is shorter, then `a <+: b`. -/
theorem prefix_transitivity {α} (a b full : List α) (ha : a <+: full) (hb : b <+: full)
    (hlen : a.length ≤ b.length) : a <+: b := by
  obtain ⟨t, ht⟩ := ha; obtain ⟨s, hs⟩ := hb
  have heq : a ++ t = b ++ s := ht.trans hs.symm
  have htb : b.take a.length = a := by
    have h1 : (a ++ t).take a.length = a := List.take_left' rfl
    have h2 : (a ++ t).take a.length = b.take a.length := by
      rw [heq, List.take_append_of_le_length hlen]
    rw [h1] at h2; exact h2.symm
  rw [List.prefix_iff_eq_take]; exact htb.symm

-- § pipeline step ordering

/-- `createSession` must precede `buildContext`. -/
theorem session_before_context :
    stepOrder .createSession < stepOrder .buildContext := by decide

/-- `buildContext` must precede `runAgent`. -/
theorem context_before_agent :
    stepOrder .buildContext < stepOrder .runAgent := by decide

/-- `runAgent` must precede `appendEvent`. -/
theorem run_before_append :
    stepOrder .runAgent < stepOrder .appendEvent := by decide

/-- The pipeline order is strict total order on the four active steps. -/
theorem pipeline_total_order :
    stepOrder .createSession < stepOrder .buildContext ∧
    stepOrder .buildContext  < stepOrder .runAgent     ∧
    stepOrder .runAgent      < stepOrder .appendEvent  := ⟨by decide, by decide, by decide⟩

-- § state delta accumulation

abbrev State := String → Option String

def applyDelta (st : State) : List (String × String) → State
  | [] => st
  | (k, v) :: d => fun x => if x = k then some v else applyDelta st d x

def foldDeltas (st : State) (evs : List Event) : State :=
  evs.foldl (fun acc e => applyDelta acc e.stateDelta) st

/-- A single event's delta is applied to the state. -/
theorem fold_single (st : State) (e : Event) :
    foldDeltas st [e] = applyDelta st e.stateDelta := by simp [foldDeltas]

/-- Folding deltas across events is associative (left fold). -/
theorem fold_append (st : State) (evs1 evs2 : List Event) :
    foldDeltas st (evs1 ++ evs2) = foldDeltas (foldDeltas st evs1) evs2 := by
  simp [foldDeltas, List.foldl_append]

/-- Adding an event at the end extends the accumulated state. -/
theorem fold_snoc (st : State) (evs : List Event) (e : Event) :
    foldDeltas st (evs ++ [e]) = applyDelta (foldDeltas st evs) e.stateDelta := by
  simp [foldDeltas, List.foldl_append]

/-- An empty event list leaves the state unchanged. -/
theorem fold_empty (st : State) : foldDeltas st [] = st := rfl

-- § FunctionCallID link (tool → LLM)

/-- `FunctionCallID` links a tool response to its originating LLM call. -/
structure FunctionCall where
  id : String
  name : String

structure FunctionResponse where
  callID : String
  result : String

def idLink (calls : List FunctionCall) (resp : FunctionResponse) : Option FunctionCall :=
  calls.find? (fun c => c.id == resp.callID)

/-- A response whose callID matches an LLM call is linked to that call. -/
theorem response_links_to_call (calls : List FunctionCall) (c : FunctionCall) (resp : FunctionResponse)
    (hc : c ∈ calls) (hid : resp.callID = c.id) :
    (idLink calls resp).isSome := by
  simp only [idLink, List.find?_isSome]
  exact ⟨c, hc, by simp [hid]⟩

/-- A response with no matching call id returns no link. -/
theorem response_no_link (calls : List FunctionCall) (resp : FunctionResponse)
    (h : ∀ c ∈ calls, c.id ≠ resp.callID) :
    idLink calls resp = none := by
  apply List.find?_eq_none.mpr
  intro c hc
  simp only [Bool.not_eq_true, beq_eq_false_iff_ne]
  exact h c hc

-- § history / recent split

def histRecent (evs : List Event) (n : Nat) : List Event × List Event :=
  if n = 0 then (evs, evs)
  else (evs, evs.drop (evs.length - n))

/-- The full history is never discarded by `NumRecentEvents`. -/
theorem history_preserved (evs : List Event) (n : Nat) :
    (histRecent evs n).1 = evs := by simp [histRecent]; split <;> rfl

/-- `NumRecentEvents = 0` returns the full event list as recent too. -/
theorem recent_zero_is_all (evs : List Event) : (histRecent evs 0).2 = evs := by
  simp [histRecent]

/-- `NumRecentEvents = n > 0` returns at most `n` events. -/
theorem recent_bounded (evs : List Event) (n : Nat) (h : 0 < n) :
    (histRecent evs n).2.length ≤ n := by
  simp only [histRecent]
  have hne : ¬(n = 0) := Nat.pos_iff_ne_zero.mp h
  simp only [histRecent, hne, ↓reduceIte, List.length_drop]; omega

/-- The recent slice is a suffix of the full history. -/
theorem recent_suffix (evs : List Event) (n : Nat) (h : 0 < n) :
    (histRecent evs n).2 <:+ evs := by
  have hne : ¬(n = 0) := Nat.pos_iff_ne_zero.mp h
  simp only [histRecent, hne, ↓reduceIte]
  exact List.drop_suffix _ _

end EinsteinOSIntegration