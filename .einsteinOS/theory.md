
## FILE: /mnt/user-data/outputs/AgentInvocationContext.lean
/-!
# MODULE: agent_invocation_context
SOURCES: agent.go
Formal model of the agent contract in `agent.go`: the `Agent` interface (Name, Description, Run),
the `InvocationContext` record and its unimplemented `Cancel`, the three `StreamingMode`
constants, `AgentRunConfig` with Go zero values, and `NewInvocationID` over a UUID source.

## Source semantics
- An agent is fully determined by its three methods; `Run` takes the caller context and the
  parent invocation context and yields either an event stream or an error.
- `InvocationContext` carries invocation id, branch, agent, end flag, user content, run config,
  session service and session; its Go zero value has every pointer nil and `EndInvocation = false`.
- `Cancel` panics with "unimplemented" for every argument; its documented intent is
  adk-python `end_invocation`, i.e. setting the end flag.
- `StreamingMode` has exactly the string values "none", "sse", "bidi"; the Go zero value of the
  string type is "", which is none of them.
- `NewInvocationID` returns a fresh UUID string (36 characters); successive ids are distinct.

## Form template identifiers
- `Agent` → `AgentIface{name, description, run}`
- `InvocationContext` → `InvocationCtx{invocation_id, branch, agent, end_invocation, user_content, run_config, session_service, session}`
- `InvocationContext.Cancel` → `InvocationCtx::cancel` (panics: unimplemented)
- `StreamingMode{None,SSE,Bidi}` → `StreamingMode::{kNone,kSse,kBidi}` with wire strings
- `AgentRunConfig` → `AgentRunConfig{...}` (zero-initialised)
- `NewInvocationID` → `new_invocation_id(UuidSource&)`
-/

namespace EinsteinOS.AgentInvocationContext

-- § Panic model

/-- A Go `panic("unimplemented")` is modelled as the single panic value `unimplemented`. -/
inductive Panic where
  | unimplemented
  deriving DecidableEq, Repr

/-- There is exactly one panic value in this module's model. -/
theorem panic_unique (p q : Panic) : p = q := by
  cases p; cases q; rfl

-- § Agent interface

/-- `type Agent interface { Name; Description; Run }`. `Ctx` is `context.Context`, `Ic` the
parent invocation context, `Stream` the `EventStream`, `Err` Go's `error`. -/
structure Agent (Ctx Ic Stream Err : Type) where
  name : String
  description : String
  run : Ctx → Ic → Except Err Stream

/-- "Agent is the agent type": an agent is fully determined by Name, Description and Run. -/
theorem agent_ext {Ctx Ic Stream Err : Type} (a b : Agent Ctx Ic Stream Err)
    (hn : a.name = b.name) (hd : a.description = b.description) (hr : a.run = b.run) :
    a = b := by
  cases a; cases b; simp_all

/-- "Run runs the agent with the invocation context": `Run` is a function of exactly the caller
context and the parent invocation context — equal inputs give equal results. -/
theorem agent_run_deterministic {Ctx Ic Stream Err : Type} (a : Agent Ctx Ic Stream Err)
    (c₁ c₂ : Ctx) (p₁ p₂ : Ic) (hc : c₁ = c₂) (hp : p₁ = p₂) : a.run c₁ p₁ = a.run c₂ p₂ := by
  subst hc; subst hp; rfl

/-- `Run` returns `(EventStream, error)`: every result is either a stream or an error, never both. -/
theorem agent_run_result_dichotomy {Ctx Ic Stream Err : Type} (a : Agent Ctx Ic Stream Err)
    (c : Ctx) (p : Ic) :
    (∃ s, a.run c p = .ok s) ∨ (∃ e, a.run c p = .error e) := by
  cases h : a.run c p with
  | ok s => exact Or.inl ⟨s, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

-- § InvocationContext

/-- `type InvocationContext struct`. Go pointer/interface fields are `Option`s (nil = `none`). -/
structure InvocationContext (A Content Cfg Svc Sess : Type) where
  invocationID : String
  branch : String
  agent : Option A
  endInvocation : Bool
  userContent : Option Content
  runConfig : Option Cfg
  sessionService : Option Svc
  session : Option Sess

/-- The Go zero value `InvocationContext{}`. -/
def InvocationContext.zero {A Content Cfg Svc Sess : Type} : InvocationContext A Content Cfg Svc Sess :=
  { invocationID := "", branch := "", agent := none, endInvocation := false,
    userContent := none, runConfig := none, sessionService := none, session := none }

/-- "InvocationContext is the agent invocation context": its zero value has not ended and has no
agent, session or session service attached. -/
theorem invocationContext_zero {A Content Cfg Svc Sess : Type} :
    let z := (InvocationContext.zero : InvocationContext A Content Cfg Svc Sess)
    z.endInvocation = false ∧ z.agent = none ∧ z.session = none ∧ z.sessionService = none ∧
    z.userContent = none ∧ z.runConfig = none ∧ z.invocationID = "" ∧ z.branch = "" := by
  simp [InvocationContext.zero]

-- § Cancel

/-- `func (ic *InvocationContext) Cancel(error) { panic("unimplemented") }`. -/
def InvocationContext.cancel {A Content Cfg Svc Sess Err : Type}
    (_ic : InvocationContext A Content Cfg Svc Sess) (_e : Err) : Except Panic Unit :=
  .error .unimplemented

/-- "Cancel cancels the invocation" — as written, it panics with "unimplemented" for every
context and every error argument. -/
theorem cancel_always_panics {A Content Cfg Svc Sess Err : Type}
    (ic : InvocationContext A Content Cfg Svc Sess) (e : Err) :
    ic.cancel e = .error .unimplemented := rfl

/-- `Cancel` never returns normally. -/
theorem cancel_never_returns {A Content Cfg Svc Sess Err : Type}
    (ic : InvocationContext A Content Cfg Svc Sess) (e : Err) :
    ¬ ∃ u, ic.cancel e = .ok u := by
  rintro ⟨u, h⟩; cases h

/-- The intended semantics from the TODO: adk-python `end_invocation` sets the end flag. -/
def InvocationContext.endInvocationSpec {A Content Cfg Svc Sess : Type}
    (ic : InvocationContext A Content Cfg Svc Sess) : InvocationContext A Content Cfg Svc Sess :=
  { ic with endInvocation := true }

/-- "this implements adk-python InvocationContext.end_invocation": the intended effect marks the
invocation ended, keeps every other field, and is idempotent. -/
theorem endInvocationSpec_props {A Content Cfg Svc Sess : Type}
    (ic : InvocationContext A Content Cfg Svc Sess) :
    ic.endInvocationSpec.endInvocation = true ∧
    ic.endInvocationSpec.invocationID = ic.invocationID ∧
    ic.endInvocationSpec.branch = ic.branch ∧
    ic.endInvocationSpec.session = ic.session ∧
    ic.endInvocationSpec.endInvocationSpec = ic.endInvocationSpec := by
  simp [InvocationContext.endInvocationSpec]

-- § StreamingMode

/-- `type StreamingMode string` with constants None, SSE, Bidi. -/
inductive StreamingMode where
  | none
  | sse
  | bidi
  deriving DecidableEq, Repr

/-- The wire string of each constant. -/
def StreamingMode.toGo : StreamingMode → String
  | .none => "none"
  | .sse => "sse"
  | .bidi => "bidi"

/-- Parse a Go `StreamingMode` string back to a constant. -/
def StreamingMode.ofGo? : String → Option StreamingMode
  | "none" => some .none
  | "sse" => some .sse
  | "bidi" => some .bidi
  | _ => Option.none

/-- `StreamingModeNone = "none"`, `StreamingModeSSE = "sse"`, `StreamingModeBidi = "bidi"`. -/
theorem streamingMode_values :
    StreamingMode.none.toGo = "none" ∧ StreamingMode.sse.toGo = "sse" ∧
    StreamingMode.bidi.toGo = "bidi" := ⟨rfl, rfl, rfl⟩

/-- Every constant round-trips through its string. -/
theorem streamingMode_roundtrip (m : StreamingMode) : StreamingMode.ofGo? m.toGo = some m := by
  cases m <;> decide

/-- The three constants have pairwise distinct strings. -/
theorem streamingMode_toGo_injective (m₁ m₂ : StreamingMode) (h : m₁.toGo = m₂.toGo) : m₁ = m₂ := by
  have := congrArg StreamingMode.ofGo? h
  rw [streamingMode_roundtrip, streamingMode_roundtrip] at this
  exact Option.some.inj this

/-- There are exactly three streaming modes. -/
theorem streamingMode_cases (m : StreamingMode) :
    m = .none ∨ m = .sse ∨ m = .bidi := by
  cases m <;> simp

/-- The Go zero value of `StreamingMode` is `""`, which is none of the declared constants. -/
theorem streamingMode_zero_is_not_a_constant : StreamingMode.ofGo? "" = Option.none := by decide

-- § AgentRunConfig

/-- `type AgentRunConfig struct`, with Go zero values as defaults. The streaming mode is stored
as its Go string so that the zero value `""` is representable. -/
structure AgentRunConfig (Speech Transcr : Type) where
  speechConfig : Option Speech := Option.none
  outputAudioTranscriptionConfig : Option Transcr := Option.none
  responseModalities : List String := []
  streamingMode : String := ""
  saveInputBlobsAsArtifacts : Bool := false
  supportCFC : Bool := false
  maxLLMCalls : Int := 0

/-- "AgentRunConfig represents the runtime related configuration": the zero configuration has no
speech or transcription config, no modalities, CFC and blob-saving off, and `MaxLLMCalls = 0`. -/
theorem agentRunConfig_zero {Speech Transcr : Type} :
    let c : AgentRunConfig Speech Transcr := {}
    c.speechConfig = Option.none ∧ c.outputAudioTranscriptionConfig = Option.none ∧
    c.responseModalities = [] ∧ c.saveInputBlobsAsArtifacts = false ∧
    c.supportCFC = false ∧ c.maxLLMCalls = 0 := by
  simp

/-- The zero configuration's streaming mode does not name any declared `StreamingMode`. -/
theorem agentRunConfig_zero_streamingMode {Speech Transcr : Type} :
    StreamingMode.ofGo? ({} : AgentRunConfig Speech Transcr).streamingMode = Option.none :=
  streamingMode_zero_is_not_a_constant

-- § NewInvocationID

/-- `uuid.NewString` as an injective generator indexed by a counter, producing 36-char strings. -/
structure UuidSource where
  gen : Nat → String
  inj : ∀ a b, gen a = gen b → a = b
  len : ∀ n, (gen n).length = 36

/-- `NewInvocationID` with explicit generator state: returns the id and the next state. -/
def newInvocationID (u : UuidSource) (n : Nat) : String × Nat := (u.gen n, n + 1)

/-- "NewInvocationID creates a new flow invocation ID": the id is a 36-character UUID string. -/
theorem newInvocationID_length (u : UuidSource) (n : Nat) : (newInvocationID u n).1.length = 36 :=
  u.len n

/-- Two successive calls produce different invocation ids. -/
theorem newInvocationID_fresh (u : UuidSource) (n : Nat) :
    (newInvocationID u n).1 ≠ (newInvocationID u (newInvocationID u n).2).1 := by
  intro h
  have := u.inj _ _ h
  simp [newInvocationID] at this

/-- Ids drawn from distinct generator states are distinct. -/
theorem newInvocationID_distinct (u : UuidSource) (i j : Nat) (hij : i ≠ j) :
    (newInvocationID u i).1 ≠ (newInvocationID u j).1 := by
  intro h; exact hij (u.inj _ _ h)

end EinsteinOS.AgentInvocationContext



## FILE: /mnt/user-data/outputs/EventModel.lean
/-!
# MODULE: event_model
SOURCES: event.go
Formal model of conversation events in `event.go`: `NewEvent`, the `Event` record, the
`EventStream` iterator, the dotted `Branch` hierarchy that hides peer agents' history,
`EventAction` with its state delta, and `EventState`.

## Source semantics
- `NewEvent(inv)` sets a fresh UUID id, the given invocation id and the current time; every other
  field is its zero value. Successive events get distinct ids.
- `EventStream = iter.Seq2[*Event, error]`: a consumer reads (event, error) pairs in order and
  stops at the first error.
- `LongRunningToolIDs` is only meaningful on a function-call event; `Author` is "user" or the name
  of an agent.
- `Branch` is `agent_1.agent_2.agent_3`, each segment the parent of the next. An event is visible
  to an agent iff the event's branch is a prefix of the agent's branch, so peers do not see each other.
- `EventAction`: `SkipSummarization` only on function-response events; a non-empty
  `TransferToAgent` names the transfer target; `Escalate` defaults to false; `StateDelta` overrides
  the session state key by key.

## Form template identifiers
- `Event` → `Event{id, time, invocation_id, long_running_tool_ids, author, branch, actions, llm_response}`
- `NewEvent` → `Event::make(UuidSource&, Clock&, invocation_id)`
- `EventStream` → `EventStream` (ordered pairs, drained up to first error)
- `Branch` → `BranchPath` (segments joined by '.'), `visible_to(event_branch, agent_branch)`
- `EventAction` → `EventAction{skip_summarization, transfer_to_agent, escalate, state_delta}`
- `EventState` → `EventState` (string-keyed map, delta wins)
-/

namespace EinsteinOS.EventModel

-- § UUID and clock

/-- `uuid.NewString` as an injective counter-indexed generator. -/
structure UuidSource where
  gen : Nat → String
  inj : ∀ a b, gen a = gen b → a = b

-- § Event

/-- `type EventAction struct`, with Go zero values as defaults. `V` is the `any` value type. -/
structure EventAction (V : Type) where
  skipSummarization : Bool := false
  transferToAgent : String := ""
  escalate : Bool := false
  stateDelta : List (String × V) := []

/-- `type Event struct`. `Time` is `time.Time`; `Resp` is `LLMResponse`. -/
structure Event (Time Resp V : Type) where
  id : String
  time : Time
  invocationID : String
  longRunningToolIDs : List String := []
  author : String := ""
  branch : String := ""
  actions : List (EventAction V) := []
  llmResponse : Option Resp := none

/-- `NewEvent(invocationID)` with explicit UUID state and clock reading `now`. -/
def newEvent {Time Resp V : Type} (u : UuidSource) (n : Nat) (now : Time) (inv : String) :
    Event Time Resp V × Nat :=
  ({ id := u.gen n, time := now, invocationID := inv }, n + 1)

/-- "NewEvent creates a new event": it carries the given invocation id and the current time. -/
theorem newEvent_sets_invocation_and_time {Time Resp V : Type} (u : UuidSource) (n : Nat)
    (now : Time) (inv : String) :
    (newEvent (Resp := Resp) (V := V) u n now inv).1.invocationID = inv ∧
    (newEvent (Resp := Resp) (V := V) u n now inv).1.time = now := ⟨rfl, rfl⟩

/-- Every field other than id, time and invocation id starts at its zero value. -/
theorem newEvent_zero_fields {Time Resp V : Type} (u : UuidSource) (n : Nat) (now : Time)
    (inv : String) :
    let e := (newEvent (Resp := Resp) (V := V) u n now inv).1
    e.longRunningToolIDs = [] ∧ e.author = "" ∧ e.branch = "" ∧ e.actions = [] ∧
    e.llmResponse = none := by
  simp [newEvent]

/-- "The followings are set by the session": successive events get distinct ids. -/
theorem newEvent_ids_fresh {Time Resp V : Type} (u : UuidSource) (n : Nat) (t₁ t₂ : Time)
    (i₁ i₂ : String) :
    (newEvent (Resp := Resp) (V := V) u n t₁ i₁).1.id ≠
    (newEvent (Resp := Resp) (V := V) u (newEvent (Resp := Resp) (V := V) u n t₁ i₁).2 t₂ i₂).1.id := by
  intro h
  have := u.inj _ _ h
  simp [newEvent] at this

-- § EventStream

/-- `EventStream = iter.Seq2[*Event, error]`, as the finite ordered list of yielded pairs. -/
abbrev EventStream (Ev Err : Type) := List (Ev × Option Err)

/-- A consumer that ranges over the stream, collecting events and stopping at the first error. -/
def drain {Ev Err : Type} : EventStream Ev Err → List Ev × Option Err
  | [] => ([], none)
  | (_, some err) :: _ => ([], some err)
  | (ev, none) :: rest => let r := drain rest; (ev :: r.1, r.2)

/-- On a stream with no errors the consumer sees every event, in order, and no error. -/
theorem drain_no_error {Ev Err : Type} (evs : List Ev) :
    drain (evs.map (fun e => (e, (none : Option Err)))) = (evs, none) := by
  induction evs with
  | nil => rfl
  | cons e rest ih => simp [drain, ih]

/-- Events after the first error are never delivered. -/
theorem drain_stops_at_error {Ev Err : Type} (pre : List Ev) (ev : Ev) (err : Err)
    (post : EventStream Ev Err) :
    drain (pre.map (fun e => (e, (none : Option Err))) ++ (ev, some err) :: post) =
      (pre, some err) := by
  induction pre with
  | nil => rfl
  | cons e rest ih => simp [drain, ih]

-- § Long-running tool ids and author

/-- "Only valid for function call event": well-formedness w.r.t. a classifier `isFunctionCall`. -/
def longRunningWellFormed {Time Resp V : Type} (isFunctionCall : Option Resp → Bool)
    (e : Event Time Resp V) : Prop :=
  e.longRunningToolIDs ≠ [] → isFunctionCall e.llmResponse = true

/-- "Agent client will know from this field about which function call is long running." -/
def isLongRunning {Time Resp V : Type} (e : Event Time Resp V) (callID : String) : Bool :=
  e.longRunningToolIDs.contains callID

/-- A fresh event is well-formed for any classifier: it lists no long-running ids. -/
theorem newEvent_longRunning_wf {Time Resp V : Type} (isFC : Option Resp → Bool) (u : UuidSource)
    (n : Nat) (now : Time) (inv : String) :
    longRunningWellFormed isFC (newEvent (Resp := Resp) (V := V) u n now inv).1 := by
  intro h; exact absurd rfl h

/-- "Set of IDs of the long running function calls": an id is long-running iff it is listed. -/
theorem isLongRunning_iff {Time Resp V : Type} (e : Event Time Resp V) (c : String) :
    isLongRunning e c = true ↔ c ∈ e.longRunningToolIDs := by
  simp [isLongRunning]

/-- "User or the name of the agent": who appended the event. -/
inductive AuthorKind where
  | user
  | agent (name : String)
  deriving DecidableEq, Repr

/-- Classify an `Author` string. -/
def authorKind (s : String) : AuthorKind := if s = "user" then .user else .agent s

/-- The author is either the user or an agent whose name is exactly the author string. -/
theorem authorKind_spec (s : String) :
    (s = "user" ∧ authorKind s = .user) ∨ (s ≠ "user" ∧ authorKind s = .agent s) := by
  by_cases h : s = "user"
  · left; simp [authorKind, h]
  · right; simp [authorKind, h]

-- § Branch

/-- A branch as its list of agent names, root first. -/
abbrev Branch := List String

/-- "The format is like agent_1.agent_2.agent_3". -/
def Branch.render (b : Branch) : String := String.intercalate "." b

/-- The documented example renders as written. -/
theorem branch_render_example :
    Branch.render ["agent_1", "agent_2", "agent_3"] = "agent_1.agent_2.agent_3" := by decide

/-- The branch of a sub-agent: parent segments followed by the child's name. -/
def Branch.child (parent : Branch) (name : String) : Branch := parent ++ [name]

/-- Visibility: an event on branch `eb` is visible to an agent on branch `ab` iff `eb` is a prefix. -/
def visibleTo : Branch → Branch → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && visibleTo xs ys

/-- Every agent sees events on its own branch. -/
theorem visibleTo_refl (b : Branch) : visibleTo b b = true := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [visibleTo, ih]

/-- Visibility is transitive along the ancestor chain. -/
theorem visibleTo_trans (a b c : Branch) (h₁ : visibleTo a b = true) (h₂ : visibleTo b c = true) :
    visibleTo a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [visibleTo] at h₁
    | cons y ys =>
      cases c with
      | nil => simp [visibleTo] at h₂
      | cons z zs =>
        simp [visibleTo] at h₁ h₂ ⊢
        exact ⟨h₁.1.trans h₂.1, ih ys zs h₁.2 h₂.2⟩

/-- "agent_1 is the parent of agent_2": a parent's events are visible to its child. -/
theorem parent_visible_to_child (p : Branch) (name : String) :
    visibleTo p (p.child name) = true := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [visibleTo, Branch.child] at ih ⊢; exact ih

/-- "multiple sub-agent shouldn't see their peer agents' conversation history": siblings with
different names do not see each other's events. -/
theorem peers_not_visible (p : Branch) (a b : String) (hab : a ≠ b) :
    visibleTo (p.child a) (p.child b) = false := by
  induction p with
  | nil => simp [visibleTo, Branch.child, hab]
  | cons x xs ih => simp [visibleTo, Branch.child] at ih ⊢; exact ih

/-- A child's events are not visible to its parent. -/
theorem child_not_visible_to_parent (p : Branch) (name : String) :
    visibleTo (p.child name) p = false := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [visibleTo, Branch.child] at ih ⊢; exact ih

-- § EventAction

/-- "If set, the event transfers to the specified agent": the empty string means no transfer. -/
def EventAction.transferTarget? {V : Type} (a : EventAction V) : Option String :=
  if a.transferToAgent = "" then none else some a.transferToAgent

/-- A transfer happens exactly when `TransferToAgent` is set, and targets that agent. -/
theorem transferTarget_spec {V : Type} (a : EventAction V) (t : String) :
    a.transferTarget? = some t ↔ a.transferToAgent = t ∧ t ≠ "" := by
  unfold EventAction.transferTarget?
  by_cases h : a.transferToAgent = ""
  · simp [h]
  · simp only [h, ite_false, Option.some.injEq]
    constructor
    · intro h'; subst h'; exact ⟨rfl, h⟩
    · intro ⟨h1, _⟩; exact h1

/-- The zero action does not transfer, escalate, skip summarization or change state. -/
theorem eventAction_zero {V : Type} :
    let a : EventAction V := {}
    a.transferTarget? = none ∧ a.escalate = false ∧ a.skipSummarization = false ∧
    a.stateDelta = [] := by
  simp [EventAction.transferTarget?]

/-- "Only valid for function response event": well-formedness of `SkipSummarization`. -/
def skipWellFormed {V : Type} (isFunctionResponse : Bool) (a : EventAction V) : Prop :=
  a.skipSummarization = true → isFunctionResponse = true

/-- "If true, it won't call model to summarize": the model is called iff the flag is off. -/
def callsModelToSummarize {V : Type} (a : EventAction V) : Bool := !a.skipSummarization

/-- Skipping summarization and calling the model are exclusive, and the zero action calls it. -/
theorem skipSummarization_spec {V : Type} (a : EventAction V) :
    (a.skipSummarization = true ↔ callsModelToSummarize a = false) ∧
    callsModelToSummarize ({} : EventAction V) = true ∧ skipWellFormed false ({} : EventAction V) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold callsModelToSummarize; cases a.skipSummarization <;> simp
  · intro h; cases h

-- § EventState

/-- `type EventState map[string]any`, as an association list where the head binding wins. -/
abbrev EventState (V : Type) := List (String × V)

/-- Read a key from the state. -/
def EventState.get {V : Type} (s : EventState V) (k : String) : Option V := s.lookup k

/-- Apply an action's `StateDelta`: delta bindings take precedence over the old state. -/
def EventState.applyDelta {V : Type} (s : EventState V) (delta : List (String × V)) :
    EventState V := delta ++ s

/-- A key set in the delta reads back with the delta's value. -/
theorem applyDelta_overrides {V : Type} (s : EventState V) (delta : List (String × V))
    (k : String) (v : V) (h : delta.lookup k = some v) :
    (s.applyDelta delta).get k = some v := by
  unfold EventState.applyDelta EventState.get
  induction delta with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk; simp [List.lookup] at h ⊢; exact h
    · have hb : (k == k') = false := by simp [hk]
      simp [List.lookup, hb] at h ⊢; exact ih h

/-- A key absent from the delta keeps its old value. -/
theorem applyDelta_preserves {V : Type} (s : EventState V) (delta : List (String × V))
    (k : String) (h : delta.lookup k = none) :
    (s.applyDelta delta).get k = s.get k := by
  unfold EventState.applyDelta EventState.get
  induction delta with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k', v'⟩ := p
    by_cases hk : k = k'
    · subst hk; simp [List.lookup] at h
    · have hb : (k == k') = false := by simp [hk]
      simp only [List.cons_append, List.lookup, hb] at h ⊢; exact ih h

/-- The empty delta leaves the state unchanged. -/
theorem applyDelta_nil {V : Type} (s : EventState V) : s.applyDelta [] = s := rfl

end EinsteinOS.EventModel



## FILE: /mnt/user-data/outputs/SessionService.lean
/-!
# MODULE: session_service
SOURCES: session.go
Formal model of session storage in `session.go`: the `SessionService` interface (Create, Get,
List, Delete, AppendEvent), the `Session` record with its backing store, the delegating
`Session.AppendEvent`, and the five request records with their required and optional fields.

## Source semantics
- A `SessionService` is fully determined by its five operations; each takes a context and a request.
- `Session.AppendEvent(ctx, e)` performs exactly `store.AppendEvent(ctx, {Session: s, Event: e})`
  and returns its error unchanged.
- `SessionCreateRequest`: AppName and UserID are required; an empty SessionID means the service
  assigns a fresh one; `State` is optional initial state.
- `SessionGetRequest`: AppName, UserID, SessionID required; `NumRecentEvents` (zero = unset)
  limits to the most recent events, `After` (zero = unset) keeps only later events.
- `SessionListRequest` scopes the listing to one (AppName, UserID); `SessionDeleteRequest`
  identifies a unique session by (AppName, UserID, SessionID).
- `SessionAppendEventRequest` carries the whole session; its identifying triple is derived from it.

## Form template identifiers
- `SessionService` → `SessionService{create, get, list, remove, append_event}`
- `Session` → `Session{id, app_name, user_id, store}`
- `Session.AppendEvent` → `Session::append_event` (delegates to `store.append_event`)
- `SessionCreateRequest` → `CreateRequest{app_name, user_id, session_id, state}`
- `SessionGetRequest` → `GetRequest{app_name, user_id, session_id, num_recent_events, after}`
- `SessionListRequest` → `ListRequest{app_name, user_id}`
- `SessionDeleteRequest` → `DeleteRequest{app_name, user_id, session_id}`
- `SessionAppendEventRequest` → `AppendEventRequest{session, event}`
-/

namespace EinsteinOS.SessionService

-- § Session and requests

/-- `type Session struct { ID, AppName, UserID string; store SessionService }`. The store is an
opaque handle `St` to the backing storage. -/
structure Session (St : Type) where
  id : String
  appName : String
  userID : String
  store : St

/-- `type SessionAppendEventRequest struct { Session *Session; Event *Event }`. -/
structure AppendEventRequest (St Ev : Type) where
  session : Session St
  event : Ev

/-- `type SessionCreateRequest struct`. -/
structure CreateRequest (V : Type) where
  appName : String
  userID : String
  sessionID : String := ""
  state : Option (List (String × V)) := none

/-- `type SessionGetRequest struct`; time is a natural-number timestamp, `0` is the zero time. -/
structure GetRequest where
  appName : String
  userID : String
  sessionID : String
  numRecentEvents : Nat := 0
  after : Nat := 0

/-- `type SessionListRequest struct`. -/
structure ListRequest where
  appName : String
  userID : String

/-- `type SessionDeleteRequest struct`. -/
structure DeleteRequest where
  appName : String
  userID : String
  sessionID : String

-- § SessionService interface

/-- `type SessionService interface` over context `Ctx`, store `St`, event `Ev`, error `Err`. -/
structure SessionService (Ctx St Ev Err V : Type) where
  create : Ctx → St → CreateRequest V → Except Err (Session St)
  get : Ctx → St → GetRequest → Except Err (Session St)
  list : Ctx → St → ListRequest → Except Err (List (Session St))
  delete : Ctx → St → DeleteRequest → Except Err Unit
  appendEvent : Ctx → St → AppendEventRequest St Ev → Except Err Unit

/-- "SessionService abstracts the session storage": a service is determined by its five operations. -/
theorem sessionService_ext {Ctx St Ev Err V : Type} (a b : SessionService Ctx St Ev Err V)
    (h1 : a.create = b.create) (h2 : a.get = b.get) (h3 : a.list = b.list)
    (h4 : a.delete = b.delete) (h5 : a.appendEvent = b.appendEvent) : a = b := by
  cases a; cases b; simp_all

-- § Session.AppendEvent

/-- `func (s *Session) AppendEvent(ctx, event) error`. -/
def Session.appendEvent {Ctx St Ev Err V : Type} (svc : SessionService Ctx St Ev Err V)
    (ctx : Ctx) (s : Session St) (e : Ev) : Except Err Unit :=
  svc.appendEvent ctx s.store { session := s, event := e }

/-- "AppendEvent appends the event to the session" — "This corresponds to python
SessionService.append_event": it is exactly the store's AppendEvent on `{Session: s, Event: e}`. -/
theorem session_appendEvent_delegates {Ctx St Ev Err V : Type}
    (svc : SessionService Ctx St Ev Err V) (ctx : Ctx) (s : Session St) (e : Ev) :
    s.appendEvent svc ctx e = svc.appendEvent ctx s.store { session := s, event := e } := rfl

/-- The error returned by the store is returned unchanged. -/
theorem session_appendEvent_error_passthrough {Ctx St Ev Err V : Type}
    (svc : SessionService Ctx St Ev Err V) (ctx : Ctx) (s : Session St) (e : Ev) (err : Err)
    (h : svc.appendEvent ctx s.store { session := s, event := e } = .error err) :
    s.appendEvent svc ctx e = .error err := h

/-- "backing storage (e.g. in-memory, vertex ai ...)": two sessions with the same store and fields
behave identically under any service. -/
theorem session_appendEvent_depends_only_on_session {Ctx St Ev Err V : Type}
    (svc : SessionService Ctx St Ev Err V) (ctx : Ctx) (s₁ s₂ : Session St) (e : Ev)
    (h : s₁ = s₂) : s₁.appendEvent svc ctx e = s₂.appendEvent svc ctx e := by
  subst h; rfl

-- § Required fields

/-- "Required": AppName and UserID must be non-empty. -/
def CreateRequest.valid {V : Type} (r : CreateRequest V) : Prop := r.appName ≠ "" ∧ r.userID ≠ ""

instance {V : Type} (r : CreateRequest V) : Decidable r.valid := by
  unfold CreateRequest.valid; infer_instance

/-- A request with an empty AppName or UserID is invalid. -/
theorem createRequest_required {V : Type} (r : CreateRequest V) :
    ¬ r.valid ↔ r.appName = "" ∨ r.userID = "" := by
  unfold CreateRequest.valid
  by_cases h1 : r.appName = "" <;> by_cases h2 : r.userID = "" <;> simp [h1, h2]

/-- "If unset, the service will assign a new session ID". -/
def CreateRequest.resolveID {V : Type} (r : CreateRequest V) (fresh : String) : String :=
  if r.sessionID = "" then fresh else r.sessionID

/-- An unset SessionID is replaced by the fresh one; a set SessionID is kept. -/
theorem resolveID_spec {V : Type} (r : CreateRequest V) (fresh : String) :
    (r.sessionID = "" → r.resolveID fresh = fresh) ∧
    (r.sessionID ≠ "" → r.resolveID fresh = r.sessionID) := by
  constructor
  · intro h; simp [CreateRequest.resolveID, h]
  · intro h; simp [CreateRequest.resolveID, h]

/-- "State is an optional field to configure the initial state": absent means empty state. -/
def CreateRequest.initialState {V : Type} (r : CreateRequest V) : List (String × V) :=
  r.state.getD []

/-- With no State the session starts empty; with State it starts with exactly that state. -/
theorem initialState_spec {V : Type} (r : CreateRequest V) :
    (r.state = none → r.initialState = []) ∧ (∀ st, r.state = some st → r.initialState = st) := by
  constructor
  · intro h; simp [CreateRequest.initialState, h]
  · intro st h; simp [CreateRequest.initialState, h]

-- § Get filters

/-- Keep the last `n` elements. -/
def lastN {α : Type} (n : Nat) (l : List α) : List α := l.drop (l.length - n)

/-- The event list returned by Get, given `(timestamp, event)` pairs in append order. -/
def GetRequest.select {Ev : Type} (r : GetRequest) (evs : List (Nat × Ev)) : List (Nat × Ev) :=
  let kept := if r.after = 0 then evs else evs.filter (fun p => decide (r.after < p.1))
  if r.numRecentEvents = 0 then kept else lastN r.numRecentEvents kept

/-- "Optional fields": with both left unset, Get returns every event. -/
theorem select_unset {Ev : Type} (a u s : String) (evs : List (Nat × Ev)) :
    ({ appName := a, userID := u, sessionID := s } : GetRequest).select evs = evs := by
  simp [GetRequest.select]

/-- NumRecentEvents bounds the number of returned events. -/
theorem select_numRecent_bound {Ev : Type} (r : GetRequest) (evs : List (Nat × Ev))
    (h : r.numRecentEvents ≠ 0) : (r.select evs).length ≤ r.numRecentEvents := by
  simp only [GetRequest.select, h, ite_false, lastN, List.length_drop]
  omega

/-- After: every returned event is strictly later than `After`. -/
theorem select_after {Ev : Type} (r : GetRequest) (evs : List (Nat × Ev)) (h : r.after ≠ 0)
    (p : Nat × Ev) (hp : p ∈ r.select evs) : r.after < p.1 := by
  simp only [GetRequest.select, h, ite_false] at hp
  split at hp
  · simp at hp; exact hp.2
  · have := List.mem_of_mem_drop hp
    simp at this; exact this.2

/-- Returned events are always events of the session. -/
theorem select_subset {Ev : Type} (r : GetRequest) (evs : List (Nat × Ev)) (p : Nat × Ev)
    (hp : p ∈ r.select evs) : p ∈ evs := by
  unfold GetRequest.select at hp
  have hk : ∀ q, q ∈ (if r.after = 0 then evs else evs.filter (fun p => decide (r.after < p.1))) →
      q ∈ evs := by
    intro q hq; split at hq
    · exact hq
    · exact (List.mem_filter.mp hq).1
  simp only at hp
  split at hp
  · exact hk p hp
  · exact hk p (List.mem_of_mem_drop hp)

-- § List and Delete scoping

/-- List semantics over a collection of sessions: those of the requested app and user. -/
def ListRequest.select {St : Type} (r : ListRequest) (all : List (Session St)) : List (Session St) :=
  all.filter (fun s => s.appName == r.appName && s.userID == r.userID)

/-- "App name and user id. Required.": every listed session belongs to that app and user. -/
theorem list_scoped {St : Type} (r : ListRequest) (all : List (Session St)) (s : Session St)
    (h : s ∈ r.select all) : s.appName = r.appName ∧ s.userID = r.userID := by
  simp [ListRequest.select] at h
  exact h.2

/-- The identifying key of a delete request. -/
def DeleteRequest.key (r : DeleteRequest) : String × String × String :=
  (r.appName, r.userID, r.sessionID)

/-- "Identifies a unique session object": the key determines the request. -/
theorem deleteRequest_key_injective (r₁ r₂ : DeleteRequest) (h : r₁.key = r₂.key) : r₁ = r₂ := by
  cases r₁; cases r₂; simp [DeleteRequest.key] at h; simp [h]

/-- Delete targets the unique stored session whose key matches. -/
def DeleteRequest.matches {St : Type} (r : DeleteRequest) (s : Session St) : Bool :=
  s.appName == r.appName && s.userID == r.userID && s.id == r.sessionID

/-- Two sessions both matched by one delete request share their whole key. -/
theorem delete_match_unique_key {St : Type} (r : DeleteRequest) (s₁ s₂ : Session St)
    (h₁ : r.matches s₁ = true) (h₂ : r.matches s₂ = true) :
    s₁.appName = s₂.appName ∧ s₁.userID = s₂.userID ∧ s₁.id = s₂.id := by
  simp [DeleteRequest.matches] at h₁ h₂
  exact ⟨h₁.1.1.trans h₂.1.1.symm, h₁.1.2.trans h₂.1.2.symm, h₁.2.trans h₂.2.symm⟩

-- § AppendEvent request

/-- "why not just AppName/UserID/SessionID?": the identifying triple carried by the request. -/
def AppendEventRequest.key {St Ev : Type} (r : AppendEventRequest St Ev) : String × String × String :=
  (r.session.appName, r.session.userID, r.session.id)

/-- The triple loses only the store handle: equal triple, store and event give equal requests. -/
theorem appendEventRequest_determined {St Ev : Type} (r₁ r₂ : AppendEventRequest St Ev)
    (hk : r₁.key = r₂.key) (hs : r₁.session.store = r₂.session.store) (he : r₁.event = r₂.event) :
    r₁ = r₂ := by
  obtain ⟨⟨i₁, a₁, u₁, st₁⟩, e₁⟩ := r₁
  obtain ⟨⟨i₂, a₂, u₂, st₂⟩, e₂⟩ := r₂
  simp [AppendEventRequest.key] at hk hs he
  obtain ⟨ha, hu, hi⟩ := hk
  subst ha hu hi hs he; rfl

end EinsteinOS.SessionService



## FILE: /mnt/user-data/outputs/LlmModelContract.lean
/-!
# MODULE: llm_model_contract
SOURCES: llm.go
Formal model of the language-model boundary in `llm.go`: the `Model` interface, `LLMRequest`
with its two unimplemented append methods, the `LLMResponseStream`, and `LLMResponse` with its
streaming flags and error fields.

## Source semantics
- A `Model` is determined by `Name` and `GenerateContent(ctx, req, stream)`, which yields a response
  stream or an error.
- `LLMRequest` holds the model, the contents in order and the generate config; its zero value has
  no model, no contents and no config.
- `AppendInstructions` and `AppendTools` panic with "unimplemented" for every argument list.
- `LLMResponse` represents the first candidate, if any. `Partial` is only used in streaming mode for
  plain text; `TurnComplete` is only used in streaming mode; `Interrupted` flags an interrupted
  generation; a non-zero `ErrorCode` or non-empty `ErrorMessage` marks an error response.

## Form template identifiers
- `Model` → `LlmModel{name, generate_content}`
- `LLMRequest` → `LlmRequest{model, contents, generate_config}`
- `LLMRequest.AppendInstructions` / `AppendTools` → `LlmRequest::append_instructions` / `append_tools` (panic: unimplemented)
- `LLMResponseStream` → `LlmResponseStream` (ordered (response, error) pairs)
- `LLMResponse` → `LlmResponse{content, grounding_metadata, partial (Lean field `isPartial`, since `partial` is a Lean keyword), turn_complete, interrupted, error_code, error_message}`
-/

namespace EinsteinOS.LlmModelContract

-- § Panic model

/-- A Go `panic("unimplemented")`. -/
inductive Panic where
  | unimplemented
  deriving DecidableEq, Repr

-- § Model interface

/-- `type Model interface { Name(); GenerateContent(ctx, req, stream) }`. `Req` is the request
type and `Stream` the response stream. -/
structure Model (Ctx Req Stream Err : Type) where
  name : String
  generateContent : Ctx → Req → Bool → Except Err Stream

/-- "Model is the LLM Model": a model is determined by its name and its generate function. -/
theorem model_ext {Ctx Req Stream Err : Type} (a b : Model Ctx Req Stream Err)
    (hn : a.name = b.name) (hg : a.generateContent = b.generateContent) : a = b := by
  cases a; cases b; simp_all

/-- `GenerateContent` returns either a stream or an error, for both the streaming and the
non-streaming flag. -/
theorem generateContent_dichotomy {Ctx Req Stream Err : Type} (m : Model Ctx Req Stream Err)
    (c : Ctx) (r : Req) (stream : Bool) :
    (∃ s, m.generateContent c r stream = .ok s) ∨ (∃ e, m.generateContent c r stream = .error e) := by
  cases m.generateContent c r stream with
  | ok s => exact Or.inl ⟨s, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

-- § LLMRequest

/-- `type LLMRequest struct { Model; Contents; GenerateConfig }`; `M` is the model handle. -/
structure LLMRequest (M Content Cfg : Type) where
  model : Option M := none
  contents : List Content := []
  generateConfig : Option Cfg := none

/-- "LLMRequest is the input to LLMModel's generate functions": the zero request has no model, no
contents and no config. -/
theorem llmRequest_zero {M Content Cfg : Type} :
    let r : LLMRequest M Content Cfg := {}
    r.model = none ∧ r.contents = [] ∧ r.generateConfig = none := by
  simp

/-- `func (r *LLMRequest) AppendInstructions(instructions ...string) { panic("unimplemented") }`. -/
def LLMRequest.appendInstructions {M Content Cfg : Type} (_r : LLMRequest M Content Cfg)
    (_instructions : List String) : Except Panic (LLMRequest M Content Cfg) :=
  .error .unimplemented

/-- `func (r *LLMRequest) AppendTools(tools ...Tool) { panic("unimplemented") }`. -/
def LLMRequest.appendTools {M Content Cfg Tool : Type} (_r : LLMRequest M Content Cfg)
    (_tools : List Tool) : Except Panic (LLMRequest M Content Cfg) :=
  .error .unimplemented

/-- "This allows passing in ... system instructions": as written, AppendInstructions panics for
every request and every argument list, including the empty one. -/
theorem appendInstructions_panics {M Content Cfg : Type} (r : LLMRequest M Content Cfg)
    (xs : List String) : r.appendInstructions xs = .error .unimplemented := rfl

/-- "This allows passing in tools": as written, AppendTools panics for every argument list. -/
theorem appendTools_panics {M Content Cfg Tool : Type} (r : LLMRequest M Content Cfg)
    (ts : List Tool) : r.appendTools ts = .error .unimplemented := rfl

/-- Neither append method ever returns a modified request. -/
theorem append_never_returns {M Content Cfg Tool : Type} (r : LLMRequest M Content Cfg)
    (xs : List String) (ts : List Tool) :
    (¬ ∃ r', r.appendInstructions xs = .ok r') ∧ (¬ ∃ r', r.appendTools ts = .ok r') := by
  constructor <;> rintro ⟨r', h⟩ <;> cases h

-- § LLMResponseStream

/-- `type LLMResponseStream iter.Seq2[*LLMResponse, error]`, as the ordered list of yielded pairs. -/
abbrev LLMResponseStream (Resp Err : Type) := List (Resp × Option Err)

/-- Responses delivered to a consumer that stops at the first error. -/
def collect {Resp Err : Type} : LLMResponseStream Resp Err → List Resp
  | [] => []
  | (_, some _) :: _ => []
  | (r, none) :: rest => r :: collect rest

/-- "the output of LLMModel's generate functions": delivered responses are a prefix of the stream. -/
theorem collect_length_le {Resp Err : Type} (s : LLMResponseStream Resp Err) :
    (collect s).length ≤ s.length := by
  induction s with
  | nil => simp [collect]
  | cons p rest ih =>
    obtain ⟨r, e⟩ := p
    cases e <;> simp [collect] <;> omega

-- § LLMResponse

/-- `type LLMResponse struct`, with Go zero values as defaults. -/
structure LLMResponse (Content Grounding : Type) where
  content : Option Content := none
  groundingMetadata : Option Grounding := none
  isPartial : Bool := false
  turnComplete : Bool := false
  interrupted : Bool := false
  errorCode : Int := 0
  errorMessage : String := ""

/-- "LLMResponse provides the first candidate response from the model if available". -/
def LLMResponse.ofCandidates {Content Grounding : Type} (cands : List Content) :
    LLMResponse Content Grounding :=
  { content := cands.head? }

/-- The response holds the first candidate when there is one, and no content otherwise. -/
theorem ofCandidates_spec {Content Grounding : Type} (c : Content) (rest : List Content) :
    (LLMResponse.ofCandidates (Grounding := Grounding) (c :: rest)).content = some c ∧
    (LLMResponse.ofCandidates (Grounding := Grounding) ([] : List Content)).content = none :=
  ⟨rfl, rfl⟩

/-- Well-formedness of the streaming flags for a given mode and plain-text classifier:
"Partial ... Only used for streaming mode and when the content is plain text";
"TurnComplete ... Only used for streaming mode". -/
def LLMResponse.flagsWellFormed {Content Grounding : Type} (isPlainText : Option Content → Bool)
    (streaming : Bool) (r : LLMResponse Content Grounding) : Prop :=
  (r.isPartial = true → streaming = true ∧ isPlainText r.content = true) ∧
  (r.turnComplete = true → streaming = true)

/-- In non-streaming mode a well-formed response has neither flag set. -/
theorem nonStreaming_flags_off {Content Grounding : Type} (isPlainText : Option Content → Bool)
    (r : LLMResponse Content Grounding) (h : r.flagsWellFormed isPlainText false) :
    r.isPartial = false ∧ r.turnComplete = false := by
  obtain ⟨hp, ht⟩ := h
  constructor
  · cases hpr : r.isPartial
    · rfl
    · have := (hp hpr).1; cases this
  · cases htr : r.turnComplete
    · rfl
    · have := ht htr; cases this

/-- A partial response in a well-formed stream always carries plain text. -/
theorem partial_is_plain_text {Content Grounding : Type} (isPlainText : Option Content → Bool)
    (streaming : Bool) (r : LLMResponse Content Grounding)
    (h : r.flagsWellFormed isPlainText streaming) (hp : r.isPartial = true) :
    isPlainText r.content = true := (h.1 hp).2

/-- The zero response is well-formed in every mode. -/
theorem zero_flags_wellFormed {Content Grounding : Type} (isPlainText : Option Content → Bool)
    (streaming : Bool) : ({} : LLMResponse Content Grounding).flagsWellFormed isPlainText streaming := by
  constructor <;> intro h <;> cases h

/-- "Flag indicating that LLM was interrupted": the zero response is not interrupted, not partial
and does not complete a turn. -/
theorem zero_response_flags {Content Grounding : Type} :
    let r : LLMResponse Content Grounding := {}
    r.interrupted = false ∧ r.isPartial = false ∧ r.turnComplete = false := by
  simp

/-- An error response: non-zero `ErrorCode` or non-empty `ErrorMessage`. -/
def LLMResponse.isError {Content Grounding : Type} (r : LLMResponse Content Grounding) : Bool :=
  r.errorCode != 0 || r.errorMessage != ""

/-- The zero response is not an error; setting either error field makes it one. -/
theorem isError_spec {Content Grounding : Type} (code : Int) (msg : String) :
    ({} : LLMResponse Content Grounding).isError = false ∧
    (code ≠ 0 → ({ errorCode := code } : LLMResponse Content Grounding).isError = true) ∧
    (msg ≠ "" → ({ errorMessage := msg } : LLMResponse Content Grounding).isError = true) := by
  refine ⟨by simp [LLMResponse.isError], ?_, ?_⟩
  · intro h; simp [LLMResponse.isError, h]
  · intro h; simp [LLMResponse.isError, h]

end EinsteinOS.LlmModelContract



## FILE: /mnt/user-data/outputs/RunnerInvocation.lean
/-!
# MODULE: runner_invocation
SOURCES: internal/runner/runner.go
Formal model of `Runner` in `internal/runner/runner.go`: the record of app name, agent and session
service; `Run`, which currently panics; the run-config compatibility rule its TODO describes
(support_cfc requires an LLM agent); the commented-out intended flow (create the session, then
build the invocation context); and the package layering proposed to avoid an import cycle.

## Source semantics
- `Runner{AppName, Agent, SessionService}`; `Run(ctx, userID, sessionID, msg, cfg)` panics with
  "unimplemented" for every input.
- Intended validation: a config is compatible with an agent unless it enables `SupportCFC` and
  the agent is not an LLM agent.
- Intended flow: call `SessionService.Create(AppName, userID)`; on error return that error; on
  success build an invocation context holding a fresh invocation id, the runner's agent, the new
  session, the session service, the user message and the config.
- Proposed layering: runner imports adk and agent; agent imports adk; adk imports neither, so
  there is no cycle.

## Form template identifiers
- `Runner` → `Runner{app_name, agent, session_service}`
- `Runner.Run` → `Runner::run` (panics: unimplemented)
- cfg/agent validation → `is_compatible(AgentRunConfig, AgentKind)`
- intended flow → `Runner::run_intended` → `InvocationCtx`
- package layering → `Pkg{adk, agent, runner}` with `imports(Pkg)`
-/

namespace EinsteinOS.RunnerInvocation

-- § Panic model

/-- A Go `panic("unimplemened")` (sic). -/
inductive Panic where
  | unimplemented
  deriving DecidableEq, Repr

-- § Runner

/-- `type Runner struct { AppName; Agent; SessionService }`. -/
structure Runner (A Svc : Type) where
  appName : String
  agent : A
  sessionService : Svc

/-- `func (r *Runner) Run(ctx, userID, sessionID, msg, cfg) (adk.EventStream, error)`, as written. -/
def Runner.run {A Svc Ctx Msg Cfg Stream Err : Type} (_r : Runner A Svc) (_ctx : Ctx)
    (_userID _sessionID : String) (_msg : Msg) (_cfg : Cfg) :
    Except Panic (Except Err Stream) :=
  .error .unimplemented

/-- "Run runs the agent" — as written, it panics for every runner and every input. -/
theorem run_always_panics {A Svc Ctx Msg Cfg Stream Err : Type} (r : Runner A Svc) (ctx : Ctx)
    (u s : String) (m : Msg) (c : Cfg) :
    (r.run ctx u s m c : Except Panic (Except Err Stream)) = .error .unimplemented := rfl

/-- `Run` never returns either a stream or an error to the caller. -/
theorem run_never_returns {A Svc Ctx Msg Cfg Stream Err : Type} (r : Runner A Svc) (ctx : Ctx)
    (u s : String) (m : Msg) (c : Cfg) :
    ¬ ∃ res : Except Err Stream, r.run ctx u s m c = .ok res := by
  rintro ⟨res, h⟩; cases h

-- § Config compatibility

/-- The kind of agent, as far as the validation rule needs it. -/
inductive AgentKind where
  | llm
  | other
  deriving DecidableEq, Repr

/-- "we need to validate whether cfg is compatible with the Agent ... support_cfc requires Agent
to be LLMAgent". -/
def compatible (supportCFC : Bool) (k : AgentKind) : Bool := !supportCFC || k == .llm

/-- CFC on a non-LLM agent is incompatible; CFC on an LLM agent is compatible. -/
theorem compatible_cfc (k : AgentKind) :
    compatible true k = true ↔ k = .llm := by
  cases k <;> decide

/-- A config without CFC is compatible with every agent. -/
theorem compatible_no_cfc (k : AgentKind) : compatible false k = true := by
  cases k <;> rfl

/-- An LLM agent accepts every config. -/
theorem compatible_llm (cfc : Bool) : compatible cfc .llm = true := by
  cases cfc <;> rfl

-- § Intended flow

/-- The invocation context built by the intended flow. -/
structure InvocationContext (A Svc Sess Msg Cfg : Type) where
  invocationID : String
  agent : A
  sessionService : Svc
  session : Sess
  userContent : Msg
  runConfig : Cfg

/-- The commented-out body: `session, err := r.SessionService.Create(r.AppName, userID, nil)`;
`if err != nil { return nil, err }`; `invocationCtx := r.newInvocationContext(ctx, session, msg, cfg)`. -/
def Runner.runIntended {A Svc Sess Msg Cfg Err : Type} (r : Runner A Svc)
    (create : Svc → String → String → Except Err Sess) (freshID : String)
    (userID : String) (msg : Msg) (cfg : Cfg) :
    Except Err (InvocationContext A Svc Sess Msg Cfg) :=
  match create r.sessionService r.appName userID with
  | .error e => .error e
  | .ok sess => .ok { invocationID := freshID, agent := r.agent, sessionService := r.sessionService,
                      session := sess, userContent := msg, runConfig := cfg }

/-- "if err != nil { return nil, err }": a Create error is returned unchanged. -/
theorem runIntended_create_error {A Svc Sess Msg Cfg Err : Type} (r : Runner A Svc)
    (create : Svc → String → String → Except Err Sess) (fid u : String) (m : Msg) (c : Cfg)
    (e : Err) (h : create r.sessionService r.appName u = .error e) :
    r.runIntended create fid u m c = .error e := by
  simp [Runner.runIntended, h]

/-- "invocationCtx := r.newInvocationContext(ctx, session, msg, cfg)": on success the context holds
the created session, the runner's agent and service, the message and the config. -/
theorem runIntended_success {A Svc Sess Msg Cfg Err : Type} (r : Runner A Svc)
    (create : Svc → String → String → Except Err Sess) (fid u : String) (m : Msg) (c : Cfg)
    (sess : Sess) (h : create r.sessionService r.appName u = .ok sess) :
    r.runIntended create fid u m c =
      .ok { invocationID := fid, agent := r.agent, sessionService := r.sessionService,
            session := sess, userContent := m, runConfig := c } := by
  simp [Runner.runIntended, h]

/-- The session is created for the runner's own app name and the caller's user id. -/
theorem runIntended_uses_appName {A Svc Sess Msg Cfg Err : Type} (r : Runner A Svc)
    (create : Svc → String → String → Except Err Sess) (fid u : String) (m : Msg) (c : Cfg) :
    (∃ e, r.runIntended create fid u m c = .error e ∧ create r.sessionService r.appName u = .error e) ∨
    (∃ sess ic, r.runIntended create fid u m c = .ok ic ∧
       create r.sessionService r.appName u = .ok sess ∧ ic.session = sess) := by
  cases h : create r.sessionService r.appName u with
  | error e => exact Or.inl ⟨e, by simp [Runner.runIntended, h], rfl⟩
  | ok sess => exact Or.inr ⟨sess, _, runIntended_success r create fid u m c sess h, rfl, rfl⟩

-- § Package layering

/-- The packages in "runner imports adk, agent. agent imports adk". -/
inductive Pkg where
  | adk
  | agent
  | runner
  deriving DecidableEq, Repr

/-- The proposed import graph. -/
def imports : Pkg → List Pkg
  | .adk => []
  | .agent => [.adk]
  | .runner => [.adk, .agent]

/-- Packages reachable from `p` in at most `n` import steps. -/
def reach : Nat → Pkg → List Pkg
  | 0, p => [p]
  | n + 1, p => p :: (imports p).flatMap (reach n)

/-- Layer rank: adk below agent below runner. -/
def rank : Pkg → Nat
  | .adk => 0
  | .agent => 1
  | .runner => 2

/-- Every import points strictly down the layering. -/
theorem imports_lower (p q : Pkg) (h : q ∈ imports p) : rank q < rank p := by
  cases p <;> cases q <;> simp [imports, rank] at h ⊢

/-- Everything reachable from `p` sits at or below `p`'s layer. -/
theorem reach_rank (n : Nat) (p q : Pkg) (h : q ∈ reach n p) : rank q ≤ rank p := by
  induction n generalizing p with
  | zero => simp [reach] at h; subst h; exact Nat.le_refl _
  | succ n ih =>
    simp only [reach, List.mem_cons, List.mem_flatMap] at h
    rcases h with h | ⟨r, hr, hq⟩
    · subst h; exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih r hq) (imports_lower p r hr))

/-- "Note that checking that directly in this package results in circular dependency": under the
proposed layering no package reaches itself through its imports, i.e. the graph is acyclic. -/
theorem layering_acyclic (p : Pkg) (n : Nat) :
    p ∉ (imports p).flatMap (reach n) := by
  intro h
  simp only [List.mem_flatMap] at h
  obtain ⟨q, hq, hp⟩ := h
  have h1 := reach_rank n q p hp
  have h2 := imports_lower p q hq
  omega

/-- `adk` imports nothing, so it can never import the runner. -/
theorem adk_independent : Pkg.runner ∉ imports .adk ∧ Pkg.agent ∉ imports .adk := by decide

end EinsteinOS.RunnerInvocation




[LIGHT FILES — structure only, no LAYER 1a/1b]
  adk.go (8 lines)
  tool.go (36 lines)
  tool/function.go (13 lines)
  agent/llm_agent.go (43 lines)
  model/genai.go (82 lines)
  .github/workflows/go.yml (29 lines)
