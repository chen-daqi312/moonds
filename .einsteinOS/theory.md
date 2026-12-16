
## FILE: /mnt/user-data/outputs/AgentInvocation.lean
/-!
# MODULE: agent_invocation
SOURCES: agent/agent.go
Formal model of the ADK agent contract that Ref ports: an agent tree with
parent/root/sub-agent navigation, the event stream returned by `Run`/`RunLive`,
the per-invocation context and run configuration, and invocation-ID generation.

## Source semantics
* "Package agent provides ADK agents." — the module exports one notion of agent;
  every agent is a view of a node in a well-formed (acyclic) agent registry.
* "Agent is implemented by ADK agents." — anything supplying `Name`, `Description`,
  `ParentAgent`, `RootAgent`, `SubAgents`, `Run`, `RunLive` is an agent. In the tree:
  a parentless agent is its own root; a sub-agent has the same root as its parent;
  the root has no parent; `RootAgent` is idempotent; `SubAgents(a)` is exactly the
  set of agents whose parent is `a`.
* `Run` / `RunLive` return `iter.Seq2[*event.Event, error]`: a push iterator. The
  consumer's `yield` receives pairs in order; after `yield` returns false nothing
  more is delivered. Delivered output is always a prefix of the producer's stream.
  `RunLive` consumes a sequence (`iter.Seq`) of parent contexts.
* "InvocationContext is the invocation context." — a record of `InvocationID`,
  `Branch`, `Agent`, `EndInvocation`, `UserContent` (nullable), `RunConfig`
  (nullable). Setting `EndInvocation` changes no other field and is idempotent.
* `StreamingMode` is a string type with constants "none", "sse", "bidi", pairwise
  distinct; the Go zero value "" is none of them.
* "RunConfig represents the runtime related configuration." — its zero value has
  nil pointers, empty modalities, zero-string streaming mode, false flags and
  `MaxLLMCalls = 0`.
* "NewInvocationID creates a new flow invocation ID." — `uuid.NewString()`: 32 hex
  digits rendered 8-4-4-4-12 with hyphens (36 chars); stripping hyphens recovers
  the digits, so distinct digit sources give distinct invocation IDs.

## Form template identifiers
* `Agent` (Go interface `agent.Agent`) → `AgentIface` ; `Name` → `name`,
  `Description` → `description`, `ParentAgent` → `parentAgent`, `RootAgent` →
  `rootAgent`, `SubAgents` → `subAgents`, `Run` → `run`, `RunLive` → `runLive`
* agent tree storage → `Registry` / `AgentRec` ; parent link → `parentOf`,
  root lookup → `rootOf`, children → `subAgentsOf`, acyclicity → `WellFormed`
* `iter.Seq2[*event.Event, error]` → `Seq2 Ev Err` (list of pairs),
  consumer loop with `yield` → `deliver`
* `iter.Seq[*InvocationContext]` → `List Ctx`
* `InvocationContext` → `InvocationContext` ; `EndInvocation=true` → `endInvocation`
* `StreamingMode` + constants → `StreamingMode`, `StreamingMode.none/sse/bidi`
* `RunConfig` → `RunConfig`, Go zero value → `RunConfig.zero`
* `NewInvocationID` / `uuid.NewString` → `newInvocationID` / `hyphenate`
-/

namespace EinsteinOS.Agent

-- § iter_seq2

/-- `iter.Seq2[E, error]` modelled as the finite ordered stream of pairs the
producer would push. -/
abbrev Seq2 (α β : Type) := List (α × β)

/-- The Go range-over-func loop: each pair is passed to `yield`; when `yield`
returns false the pair has been delivered and the iterator stops. -/
def deliver {α β : Type} : Seq2 α β → (α → β → Bool) → List (α × β)
  | [], _ => []
  | (a, b) :: t, y => if y a b then (a, b) :: deliver t y else [(a, b)]

/-- Delivered events are always a prefix of the producer's stream (order kept,
nothing invented). -/
theorem deliver_prefix {α β : Type} (l : Seq2 α β) (y : α → β → Bool) :
    ∃ s, deliver l y ++ s = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : y a b = true
    · obtain ⟨s, hs⟩ := ih
      exact ⟨s, by simp [deliver, h, hs]⟩
    · exact ⟨t, by simp [deliver, h]⟩

/-- A consumer that never stops receives the whole stream. -/
theorem deliver_all {α β : Type} (l : Seq2 α β) (y : α → β → Bool)
    (hy : ∀ a b, y a b = true) : deliver l y = l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp [deliver, hy, ih]

/-- When `yield` returns false nothing after that pair is delivered. -/
theorem deliver_stop {α β : Type} (a : α) (b : β) (t : Seq2 α β)
    (y : α → β → Bool) (h : y a b = false) : deliver ((a, b) :: t) y = [(a, b)] := by
  simp [deliver, h]

/-- The consumer never sees more pairs than were produced. -/
theorem deliver_length_le {α β : Type} (l : Seq2 α β) (y : α → β → Bool) :
    (deliver l y).length ≤ l.length := by
  obtain ⟨s, hs⟩ := deliver_prefix l y
  have := congrArg List.length hs
  simp at this
  omega

-- § agent_tree

/-- One registered ADK agent: its name, description and parent link. -/
structure AgentRec where
  name : String
  description : String
  parent : Option Nat

/-- The set of agents of a process, indexed by position. -/
abbrev Registry := List AgentRec

/-- `ParentAgent()`: nil (`none`) for a top-level agent or an unknown index. -/
def parentOf (reg : Registry) (i : Nat) : Option Nat := (reg[i]?).bind AgentRec.parent

/-- Agent trees are acyclic: a parent is registered before its children. -/
def WellFormed (reg : Registry) : Prop := ∀ i p, parentOf reg i = some p → p < i

/-- Walk parent links with fuel. -/
def rootAux (reg : Registry) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i =>
    match parentOf reg i with
    | none => i
    | some p => rootAux reg f p

/-- `RootAgent()`. -/
def rootOf (reg : Registry) (i : Nat) : Nat := rootAux reg (i + 1) i

/-- `SubAgents()`: every registered agent whose parent is `i`, in order. -/
def subAgentsOf (reg : Registry) (i : Nat) : List Nat :=
  (List.range reg.length).filter (fun j => decide (parentOf reg j = some i))

/-- `Name()`. -/
def nameOf (reg : Registry) (i : Nat) : String := ((reg[i]?).map AgentRec.name).getD ""

/-- `Description()`. -/
def descriptionOf (reg : Registry) (i : Nat) : String :=
  ((reg[i]?).map AgentRec.description).getD ""

/-- Enough fuel always gives the same root (fuel-independence). -/
theorem rootAux_fuel (reg : Registry) (hwf : WellFormed reg) :
    ∀ i f g, i < f → i < g → rootAux reg f i = rootAux reg g i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro f g hf hg
    cases f with
    | zero => omega
    | succ f =>
      cases g with
      | zero => omega
      | succ g =>
        cases hp : parentOf reg i with
        | none => simp only [rootAux, hp]
        | some p =>
          have hpi := hwf i p hp
          simp only [rootAux, hp]
          exact ih p hpi f g (by omega) (by omega)

/-- The root reached with enough fuel has no parent. -/
theorem rootAux_parentless (reg : Registry) (hwf : WellFormed reg) :
    ∀ i f, i < f → parentOf reg (rootAux reg f i) = none := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro f hf
    cases f with
    | zero => omega
    | succ f =>
      cases hp : parentOf reg i with
      | none => simp only [rootAux, hp]
      | some p =>
        have hpi := hwf i p hp
        simp only [rootAux, hp]
        exact ih p hpi f (by omega)

/-- A top-level agent (nil `ParentAgent`) is its own `RootAgent`. -/
theorem root_of_parentless (reg : Registry) (i : Nat) (h : parentOf reg i = none) :
    rootOf reg i = i := by
  simp [rootOf, rootAux, h]

/-- An agent and its parent share the same `RootAgent`. -/
theorem root_eq_parent_root (reg : Registry) (hwf : WellFormed reg) (i p : Nat)
    (h : parentOf reg i = some p) : rootOf reg i = rootOf reg p := by
  have hpi := hwf i p h
  simp only [rootOf, rootAux, h]
  exact rootAux_fuel reg hwf p i (p + 1) (by omega) (by omega)

/-- `RootAgent` has no parent. -/
theorem root_parentless (reg : Registry) (hwf : WellFormed reg) (i : Nat) :
    parentOf reg (rootOf reg i) = none :=
  rootAux_parentless reg hwf i (i + 1) (by omega)

/-- `RootAgent` is idempotent: the root's root is the root. -/
theorem root_idem (reg : Registry) (hwf : WellFormed reg) (i : Nat) :
    rootOf reg (rootOf reg i) = rootOf reg i :=
  root_of_parentless reg _ (root_parentless reg hwf i)

/-- `SubAgents(i)` lists exactly the registered agents whose parent is `i`. -/
theorem mem_subAgents (reg : Registry) (i j : Nat) :
    j ∈ subAgentsOf reg i ↔ j < reg.length ∧ parentOf reg j = some i := by
  simp [subAgentsOf]

/-- Each sub-agent's `ParentAgent` is the agent that lists it. -/
theorem subAgent_parent (reg : Registry) (i j : Nat) (h : j ∈ subAgentsOf reg i) :
    parentOf reg j = some i := ((mem_subAgents reg i j).1 h).2

/-- No agent is its own (transitive) child: sub-agents sit strictly below. -/
theorem subAgent_index_gt (reg : Registry) (hwf : WellFormed reg) (i j : Nat)
    (h : j ∈ subAgentsOf reg i) : i < j :=
  hwf j i (subAgent_parent reg i j h)

/-- A sub-agent has the same `RootAgent` as the agent that owns it. -/
theorem subAgent_root (reg : Registry) (hwf : WellFormed reg) (i j : Nat)
    (h : j ∈ subAgentsOf reg i) : rootOf reg j = rootOf reg i :=
  root_eq_parent_root reg hwf j i (subAgent_parent reg i j h)

-- § agent_interface

/-- The `Agent` interface: the seven methods, with `Run` returning a `Seq2` and
`RunLive` taking a sequence of parent contexts. -/
structure AgentIface (Ev Err Ctx : Type) where
  name : String
  description : String
  parentAgent : Option Nat
  rootAgent : Nat
  subAgents : List Nat
  run : Ctx → Seq2 Ev Err
  runLive : List Ctx → Seq2 Ev Err

/-- An ADK agent implementation: a registry node plus its run behaviour. -/
def implement {Ev Err Ctx : Type} (reg : Registry) (i : Nat)
    (run : Ctx → Seq2 Ev Err) (runLive : List Ctx → Seq2 Ev Err) : AgentIface Ev Err Ctx :=
  { name := nameOf reg i, description := descriptionOf reg i,
    parentAgent := parentOf reg i, rootAgent := rootOf reg i,
    subAgents := subAgentsOf reg i, run := run, runLive := runLive }

/-- "Agent is implemented by ADK agents": every registry node, given run
behaviour, yields an `Agent` whose navigation methods are the registry's. -/
theorem implement_spec {Ev Err Ctx : Type} (reg : Registry) (i : Nat)
    (run : Ctx → Seq2 Ev Err) (runLive : List Ctx → Seq2 Ev Err) :
    let a := implement reg i run runLive
    a.parentAgent = parentOf reg i ∧ a.rootAgent = rootOf reg i ∧
      a.subAgents = subAgentsOf reg i ∧ a.run = run ∧ a.runLive = runLive := by
  simp [implement]

/-- Implemented agents agree with their parent on `RootAgent`. -/
theorem implement_parent_root {Ev Err Ctx : Type} (reg : Registry) (hwf : WellFormed reg)
    (i p : Nat) (run : Ctx → Seq2 Ev Err) (runLive : List Ctx → Seq2 Ev Err)
    (h : (implement reg i run runLive).parentAgent = some p) :
    (implement reg i run runLive).rootAgent = (implement reg p run runLive).rootAgent := by
  simp only [implement] at h ⊢
  exact root_eq_parent_root reg hwf i p h

/-- `RunLive` over a sequence of parent contexts delivers a prefix of its stream. -/
theorem runLive_prefix {Ev Err Ctx : Type} (a : AgentIface Ev Err Ctx) (cs : List Ctx)
    (y : Ev → Err → Bool) : ∃ s, deliver (a.runLive cs) y ++ s = a.runLive cs :=
  deliver_prefix _ y

/-- `Run` for a parent context delivers a prefix of its stream. -/
theorem run_prefix {Ev Err Ctx : Type} (a : AgentIface Ev Err Ctx) (c : Ctx)
    (y : Ev → Err → Bool) : ∃ s, deliver (a.run c) y ++ s = a.run c :=
  deliver_prefix _ y

-- § streaming_mode

/-- `type StreamingMode string`. -/
structure StreamingMode where
  val : String
deriving DecidableEq

/-- `StreamingModeNone = "none"`. -/
def StreamingMode.none : StreamingMode := ⟨"none"⟩
/-- `StreamingModeSSE = "sse"`. -/
def StreamingMode.sse : StreamingMode := ⟨"sse"⟩
/-- `StreamingModeBidi = "bidi"`. -/
def StreamingMode.bidi : StreamingMode := ⟨"bidi"⟩

/-- The three constants carry exactly their declared string values. -/
theorem streamingMode_values :
    StreamingMode.none.val = "none" ∧ StreamingMode.sse.val = "sse" ∧
      StreamingMode.bidi.val = "bidi" := ⟨rfl, rfl, rfl⟩

/-- The three streaming modes are pairwise distinct. -/
theorem streamingMode_distinct :
    StreamingMode.none ≠ StreamingMode.sse ∧ StreamingMode.none ≠ StreamingMode.bidi ∧
      StreamingMode.sse ≠ StreamingMode.bidi := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- § run_config

/-- `RunConfig`: pointers are `Option`, `[]string` is `List String`, `int` is `Int`. -/
structure RunConfig (Speech Transcr : Type) where
  speechConfig : Option Speech
  outputAudioTranscriptionConfig : Option Transcr
  responseModalities : List String
  streamingMode : StreamingMode
  saveInputBlobsAsArtifacts : Bool
  supportCFC : Bool
  maxLLMCalls : Int

/-- The Go zero value `RunConfig{}`. -/
def RunConfig.zero (Speech Transcr : Type) : RunConfig Speech Transcr :=
  { speechConfig := Option.none, outputAudioTranscriptionConfig := Option.none,
    responseModalities := [], streamingMode := ⟨""⟩,
    saveInputBlobsAsArtifacts := false, supportCFC := false, maxLLMCalls := 0 }

/-- The zero `RunConfig` has nil configs, no modalities, false flags and no LLM-call count. -/
theorem runConfig_zero_fields (S T : Type) :
    (RunConfig.zero S T).speechConfig = Option.none ∧
      (RunConfig.zero S T).outputAudioTranscriptionConfig = Option.none ∧
      (RunConfig.zero S T).responseModalities = [] ∧
      (RunConfig.zero S T).saveInputBlobsAsArtifacts = false ∧
      (RunConfig.zero S T).supportCFC = false ∧ (RunConfig.zero S T).maxLLMCalls = 0 := by
  simp [RunConfig.zero]

/-- The zero value's streaming mode is none of the three declared constants. -/
theorem runConfig_zero_mode (S T : Type) :
    (RunConfig.zero S T).streamingMode ≠ StreamingMode.none ∧
      (RunConfig.zero S T).streamingMode ≠ StreamingMode.sse ∧
      (RunConfig.zero S T).streamingMode ≠ StreamingMode.bidi := by
  simp only [RunConfig.zero]
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- § invocation_context

/-- `InvocationContext` (the TODO fields are not part of the source contract). -/
structure InvocationContext (Content Cfg : Type) where
  invocationID : String
  branch : String
  agent : Nat
  endInvocation : Bool
  userContent : Option Content
  runConfig : Option Cfg

/-- Setting `EndInvocation = true`. -/
def InvocationContext.finish {C K : Type} (c : InvocationContext C K) : InvocationContext C K :=
  { c with endInvocation := true }

/-- Ending an invocation sets the flag and leaves every other field unchanged. -/
theorem finish_spec {C K : Type} (c : InvocationContext C K) :
    c.finish.endInvocation = true ∧ c.finish.invocationID = c.invocationID ∧
      c.finish.branch = c.branch ∧ c.finish.agent = c.agent ∧
      c.finish.userContent = c.userContent ∧ c.finish.runConfig = c.runConfig := by
  simp [InvocationContext.finish]

/-- Ending an invocation twice is the same as ending it once. -/
theorem finish_idem {C K : Type} (c : InvocationContext C K) : c.finish.finish = c.finish := rfl

-- § invocation_id

/-- `uuid.NewString()` layout: 32 hex digits as 8-4-4-4-12 with hyphens. -/
def hyphenate (h : List Char) : List Char :=
  let r1 := h.drop 8
  let r2 := r1.drop 4
  let r3 := r2.drop 4
  let r4 := r3.drop 4
  h.take 8 ++ '-' :: (r1.take 4 ++ '-' :: (r2.take 4 ++ '-' :: (r3.take 4 ++ '-' :: r4)))

/-- Lower-case hexadecimal digit. -/
def isHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- `NewInvocationID`: format the 32 random hex digits produced in state `n`. -/
def newInvocationID (gen : Nat → List Char) (n : Nat) : List Char := hyphenate (gen n)

/-- A UUID string has 36 characters. -/
theorem hyphenate_length (h : List Char) (hl : h.length = 32) : (hyphenate h).length = 36 := by
  simp [hyphenate, hl]

/-- Removing the hyphens recovers the digits. -/
theorem hyphenate_strip (h : List Char) (hn : ∀ c ∈ h, c ≠ '-') :
    (hyphenate h).filter (fun c => c != '-') = h := by
  have keep : ∀ l : List Char, (∀ c ∈ l, c ≠ '-') → l.filter (fun c => c != '-') = l := by
    intro l hl
    exact List.filter_eq_self.2 (fun c hc => by simpa using hl c hc)
  have hd : ∀ n, ∀ c ∈ h.drop n, c ≠ '-' := fun n c hc => hn c (List.mem_of_mem_drop hc)
  have ht : ∀ l : List Char, (∀ c ∈ l, c ≠ '-') → ∀ n, ∀ c ∈ l.take n, c ≠ '-' :=
    fun l hl n c hc => hl c (List.mem_of_mem_take hc)
  simp only [hyphenate, List.filter_append, List.filter_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.drop_drop]
  rw [keep _ (ht h hn 8), keep _ (ht _ (hd 8) 4), keep _ (ht _ (hd (8 + 4)) 4),
    keep _ (ht _ (hd (8 + 4 + 4)) 4), keep _ (hd (8 + 4 + 4 + 4))]
  simp only [← List.drop_drop, List.take_append_drop]

/-- Hex digits contain no hyphen. -/
theorem isHex_ne_hyphen (c : Char) (h : isHex c = true) : c ≠ '-' := by
  intro hc; subst hc; revert h; decide

/-- "creates a new flow invocation ID": if the digit source never repeats, the IDs never repeat. -/
theorem newInvocationID_injective (gen : Nat → List Char)
    (hhex : ∀ n, ∀ c ∈ gen n, isHex c = true)
    (hinj : ∀ m n, gen m = gen n → m = n) :
    ∀ m n, newInvocationID gen m = newInvocationID gen n → m = n := by
  intro m n h
  apply hinj
  have hm := hyphenate_strip (gen m) (fun c hc => isHex_ne_hyphen c (hhex m c hc))
  have hn := hyphenate_strip (gen n) (fun c hc => isHex_ne_hyphen c (hhex n c hc))
  rw [← hm, ← hn]
  simp only [newInvocationID] at h
  rw [h]

/-- Every invocation ID from 32 generated digits has length 36. -/
theorem newInvocationID_length (gen : Nat → List Char) (n : Nat)
    (hl : (gen n).length = 32) : (newInvocationID gen n).length = 36 :=
  hyphenate_length _ hl

end EinsteinOS.Agent



## FILE: /mnt/user-data/outputs/SessionRunner.lean
/-!
# MODULE: session_runner
SOURCES: runner.go
Formal model of the ADK `Runner` contract: an application-named entry point that
runs one new user message in a (user, session) with an optional run configuration
and returns an event/error stream; live running is not part of this interface yet.

## Source semantics
* `type Runner interface` has exactly two operations, `AppName() string` and `Run`;
  a runner is determined by them (extensionality), and any such pair is a runner.
* `Run(ctx, userID, sessionID, newMessage, runConfig)` takes a user id, a session id,
  a nullable `*genai.Content` and a nullable `*agent.RunConfig`, and returns
  `iter.Seq2[*event.Event, error]`; the consumer receives an in-order prefix of
  that stream, ending right after the first pair its `yield` rejects.
* `Run` is a function of its arguments: equal requests give equal streams.
* "TODO(jbd): Add RunLive." — no live/bidirectional entry point exists: the runner
  record carries no operation other than `appName` and `run`.

## Form template identifiers
* `Runner` (Go interface `adk.Runner`) → `Runner` ; `AppName` → `appName`, `Run` → `run`
* `Run` arguments → `RunRequest` (`userID`, `sessionID`, `newMessage`, `runConfig`)
* `*genai.Content` → `Option Content`, `*agent.RunConfig` → `Option Cfg`
* `iter.Seq2[*event.Event, error]` → `Seq2 Ev Err`, consumer loop → `deliver`
-/

namespace EinsteinOS.Runner

-- § iter_seq2

/-- `iter.Seq2[*event.Event, error]` as the ordered stream the producer pushes. -/
abbrev Seq2 (α β : Type) := List (α × β)

/-- Range-over-func consumption: stop right after `yield` returns false. -/
def deliver {α β : Type} : Seq2 α β → (α → β → Bool) → List (α × β)
  | [], _ => []
  | (a, b) :: t, y => if y a b then (a, b) :: deliver t y else [(a, b)]

/-- Delivered pairs are a prefix of the stream. -/
theorem deliver_prefix {α β : Type} (l : Seq2 α β) (y : α → β → Bool) :
    ∃ s, deliver l y ++ s = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : y a b = true
    · obtain ⟨s, hs⟩ := ih
      exact ⟨s, by simp [deliver, h, hs]⟩
    · exact ⟨t, by simp [deliver, h]⟩

/-- A consumer that always continues sees the full stream. -/
theorem deliver_all {α β : Type} (l : Seq2 α β) (y : α → β → Bool)
    (hy : ∀ a b, y a b = true) : deliver l y = l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp [deliver, hy, ih]

/-- Nothing is delivered after the pair that `yield` rejects. -/
theorem deliver_stop {α β : Type} (a : α) (b : β) (t : Seq2 α β)
    (y : α → β → Bool) (h : y a b = false) : deliver ((a, b) :: t) y = [(a, b)] := by
  simp [deliver, h]

-- § runner_interface

/-- The arguments of `Run` (the `context.Context` carries no data in the contract). -/
structure RunRequest (Content Cfg : Type) where
  userID : String
  sessionID : String
  newMessage : Option Content
  runConfig : Option Cfg

/-- `type Runner interface { AppName() string; Run(...) iter.Seq2[...] }`. -/
structure Runner (Content Cfg Ev Err : Type) where
  appName : String
  run : RunRequest Content Cfg → Seq2 Ev Err

/-- The Go call `r.Run(ctx, userID, sessionID, newMessage, runConfig)`. -/
def Runner.call {C K E R : Type} (r : Runner C K E R) (userID sessionID : String)
    (newMessage : Option C) (runConfig : Option K) : Seq2 E R :=
  r.run ⟨userID, sessionID, newMessage, runConfig⟩

/-- Any application name and run function form a `Runner`, exposing exactly them. -/
theorem runner_mk_spec {C K E R : Type} (n : String) (f : RunRequest C K → Seq2 E R) :
    (Runner.mk n f).appName = n ∧ (Runner.mk n f).run = f := ⟨rfl, rfl⟩

/-- A `Runner` is determined by `AppName` and `Run` alone (no `RunLive` yet). -/
theorem runner_ext {C K E R : Type} (r s : Runner C K E R)
    (ha : r.appName = s.appName) (hr : r.run = s.run) : r = s := by
  cases r; cases s; simp_all

/-- `Run` is a function of its five arguments: equal arguments, equal streams. -/
theorem call_congr {C K E R : Type} (r : Runner C K E R) (u u' s s' : String)
    (m m' : Option C) (k k' : Option K) (hu : u = u') (hs : s = s') (hm : m = m')
    (hk : k = k') : r.call u s m k = r.call u' s' m' k' := by
  subst hu hs hm hk; rfl

/-- The request built by a call carries exactly the given user, session, message and config. -/
theorem call_request {C K E R : Type} (r : Runner C K E R) (u s : String) (m : Option C)
    (k : Option K) : r.call u s m k = r.run ⟨u, s, m, k⟩ := rfl

/-- A nil `newMessage` and nil `runConfig` are accepted inputs of `Run`. -/
theorem call_nil_args {C K E R : Type} (r : Runner C K E R) (u s : String) :
    r.call u s none none = r.run ⟨u, s, none, none⟩ := rfl

/-- The events a caller of `Run` consumes are an in-order prefix of the runner's stream. -/
theorem call_prefix {C K E R : Type} (r : Runner C K E R) (u s : String) (m : Option C)
    (k : Option K) (y : E → R → Bool) :
    ∃ t, deliver (r.call u s m k) y ++ t = r.call u s m k :=
  deliver_prefix _ y

/-- A caller that never breaks out of the loop receives every event of `Run`. -/
theorem call_all {C K E R : Type} (r : Runner C K E R) (u s : String) (m : Option C)
    (k : Option K) (y : E → R → Bool) (hy : ∀ a b, y a b = true) :
    deliver (r.call u s m k) y = r.call u s m k :=
  deliver_all _ y hy

end EinsteinOS.Runner




[LIGHT FILES — structure only, no LAYER 1a/1b]
  event/event.go (38 lines)
  adk.go (6 lines)
  .github/workflows/go.yml (29 lines)
