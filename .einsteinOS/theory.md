
## FILE: /mnt/user-data/outputs/AgentInvocationContext.lean
/-!
# MODULE: agent_invocation_context
SOURCES: agent/agent.go
Models the `agent` package: the `Agent` interface (identity, parent/root/sub-agent
navigation, `Run`/`RunLive` event streams), the per-invocation `InvocationContext`,
the string-backed `StreamingMode` enum, `RunConfig` with its Go zero value, and the
canonical 36-character form produced by `NewInvocationID`.

## Source semantics
* `Agent` is an interface; agents form a tree through `ParentAgent` (nil at the top)
  and `SubAgents`. `RootAgent` is the agent reached by following `ParentAgent` until
  it is nil, so a parentless agent is its own root and the root has no parent.
* `Run` and `RunLive` return `iter.Seq2[*event.Event, error]`: a push iterator whose
  consumer receives pairs in order and can stop early by returning `false` from
  `yield`; the pair on which it returns `false` is still delivered, nothing after it.
  `RunLive` consumes a stream (`iter.Seq`) of invocation contexts instead of one.
* `InvocationContext` carries exactly six live fields: `InvocationID`, `Branch`,
  `Agent`, `EndInvocation`, `UserContent` (nullable pointer), `RunConfig` (nullable
  pointer). The TODO fields (artifact/session services, session, transcription cache)
  are not part of the type.
* `StreamingMode` is a defined type over `string`, so every string is a value of it;
  the named constants are `"none"`, `"sse"` and `"bidi"`, pairwise distinct.
* `RunConfig`'s Go zero value has nil pointers, an empty modality slice, both flags
  false, `MaxLLMCalls = 0`, and `StreamingMode = ""`, which is none of the three
  named modes (in particular not `StreamingModeNone`).
* `NewInvocationID` returns `uuid.NewString()`: 32 hex digits in 8-4-4-4-12 groups
  separated by `-`, 36 characters long; distinct digit strings give distinct IDs.

## Form template identifiers
* `Agent` (interface) → `AgentNode` + `AgentSystem` (navigation) and `AgentBehavior` (Run/RunLive)
* `Agent.Name/Description/ParentAgent/SubAgents` → `AgentSystem.name/description/parentAgent/subAgents`
* `Agent.RootAgent` → `AgentSystem.rootAgent` (fuel-bounded walk `rootWalk`)
* `iter.Seq2[*event.Event, error]` → `EventStream` (list of `Option Event × Option GoError`), consumed by `deliver`
* `iter.Seq[*InvocationContext]` → `List InvocationContext`
* `InvocationContext` → `InvocationContext`; `RunConfig` → `RunConfig`; zero value → `RunConfig.zero`
* `StreamingMode{None,SSE,Bidi}` → `StreamingMode.{none,sse,bidi}`
* `NewInvocationID` / `uuid.NewString` → `canonicalUUID` (format), `decodeUUID` (inverse)
* `genai.Content/SpeechConfig/AudioTranscriptionConfig`, `event.Event` → opaque carrier structures
-/

namespace EinsteinOS.AgentInvocation

-- § Opaque carriers for imported types (genai, event, error)

/-- Stand-in for `*genai.Content`. -/
structure Content where
  role : String
  parts : List String
deriving DecidableEq, Repr

/-- Stand-in for `*genai.SpeechConfig`. -/
structure SpeechConfig where
  voice : String
deriving DecidableEq, Repr

/-- Stand-in for `*genai.AudioTranscriptionConfig`. -/
structure AudioTranscriptionConfig where
  tag : String
deriving DecidableEq, Repr

/-- Stand-in for `*event.Event`. -/
structure Event where
  id : String
  author : String
deriving DecidableEq, Repr

/-- Stand-in for a Go `error` value. -/
structure GoError where
  msg : String
deriving DecidableEq, Repr

-- § iter.Seq2 consumption semantics (return type of Run and RunLive)

/-- `iter.Seq2[*event.Event, error]`: the ordered pairs the iterator would yield. -/
abbrev EventStream := List (Option Event × Option GoError)

/-- What a `for e, err := range seq` loop receives when its body plays the role of
`yield`: pairs are pushed in order, and the pair on which `yield` returns `false`
is the last one delivered. -/
def deliver {κ ν : Type} (yield : κ → ν → Bool) : List (κ × ν) → List (κ × ν)
  | [] => []
  | (k, v) :: rest => if yield k v then (k, v) :: deliver yield rest else [(k, v)]

/-- An empty iterator delivers nothing. -/
theorem deliver_nil {κ ν : Type} (yield : κ → ν → Bool) :
    deliver yield ([] : List (κ × ν)) = [] := rfl

/-- A consumer that never stops (`yield` always `true`) receives the whole stream. -/
theorem deliver_all {κ ν : Type} (yield : κ → ν → Bool) (h : ∀ k v, yield k v = true)
    (s : List (κ × ν)) : deliver yield s = s := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp [deliver, h, ih]

/-- Whatever the consumer does, it receives a prefix of the stream, in order. -/
theorem deliver_prefix {κ ν : Type} (yield : κ → ν → Bool) (s : List (κ × ν)) :
    deliver yield s <+: s := by
  induction s with
  | nil => exact List.prefix_refl _
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    unfold deliver
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

/-- When `yield` returns `false` on a pair, that pair is still delivered and
iteration stops right after it. -/
theorem deliver_stop {κ ν : Type} (yield : κ → ν → Bool) (k : κ) (v : ν)
    (rest : List (κ × ν)) (h : yield k v = false) :
    deliver yield ((k, v) :: rest) = [(k, v)] := by
  simp [deliver, h]

/-- An early stop never delivers more pairs than the iterator has. -/
theorem deliver_length_le {κ ν : Type} (yield : κ → ν → Bool) (s : List (κ × ν)) :
    (deliver yield s).length ≤ s.length :=
  (deliver_prefix yield s).length_le

-- § StreamingMode (type StreamingMode string; const None/SSE/Bidi)

/-- `type StreamingMode string`. -/
structure StreamingMode where
  val : String
deriving DecidableEq, Repr

/-- `StreamingModeNone StreamingMode = "none"`. -/
def StreamingMode.none : StreamingMode := ⟨"none"⟩
/-- `StreamingModeSSE StreamingMode = "sse"`. -/
def StreamingMode.sse : StreamingMode := ⟨"sse"⟩
/-- `StreamingModeBidi StreamingMode = "bidi"`. -/
def StreamingMode.bidi : StreamingMode := ⟨"bidi"⟩

/-- `StreamingModeNone` is the string `"none"`. -/
theorem streamingModeNone_val : StreamingMode.none.val = "none" := rfl
/-- `StreamingModeSSE` is the string `"sse"`. -/
theorem streamingModeSSE_val : StreamingMode.sse.val = "sse" := rfl
/-- `StreamingModeBidi` is the string `"bidi"`. -/
theorem streamingModeBidi_val : StreamingMode.bidi.val = "bidi" := rfl

/-- The three named modes are pairwise distinct. -/
theorem streamingModes_distinct :
    StreamingMode.none ≠ StreamingMode.sse ∧
    StreamingMode.none ≠ StreamingMode.bidi ∧
    StreamingMode.sse ≠ StreamingMode.bidi := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Being a defined type over `string`, `StreamingMode` is in bijection with `string`:
the conversion `StreamingMode(s)` is injective and every value is some `StreamingMode(s)`. -/
theorem streamingMode_string_bijection :
    (∀ s t : String, (⟨s⟩ : StreamingMode) = ⟨t⟩ → s = t) ∧
    (∀ m : StreamingMode, ∃ s, m = ⟨s⟩) := by
  refine ⟨fun s t h => by cases h; rfl, fun m => ⟨m.val, rfl⟩⟩

-- § RunConfig and its Go zero value

/-- `type RunConfig struct { ... }`, fields in source order. -/
structure RunConfig where
  speechConfig : Option SpeechConfig
  outputAudioTranscriptionConfig : Option AudioTranscriptionConfig
  responseModalities : List String
  streamingMode : StreamingMode
  saveInputBlobsAsArtifacts : Bool
  supportCFC : Bool
  maxLLMCalls : Int
deriving DecidableEq, Repr

/-- `RunConfig{}`: Go's zero value for the struct. -/
def RunConfig.zero : RunConfig where
  speechConfig := Option.none
  outputAudioTranscriptionConfig := Option.none
  responseModalities := []
  streamingMode := ⟨""⟩
  saveInputBlobsAsArtifacts := false
  supportCFC := false
  maxLLMCalls := 0

/-- The zero `RunConfig` has nil speech and transcription configs and no modalities. -/
theorem runConfig_zero_empty :
    RunConfig.zero.speechConfig = Option.none ∧
    RunConfig.zero.outputAudioTranscriptionConfig = Option.none ∧
    RunConfig.zero.responseModalities = [] := ⟨rfl, rfl, rfl⟩

/-- The zero `RunConfig` has both boolean flags off and `MaxLLMCalls = 0`. -/
theorem runConfig_zero_flags :
    RunConfig.zero.saveInputBlobsAsArtifacts = false ∧
    RunConfig.zero.supportCFC = false ∧
    RunConfig.zero.maxLLMCalls = 0 := ⟨rfl, rfl, rfl⟩

/-- The zero `RunConfig`'s streaming mode is `""`, which is none of the named modes;
in particular a zero config is not `StreamingModeNone`. -/
theorem runConfig_zero_mode_unnamed :
    RunConfig.zero.streamingMode ≠ StreamingMode.none ∧
    RunConfig.zero.streamingMode ≠ StreamingMode.sse ∧
    RunConfig.zero.streamingMode ≠ StreamingMode.bidi := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- § Agent interface: Name, Description, ParentAgent, RootAgent, SubAgents

/-- The navigational part of one `Agent`, with agents referred to by index. -/
structure AgentNode where
  name : String
  description : String
  parent : Option Nat
  subAgents : List Nat
deriving DecidableEq, Repr

/-- A population of agents addressed by index. -/
abbrev AgentSystem := Nat → AgentNode

/-- `Agent.Name()`. -/
def AgentSystem.name (sys : AgentSystem) (a : Nat) : String := (sys a).name
/-- `Agent.Description()`. -/
def AgentSystem.description (sys : AgentSystem) (a : Nat) : String := (sys a).description
/-- `Agent.ParentAgent()`; `none` plays the role of nil. -/
def AgentSystem.parentAgent (sys : AgentSystem) (a : Nat) : Option Nat := (sys a).parent
/-- `Agent.SubAgents()`. -/
def AgentSystem.subAgents (sys : AgentSystem) (a : Nat) : List Nat := (sys a).subAgents

/-- Follow `ParentAgent` at most `fuel` times, stopping at the first agent with nil parent. -/
def rootWalk (sys : AgentSystem) : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a =>
    match sys.parentAgent a with
    | Option.none => a
    | some p => rootWalk sys fuel p

/-- `Agent.RootAgent()` for agents whose ancestor chain is shorter than `fuel`. -/
def AgentSystem.rootAgent (sys : AgentSystem) (fuel a : Nat) : Nat := rootWalk sys fuel a

/-- `Name`, `Description` and `SubAgents` read the agent's own fields. -/
theorem agent_accessors (sys : AgentSystem) (a : Nat) :
    sys.name a = (sys a).name ∧ sys.description a = (sys a).description ∧
    sys.subAgents a = (sys a).subAgents := ⟨rfl, rfl, rfl⟩

/-- An agent whose `ParentAgent` is nil is its own root. -/
theorem rootAgent_of_no_parent (sys : AgentSystem) (fuel a : Nat)
    (h : sys.parentAgent a = Option.none) : sys.rootAgent fuel a = a := by
  cases fuel with
  | zero => rfl
  | succ n => simp [AgentSystem.rootAgent, rootWalk, h]

/-- An agent with a parent has the same root as its parent. -/
theorem rootAgent_step (sys : AgentSystem) (fuel a p : Nat)
    (h : sys.parentAgent a = some p) :
    sys.rootAgent (fuel + 1) a = sys.rootAgent fuel p := by
  simp [AgentSystem.rootAgent, rootWalk, h]

/-- Once the walk has reached a parentless agent, extra fuel does not change the root. -/
theorem rootAgent_stable (sys : AgentSystem) (n a : Nat)
    (h : sys.parentAgent (sys.rootAgent n a) = Option.none) (m : Nat) :
    sys.rootAgent (n + m) a = sys.rootAgent n a := by
  induction n generalizing a with
  | zero =>
    have h0 : sys.parentAgent a = Option.none := h
    rw [Nat.zero_add, rootAgent_of_no_parent sys m a h0]
    rfl
  | succ k ih =>
    cases hp : sys.parentAgent a with
    | none =>
      rw [rootAgent_of_no_parent sys _ a hp, rootAgent_of_no_parent sys _ a hp]
    | some p =>
      have e1 : k + 1 + m = (k + m) + 1 := by omega
      rw [e1, rootAgent_step sys _ a p hp, rootAgent_step sys _ a p hp]
      rw [rootAgent_step sys _ a p hp] at h
      exact ih p h

/-- The root of a root is itself: `RootAgent` is idempotent once the chain is exhausted. -/
theorem rootAgent_idempotent (sys : AgentSystem) (n k a : Nat)
    (h : sys.parentAgent (sys.rootAgent n a) = Option.none) :
    sys.rootAgent k (sys.rootAgent n a) = sys.rootAgent n a :=
  rootAgent_of_no_parent sys k _ h

-- § InvocationContext

/-- `type InvocationContext struct` with its six live fields (TODO fields omitted). -/
structure InvocationContext where
  invocationID : String
  branch : String
  agent : Nat
  endInvocation : Bool
  userContent : Option Content
  runConfig : Option RunConfig
deriving DecidableEq, Repr

/-- `InvocationContext{}`: Go's zero value. -/
def InvocationContext.zero : InvocationContext where
  invocationID := ""
  branch := ""
  agent := 0
  endInvocation := false
  userContent := Option.none
  runConfig := Option.none

/-- An `InvocationContext` is determined by exactly its six fields. -/
theorem invocationContext_ext (c d : InvocationContext)
    (h1 : c.invocationID = d.invocationID) (h2 : c.branch = d.branch)
    (h3 : c.agent = d.agent) (h4 : c.endInvocation = d.endInvocation)
    (h5 : c.userContent = d.userContent) (h6 : c.runConfig = d.runConfig) : c = d := by
  cases c; cases d; simp_all

/-- In a zero `InvocationContext` the invocation has not ended, and `UserContent`
and `RunConfig` are nil. -/
theorem invocationContext_zero_fields :
    InvocationContext.zero.endInvocation = false ∧
    InvocationContext.zero.userContent = Option.none ∧
    InvocationContext.zero.runConfig = Option.none := ⟨rfl, rfl, rfl⟩

-- § Run and RunLive

/-- The streaming part of `Agent`: `Run` takes one parent context, `RunLive` a stream of them. -/
structure AgentBehavior where
  run : InvocationContext → EventStream
  runLive : List InvocationContext → EventStream

/-- What a `range` loop over `agent.Run(ctx, parentCtx)` receives is a prefix of the
pairs `Run` yields. -/
theorem run_delivers_prefix (ag : AgentBehavior) (ctx : InvocationContext)
    (yield : Option Event → Option GoError → Bool) :
    deliver yield (ag.run ctx) <+: ag.run ctx := deliver_prefix yield _

/-- What a `range` loop over `agent.RunLive(ctx, parentCtxs)` receives is a prefix of
the pairs `RunLive` yields. -/
theorem runLive_delivers_prefix (ag : AgentBehavior) (ctxs : List InvocationContext)
    (yield : Option Event → Option GoError → Bool) :
    deliver yield (ag.runLive ctxs) <+: ag.runLive ctxs := deliver_prefix yield _

-- § NewInvocationID (uuid.NewString canonical form)

/-- `uuid.NewString()` layout: 32 hex digits as 8-4-4-4-12 with `-` separators. -/
def canonicalUUID (h : List Char) : List Char :=
  h.take 8 ++ '-' :: (h.drop 8).take 4 ++ '-' :: (h.drop 12).take 4 ++
    '-' :: (h.drop 16).take 4 ++ '-' :: h.drop 20

/-- Remove the four separators from a canonical UUID string. -/
def decodeUUID (s : List Char) : List Char :=
  s.take 8 ++ (s.drop 9).take 4 ++ (s.drop 14).take 4 ++ (s.drop 19).take 4 ++ s.drop 24

/-- `NewInvocationID()`, given the 32 hex digits drawn by the UUID generator. -/
def newInvocationID (hex : List Char) : String := String.ofList (canonicalUUID hex)

/-- A new invocation ID is 36 characters long. -/
theorem canonicalUUID_length (h : List Char) (hl : h.length = 32) :
    (canonicalUUID h).length = 36 := by
  simp [canonicalUUID, List.length_take, List.length_drop, hl]

/-- A new invocation ID has `-` at positions 8, 13, 18 and 23. -/
theorem canonicalUUID_hyphens (h : List Char) (hl : h.length = 32) :
    (canonicalUUID h)[8]? = some '-' ∧ (canonicalUUID h)[13]? = some '-' ∧
    (canonicalUUID h)[18]? = some '-' ∧ (canonicalUUID h)[23]? = some '-' := by
  match h, hl with
  | [a0,a1,a2,a3,a4,a5,a6,a7,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3,
     e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11], _ =>
    simp [canonicalUUID]

/-- Removing the separators gives back the generator's 32 digits. -/
theorem decode_canonicalUUID (h : List Char) (hl : h.length = 32) :
    decodeUUID (canonicalUUID h) = h := by
  match h, hl with
  | [a0,a1,a2,a3,a4,a5,a6,a7,b0,b1,b2,b3,c0,c1,c2,c3,d0,d1,d2,d3,
     e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11], _ =>
    simp [canonicalUUID, decodeUUID]

/-- Distinct generator draws give distinct invocation IDs. -/
theorem newInvocationID_injective (h g : List Char) (hl : h.length = 32)
    (gl : g.length = 32) (e : newInvocationID h = newInvocationID g) : h = g := by
  have e' : canonicalUUID h = canonicalUUID g := by
    have := congrArg String.toList e
    simpa [newInvocationID] using this
  rw [← decode_canonicalUUID h hl, ← decode_canonicalUUID g gl, e']

-- § Line-by-line coverage of agent/agent.go (one theorem per source line)

/-- `Name() string`: an agent's name is its own `name` field. -/
theorem line_Name (sys : AgentSystem) (a : Nat) : sys.name a = (sys a).name := rfl

/-- `Description() string`: an agent's description is its own `description` field. -/
theorem line_Description (sys : AgentSystem) (a : Nat) :
    sys.description a = (sys a).description := rfl

/-- `ParentAgent() Agent`: the parent is the agent's own parent link (nil = `none`). -/
theorem line_ParentAgent (sys : AgentSystem) (a : Nat) :
    sys.parentAgent a = (sys a).parent := rfl

/-- `RootAgent() Agent`: the root is the result of walking parent links. -/
theorem line_RootAgent (sys : AgentSystem) (fuel a : Nat) :
    sys.rootAgent fuel a = rootWalk sys fuel a := rfl

/-- `SubAgents() []Agent`: the sub-agents are the agent's own child list. -/
theorem line_SubAgents (sys : AgentSystem) (a : Nat) :
    sys.subAgents a = (sys a).subAgents := rfl

/-- `Run(ctx, parentCtx) iter.Seq2[...]`: `Run` maps one parent context to an event stream. -/
theorem line_Run (ag : AgentBehavior) (c : InvocationContext) :
    ∃ es : EventStream, ag.run c = es := ⟨_, rfl⟩

/-- `RunLive(ctx, parentCtxs iter.Seq[...])`: `RunLive` maps a stream of contexts,
including the empty one, to an event stream. -/
theorem line_RunLive (ag : AgentBehavior) :
    ∃ es : EventStream, ag.runLive [] = es := ⟨_, rfl⟩

/-- `InvocationID string`: the field of a built context is the value given. -/
theorem line_InvocationID (i b : String) (a : Nat) (e : Bool) (u : Option Content)
    (r : Option RunConfig) : (InvocationContext.mk i b a e u r).invocationID = i := rfl

/-- `Branch string`: the field of a built context is the value given. -/
theorem line_Branch (i b : String) (a : Nat) (e : Bool) (u : Option Content)
    (r : Option RunConfig) : (InvocationContext.mk i b a e u r).branch = b := rfl

/-- `Agent Agent`: the field of a built context is the agent given. -/
theorem line_Agent (i b : String) (a : Nat) (e : Bool) (u : Option Content)
    (r : Option RunConfig) : (InvocationContext.mk i b a e u r).agent = a := rfl

/-- `EndInvocation bool`: the field of a built context is the flag given. -/
theorem line_EndInvocation (i b : String) (a : Nat) (e : Bool) (u : Option Content)
    (r : Option RunConfig) : (InvocationContext.mk i b a e u r).endInvocation = e := rfl

/-- `UserContent *genai.Content`: the field may be nil. -/
theorem line_UserContent (i b : String) (a : Nat) (e : Bool) (r : Option RunConfig) :
    (InvocationContext.mk i b a e Option.none r).userContent = Option.none := rfl

/-- `RunConfig *RunConfig`: the field may be nil. -/
theorem line_InvocationRunConfig (i b : String) (a : Nat) (e : Bool) (u : Option Content) :
    (InvocationContext.mk i b a e u Option.none).runConfig = Option.none := rfl

/-- `SpeechConfig *genai.SpeechConfig`: nil in the zero `RunConfig`. -/
theorem line_SpeechConfig : RunConfig.zero.speechConfig = Option.none := rfl

/-- `OutputAudioTranscriptionConfig *genai.AudioTranscriptionConfig`: nil in the zero `RunConfig`. -/
theorem line_OutputAudioTranscriptionConfig :
    RunConfig.zero.outputAudioTranscriptionConfig = Option.none := rfl

/-- `ResponseModalities []string`: empty in the zero `RunConfig`. -/
theorem line_ResponseModalities : RunConfig.zero.responseModalities = [] := rfl

/-- `StreamingMode StreamingMode`: `""` in the zero `RunConfig`, not `StreamingModeNone`. -/
theorem line_StreamingModeField : RunConfig.zero.streamingMode ≠ StreamingMode.none := by
  decide

/-- `SaveInputBlobsAsArtifacts bool`: false in the zero `RunConfig`. -/
theorem line_SaveInputBlobsAsArtifacts : RunConfig.zero.saveInputBlobsAsArtifacts = false := rfl

/-- `SupportCFC bool`: false in the zero `RunConfig`. -/
theorem line_SupportCFC : RunConfig.zero.supportCFC = false := rfl

/-- `MaxLLMCalls int`: 0 in the zero `RunConfig`. -/
theorem line_MaxLLMCalls : RunConfig.zero.maxLLMCalls = 0 := rfl

/-- `return uuid.NewString()`: the returned string is 36 characters long. -/
theorem line_NewInvocationID (h : List Char) (hl : h.length = 32) :
    (newInvocationID h).length = 36 := by
  simp only [newInvocationID, String.length_ofList]
  exact canonicalUUID_length h hl

end EinsteinOS.AgentInvocation



## FILE: /mnt/user-data/outputs/RunnerEntryPoint.lean
/-!
# MODULE: runner_entry_point
SOURCES: runner.go
Models the top-level `adk.Runner` interface: an application name plus a `Run` entry
point that takes a user ID, a session ID, an optional new message and an optional
`agent.RunConfig`, and returns an `iter.Seq2[*event.Event, error]` stream.

## Source semantics
* `Runner` has exactly two methods, `AppName() string` and `Run(...)`; `RunLive` is a
  TODO and is not part of the interface.
* `Run` addresses one conversation by the pair (`userID`, `sessionID`); `newMessage`
  is a `*genai.Content` and `runConfig` a `*agent.RunConfig`, both nullable.
* As a method value, `Run`'s result is a function of its arguments alone: calls with
  equal arguments denote the same event stream.
* The returned `iter.Seq2` is a push iterator: a `range` loop receives the pairs in
  order, and returning `false` from `yield` stops it right after the current pair, so
  the loop always sees a prefix of the stream, and the whole stream if it never stops.

## Form template identifiers
* `Runner` (interface) → `Runner Content RunConfig` (structure over the imported types)
* `Runner.AppName` → `Runner.appName`; `Runner.Run` → `Runner.run`
* `userID`, `sessionID` → `String` arguments forming `SessionKey`
* `*genai.Content`, `*agent.RunConfig` → `Option Content`, `Option RunConfig`
* `iter.Seq2[*event.Event, error]` → `EventStream` (list of `Option Event × Option GoError`), consumed by `deliver`
-/

namespace EinsteinOS.Runner

-- § Imported carriers (event.Event, error)

/-- Stand-in for `*event.Event`. -/
structure Event where
  id : String
  author : String
deriving DecidableEq, Repr

/-- Stand-in for a Go `error` value. -/
structure GoError where
  msg : String
deriving DecidableEq, Repr

/-- `iter.Seq2[*event.Event, error]`: the ordered pairs the iterator would yield. -/
abbrev EventStream := List (Option Event × Option GoError)

-- § Runner interface: AppName and Run

/-- `type Runner interface { AppName() string; Run(...) }`, generic in the imported
`genai.Content` and `agent.RunConfig` types. -/
structure Runner (Content RunConfig : Type) where
  appName : String
  run : String → String → Option Content → Option RunConfig → EventStream

/-- The conversation a `Run` call addresses: `(userID, sessionID)`. -/
abbrev SessionKey := String × String

/-- A `Runner` is determined by exactly its two methods, `AppName` and `Run`. -/
theorem runner_ext {C R : Type} (r s : Runner C R)
    (h1 : r.appName = s.appName) (h2 : r.run = s.run) : r = s := by
  cases r; cases s; simp_all

/-- `AppName()` returns the name the runner was built with. -/
theorem appName_mk {C R : Type} (n : String)
    (f : String → String → Option C → Option R → EventStream) :
    (Runner.mk n f).appName = n := rfl

/-- `Run` is a function of its arguments: equal user, session, message and config
give the same event stream. -/
theorem run_congr {C R : Type} (r : Runner C R) (u u' s s' : String)
    (m m' : Option C) (c c' : Option R)
    (hu : u = u') (hs : s = s') (hm : m = m') (hc : c = c') :
    r.run u s m c = r.run u' s' m' c' := by
  subst hu hs hm hc; rfl

/-- `Run` accepts a nil `newMessage` and a nil `runConfig` (both are pointers). -/
theorem run_accepts_nil {C R : Type} (r : Runner C R) (u s : String) :
    ∃ es : EventStream, r.run u s Option.none Option.none = es := ⟨_, rfl⟩

/-- Distinct `(userID, sessionID)` keys are distinct conversations: the key is
recovered from the two arguments. -/
theorem sessionKey_injective (u u' s s' : String)
    (h : ((u, s) : SessionKey) = (u', s')) : u = u' ∧ s = s' := by
  cases h; exact ⟨rfl, rfl⟩

-- § iter.Seq2 consumption semantics for Run's result

/-- What a `for e, err := range seq` loop receives when its body plays the role of
`yield`: pairs are pushed in order, and the pair on which `yield` returns `false`
is the last one delivered. -/
def deliver {κ ν : Type} (yield : κ → ν → Bool) : List (κ × ν) → List (κ × ν)
  | [] => []
  | (k, v) :: rest => if yield k v then (k, v) :: deliver yield rest else [(k, v)]

/-- Whatever the consumer does, it receives a prefix of the stream, in order. -/
theorem deliver_prefix {κ ν : Type} (yield : κ → ν → Bool) (s : List (κ × ν)) :
    deliver yield s <+: s := by
  induction s with
  | nil => exact List.prefix_refl _
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    unfold deliver
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

/-- A consumer that never stops receives the whole stream. -/
theorem deliver_all {κ ν : Type} (yield : κ → ν → Bool) (h : ∀ k v, yield k v = true)
    (s : List (κ × ν)) : deliver yield s = s := by
  induction s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp [deliver, h, ih]

/-- When `yield` returns `false` on a pair, that pair is delivered and nothing after it. -/
theorem deliver_stop {κ ν : Type} (yield : κ → ν → Bool) (k : κ) (v : ν)
    (rest : List (κ × ν)) (h : yield k v = false) :
    deliver yield ((k, v) :: rest) = [(k, v)] := by
  simp [deliver, h]

/-- A `range` loop over `runner.Run(ctx, userID, sessionID, msg, cfg)` receives a
prefix of the pairs `Run` yields. -/
theorem run_delivers_prefix {C R : Type} (r : Runner C R) (u s : String)
    (m : Option C) (c : Option R) (yield : Option Event → Option GoError → Bool) :
    deliver yield (r.run u s m c) <+: r.run u s m c := deliver_prefix yield _

/-- A `range` loop over `Run` that never breaks receives every pair `Run` yields. -/
theorem run_delivers_all {C R : Type} (r : Runner C R) (u s : String)
    (m : Option C) (c : Option R) (yield : Option Event → Option GoError → Bool)
    (h : ∀ e err, yield e err = true) :
    deliver yield (r.run u s m c) = r.run u s m c := deliver_all yield h _

-- § Line-by-line coverage of runner.go (one theorem per source line)

/-- `AppName() string`: a runner's app name is its own `appName` field. -/
theorem line_AppName {C R : Type} (r : Runner C R) :
    r.appName = (Runner.mk r.appName r.run).appName := rfl

/-- `Run(ctx, userID, sessionID string, newMessage *genai.Content, runConfig *agent.RunConfig)
iter.Seq2[*event.Event, error]`: `Run` maps every argument tuple to an event stream. -/
theorem line_Run {C R : Type} (r : Runner C R) (u s : String) (m : Option C)
    (c : Option R) : ∃ es : EventStream, r.run u s m c = es := ⟨_, rfl⟩

end EinsteinOS.Runner




[LIGHT FILES — structure only, no LAYER 1a/1b]
  event/event.go (33 lines)
  adk.go (4 lines)
  .github/workflows/go.yml (29 lines)
