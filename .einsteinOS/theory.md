
## FILE: /mnt/user-data/outputs/AgentInvocationContract.lean
/-!
# MODULE: agent_invocation_contract
SOURCES: agent/agent.go
The `agent` package's core contract: the `Agent` interface (identity, tree navigation, batch and
live runs returning push iterators of `(*event.Event, error)`), the `InvocationContext` handed to a
run, the `StreamingMode` string enum, the `RunConfig` record and `NewInvocationID` (a random v4 UUID).

## Source semantics
* `Agent` is a Go interface with exactly seven methods: `Name`, `Description`, `ParentAgent`,
  `RootAgent`, `SubAgents`, `Run`, `RunLive`. Interface values may be nil, so every `Agent`
  result is modeled as `Option`. The interface states no invariant linking parent/root/sub-agents.
* `Run` and `RunLive` return `iter.Seq2[*event.Event, error]`: a push iterator that offers pairs
  to `yield` in order and must stop as soon as `yield` returns `false`. `RunLive` consumes an
  `iter.Seq[*InvocationContext]`, a push iterator of (possibly nil) context pointers.
* `InvocationContext` has exactly six live fields (`InvocationID`, `Branch`, `Agent`,
  `EndInvocation`, `UserContent`, `RunConfig`); the TODO fields do not exist. Its zero value has
  empty strings, nil pointers/interfaces and `EndInvocation = false`.
* `StreamingMode` is an open string type with three named constants `"none"`, `"sse"`, `"bidi"`;
  its zero value `""` is none of them.
* `RunConfig` has seven fields; its zero value has nil configs, nil modalities, the unnamed
  streaming mode `""`, both flags false and `MaxLLMCalls = 0` (Go `int`, 64-bit on the target).
* `NewInvocationID` returns `uuid.NewString()`: 16 random bytes, version nibble forced to 4,
  variant bits forced to `10`, printed as 36 lowercase-hex characters in 8-4-4-4-12 groups.

## Form template identifiers
* `Agent` → `AgentSpec` (method table over an abstract agent carrier `A`)
* `iter.Seq2[K,V]` → `Seq2 K V`, `iter.Seq[T]` → `Seq T`, consumption by `yield` → `Seq2.drive` / `Seq.drive`
* `*event.Event` → `Option Ev`, `error` → `Option Err`, `context.Context` → `Ctx`
* `*genai.Content` → `Option Content`, `*genai.SpeechConfig` → `Option Speech`,
  `*genai.AudioTranscriptionConfig` → `Option Atc`
* `InvocationContext` → `InvocationContext A Content Cfg`, zero value → `InvocationContext.zero`
* `StreamingMode`, `StreamingModeNone/SSE/Bidi` → `StreamingMode`, `.none/.sse/.bidi`
* `RunConfig` → `RunConfig Speech Atc`, zero value → `RunConfig.zero`
* `uuid.NewString()` → `newString rand`, `NewInvocationID` → `newInvocationID rand`
  (`rand : Nat → Nat` is the 16 random bytes the uuid package reads)
-/

namespace EinsteinOS.Agent

-- § iter.Seq2 / iter.Seq (imports "iter")

/-- `iter.Seq2[K,V]`: the finite list of pairs the iterator would offer to `yield`, in order. -/
structure Seq2 (K V : Type) where
  items : List (K × V)

/-- `iter.Seq[T]`: the finite list of values the iterator would offer to `yield`, in order. -/
structure Seq (T : Type) where
  items : List T

/-- The pairs actually delivered when ranging with `yield`: delivery stops right after the first
pair for which `yield` returns `false`. -/
def drive2 {K V : Type} : List (K × V) → (K → V → Bool) → List (K × V)
  | [], _ => []
  | (k, v) :: t, y => if y k v then (k, v) :: drive2 t y else [(k, v)]

/-- Ranging over a `Seq2` with `yield`. -/
def Seq2.drive {K V : Type} (s : Seq2 K V) (y : K → V → Bool) : List (K × V) := drive2 s.items y

/-- The values actually delivered when ranging over an `iter.Seq` with `yield`. -/
def drive1 {T : Type} : List T → (T → Bool) → List T
  | [], _ => []
  | x :: t, y => if y x then x :: drive1 t y else [x]

/-- Ranging over a `Seq` with `yield`. -/
def Seq.drive {T : Type} (s : Seq T) (y : T → Bool) : List T := drive1 s.items y

/-- A consumer that never stops (`for ev, err := range agent.Run(...)` without `break`)
receives every pair the iterator offers. -/
theorem seq2_drive_all {K V : Type} (s : Seq2 K V) :
    s.drive (fun _ _ => true) = s.items := by
  cases s with
  | mk items =>
    simp only [Seq2.drive]
    induction items with
    | nil => rfl
    | cons p t ih => cases p; simp [drive2, ih]

/-- What is delivered is always a prefix of what the iterator would offer: the iterator never
invents or reorders events. -/
theorem seq2_drive_prefix {K V : Type} (l : List (K × V)) (y : K → V → Bool) :
    ∃ rest, l = drive2 l y ++ rest := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases h : y k v = true
    · obtain ⟨r, hr⟩ := ih
      exact ⟨r, by simp [drive2, h]; exact hr⟩
    · exact ⟨t, by simp [drive2, h]⟩

/-- Once `yield` returns `false`, no further pair is delivered (the `iter` stopping contract). -/
theorem seq2_stop_after_false {K V : Type} (k : K) (v : V) (t : List (K × V))
    (y : K → V → Bool) (h : y k v = false) : drive2 ((k, v) :: t) y = [(k, v)] := by
  simp [drive2, h]

/-- A consumer never receives more pairs than the iterator offers. -/
theorem seq2_drive_length_le {K V : Type} (l : List (K × V)) (y : K → V → Bool) :
    (drive2 l y).length ≤ l.length := by
  induction l with
  | nil => simp [drive2]
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases h : y k v = true <;> simp [drive2, h] <;> omega

/-- `iter.Seq` of contexts (the input of `RunLive`) is delivered in full to a consumer that
never stops. -/
theorem seq_drive_all {T : Type} (s : Seq T) : s.drive (fun _ => true) = s.items := by
  cases s with
  | mk items =>
    simp only [Seq.drive]
    induction items with
    | nil => rfl
    | cons x t ih => simp [drive1, ih]

/-- `iter.Seq` also stops right after the first `false` from `yield`. -/
theorem seq_stop_after_false {T : Type} (x : T) (t : List T) (y : T → Bool)
    (h : y x = false) : drive1 (x :: t) y = [x] := by
  simp [drive1, h]

-- § StreamingMode (type StreamingMode string; const block)

/-- `type StreamingMode string`: an open string type; any string converts to it. -/
structure StreamingMode where
  val : String
deriving DecidableEq, Repr

/-- `StreamingModeNone StreamingMode = "none"`. -/
def StreamingMode.none : StreamingMode := ⟨"none"⟩
/-- `StreamingModeSSE StreamingMode = "sse"`. -/
def StreamingMode.sse : StreamingMode := ⟨"sse"⟩
/-- `StreamingModeBidi StreamingMode = "bidi"`. -/
def StreamingMode.bidi : StreamingMode := ⟨"bidi"⟩
/-- Go's zero value of a string type is `""`. -/
def StreamingMode.zero : StreamingMode := ⟨""⟩

/-- The named mode is one of the three constants of the `const` block. -/
def StreamingMode.isNamed (m : StreamingMode) : Prop :=
  m = .none ∨ m = .sse ∨ m = .bidi

instance (m : StreamingMode) : Decidable m.isNamed := by
  unfold StreamingMode.isNamed; infer_instance

/-- `StreamingMode` is a conversion of `string`: `StreamingMode(s)` keeps `s` unchanged. -/
theorem streamingMode_conversion (s : String) : (StreamingMode.mk s).val = s := rfl

/-- Two modes are equal exactly when their underlying strings are equal. -/
theorem streamingMode_eq_iff (a b : StreamingMode) : a = b ↔ a.val = b.val := by
  cases a; cases b; simp

/-- `StreamingModeNone` is the string `"none"`. -/
theorem streamingModeNone_val : StreamingMode.none.val = "none" := rfl

/-- `StreamingModeSSE` is the string `"sse"`. -/
theorem streamingModeSSE_val : StreamingMode.sse.val = "sse" := rfl

/-- `StreamingModeBidi` is the string `"bidi"`. -/
theorem streamingModeBidi_val : StreamingMode.bidi.val = "bidi" := rfl

/-- The three named constants are pairwise distinct. -/
theorem streamingMode_constants_distinct :
    StreamingMode.none ≠ StreamingMode.sse ∧ StreamingMode.none ≠ StreamingMode.bidi ∧
    StreamingMode.sse ≠ StreamingMode.bidi := by decide

/-- The zero value `""` is none of the named constants (an unset mode is not `"none"`). -/
theorem streamingMode_zero_not_named : ¬ StreamingMode.zero.isNamed := by decide

/-- The type is open: values outside the `const` block exist. -/
theorem streamingMode_open : ∃ m : StreamingMode, ¬ m.isNamed :=
  ⟨⟨"ws"⟩, by decide⟩

-- § RunConfig

/-- `RunConfig`, exactly seven fields. `MaxLLMCalls int` is a Go `int` (64-bit on the target). -/
structure RunConfig (Speech Atc : Type) where
  speechConfig : Option Speech
  outputAudioTranscriptionConfig : Option Atc
  responseModalities : List String
  streamingMode : StreamingMode
  saveInputBlobsAsArtifacts : Bool
  supportCFC : Bool
  maxLLMCalls : Int

/-- The Go zero value `RunConfig{}`. -/
def RunConfig.zero {Speech Atc : Type} : RunConfig Speech Atc where
  speechConfig := none
  outputAudioTranscriptionConfig := none
  responseModalities := []
  streamingMode := StreamingMode.zero
  saveInputBlobsAsArtifacts := false
  supportCFC := false
  maxLLMCalls := 0

/-- A Go `int` on a 64-bit target. -/
def GoInt.inRange (i : Int) : Prop := -2 ^ 63 ≤ i ∧ i < 2 ^ 63

/-- A `RunConfig` is determined by its seven fields (no hidden state). -/
theorem runConfig_ext {Speech Atc : Type} (a b : RunConfig Speech Atc)
    (h1 : a.speechConfig = b.speechConfig)
    (h2 : a.outputAudioTranscriptionConfig = b.outputAudioTranscriptionConfig)
    (h3 : a.responseModalities = b.responseModalities)
    (h4 : a.streamingMode = b.streamingMode)
    (h5 : a.saveInputBlobsAsArtifacts = b.saveInputBlobsAsArtifacts)
    (h6 : a.supportCFC = b.supportCFC) (h7 : a.maxLLMCalls = b.maxLLMCalls) : a = b := by
  cases a; cases b; simp_all

/-- `SpeechConfig *genai.SpeechConfig` is nil in the zero value. -/
theorem runConfig_zero_speech {S A : Type} : (RunConfig.zero : RunConfig S A).speechConfig = none := rfl

/-- `OutputAudioTranscriptionConfig` is nil in the zero value. -/
theorem runConfig_zero_transcription {S A : Type} :
    (RunConfig.zero : RunConfig S A).outputAudioTranscriptionConfig = none := rfl

/-- `ResponseModalities []string` is the nil (empty) slice in the zero value. -/
theorem runConfig_zero_modalities {S A : Type} :
    (RunConfig.zero : RunConfig S A).responseModalities = [] := rfl

/-- The zero value's `StreamingMode` is `""`, which is not a named mode. -/
theorem runConfig_zero_streaming_unnamed {S A : Type} :
    ¬ (RunConfig.zero : RunConfig S A).streamingMode.isNamed := streamingMode_zero_not_named

/-- `SaveInputBlobsAsArtifacts bool` is false in the zero value. -/
theorem runConfig_zero_saveBlobs {S A : Type} :
    (RunConfig.zero : RunConfig S A).saveInputBlobsAsArtifacts = false := rfl

/-- `SupportCFC bool` is false in the zero value. -/
theorem runConfig_zero_supportCFC {S A : Type} : (RunConfig.zero : RunConfig S A).supportCFC = false := rfl

/-- `MaxLLMCalls int` is 0 in the zero value, and 0 is a valid Go `int`. -/
theorem runConfig_zero_maxLLMCalls {S A : Type} :
    (RunConfig.zero : RunConfig S A).maxLLMCalls = 0 ∧
    GoInt.inRange (RunConfig.zero : RunConfig S A).maxLLMCalls := by
  refine ⟨rfl, ?_⟩; simp [RunConfig.zero, GoInt.inRange]

-- § InvocationContext

/-- `InvocationContext`, exactly the six live fields; the `TODO(jbd)` fields do not exist. -/
structure InvocationContext (A Content Cfg : Type) where
  invocationID : String
  branch : String
  agent : Option A
  endInvocation : Bool
  userContent : Option Content
  runConfig : Option Cfg

/-- The Go zero value `InvocationContext{}`. -/
def InvocationContext.zero {A C G : Type} : InvocationContext A C G where
  invocationID := ""
  branch := ""
  agent := none
  endInvocation := false
  userContent := none
  runConfig := none

/-- An `InvocationContext` is determined by its six fields; the TODO fields add no state. -/
theorem invocationContext_ext {A C G : Type} (a b : InvocationContext A C G)
    (h1 : a.invocationID = b.invocationID) (h2 : a.branch = b.branch) (h3 : a.agent = b.agent)
    (h4 : a.endInvocation = b.endInvocation) (h5 : a.userContent = b.userContent)
    (h6 : a.runConfig = b.runConfig) : a = b := by
  cases a; cases b; simp_all

/-- `InvocationID string` and `Branch string` are empty in the zero value. -/
theorem invocationContext_zero_strings {A C G : Type} :
    (InvocationContext.zero : InvocationContext A C G).invocationID = "" ∧
    (InvocationContext.zero : InvocationContext A C G).branch = "" := ⟨rfl, rfl⟩

/-- `Agent Agent` (an interface) is nil in the zero value. -/
theorem invocationContext_zero_agent {A C G : Type} :
    (InvocationContext.zero : InvocationContext A C G).agent = none := rfl

/-- `EndInvocation bool` is false in the zero value: a fresh invocation is not ended. -/
theorem invocationContext_zero_not_ended {A C G : Type} :
    (InvocationContext.zero : InvocationContext A C G).endInvocation = false := rfl

/-- `UserContent *genai.Content` and `RunConfig *RunConfig` are nil in the zero value. -/
theorem invocationContext_zero_pointers {A C G : Type} :
    (InvocationContext.zero : InvocationContext A C G).userContent = none ∧
    (InvocationContext.zero : InvocationContext A C G).runConfig = none := ⟨rfl, rfl⟩

/-- Setting `EndInvocation` changes no other field. -/
theorem invocationContext_end_frame {A C G : Type} (c : InvocationContext A C G) (b : Bool) :
    let c' := { c with endInvocation := b }
    c'.endInvocation = b ∧ c'.invocationID = c.invocationID ∧ c'.branch = c.branch ∧
    c'.agent = c.agent ∧ c'.userContent = c.userContent ∧ c'.runConfig = c.runConfig := by
  simp

-- § Agent interface

/-- The `Agent` interface as a method table over a carrier `A` of agents. `ctx` is
`context.Context`; `parentCtx` is a possibly-nil `*InvocationContext`; events and errors in the
returned `Seq2` are possibly-nil pointers / interfaces. -/
structure AgentSpec (A Ctx Ev Err Content Cfg : Type) where
  name : A → String
  description : A → String
  parentAgent : A → Option A
  rootAgent : A → Option A
  subAgents : A → List A
  run : A → Ctx → Option (InvocationContext A Content Cfg) → Seq2 (Option Ev) (Option Err)
  runLive : A → Ctx → Seq (Option (InvocationContext A Content Cfg)) → Seq2 (Option Ev) (Option Err)

variable {A Ctx Ev Err Content Cfg : Type}

/-- An implementation of `Agent` is exactly its seven methods: equal methods, equal agent. -/
theorem agentSpec_ext (s t : AgentSpec A Ctx Ev Err Content Cfg)
    (h1 : s.name = t.name) (h2 : s.description = t.description)
    (h3 : s.parentAgent = t.parentAgent) (h4 : s.rootAgent = t.rootAgent)
    (h5 : s.subAgents = t.subAgents) (h6 : s.run = t.run) (h7 : s.runLive = t.runLive) :
    s = t := by
  cases s; cases t; simp_all

/-- `Name() string`: every agent has exactly one name. -/
theorem agent_name_functional (s : AgentSpec A Ctx Ev Err Content Cfg) (a b : A) (h : a = b) :
    s.name a = s.name b := h ▸ rfl

/-- `Description() string`: every agent has exactly one description. -/
theorem agent_description_functional (s : AgentSpec A Ctx Ev Err Content Cfg) (a b : A)
    (h : a = b) : s.description a = s.description b := h ▸ rfl

/-- `ParentAgent() Agent`: the result is either nil (no parent) or some agent. -/
theorem agent_parent_nil_or_some (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) :
    s.parentAgent a = none ∨ ∃ p, s.parentAgent a = some p := by
  cases s.parentAgent a <;> simp

/-- `RootAgent() Agent`: the result is either nil or some agent. -/
theorem agent_root_nil_or_some (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) :
    s.rootAgent a = none ∨ ∃ r, s.rootAgent a = some r := by
  cases s.rootAgent a <;> simp

/-- The interface does not enforce tree consistency: an implementation may report itself as its
own parent while having no root. Consistency is a contract implementations must keep. -/
theorem agent_interface_no_tree_invariant :
    ∃ s : AgentSpec Unit Unit Unit Unit Unit Unit,
      s.parentAgent () = some () ∧ s.rootAgent () = none :=
  ⟨{ name := fun _ => "", description := fun _ => "", parentAgent := fun _ => some (),
     rootAgent := fun _ => none, subAgents := fun _ => [], run := fun _ _ _ => ⟨[]⟩,
     runLive := fun _ _ _ => ⟨[]⟩ }, rfl, rfl⟩

/-- `SubAgents() []Agent`: a nil slice and an empty slice both mean "no sub-agents". -/
theorem agent_subAgents_empty_iff (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) :
    s.subAgents a = [] ↔ (s.subAgents a).length = 0 := by
  simp

/-- `Run(ctx, parentCtx)`: a consumer that never breaks receives every `(event, error)` pair the
run produces, in order. -/
theorem agent_run_full_delivery (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) (c : Ctx)
    (p : Option (InvocationContext A Content Cfg)) :
    (s.run a c p).drive (fun _ _ => true) = (s.run a c p).items :=
  seq2_drive_all _

/-- `Run`: breaking out of the range loop after a pair stops the run's delivery there. -/
theorem agent_run_break (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) (c : Ctx)
    (p : Option (InvocationContext A Content Cfg)) (y : Option Ev → Option Err → Bool) :
    ∃ rest, (s.run a c p).items = (s.run a c p).drive y ++ rest :=
  seq2_drive_prefix _ _

/-- `RunLive(ctx, parentCtxs)`: its output is again a `Seq2` and obeys the same delivery
contract (full delivery without break). -/
theorem agent_runLive_full_delivery (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) (c : Ctx)
    (ps : Seq (Option (InvocationContext A Content Cfg))) :
    (s.runLive a c ps).drive (fun _ _ => true) = (s.runLive a c ps).items :=
  seq2_drive_all _

/-- `RunLive`: breaking out of the range loop yields a prefix of its output. -/
theorem agent_runLive_break (s : AgentSpec A Ctx Ev Err Content Cfg) (a : A) (c : Ctx)
    (ps : Seq (Option (InvocationContext A Content Cfg))) (y : Option Ev → Option Err → Bool) :
    ∃ rest, (s.runLive a c ps).items = (s.runLive a c ps).drive y ++ rest :=
  seq2_drive_prefix _ _

-- § NewInvocationID (uuid.NewString)

/-- Lowercase hex digit for `0 ≤ n < 16` (`encoding/hex` alphabet used by `uuid.String`). -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Lowercase hex characters. -/
def isHexLower (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Two hex characters of a byte, high nibble first. -/
def byteChars (x : Nat) : List Char := [hexDigit (x / 16 % 16), hexDigit (x % 16)]

/-- Hex of the bytes at the listed indices. -/
def grp (b : Nat → Nat) (l : List Nat) : List Char := l.flatMap (fun i => byteChars (b i))

/-- RFC 4122 v4: byte 6 gets version 4 (`b&0x0f|0x40`), byte 8 variant 10 (`b&0x3f|0x80`). -/
def setV4 (b : Nat → Nat) : Nat → Nat := fun i =>
  if i = 6 then b i % 16 + 64 else if i = 8 then b i % 64 + 128 else b i % 256

/-- The canonical 8-4-4-4-12 rendering of 16 bytes. -/
def uuidChars (b : Nat → Nat) : List Char :=
  grp b [0, 1, 2, 3] ++ ['-'] ++ grp b [4, 5] ++ ['-'] ++ grp b [6, 7] ++ ['-'] ++
  grp b [8, 9] ++ ['-'] ++ grp b [10, 11, 12, 13, 14, 15]

/-- `uuid.NewString()` given the 16 random bytes it draws. -/
def newString (rand : Nat → Nat) : String := String.ofList (uuidChars (setV4 rand))

/-- `func NewInvocationID() string { return uuid.NewString() }`. -/
def newInvocationID (rand : Nat → Nat) : String := newString rand

/-- `NewInvocationID` is exactly `uuid.NewString()`. -/
theorem newInvocationID_eq (rand : Nat → Nat) : newInvocationID rand = newString rand := rfl

/-- Every digit printed is a lowercase hex character. -/
theorem hexDigit_isHex : ∀ n, n < 16 → isHexLower (hexDigit n) = true := by decide

/-- The ID's characters are the canonical rendering of the version-stamped bytes. -/
theorem newInvocationID_toList (rand : Nat → Nat) :
    (newInvocationID rand).toList = uuidChars (setV4 rand) := by
  simp [newInvocationID, newString]

/-- The ID is 36 characters long. -/
theorem newInvocationID_length (rand : Nat → Nat) : (newInvocationID rand).length = 36 := by
  rw [← String.length_toList, newInvocationID_toList]
  simp [uuidChars, grp, byteChars]

/-- The ID is never the empty string (it is a usable, non-zero identifier). -/
theorem newInvocationID_ne_empty (rand : Nat → Nat) : newInvocationID rand ≠ "" := by
  intro h
  have := newInvocationID_length rand
  rw [h] at this
  simp at this

/-- Hyphens sit at positions 8, 13, 18 and 23 (8-4-4-4-12 grouping). -/
theorem newInvocationID_hyphens (rand : Nat → Nat) :
    let l := (newInvocationID rand).toList
    l[8]? = some '-' ∧ l[13]? = some '-' ∧ l[18]? = some '-' ∧ l[23]? = some '-' := by
  simp only [newInvocationID_toList]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Position 14 is the version digit `'4'` (random UUID, version 4). -/
theorem newInvocationID_version (rand : Nat → Nat) :
    (newInvocationID rand).toList[14]? = some '4' := by
  simp only [newInvocationID_toList]
  show some (hexDigit ((rand 6 % 16 + 64) / 16 % 16)) = some '4'
  have : (rand 6 % 16 + 64) / 16 % 16 = 4 := by omega
  rw [this]; rfl

/-- Position 19 is the variant digit, one of `8 9 a b` (RFC 4122 variant). -/
theorem newInvocationID_variant (rand : Nat → Nat) :
    (newInvocationID rand).toList[19]? ∈ [some '8', some '9', some 'a', some 'b'] := by
  simp only [newInvocationID_toList]
  show some (hexDigit ((rand 8 % 64 + 128) / 16 % 16)) ∈ _
  have h1 : 8 ≤ (rand 8 % 64 + 128) / 16 % 16 := by omega
  have h2 : (rand 8 % 64 + 128) / 16 % 16 ≤ 11 := by omega
  generalize (rand 8 % 64 + 128) / 16 % 16 = v at h1 h2
  have : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- `NewInvocationID` depends on the random bytes: different draws can give different IDs. -/
theorem newInvocationID_not_constant :
    newInvocationID (fun _ => 0) ≠ newInvocationID (fun _ => 1) := by
  intro h
  have := congrArg (fun s => s.toList[1]?) h
  simp only [newInvocationID_toList] at this
  revert this; decide

end EinsteinOS.Agent




[LIGHT FILES — structure only, no LAYER 1a/1b]
  adk.go (4 lines)
  runner.go (17 lines)
  event/event.go (33 lines)
  .github/workflows/go.yml (29 lines)
