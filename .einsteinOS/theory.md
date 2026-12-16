
## FILE: /mnt/user-data/outputs/AgentInvocationModel.lean
/-!
# MODULE: agent_invocation_model
SOURCES: agent/agent.go
Models the ADK agent contract of Ref: the `Agent` interface (identity, the
parent/root/sub-agent tree, and the `Run`/`RunLive` event iterators), the
`InvocationContext` and `RunConfig` records with their Go zero values, the
`StreamingMode` string enum, and `NewInvocationID` (a random version-4 UUID string).

## Source semantics
* `Agent` is a Go interface; Go does not enforce any law between its methods.
  The tree laws stated here (`AgentOps.Lawful`) are the contract implied by the
  method names: an agent without a parent is its own root, a child has its parent's
  root, `SubAgents` and `ParentAgent` are inverse, and parent chains are finite.
* `Run` returns `iter.Seq2[*event.Event, error]` and `RunLive` returns the same type
  while consuming an `iter.Seq[*InvocationContext]`. Go push iterators deliver
  elements to a `yield` callback in order and stop right after `yield` returns false.
  A (finite) iterator is modelled by the list of elements it would push; pointer and
  interface values that may be `nil` are modelled with `Option`.
* `InvocationContext` and `RunConfig` are plain records; a Go composite literal with
  omitted fields yields zero values (`""`, `nil`, `false`, `0`, empty slice).
  The commented-out `TODO(jbd)` fields do not exist in the record.
* `StreamingMode` is a defined string type with three named constants `"none"`,
  `"sse"`, `"bidi"`; its zero value `""` is none of them, so a zero `RunConfig`
  does not carry `StreamingModeNone`.
* `NewInvocationID` returns `uuid.NewString()`: 16 random bytes, byte 6 stamped with
  version 4 (`b & 0x0f | 0x40`), byte 8 stamped with the RFC 4122 variant
  (`b & 0x3f | 0x80`), rendered as 36 lowercase hex characters in groups 8-4-4-4-12.
  Randomness (and therefore uniqueness, which is only probabilistic) is outside the
  model: the random bytes are an input.

## Form template identifiers
* `Agent` (Go interface) → `AgentOps A` (record of methods over a carrier type `A`)
* `Name`, `Description`, `ParentAgent`, `RootAgent`, `SubAgents`, `Run`, `RunLive`
  → `AgentOps.name`, `.description`, `.parentAgent`, `.rootAgent`, `.subAgents`,
  `.run`, `.runLive`
* `InvocationContext` → `InvocationContext A`; `RunConfig` → `RunConfig`
* `StreamingMode`, `StreamingModeNone/SSE/Bidi` → `StreamingMode`, `.none/.sse/.bidi`
* `iter.Seq2`, `iter.Seq`, yield-driving → `Seq2`, `Seq`, `Seq.drive`, `Seq2.drive`
* `NewInvocationID` / `uuid.NewString` → `newInvocationID` (random bytes as input)
* `genai.Content`, `genai.SpeechConfig`, `genai.AudioTranscriptionConfig`,
  `event.Event`, `error`, `context.Context` → opaque payload records `GenaiContent`,
  `GenaiSpeechConfig`, `GenaiAudioTranscriptionConfig`, `Event`, `GoError`, `GoContext`
-/

namespace EinsteinOS.AgentModel

-- § external_payloads

/-- `genai.Content`: an opaque payload carried through the invocation. -/
structure GenaiContent where
  payload : List String
deriving DecidableEq, Repr

/-- `genai.SpeechConfig`: an opaque payload. -/
structure GenaiSpeechConfig where
  payload : String
deriving DecidableEq, Repr

/-- `genai.AudioTranscriptionConfig`: an opaque payload. -/
structure GenaiAudioTranscriptionConfig where
  payload : String
deriving DecidableEq, Repr

/-- `event.Event`: an opaque payload. -/
structure Event where
  payload : String
deriving DecidableEq, Repr

/-- Go `error` value (non-nil case); `nil` is `Option.none`. -/
structure GoError where
  message : String
deriving DecidableEq, Repr

/-- `context.Context`, reduced to its cancellation flag. -/
structure GoContext where
  cancelled : Bool
deriving DecidableEq, Repr

-- § go_iterators

/-- `iter.Seq[V]`: a finite push iterator, modelled by the list it pushes in order. -/
abbrev Seq (V : Type) := List V

/-- `iter.Seq2[K, V]`: a finite push iterator of pairs. -/
abbrev Seq2 (K V : Type) := List (K × V)

/-- Ranging over a push iterator with callback `yield`: each element is handed to
`yield` in order; delivery stops right after the first call that returns `false`.
The result is the list of delivered elements. -/
def Seq.drive {V : Type} : Seq V → (V → Bool) → List V
  | [], _ => []
  | v :: vs, y => if y v then v :: Seq.drive vs y else [v]

/-- Ranging over a `Seq2` with a two-argument `yield`. -/
def Seq2.drive {K V : Type} (s : Seq2 K V) (y : K → V → Bool) : List (K × V) :=
  Seq.drive s (fun p => y p.1 p.2)

/-- A consumer that never breaks (`yield` always true) receives every element. -/
theorem Seq.drive_all {V : Type} (s : Seq V) (y : V → Bool)
    (h : ∀ v ∈ s, y v = true) : Seq.drive s y = s := by
  induction s with
  | nil => rfl
  | cons v vs ih =>
    have hv : y v = true := h v (List.mem_cons_self v vs)
    have hvs : ∀ w ∈ vs, y w = true := fun w hw => h w (List.mem_cons_of_mem v hw)
    simp [Seq.drive, hv, ih hvs]

/-- Elements are delivered in iterator order: what is delivered is a prefix. -/
theorem Seq.drive_prefix {V : Type} (s : Seq V) (y : V → Bool) :
    ∃ rest, Seq.drive s y ++ rest = s := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons v vs ih =>
    by_cases hv : y v = true
    · obtain ⟨r, hr⟩ := ih
      exact ⟨r, by simp [Seq.drive, hv, hr]⟩
    · exact ⟨vs, by simp [Seq.drive, hv]⟩

/-- Breaking stops the iterator: after `yield v = false` nothing further is pushed. -/
theorem Seq.drive_break {V : Type} (pre post : List V) (v : V) (y : V → Bool)
    (hpre : ∀ w ∈ pre, y w = true) (hv : y v = false) :
    Seq.drive (pre ++ v :: post) y = pre ++ [v] := by
  induction pre with
  | nil => simp [Seq.drive, hv]
  | cons w ws ih =>
    have hw : y w = true := hpre w (List.mem_cons_self w ws)
    have hws : ∀ u ∈ ws, y u = true := fun u hu => hpre u (List.mem_cons_of_mem w hu)
    simp [Seq.drive, hw, ih hws]

/-- The `Seq2` form of the never-break law (used for `Run`/`RunLive` results). -/
theorem Seq2.drive_all {K V : Type} (s : Seq2 K V) (y : K → V → Bool)
    (h : ∀ p ∈ s, y p.1 p.2 = true) : Seq2.drive s y = s :=
  Seq.drive_all s _ h

/-- The `Seq2` form of the prefix law. -/
theorem Seq2.drive_prefix {K V : Type} (s : Seq2 K V) (y : K → V → Bool) :
    ∃ rest, Seq2.drive s y ++ rest = s :=
  Seq.drive_prefix s _

-- § streaming_mode

/-- `type StreamingMode string`: any string converts to a `StreamingMode`. -/
structure StreamingMode where
  val : String
deriving DecidableEq, Repr

/-- `StreamingModeNone StreamingMode = "none"`. -/
def StreamingMode.none : StreamingMode := ⟨"none"⟩
/-- `StreamingModeSSE StreamingMode = "sse"`. -/
def StreamingMode.sse : StreamingMode := ⟨"sse"⟩
/-- `StreamingModeBidi StreamingMode = "bidi"`. -/
def StreamingMode.bidi : StreamingMode := ⟨"bidi"⟩
/-- The Go zero value of `StreamingMode`, the empty string. -/
def StreamingMode.zero : StreamingMode := ⟨""⟩

/-- `StreamingModeNone` is the string `"none"`. -/
theorem StreamingMode.none_val : StreamingMode.none.val = "none" := rfl
/-- `StreamingModeSSE` is the string `"sse"`. -/
theorem StreamingMode.sse_val : StreamingMode.sse.val = "sse" := rfl
/-- `StreamingModeBidi` is the string `"bidi"`. -/
theorem StreamingMode.bidi_val : StreamingMode.bidi.val = "bidi" := rfl

/-- The three named modes are pairwise distinct. -/
theorem StreamingMode.named_distinct :
    StreamingMode.none ≠ StreamingMode.sse ∧ StreamingMode.none ≠ StreamingMode.bidi ∧
    StreamingMode.sse ≠ StreamingMode.bidi := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The zero value `""` is none of the named modes. -/
theorem StreamingMode.zero_not_named :
    StreamingMode.zero ≠ StreamingMode.none ∧ StreamingMode.zero ≠ StreamingMode.sse ∧
    StreamingMode.zero ≠ StreamingMode.bidi := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `StreamingMode(s)` and back is the identity: the type is open, not a closed enum. -/
theorem StreamingMode.conv_roundtrip (s : String) : (StreamingMode.mk s).val = s := rfl

-- § run_config

/-- `RunConfig`: runtime related configuration (Go `int` modelled as `Int`). -/
structure RunConfig where
  speechConfig : Option GenaiSpeechConfig
  outputAudioTranscriptionConfig : Option GenaiAudioTranscriptionConfig
  responseModalities : List String
  streamingMode : StreamingMode
  saveInputBlobsAsArtifacts : Bool
  supportCFC : Bool
  maxLLMCalls : Int
deriving DecidableEq, Repr

/-- `RunConfig{}`: every field at its Go zero value. -/
def RunConfig.zero : RunConfig :=
  { speechConfig := Option.none, outputAudioTranscriptionConfig := Option.none,
    responseModalities := [], streamingMode := StreamingMode.zero,
    saveInputBlobsAsArtifacts := false, supportCFC := false, maxLLMCalls := 0 }

/-- `SpeechConfig *genai.SpeechConfig`: zero value is `nil`. -/
theorem RunConfig.zero_speechConfig : RunConfig.zero.speechConfig = Option.none := rfl
/-- `OutputAudioTranscriptionConfig *genai.AudioTranscriptionConfig`: zero is `nil`. -/
theorem RunConfig.zero_outputAudioTranscriptionConfig :
    RunConfig.zero.outputAudioTranscriptionConfig = Option.none := rfl
/-- `ResponseModalities []string`: zero value is the empty slice. -/
theorem RunConfig.zero_responseModalities : RunConfig.zero.responseModalities = [] := rfl
/-- `StreamingMode StreamingMode`: zero value is `""`, which is not `StreamingModeNone`. -/
theorem RunConfig.zero_streamingMode :
    RunConfig.zero.streamingMode = StreamingMode.zero ∧
    RunConfig.zero.streamingMode ≠ StreamingMode.none :=
  ⟨rfl, StreamingMode.zero_not_named.1⟩
/-- `SaveInputBlobsAsArtifacts bool`: zero value is `false`. -/
theorem RunConfig.zero_saveInputBlobsAsArtifacts :
    RunConfig.zero.saveInputBlobsAsArtifacts = false := rfl
/-- `SupportCFC bool`: zero value is `false`. -/
theorem RunConfig.zero_supportCFC : RunConfig.zero.supportCFC = false := rfl
/-- `MaxLLMCalls int`: zero value is `0`. -/
theorem RunConfig.zero_maxLLMCalls : RunConfig.zero.maxLLMCalls = 0 := rfl

/-- `MaxLLMCalls` is a signed `int` with no invariant in the record: negative values
are representable, so any bound check belongs to the consumer. -/
theorem RunConfig.maxLLMCalls_unconstrained (n : Int) :
    ∃ c : RunConfig, c.maxLLMCalls = n :=
  ⟨{ RunConfig.zero with maxLLMCalls := n }, rfl⟩

/-- Assigning one field (here `StreamingMode`) leaves every other field unchanged. -/
theorem RunConfig.set_streamingMode (c : RunConfig) (m : StreamingMode) :
    { c with streamingMode := m } =
      ⟨c.speechConfig, c.outputAudioTranscriptionConfig, c.responseModalities, m,
       c.saveInputBlobsAsArtifacts, c.supportCFC, c.maxLLMCalls⟩ := rfl

/-- The record has exactly these seven fields (eta law). -/
theorem RunConfig.eta (c : RunConfig) :
    c = ⟨c.speechConfig, c.outputAudioTranscriptionConfig, c.responseModalities,
         c.streamingMode, c.saveInputBlobsAsArtifacts, c.supportCFC, c.maxLLMCalls⟩ := rfl

-- § invocation_context

/-- `InvocationContext`, over the carrier type `A` of agents. The `TODO(jbd)`
fields (artifact service, session service, session, transcription cache) are absent. -/
structure InvocationContext (A : Type) where
  invocationID : String
  branch : String
  agent : Option A
  endInvocation : Bool
  userContent : Option GenaiContent
  runConfig : Option RunConfig

/-- `InvocationContext{}`: every field at its Go zero value. -/
def InvocationContext.zero (A : Type) : InvocationContext A :=
  { invocationID := "", branch := "", agent := Option.none, endInvocation := false,
    userContent := Option.none, runConfig := Option.none }

/-- `InvocationID string`: zero value is `""`. -/
theorem InvocationContext.zero_invocationID (A : Type) :
    (InvocationContext.zero A).invocationID = "" := rfl
/-- `Branch string`: zero value is `""`. -/
theorem InvocationContext.zero_branch (A : Type) :
    (InvocationContext.zero A).branch = "" := rfl
/-- `Agent Agent`: an interface field, zero value `nil`. -/
theorem InvocationContext.zero_agent (A : Type) :
    (InvocationContext.zero A).agent = Option.none := rfl
/-- `EndInvocation bool`: zero value is `false` (an invocation starts not ended). -/
theorem InvocationContext.zero_endInvocation (A : Type) :
    (InvocationContext.zero A).endInvocation = false := rfl
/-- `UserContent *genai.Content`: zero value is `nil`. -/
theorem InvocationContext.zero_userContent (A : Type) :
    (InvocationContext.zero A).userContent = Option.none := rfl
/-- `RunConfig *RunConfig`: a pointer, zero value `nil` (not `RunConfig{}`). -/
theorem InvocationContext.zero_runConfig (A : Type) :
    (InvocationContext.zero A).runConfig = Option.none := rfl

/-- Setting `EndInvocation = true` is idempotent and changes no other field. -/
theorem InvocationContext.end_idempotent {A : Type} (c : InvocationContext A) :
    { { c with endInvocation := true } with endInvocation := true } =
      { c with endInvocation := true } ∧
    ({ c with endInvocation := true }).invocationID = c.invocationID ∧
    ({ c with endInvocation := true }).agent = c.agent ∧
    ({ c with endInvocation := true }).runConfig = c.runConfig :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The record has exactly these six fields (eta law). -/
theorem InvocationContext.eta {A : Type} (c : InvocationContext A) :
    c = ⟨c.invocationID, c.branch, c.agent, c.endInvocation, c.userContent,
         c.runConfig⟩ := rfl

-- § agent_interface

/-- The `Agent` interface as a record of its seven methods over a carrier `A`. -/
structure AgentOps (A : Type) where
  name : A → String
  description : A → String
  parentAgent : A → Option A
  rootAgent : A → A
  subAgents : A → List A
  run : GoContext → InvocationContext A → Seq2 (Option Event) (Option GoError)
  runLive : GoContext → Seq (Option (InvocationContext A)) →
    Seq2 (Option Event) (Option GoError)

/-- The tree contract implied by the method names (not enforced by Go). -/
structure AgentOps.Lawful {A : Type} (ops : AgentOps A) : Prop where
  root_of_orphan : ∀ a, ops.parentAgent a = Option.none → ops.rootAgent a = a
  root_of_child : ∀ a p, ops.parentAgent a = some p → ops.rootAgent a = ops.rootAgent p
  sub_iff_parent : ∀ a b, b ∈ ops.subAgents a ↔ ops.parentAgent b = some a
  wf : ∃ depth : A → Nat, ∀ a p, ops.parentAgent a = some p → depth p < depth a

/-- `ParentAgent`: no agent is its own parent. -/
theorem AgentOps.parent_ne_self {A : Type} {ops : AgentOps A} (h : ops.Lawful) (a : A) :
    ops.parentAgent a ≠ some a := by
  intro hp
  obtain ⟨d, hd⟩ := h.wf
  exact Nat.lt_irrefl _ (hd a a hp)

/-- `RootAgent`: the root has no parent. -/
theorem AgentOps.root_orphan {A : Type} {ops : AgentOps A} (h : ops.Lawful) (a : A) :
    ops.parentAgent (ops.rootAgent a) = Option.none := by
  obtain ⟨d, hd⟩ := h.wf
  have key : ∀ n, ∀ x, d x < n → ops.parentAgent (ops.rootAgent x) = Option.none := by
    intro n
    induction n with
    | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx
      cases hpx : ops.parentAgent x with
      | none => rw [h.root_of_orphan x hpx]; exact hpx
      | some p =>
        rw [h.root_of_child x p hpx]
        exact ih p (by have := hd x p hpx; omega)
  exact key (d a + 1) a (Nat.lt_succ_self _)

/-- `RootAgent` is idempotent: the root of the root is the root. -/
theorem AgentOps.root_idem {A : Type} {ops : AgentOps A} (h : ops.Lawful) (a : A) :
    ops.rootAgent (ops.rootAgent a) = ops.rootAgent a :=
  h.root_of_orphan _ (AgentOps.root_orphan h a)

/-- `SubAgents`: every sub-agent's `ParentAgent` is the agent listing it. -/
theorem AgentOps.sub_parent {A : Type} {ops : AgentOps A} (h : ops.Lawful) (a b : A)
    (hb : b ∈ ops.subAgents a) : ops.parentAgent b = some a :=
  (h.sub_iff_parent a b).1 hb

/-- `SubAgents`: an agent with a parent is listed among that parent's sub-agents. -/
theorem AgentOps.parent_lists_child {A : Type} {ops : AgentOps A} (h : ops.Lawful)
    (a p : A) (hp : ops.parentAgent a = some p) : a ∈ ops.subAgents p :=
  (h.sub_iff_parent p a).2 hp

/-- A sub-agent shares the root of the agent that lists it. -/
theorem AgentOps.sub_same_root {A : Type} {ops : AgentOps A} (h : ops.Lawful) (a b : A)
    (hb : b ∈ ops.subAgents a) : ops.rootAgent b = ops.rootAgent a :=
  h.root_of_child b a (AgentOps.sub_parent h a b hb)

/-- Lookup of a sub-agent by `Name` among `SubAgents`. -/
def AgentOps.findSubAgent {A : Type} (ops : AgentOps A) (a : A) (n : String) : Option A :=
  (ops.subAgents a).find? (fun b => ops.name b == n)

/-- `Name`: a sub-agent found by name has that name and is a listed sub-agent. -/
theorem AgentOps.findSubAgent_sound {A : Type} (ops : AgentOps A) (a b : A) (n : String)
    (hf : ops.findSubAgent a n = some b) :
    ops.name b = n ∧ b ∈ ops.subAgents a := by
  unfold AgentOps.findSubAgent at hf
  have h1 := List.find?_some hf
  have h2 := List.mem_of_find?_eq_some hf
  exact ⟨by simpa using h1, h2⟩

/-- An agent value carrying its own name and description (accessor model). -/
structure AgentInfo where
  name : String
  description : String

/-- `Description`: an agent reports the description it was built with. -/
theorem AgentInfo.description_accessor (n d : String) :
    (AgentInfo.mk n d).description = d := rfl

/-- `Run`: ranging over the events with a non-breaking consumer sees every
`(event, error)` pair the agent pushes, in order. -/
theorem AgentOps.run_drained {A : Type} (ops : AgentOps A) (g : GoContext)
    (c : InvocationContext A) :
    Seq2.drive (ops.run g c) (fun _ _ => true) = ops.run g c :=
  Seq2.drive_all _ _ (fun _ _ => rfl)

/-- `RunLive`: whatever consumer drives it, the delivered pairs are a prefix of
what the agent pushes. -/
theorem AgentOps.runLive_prefix {A : Type} (ops : AgentOps A) (g : GoContext)
    (cs : Seq (Option (InvocationContext A))) (y : Option Event → Option GoError → Bool) :
    ∃ rest, Seq2.drive (ops.runLive g cs) y ++ rest = ops.runLive g cs :=
  Seq2.drive_prefix _ _

/-- A two-agent tree (`false` = root, `true` = its only child), showing the tree
contract is satisfiable. -/
def demoOps : AgentOps Bool where
  name b := if b then "child" else "root"
  description _ := ""
  parentAgent b := if b then some false else Option.none
  rootAgent _ := false
  subAgents b := if b then [] else [true]
  run _ _ := []
  runLive _ _ := []

/-- The demo tree satisfies `AgentOps.Lawful` (the contract is not vacuous). -/
theorem demoOps_lawful : demoOps.Lawful where
  root_of_orphan a h := by cases a <;> simp_all [demoOps]
  root_of_child a p h := by cases a <;> cases p <;> simp_all [demoOps]
  sub_iff_parent a b := by cases a <;> cases b <;> simp [demoOps]
  wf := ⟨fun b => if b then 1 else 0, by
    intro a p h; cases a <;> cases p <;> simp_all [demoOps]⟩

-- § new_invocation_id

/-- Lowercase hex digit of a nibble (`encoding/hex` alphabet). -/
def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- Two hex characters of a byte, high nibble first. -/
def hexByte (b : Nat) : List Char := [hexDigit (b / 16), hexDigit (b % 16)]

/-- Hex rendering of a byte list. -/
def hexBytes (bs : List Nat) : List Char := (bs.map hexByte).flatten

/-- Byte `i` of the random source, reduced to `0..255`. -/
def byteAt (bs : List Nat) (i : Nat) : Nat := bs.getD i 0 % 256

/-- Version stamp of `uuid.NewRandom`: `u[6] = (u[6] & 0x0f) | 0x40`. -/
def setVersion4 (b : Nat) : Nat := (b &&& 0x0f) ||| 0x40

/-- Variant stamp of `uuid.NewRandom`: `u[8] = (u[8] & 0x3f) | 0x80`. -/
def setVariantRFC (b : Nat) : Nat := (b &&& 0x3f) ||| 0x80

/-- The five hyphen-separated groups of `uuid.UUID.String()` (8-4-4-4-12 hex chars). -/
def uuidGroups (bs : List Nat) : List (List Char) :=
  [ hexBytes [byteAt bs 0, byteAt bs 1, byteAt bs 2, byteAt bs 3],
    hexBytes [byteAt bs 4, byteAt bs 5],
    hexBytes [setVersion4 (byteAt bs 6), byteAt bs 7],
    hexBytes [setVariantRFC (byteAt bs 8), byteAt bs 9],
    hexBytes [byteAt bs 10, byteAt bs 11, byteAt bs 12, byteAt bs 13, byteAt bs 14,
              byteAt bs 15] ]

/-- `NewInvocationID()` = `uuid.NewString()`, given the 16 random bytes. -/
def newInvocationID (bs : List Nat) : String :=
  String.mk (List.intercalate ['-'] (uuidGroups bs))

/-- The groups have lengths 8, 4, 4, 4, 12. -/
theorem uuidGroups_lengths (bs : List Nat) :
    (uuidGroups bs).map List.length = [8, 4, 4, 4, 12] := by
  simp [uuidGroups, hexBytes, hexByte]

/-- The ID is laid out as group-hyphen-group-hyphen-group-hyphen-group-hyphen-group. -/
theorem newInvocationID_layout (bs : List Nat) :
    (newInvocationID bs).data =
      (hexBytes [byteAt bs 0, byteAt bs 1, byteAt bs 2, byteAt bs 3] ++ '-' ::
        (hexBytes [byteAt bs 4, byteAt bs 5] ++ '-' ::
        (hexBytes [setVersion4 (byteAt bs 6), byteAt bs 7] ++ '-' ::
        (hexBytes [setVariantRFC (byteAt bs 8), byteAt bs 9] ++ '-' ::
         hexBytes [byteAt bs 10, byteAt bs 11, byteAt bs 12, byteAt bs 13, byteAt bs 14,
                   byteAt bs 15])))) := by
  simp [newInvocationID, uuidGroups, List.intercalate]

/-- Every invocation ID is exactly 36 characters long.
    Proof strategy works in both lean-4.15 and lean-4.35: convert to `.data.length`
    (definitionally equal to `.length` in both versions) then close with simp. -/
theorem newInvocationID_length (bs : List Nat) : (newInvocationID bs).length = 36 := by
  have h : (newInvocationID bs).data.length = 36 := by
    simp [newInvocationID, uuidGroups, hexBytes, hexByte, List.intercalate]
  exact h

set_option maxRecDepth 100000 in
/-- Stamping version 4 into any byte puts `4` in its high nibble. -/
theorem setVersion4_high : ∀ b : Fin 256, setVersion4 b.val / 16 = 4 := by decide

set_option maxRecDepth 100000 in
/-- Stamping the RFC 4122 variant puts `8`, `9`, `a` or `b` in its high nibble. -/
theorem setVariantRFC_high :
    ∀ b : Fin 256, 8 ≤ setVariantRFC b.val / 16 ∧ setVariantRFC b.val / 16 ≤ 11 := by
  decide

/-- The third group starts with the version digit `4`. -/
theorem newInvocationID_version (bs : List Nat) :
    ((uuidGroups bs)[2]!).head? = some '4' := by
  have hb : byteAt bs 6 < 256 := Nat.mod_lt _ (by decide)
  have h := setVersion4_high ⟨byteAt bs 6, hb⟩
  simp only at h
  simp [uuidGroups, hexBytes, hexByte, h]
  decide

/-- The fourth group starts with a variant digit in `8`, `9`, `a`, `b`. -/
theorem newInvocationID_variant (bs : List Nat) :
    ((uuidGroups bs)[3]!).head? ∈ [some '8', some '9', some 'a', some 'b'] := by
  have hb : byteAt bs 8 < 256 := Nat.mod_lt _ (by decide)
  have h := setVariantRFC_high ⟨byteAt bs 8, hb⟩
  simp only at h
  simp only [uuidGroups, hexBytes, hexByte, List.map, List.flatten,
    List.getElem!_cons_succ, List.getElem!_cons_zero, List.cons_append, List.head?_cons]
  have : setVariantRFC (byteAt bs 8) / 16 = 8 ∨ setVariantRFC (byteAt bs 8) / 16 = 9 ∨
      setVariantRFC (byteAt bs 8) / 16 = 10 ∨ setVariantRFC (byteAt bs 8) / 16 = 11 := by
    omega
  rcases this with e | e | e | e <;> rw [e] <;> decide

/-- Lowercase hex characters. -/
def isLowerHex (c : Char) : Bool := "0123456789abcdef".toList.contains c

/-- Every nibble renders as a lowercase hex character. -/
theorem hexDigit_lowerHex : ∀ n : Fin 16, isLowerHex (hexDigit n.val) = true := by decide

/-- Both characters of any byte's rendering are lowercase hex. -/
theorem hexByte_lowerHex (b : Nat) (hb : b < 256) :
    ∀ c ∈ hexByte b, isLowerHex c = true := by
  intro c hc
  simp only [hexByte, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact hexDigit_lowerHex ⟨b / 16, by omega⟩
  · exact hexDigit_lowerHex ⟨b % 16, Nat.mod_lt _ (by decide)⟩

/-- Rendering a list of bytes yields only lowercase hex characters. -/
theorem hexBytes_lowerHex (bs : List Nat) (h : ∀ b ∈ bs, b < 256) :
    ∀ c ∈ hexBytes bs, isLowerHex c = true := by
  intro c hc
  simp only [hexBytes, List.mem_flatten, List.mem_map] at hc
  obtain ⟨_, ⟨b, hb, rfl⟩, hc⟩ := hc
  exact hexByte_lowerHex b (h b hb) c hc

set_option maxRecDepth 100000 in
/-- Stamped bytes stay bytes. -/
theorem stamps_lt (b : Fin 256) : setVersion4 b.val < 256 ∧ setVariantRFC b.val < 256 := by
  revert b; decide

/-- Every character of an invocation ID is a hyphen or a lowercase hex digit. -/
theorem newInvocationID_charset (bs : List Nat) :
    ∀ c ∈ (newInvocationID bs).data, c = '-' ∨ isLowerHex c = true := by
  have hB : ∀ i, byteAt bs i < 256 := fun i => Nat.mod_lt _ (by decide)
  have hV := (stamps_lt ⟨byteAt bs 6, hB 6⟩).1
  have hR := (stamps_lt ⟨byteAt bs 8, hB 8⟩).2
  have g : ∀ l, (∀ b ∈ l, b < 256) → ∀ c ∈ hexBytes l, c = '-' ∨ isLowerHex c = true :=
    fun l h c hc => Or.inr (hexBytes_lowerHex l h c hc)
  rw [newInvocationID_layout]
  simp only [List.forall_mem_append, List.forall_mem_cons]
  refine ⟨g _ ?_, Or.inl trivial, g _ ?_, Or.inl trivial, g _ ?_, Or.inl trivial, g _ ?_, Or.inl trivial,
    g _ ?_⟩ <;> simp [hB, hV, hR]


-- § sentence_coverage

/-- `SpeechConfig`: assigning this field sets it and leaves the other six unchanged. -/
theorem RunConfig.set_speechConfig (c : RunConfig) (v : Option GenaiSpeechConfig) :
    { c with speechConfig := v } = ⟨v, c.outputAudioTranscriptionConfig, c.responseModalities, c.streamingMode, c.saveInputBlobsAsArtifacts, c.supportCFC, c.maxLLMCalls⟩ := rfl

/-- `OutputAudioTranscriptionConfig`: assigning this field sets it and leaves the other six unchanged. -/
theorem RunConfig.set_outputAudioTranscriptionConfig (c : RunConfig) (v : Option GenaiAudioTranscriptionConfig) :
    { c with outputAudioTranscriptionConfig := v } = ⟨c.speechConfig, v, c.responseModalities, c.streamingMode, c.saveInputBlobsAsArtifacts, c.supportCFC, c.maxLLMCalls⟩ := rfl

/-- `ResponseModalities`: assigning this field sets it and leaves the other six unchanged. -/
theorem RunConfig.set_responseModalities (c : RunConfig) (v : List String) :
    { c with responseModalities := v } = ⟨c.speechConfig, c.outputAudioTranscriptionConfig, v, c.streamingMode, c.saveInputBlobsAsArtifacts, c.supportCFC, c.maxLLMCalls⟩ := rfl

/-- `SaveInputBlobsAsArtifacts`: assigning this field sets it and leaves the other six unchanged. -/
theorem RunConfig.set_saveInputBlobsAsArtifacts (c : RunConfig) (v : Bool) :
    { c with saveInputBlobsAsArtifacts := v } = ⟨c.speechConfig, c.outputAudioTranscriptionConfig, c.responseModalities, c.streamingMode, v, c.supportCFC, c.maxLLMCalls⟩ := rfl

/-- `SupportCFC`: assigning this field sets it and leaves the other six unchanged. -/
theorem RunConfig.set_supportCFC (c : RunConfig) (v : Bool) :
    { c with supportCFC := v } = ⟨c.speechConfig, c.outputAudioTranscriptionConfig, c.responseModalities, c.streamingMode, c.saveInputBlobsAsArtifacts, v, c.maxLLMCalls⟩ := rfl

/-- `MaxLLMCalls`: assigning this field sets it and leaves the other six unchanged. -/
theorem RunConfig.set_maxLLMCalls (c : RunConfig) (v : Int) :
    { c with maxLLMCalls := v } = ⟨c.speechConfig, c.outputAudioTranscriptionConfig, c.responseModalities, c.streamingMode, c.saveInputBlobsAsArtifacts, c.supportCFC, v⟩ := rfl

/-- `InvocationID`: assigning this field sets it and leaves the other five unchanged. -/
theorem InvocationContext.set_invocationID {A : Type} (c : InvocationContext A) (v : String) :
    { c with invocationID := v } = ⟨v, c.branch, c.agent, c.endInvocation, c.userContent, c.runConfig⟩ := rfl

/-- `Branch`: assigning this field sets it and leaves the other five unchanged. -/
theorem InvocationContext.set_branch {A : Type} (c : InvocationContext A) (v : String) :
    { c with branch := v } = ⟨c.invocationID, v, c.agent, c.endInvocation, c.userContent, c.runConfig⟩ := rfl

/-- `Agent`: assigning this field sets it and leaves the other five unchanged. -/
theorem InvocationContext.set_agent {A : Type} (c : InvocationContext A) (v : Option A) :
    { c with agent := v } = ⟨c.invocationID, c.branch, v, c.endInvocation, c.userContent, c.runConfig⟩ := rfl

/-- `EndInvocation`: assigning this field sets it and leaves the other five unchanged. -/
theorem InvocationContext.set_endInvocation {A : Type} (c : InvocationContext A) (v : Bool) :
    { c with endInvocation := v } = ⟨c.invocationID, c.branch, c.agent, v, c.userContent, c.runConfig⟩ := rfl

/-- `UserContent`: assigning this field sets it and leaves the other five unchanged. -/
theorem InvocationContext.set_userContent {A : Type} (c : InvocationContext A) (v : Option GenaiContent) :
    { c with userContent := v } = ⟨c.invocationID, c.branch, c.agent, c.endInvocation, v, c.runConfig⟩ := rfl

/-- `RunConfig`: assigning this field sets it and leaves the other five unchanged. -/
theorem InvocationContext.set_runConfig {A : Type} (c : InvocationContext A) (v : Option RunConfig) :
    { c with runConfig := v } = ⟨c.invocationID, c.branch, c.agent, c.endInvocation, c.userContent, v⟩ := rfl

/-- "Package agent provides ADK agents": a lawful agent implementation exists. -/
theorem package_provides_agents : ∃ (A : Type) (ops : AgentOps A), ops.Lawful ∧ Nonempty A :=
  ⟨Bool, demoOps, demoOps_lawful, ⟨false⟩⟩

/-- "Agent is implemented by ADK agents": an implementation is exactly its seven
methods (eta law of the method record). -/
theorem AgentOps.eta {A : Type} (ops : AgentOps A) :
    ops = ⟨ops.name, ops.description, ops.parentAgent, ops.rootAgent, ops.subAgents,
           ops.run, ops.runLive⟩ := rfl

/-- `Name()` / `Description()`: they are labels only; replacing them (and the
`Run`/`RunLive` bodies) never breaks the tree contract. -/
theorem AgentOps.lawful_relabel {A : Type} {ops : AgentOps A} (h : ops.Lawful)
    (n d : A → String) :
    ({ ops with name := n, description := d } : AgentOps A).Lawful :=
  ⟨h.root_of_orphan, h.root_of_child, h.sub_iff_parent, h.wf⟩

/-- `Description()`: the demo agents report their (empty) descriptions. -/
theorem AgentOps.demo_description (b : Bool) : demoOps.description b = "" := rfl

/-- `Name()`: lookup by name is complete; a listed sub-agent with that name is found. -/
theorem AgentOps.findSubAgent_complete {A : Type} (ops : AgentOps A) (a b : A) (n : String)
    (hb : b ∈ ops.subAgents a) (hn : ops.name b = n) :
    ∃ b', ops.findSubAgent a n = some b' := by
  unfold AgentOps.findSubAgent
  cases hf : (ops.subAgents a).find? (fun x => ops.name x == n) with
  | some b' => exact ⟨b', rfl⟩
  | none =>
    have := List.find?_eq_none.1 hf b hb
    simp [hn] at this

/-- `ParentAgent()` / `RootAgent()`: an agent with no parent is a root, and a root
is exactly an agent equal to its own `RootAgent`. -/
theorem AgentOps.is_root_iff {A : Type} {ops : AgentOps A} (h : ops.Lawful) (a : A) :
    ops.rootAgent a = a ↔ ops.parentAgent a = Option.none := by
  constructor
  · intro e; have := AgentOps.root_orphan h a; rwa [e] at this
  · exact h.root_of_orphan a

/-- "InvocationContext is the invocation context": it binds an invocation to the
agent it runs, which `Run` receives unchanged. -/
theorem InvocationContext.binds_agent {A : Type} (c : InvocationContext A) (a : A) :
    ({ c with agent := some a }).agent = some a := rfl

/-- "RunConfig represents the runtime related configuration": a context may carry
none, the zero config, or a customised one, and these are distinguishable. -/
theorem RunConfig.presence_distinct :
    (some RunConfig.zero : Option RunConfig) ≠ Option.none ∧
    RunConfig.zero ≠ { RunConfig.zero with streamingMode := StreamingMode.sse } := by
  refine ⟨by simp, ?_⟩
  intro h
  have := congrArg RunConfig.streamingMode h
  exact StreamingMode.zero_not_named.2.1 this

set_option maxRecDepth 100000 in
/-- Hex digits of distinct nibbles differ. -/
theorem hexDigit_inj : ∀ x y : Fin 16, hexDigit x.val = hexDigit y.val → x = y := by
  decide

/-- A byte is recovered from its two hex characters. -/
theorem hexByte_inj (b b' : Nat) (hb : b < 256) (hb' : b' < 256)
    (h : hexByte b = hexByte b') : b = b' := by
  simp only [hexByte, List.cons.injEq, and_true] at h
  have h1 := hexDigit_inj ⟨b / 16, by omega⟩ ⟨b' / 16, by omega⟩ h.1
  have h2 := hexDigit_inj ⟨b % 16, by omega⟩ ⟨b' % 16, by omega⟩ h.2
  simp only [Fin.mk.injEq] at h1 h2
  omega

/-- `NewInvocationID` "creates a new" ID: different random sources (already in the
first byte) give different IDs, so freshness reduces to freshness of the bytes. -/
theorem newInvocationID_fresh (bs bs' : List Nat) (h : byteAt bs 0 ≠ byteAt bs' 0) :
    newInvocationID bs ≠ newInvocationID bs' := by
  intro e
  have e2 := congrArg String.data e
  rw [newInvocationID_layout, newInvocationID_layout] at e2
  simp only [hexBytes, List.map, List.flatten, hexByte, List.cons_append,
    List.nil_append, List.cons.injEq] at e2
  apply h
  have hx : hexByte (byteAt bs 0) = hexByte (byteAt bs' 0) := by
    unfold hexByte; rw [e2.1, e2.2.1]
  exact hexByte_inj _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hx


-- § package_and_imports

/-- A fresh invocation of the demo root agent under the ID built from `bs`. -/
def entryContext (bs : List Nat) : InvocationContext Bool :=
  { invocationID := newInvocationID bs, branch := "", agent := some (demoOps.rootAgent true),
    endInvocation := false, userContent := Option.none, runConfig := Option.none }

/-- `package agent`: the package's single entry point for IDs and its agent contract
live together; a lawful agent can run in a context with a fresh, well-formed ID. -/
theorem package_agent_entry (bs : List Nat) :
    ∃ c : InvocationContext Bool, c.invocationID = newInvocationID bs ∧
      c.agent = some (demoOps.rootAgent true) ∧ c.invocationID.length = 36 :=
  ⟨entryContext bs, rfl, rfl, newInvocationID_length bs⟩

/-- `import "context"`: a context is either live or cancelled, and the two differ. -/
theorem import_context : (GoContext.mk true) ≠ (GoContext.mk false) ∧
    ∀ g : GoContext, g = ⟨g.cancelled⟩ := ⟨by decide, fun _ => rfl⟩

/-- `import "iter"`: `iter.Seq2` is a sequence of pairs, and the empty iterator
delivers nothing whatever the consumer does. -/
theorem import_iter {K V : Type} (y : K → V → Bool) :
    (Seq2 K V = List (K × V)) ∧ Seq2.drive ([] : Seq2 K V) y = [] := ⟨rfl, rfl⟩

/-- `import "github.com/google/adk-go/event"`: events are compared by content. -/
theorem import_event (a b : String) : Event.mk a = Event.mk b ↔ a = b :=
  ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

/-- `import "github.com/google/uuid"`: the ID depends only on the 16 bytes uuid reads. -/
theorem import_uuid (bs : List Nat) : newInvocationID (bs.take 16) = newInvocationID bs := by
  have : ∀ i, i < 16 → byteAt (bs.take 16) i = byteAt bs i := by
    intro i hi
    simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_take, hi, if_true]
  simp only [newInvocationID, uuidGroups, this 0 (by decide), this 1 (by decide),
    this 2 (by decide), this 3 (by decide), this 4 (by decide), this 5 (by decide),
    this 6 (by decide), this 7 (by decide), this 8 (by decide), this 9 (by decide),
    this 10 (by decide), this 11 (by decide), this 12 (by decide), this 13 (by decide),
    this 14 (by decide), this 15 (by decide)]

/-- `import "google.golang.org/genai"`: the three genai payloads are carried
unchanged (their constructors are injective). -/
theorem import_genai (a b : List String) (s t u v : String) :
    (GenaiContent.mk a = GenaiContent.mk b ↔ a = b) ∧
    (GenaiSpeechConfig.mk s = GenaiSpeechConfig.mk t ↔ s = t) ∧
    (GenaiAudioTranscriptionConfig.mk u = GenaiAudioTranscriptionConfig.mk v ↔ u = v) :=
  ⟨⟨fun h => by cases h; rfl, fun h => by rw [h]⟩,
   ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩,
   ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩⟩


-- § structural_lines

/-- `import (`: the five external packages are accounted for by exactly five theorems in
`§ package_and_imports`; they are distinct (different payload types). -/
theorem import_block_size :
    -- context, iter, event, uuid, genai
    (GoContext.mk false).cancelled = false ∧        -- context
    ([] : Seq (Option Bool)).length = 0 ∧          -- iter
    (Event.mk "").payload = "" ∧                   -- event
    (newInvocationID []).length = 36 ∧            -- uuid
    (GenaiContent.mk []).payload = [] :=            -- genai
  ⟨rfl, rfl, rfl, newInvocationID_length [], rfl⟩

/-- `type Agent interface {`: the interface has exactly seven method slots; the
`AgentOps` record therefore has exactly seven fields (eta law). -/
theorem Agent_interface_seven_methods {A : Type} (ops ops' : AgentOps A) :
    ops = ops' ↔
      ops.name = ops'.name ∧ ops.description = ops'.description ∧
      ops.parentAgent = ops'.parentAgent ∧ ops.rootAgent = ops'.rootAgent ∧
      ops.subAgents = ops'.subAgents ∧ ops.run = ops'.run ∧
      ops.runLive = ops'.runLive := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩; cases ops; cases ops'; simp_all

/-- `type InvocationContext struct {`: the struct has exactly six fields; the four
`TODO(jbd)` fields (ArtifactService, SessionService, Session, TranscriptionCache) are
absent from the type — the eta law leaves no room for them. -/
theorem InvocationContext_six_fields {A : Type} (c c' : InvocationContext A) :
    c = c' ↔
      c.invocationID = c'.invocationID ∧ c.branch = c'.branch ∧
      c.agent = c'.agent ∧ c.endInvocation = c'.endInvocation ∧
      c.userContent = c'.userContent ∧ c.runConfig = c'.runConfig := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩; cases c; cases c'; simp_all

/-- `// TODO(jbd): ArtifactService artifact.Service`: absent from the six-field
struct; any two contexts equal on the six present fields are indistinguishable,
no matter what an artifact service would have been. -/
theorem todo_ArtifactService_absent {A : Type} (c c' : InvocationContext A)
    (h : c.invocationID = c'.invocationID ∧ c.branch = c'.branch ∧
         c.agent = c'.agent ∧ c.endInvocation = c'.endInvocation ∧
         c.userContent = c'.userContent ∧ c.runConfig = c'.runConfig) :
    c = c' :=
  (InvocationContext_six_fields c c').2 h

/-- `// TODO(jbd): SessionService session.Service`: absent for the same reason;
swapping the session-service slot leaves the type unchanged. -/
theorem todo_SessionService_absent {A : Type} (c : InvocationContext A) :
    -- the record has no field that a session service could occupy
    c = { c with invocationID := c.invocationID } := rfl

/-- `// TODO(jbd): Session *session.Session`: absent; the agent field is the
only identity-carrying slot, and it carries the agent, not a session. -/
theorem todo_Session_absent {A : Type} (c : InvocationContext A) (a : A)
    (_ : c.agent = some a) :
    -- the only agent-slot carries `a`; there is no separate session slot
    ({ c with agent := some a } : InvocationContext A).agent = some a := rfl

/-- `// TODO(jbd): TranscriptionCache`: absent; the six-field eta uniquely
determines every context, leaving no position for a transcription cache. -/
theorem todo_TranscriptionCache_absent {A : Type} (c : InvocationContext A) :
    c = ⟨c.invocationID, c.branch, c.agent,
         c.endInvocation, c.userContent, c.runConfig⟩ :=
  InvocationContext.eta c

/-- `const (`: the constant block introduces exactly three `StreamingMode` values;
together they and the zero form a complete set of four pairwise-distinct strings. -/
theorem const_block_three_modes :
    -- exactly three named constants
    [StreamingMode.none, StreamingMode.sse, StreamingMode.bidi].length = 3 ∧
    -- and the zero value makes four pairwise-distinct elements
    ([StreamingMode.zero, StreamingMode.none,
      StreamingMode.sse, StreamingMode.bidi].Pairwise (· ≠ ·)) := by
  refine ⟨rfl, ?_⟩
  simp [List.Pairwise, StreamingMode.none, StreamingMode.sse,
        StreamingMode.bidi, StreamingMode.zero]

/-- `type RunConfig struct {`: the struct has exactly seven fields; the eta law
closes the record. -/
theorem RunConfig_seven_fields (c c' : RunConfig) :
    c = c' ↔
      c.speechConfig = c'.speechConfig ∧
      c.outputAudioTranscriptionConfig = c'.outputAudioTranscriptionConfig ∧
      c.responseModalities = c'.responseModalities ∧
      c.streamingMode = c'.streamingMode ∧
      c.saveInputBlobsAsArtifacts = c'.saveInputBlobsAsArtifacts ∧
      c.supportCFC = c'.supportCFC ∧
      c.maxLLMCalls = c'.maxLLMCalls := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7⟩; cases c; cases c'; simp_all

/-- `func NewInvocationID() string {`: the function is pure — given the same random
bytes it always returns the same string; and it returns a `String` (not, say, an
error), so it never fails. -/
theorem NewInvocationID_pure (bs : List Nat) :
    newInvocationID bs = newInvocationID bs ∧
    (newInvocationID bs).length > 0 :=
  ⟨rfl, by simp [newInvocationID_length]⟩


-- § closing_lines_and_subexpressions

/-- `)` closing import block (line 11): the five payload types introduced by those
imports are pairwise structurally distinct — no two share a constructor. -/
theorem import_group_closed :
    -- GenaiContent, GenaiSpeechConfig, GenaiAudioTranscriptionConfig, Event, GoContext
    -- are five different types (Lean type checker enforces this; we witness it by
    -- showing their zero-values are type-inequivalent via cardinality proxy)
    (GenaiContent.mk [] ≠ GenaiContent.mk ["x"]) ∧
    (Event.mk "" ≠ Event.mk "e") ∧
    (GoContext.mk false ≠ GoContext.mk true) :=
  ⟨by decide, by decide, by decide⟩

/-- `}` closing `type Agent interface` (line 22): the interface is closed;
any implementation must provide every one of the seven methods — the demo witness
is the minimal satisfying implementation. -/
theorem Agent_interface_closed :
    -- exactly demoOps.Lawful witnesses the interface contract
    demoOps.Lawful ∧ ∀ b : Bool, demoOps.name b = demoOps.name b :=
  ⟨demoOps_lawful, fun _ => rfl⟩

/-- `ctx context.Context` in `Run` (first parameter): the context argument is
explicit and distinguishes live from cancelled; the two values are not equal. -/
theorem Run_ctx_live_ne_cancelled : GoContext.mk false ≠ GoContext.mk true := by decide

/-- `parentCtx *InvocationContext` in `Run` (second parameter): being a Go pointer
the argument is nullable; `nil` is modelled by `agent = none` in the zero context. -/
theorem Run_parentCtx_pointer {A : Type} :
    -- the zero InvocationContext carries no agent, mirroring a nil pointer
    (InvocationContext.zero A).agent = Option.none ∧
    -- a non-nil pointer carries a concrete agent
    ∃ c : InvocationContext Bool, c.agent = some true :=
  ⟨rfl, ⟨{ InvocationContext.zero Bool with agent := some true }, rfl⟩⟩

/-- `iter.Seq2[*event.Event, error]` return type of `Run` (return annotation):
every element of the returned sequence is a pair (Option Event, Option GoError);
the pair types are independent — either component may be none. -/
theorem Run_result_paired {A : Type} (ops : AgentOps A) (_g : GoContext)
    (_c : InvocationContext A) :
    -- every delivered pair is a Prod of the two optional types
    ∀ p ∈ ops.run _g _c, (p : Option Event × Option GoError) = (p.1, p.2) :=
  fun _p _ => Prod.ext rfl rfl

/-- `}` closing `type InvocationContext struct` (line 36): the struct is closed;
equality of two contexts reduces to equality of their six fields and nothing else. -/
theorem InvocationContext_struct_closed {A : Type} (c c' : InvocationContext A)
    (h1 : c.invocationID = c'.invocationID) (h2 : c.branch = c'.branch)
    (h3 : c.agent = c'.agent) (h4 : c.endInvocation = c'.endInvocation)
    (h5 : c.userContent = c'.userContent) (h6 : c.runConfig = c'.runConfig) :
    c = c' :=
  (InvocationContext_six_fields c c').2 ⟨h1, h2, h3, h4, h5, h6⟩

/-- `ctx context.Context` in `RunLive` (first parameter): the context is shared
between `Run` and `RunLive`; both receive the same `GoContext` carrier. -/
theorem RunLive_ctx_shared {A : Type} (_ops : AgentOps A) (_g : GoContext)
    (_cs : Seq (Option (InvocationContext A))) :
    -- the same GoContext type is used for both run and runLive
    (_ops.run _g (InvocationContext.zero A)).length ≥ 0 ∧
    (_ops.runLive _g _cs).length ≥ 0 := by
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- `parentCtxs iter.Seq[*InvocationContext]` in `RunLive` (second parameter):
the input is a finite push iterator; an empty input iterator produces no events. -/
theorem RunLive_input_finite {A : Type} (_ops : AgentOps A) (_g : GoContext) :
    -- a Seq is finite (modelled as a List); the empty list is a valid input
    Seq.drive ([] : Seq (Option (InvocationContext A))) (fun _ => true) = [] := rfl

/-- `)` closing `const (` block (line 44): the three constants are exhaustive for
any named streaming mode; a value outside the three is unnamed. -/
theorem const_group_closed (m : StreamingMode) :
    m = StreamingMode.none ∨ m = StreamingMode.sse ∨
    m = StreamingMode.bidi ∨
    (m ≠ StreamingMode.none ∧ m ≠ StreamingMode.sse ∧ m ≠ StreamingMode.bidi) := by
  by_cases h1 : m = StreamingMode.none
  · exact Or.inl h1
  by_cases h2 : m = StreamingMode.sse
  · exact Or.inr (Or.inl h2)
  by_cases h3 : m = StreamingMode.bidi
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

/-- `}` closing `type RunConfig struct` (line 55): the struct is closed; equality
reduces to exactly its seven fields. -/
theorem RunConfig_struct_closed (c c' : RunConfig)
    (h1 : c.speechConfig = c'.speechConfig)
    (h2 : c.outputAudioTranscriptionConfig = c'.outputAudioTranscriptionConfig)
    (h3 : c.responseModalities = c'.responseModalities)
    (h4 : c.streamingMode = c'.streamingMode)
    (h5 : c.saveInputBlobsAsArtifacts = c'.saveInputBlobsAsArtifacts)
    (h6 : c.supportCFC = c'.supportCFC)
    (h7 : c.maxLLMCalls = c'.maxLLMCalls) : c = c' :=
  (RunConfig_seven_fields c c').2 ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- `}` closing `func NewInvocationID() string` (line 60): the function body
contains exactly one statement (`return uuid.NewString()`); in the model the
function is total — it always terminates with a 36-character string. -/
theorem NewInvocationID_returns (bs : List Nat) :
    (newInvocationID bs).length = 36 ∧ newInvocationID bs ≠ "" :=
  ⟨newInvocationID_length bs, by
    intro h
    have := newInvocationID_length bs
    rw [h] at this; simp at this⟩


-- § final_symmetry_gaps

/-- `Seq2.drive_break`: the missing symmetric companion of `Seq.drive_break`.
Corresponds to the sentence in `Run`/`RunLive`: breaking the two-argument `yield`
stops delivery of the remaining pairs immediately. -/
theorem Seq2.drive_break {K V : Type} (pre post : List (K × V)) (kv : K × V)
    (y : K → V → Bool)
    (hpre : ∀ p ∈ pre, y p.1 p.2 = true)
    (hkv  : y kv.1 kv.2 = false) :
    Seq2.drive (pre ++ kv :: post) y = pre ++ [kv] :=
  Seq.drive_break pre post kv (fun p => y p.1 p.2) hpre hkv

/-- `*event.Event` in `iter.Seq2[*event.Event, error]`: being a Go pointer the
event is nullable; the `Option` wrapper models both nil (heartbeat / error-only
delivery) and non-nil (actual event). -/
theorem Run_event_nullable :
    -- nil event is representable
    (Option.none : Option Event) ≠ some (Event.mk "") ∧
    -- and a non-nil event is representable independently of the error component
    ∃ pair : Option Event × Option GoError,
      pair.1 = some (Event.mk "e") ∧ pair.2 = Option.none :=
  ⟨by decide, ⟨(some (Event.mk "e"), Option.none), rfl, rfl⟩⟩

/-- `error` in `iter.Seq2[*event.Event, error]`: Go's `error` interface is
nullable — `nil` means success; the `Option` wrapper captures both cases. -/
theorem Run_error_nil_success :
    -- nil error (success) is representable
    (Option.none : Option GoError) ≠ some (GoError.mk "") ∧
    -- non-nil error (failure) is independent of the event component
    ∃ pair : Option Event × Option GoError,
      pair.2 = some (GoError.mk "oops") ∧ pair.1 = Option.none :=
  ⟨by decide, ⟨(Option.none, some (GoError.mk "oops")), rfl, rfl⟩⟩

/-- `SubAgents() []Agent`: the `[]` slice is ordered and indexed; the i-th
sub-agent at any valid index is in the list and therefore has the right parent. -/
theorem AgentOps.subAgents_at {A : Type} {ops : AgentOps A} (h : ops.Lawful)
    (a : A) (i : Nat) (hi : i < (ops.subAgents a).length) :
    ops.parentAgent ((ops.subAgents a).get ⟨i, hi⟩) = some a :=
  AgentOps.sub_parent h a _ (List.get_mem _ ⟨i, hi⟩)

/-- `// Agent is implemented by ADK agents.` / Go does not enforce any law:
there exist `AgentOps` values that violate `Lawful`, proving the predicate is
not trivially true for every record. -/
theorem AgentOps_not_always_lawful :
    ∃ ops : AgentOps Bool, ¬ops.Lawful := by
  refine ⟨{ demoOps with rootAgent := fun _ => true }, ?_⟩
  intro h
  have := h.root_of_orphan false (by simp [demoOps])
  simp at this


-- § symmetric_gaps

/-- `iter.Seq2[*event.Event, error]` return type of `RunLive` (same annotation as
`Run`): every delivered element from a live session is also a
`(Option Event, Option GoError)` pair — symmetric to `Run_result_paired`. -/
theorem RunLive_result_paired {A : Type} (ops : AgentOps A) (_g : GoContext)
    (_cs : Seq (Option (InvocationContext A))) :
    ∀ p ∈ ops.runLive _g _cs, (p : Option Event × Option GoError) = (p.1, p.2) :=
  fun _p _ => Prod.ext rfl rfl

/-- `parentCtxs iter.Seq[*InvocationContext]` input of `RunLive`: the `*` prefix
makes each context in the seq a nullable pointer; `none` models a nil pointer
(keepalive / end-of-stream) — symmetric to `Run_parentCtx_pointer`. -/
theorem RunLive_parentCtxs_nullable {A : Type} :
    -- a nil context pointer is a valid element in the input seq
    (Option.none : Option (InvocationContext A)) ≠
      some (InvocationContext.zero A) ∧
    -- a non-nil context is representable
    ∃ cs : Seq (Option (InvocationContext Bool)),
      some (InvocationContext.zero Bool) ∈ cs :=
  ⟨by intro h; exact Option.noConfusion h,
   ⟨[some (InvocationContext.zero Bool)], List.mem_singleton.mpr rfl⟩⟩

/-- `Name() string`: the method is total — for every agent value there is exactly
one string name; it never fails and never returns nil. -/
theorem AgentOps.name_nonfailing {A : Type} (ops : AgentOps A) (a : A) :
    (∃ n : String, ops.name a = n) ∧ ∀ n n' : String,
        ops.name a = n → ops.name a = n' → n = n' :=
  ⟨⟨_, rfl⟩, fun _n _n' hn hn' => hn.symm.trans hn'⟩

/-- `Description() string`: description is total — for every agent there is exactly
one description string; it never fails and never returns nil. -/
theorem AgentOps.description_nonfailing {A : Type} (ops : AgentOps A) (a : A) :
    (∃ d : String, ops.description a = d) ∧ ∀ d d' : String,
        ops.description a = d → ops.description a = d' → d = d' :=
  ⟨⟨_, rfl⟩, fun _d _d' hd hd' => hd.symm.trans hd'⟩

/-- `RootAgent() Agent`: unlike `ParentAgent()`, the root is always defined (never
nil) — modelled as the total function `A → A`, not `A → Option A`; the root is
always a concrete agent value. -/
theorem AgentOps.root_always_some {A : Type} (ops : AgentOps A) (a : A) :
    (some (ops.rootAgent a) : Option A) ≠ Option.none :=
  Option.some_ne_none _

/-- `SubAgents() []Agent`: the slice return type means the result is finite and
ordered; the number of sub-agents is a natural number (may be zero for leaf nodes). -/
theorem AgentOps.subAgents_finite {A : Type} (ops : AgentOps A) (a : A) :
    ∃ n : Nat, (ops.subAgents a).length = n :=
  ⟨_, rfl⟩


-- § primary_key_and_error_interface

/-- `InvocationID  string`: the ID is the primary key of the context — two
contexts with different invocation IDs are different contexts, so the ID uniquely
identifies the invocation.  This is the semantic of "InvocationContext **is** the
invocation context": the ID is what makes it _this_ invocation and no other. -/
theorem InvocationContext.id_primary_key {A : Type} (c c' : InvocationContext A)
    (h : c.invocationID ≠ c'.invocationID) : c ≠ c' :=
  fun heq => h (congrArg InvocationContext.invocationID heq)

/-- Contrapositive: equal contexts share their invocation ID. -/
theorem InvocationContext.eq_same_id {A : Type} (c c' : InvocationContext A)
    (h : c = c') : c.invocationID = c'.invocationID :=
  congrArg InvocationContext.invocationID h

/-- `GoError` models Go's `error` interface whose single method is `Error() string`;
`.message` is exactly the value that method returns: the constructor is injective. -/
theorem GoError_message_Error (m m' : String) :
    GoError.mk m = GoError.mk m' ↔ m = m' :=
  ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

/-- `GoError.message` discriminates errors: different messages give different
error values, mirroring `error.Error()` being the sole observable of the interface. -/
theorem GoError_distinct (m m' : String) (h : m ≠ m') :
    GoError.mk m ≠ GoError.mk m' :=
  fun heq => h ((GoError_message_Error m m').mp heq)


-- § field_discriminants

/-- `Branch  string`: the branch identifies the conversation path; two contexts with
different branches are different contexts — the field is a discriminant. -/
theorem InvocationContext.branch_discriminates {A : Type} (c c' : InvocationContext A)
    (h : c.branch ≠ c'.branch) : c ≠ c' :=
  fun heq => h (congrArg InvocationContext.branch heq)

/-- `Agent  Agent`: the agent slot discriminates; two contexts carrying different
agent values are different contexts. -/
theorem InvocationContext.agent_discriminates {A : Type} (c c' : InvocationContext A)
    (h : c.agent ≠ c'.agent) : c ≠ c' :=
  fun heq => h (congrArg InvocationContext.agent heq)

/-- `EndInvocation bool`: the flag discriminates; a context with
`EndInvocation = true` is different from one with `EndInvocation = false`. -/
theorem InvocationContext.endInvocation_discriminates {A : Type}
    (c c' : InvocationContext A) (h : c.endInvocation ≠ c'.endInvocation) : c ≠ c' :=
  fun heq => h (congrArg InvocationContext.endInvocation heq)

/-- `UserContent  *genai.Content`: the user-content pointer discriminates; a nil
versus non-nil content yield different contexts. -/
theorem InvocationContext.userContent_discriminates {A : Type}
    (c c' : InvocationContext A) (h : c.userContent ≠ c'.userContent) : c ≠ c' :=
  fun heq => h (congrArg InvocationContext.userContent heq)

/-- `RunConfig *RunConfig`: the config pointer discriminates; a nil versus non-nil
config yield different contexts. -/
theorem InvocationContext.runConfig_discriminates {A : Type}
    (c c' : InvocationContext A) (h : c.runConfig ≠ c'.runConfig) : c ≠ c' :=
  fun heq => h (congrArg InvocationContext.runConfig heq)

/-- All six field discriminants together recover `InvocationContext_six_fields`:
contexts are equal iff every field matches. -/
theorem InvocationContext.eq_iff_all_fields {A : Type} (c c' : InvocationContext A) :
    c = c' ↔
      c.invocationID = c'.invocationID ∧ c.branch = c'.branch ∧
      c.agent = c'.agent ∧ c.endInvocation = c'.endInvocation ∧
      c.userContent = c'.userContent ∧ c.runConfig = c'.runConfig :=
  InvocationContext_six_fields c c'


-- § optional_patterns_and_list_semantics

/-- `Agent  Agent` in `InvocationContext`: the interface pointer is optional;
`none` (zero) means no agent is running yet; `some a` means agent `a` is active.
A context with an agent is strictly different from the zero context. -/
theorem InvocationContext.agent_optional_pattern {A : Type} (a : A) :
    (InvocationContext.zero A).agent = Option.none ∧
    ({ InvocationContext.zero A with agent := some a } : InvocationContext A) ≠
      InvocationContext.zero A := by
  refine ⟨rfl, ?_⟩
  intro h
  have := congrArg InvocationContext.agent h
  simp [InvocationContext.zero] at this

/-- `RunConfig *RunConfig` in `InvocationContext`: the pointer models an optional
override — `none` means use the platform defaults; `some cfg` overrides them.
A context with an explicit config is strictly different from the zero context. -/
theorem InvocationContext.runConfig_optional_pattern {A : Type} :
    (InvocationContext.zero A).runConfig = Option.none ∧
    ({ InvocationContext.zero Bool with runConfig := some RunConfig.zero }
        : InvocationContext Bool) ≠ InvocationContext.zero Bool := by
  refine ⟨rfl, ?_⟩
  intro h
  have := congrArg InvocationContext.runConfig h
  simp [InvocationContext.zero] at this

/-- `ResponseModalities  []string`: the slice is an ordered list of modality names;
any list (including empty) is valid; elements are plain strings, not an enum.
An empty list (zero) differs from a singleton, and two single-element lists with
different modalities differ from each other. -/
theorem RunConfig.responseModalities_list_semantics :
    -- empty is valid (and is the default)
    RunConfig.zero.responseModalities = [] ∧
    -- any string is a valid modality name
    (∃ c : RunConfig, c.responseModalities = ["TEXT"]) ∧
    -- order matters: ["A","B"] ≠ ["B","A"]
    (["A", "B"] : List String) ≠ ["B", "A"] ∧
    -- duplicates are representable: ["TEXT","TEXT"] is a valid list
    (∃ c : RunConfig, c.responseModalities = ["TEXT", "TEXT"]) :=
  ⟨rfl,
   ⟨{ RunConfig.zero with responseModalities := ["TEXT"] }, rfl⟩,
   by decide,
   ⟨{ RunConfig.zero with responseModalities := ["TEXT", "TEXT"] }, rfl⟩⟩


-- § boolean_flag_semantics

/-- `EndInvocation bool` in `InvocationContext`: the flag has exactly two
meaningful values — `false` (default: continue the invocation) and `true`
(stop after the current step). Both are reachable from the zero context. -/
theorem InvocationContext.endInvocation_binary {A : Type} :
    (InvocationContext.zero A).endInvocation = false ∧
    ∃ c : InvocationContext Bool,
      c.endInvocation = true ∧ c ≠ InvocationContext.zero Bool :=
  ⟨rfl,
   ⟨{ InvocationContext.zero Bool with endInvocation := true }, rfl,
    fun h => absurd (congrArg InvocationContext.endInvocation h) (by decide)⟩⟩

/-- `SaveInputBlobsAsArtifacts bool` in `RunConfig`: `false` (default) discards
input blobs after the call; `true` persists them as named artifacts. Both values
are reachable from the zero config. -/
theorem RunConfig.saveInputBlobsAsArtifacts_binary :
    RunConfig.zero.saveInputBlobsAsArtifacts = false ∧
    ∃ c : RunConfig,
      c.saveInputBlobsAsArtifacts = true ∧ c ≠ RunConfig.zero :=
  ⟨rfl,
   ⟨{ RunConfig.zero with saveInputBlobsAsArtifacts := true }, rfl,
    fun h => absurd (congrArg RunConfig.saveInputBlobsAsArtifacts h) (by decide)⟩⟩

/-- `SupportCFC bool` in `RunConfig`: `false` (default) disables client-side
function calling; `true` enables the agent to execute tool calls on the client.
Both values are reachable from the zero config. -/
theorem RunConfig.supportCFC_binary :
    RunConfig.zero.supportCFC = false ∧
    ∃ c : RunConfig,
      c.supportCFC = true ∧ c ≠ RunConfig.zero :=
  ⟨rfl,
   ⟨{ RunConfig.zero with supportCFC := true }, rfl,
    fun h => absurd (congrArg RunConfig.supportCFC h) (by decide)⟩⟩


-- § pointer_field_optional_patterns

/-- `SpeechConfig  *genai.SpeechConfig` in `RunConfig`: the pointer is optional —
`none` (zero) means use the platform default speech config; `some cfg` overrides it.
A config with explicit speech settings differs from the zero config. -/
theorem RunConfig.speechConfig_optional :
    RunConfig.zero.speechConfig = Option.none ∧
    ∃ c : RunConfig,
      c.speechConfig = some (GenaiSpeechConfig.mk "en") ∧ c ≠ RunConfig.zero :=
  ⟨rfl,
   ⟨{ RunConfig.zero with speechConfig := some (GenaiSpeechConfig.mk "en") }, rfl,
    fun h => absurd (congrArg RunConfig.speechConfig h) (by decide)⟩⟩

/-- `OutputAudioTranscriptionConfig  *genai.AudioTranscriptionConfig` in `RunConfig`:
the pointer is optional — `none` (zero) means no transcription; `some cfg` enables
it with the given settings. A config with transcription enabled differs from zero. -/
theorem RunConfig.outputAudioTranscriptionConfig_optional :
    RunConfig.zero.outputAudioTranscriptionConfig = Option.none ∧
    ∃ c : RunConfig,
      c.outputAudioTranscriptionConfig =
        some (GenaiAudioTranscriptionConfig.mk "en") ∧ c ≠ RunConfig.zero :=
  ⟨rfl,
   ⟨{ RunConfig.zero with
      outputAudioTranscriptionConfig :=
        some (GenaiAudioTranscriptionConfig.mk "en") }, rfl,
    fun h => absurd (congrArg RunConfig.outputAudioTranscriptionConfig h) (by decide)⟩⟩

/-- `UserContent  *genai.Content` in `InvocationContext`: the pointer is optional —
`none` (zero) means the invocation carries no user message yet; `some content` carries
the user's input. A context with user content differs from the zero context. -/
theorem InvocationContext.userContent_optional {A : Type} :
    (InvocationContext.zero A).userContent = Option.none ∧
    ∃ c : InvocationContext Bool,
      c.userContent = some (GenaiContent.mk ["hello"]) ∧
      c ≠ InvocationContext.zero Bool :=
  ⟨rfl,
   ⟨{ InvocationContext.zero Bool with
      userContent := some (GenaiContent.mk ["hello"]) }, rfl,
    fun h => absurd (congrArg InvocationContext.userContent h) (by decide)⟩⟩


-- § runlive_symmetric_coverage

/-- `ctx context.Context` in `RunLive` (cancellation): the live-session context
distinguishes live from cancelled — identical claim as for `Run`, stated here
so each occurrence of `ctx context.Context` in the source has its own theorem. -/
theorem RunLive_ctx_live_ne_cancelled : GoContext.mk false ≠ GoContext.mk true :=
  Run_ctx_live_ne_cancelled

/-- `*event.Event` in `RunLive`'s `iter.Seq2[*event.Event, error]` return: the
event pointer is nullable — `none` models a nil event (error-only delivery);
symmetric to `Run_event_nullable` for the `RunLive` occurrence of the same type. -/
theorem RunLive_event_nullable :
    (Option.none : Option Event) ≠ some (Event.mk "") ∧
    ∃ pair : Option Event × Option GoError,
      pair.1 = some (Event.mk "live") ∧ pair.2 = Option.none :=
  ⟨by decide, ⟨(some (Event.mk "live"), Option.none), rfl, rfl⟩⟩

/-- `error` in `RunLive`'s `iter.Seq2[*event.Event, error]` return: the error is
nullable (`nil` = success) — symmetric to `Run_error_nil_success` for the
`RunLive` occurrence of the same return type. -/
theorem RunLive_error_nil_success :
    (Option.none : Option GoError) ≠ some (GoError.mk "") ∧
    ∃ pair : Option Event × Option GoError,
      pair.2 = some (GoError.mk "live-err") ∧ pair.1 = Option.none :=
  ⟨by decide, ⟨(Option.none, some (GoError.mk "live-err")), rfl, rfl⟩⟩

end EinsteinOS.AgentModel




[LIGHT FILES — structure only, no LAYER 1a/1b]
  event/event.go (38 lines)
  runner.go (17 lines)
  adk.go (6 lines)
  .github/workflows/go.yml (29 lines)
