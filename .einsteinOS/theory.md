
## FILE: /mnt/user-data/outputs/AgentInvocationContext.lean
/-!
# MODULE: agent_invocation_context
SOURCES: reference@eee4c74bbef9:agent/agent.go
Formal model of the `agent` package: the `Agent` interface (name, description, parent/root/sub-agent
hierarchy, `Run`/`RunLive` event streams), the `InvocationContext` record, the `StreamingMode`
enumeration, the `RunConfig` record and `NewInvocationID` (a `uuid.NewString()` wrapper).
The Go file imports `github.com/google/adk-go/event`, i.e. it is a vendored snapshot of google/adk-go.

## Source semantics
S1. Every agent has a name and a description, and may have a parent agent.
S2. An agent without a parent is its own root.
S3. A sub-agent attached under `p` reports `p` as its parent.
S4. A sub-agent has the same root as its parent.
S5. A sub-agent is exactly one level deeper than its parent.
S6. Every agent in a `SubAgents()` list built by attaching children is well-parented.
S7. `Run` / `RunLive` return `iter.Seq2[*event.Event, error]`: the consumer sees a prefix of the pairs
    the producer would yield.
S8. If the consumer's `yield` never returns false, it sees every pair.
S9. The first `yield` returning false stops the iteration right after that pair.
S10. The Go zero `InvocationContext` has `EndInvocation = false`, nil `UserContent`, nil `RunConfig`.
S11. Setting `EndInvocation` changes no other field of the context and is idempotent.
S12. `StreamingMode` has exactly three named values with wire strings "none", "sse", "bidi";
     decoding a wire string inverts encoding, so distinct modes have distinct wire strings.
S13. The Go zero `StreamingMode` is the empty string, which is none of the three named modes.
S14. The Go zero `RunConfig` has no speech/transcription config, no modalities, all flags false,
     and `MaxLLMCalls = 0`.
S15. `NewInvocationID` yields the canonical 36-character UUID text form 8-4-4-4-12.
S16. That text has exactly four hyphens; removing them recovers the 32 hex digits.
S17. Hence distinct 128-bit values give distinct invocation IDs.

## Form template identifiers
Agent → `AgentSpec` (node : `AgentNode`, subAgents, run, runLive);
Agent.Name/Description/ParentAgent/RootAgent/SubAgents → `AgentNode.name/description/parent?/rootName`, `AgentSpec.subAgents`;
iter.Seq2[*event.Event, error] → `Seq2 (Option Event) (Option GoError)`, consumption → `deliver`;
InvocationContext → `InvocationContext`; InvocationContext{} → `InvocationContext.zero`;
StreamingMode{None,SSE,Bidi} → `StreamingMode.{none,sse,bidi}`, string value → `StreamingMode.wire`;
RunConfig → `RunConfig`, RunConfig{} → `RunConfig.zero`;
NewInvocationID → `uuidChars` (applied to 32 random hex digits);
genai.Content / genai.SpeechConfig / genai.AudioTranscriptionConfig / event.Event → opaque payload records.
-/

namespace EinsteinOS.AgentInvocationContext

-- § opaque external types

/-- Opaque stand-in for `*genai.Content`. -/
structure GenaiContent where
  payload : String
deriving DecidableEq, Repr

/-- Opaque stand-in for `*genai.SpeechConfig`. -/
structure SpeechConfig where
  payload : String
deriving DecidableEq, Repr

/-- Opaque stand-in for `*genai.AudioTranscriptionConfig`. -/
structure AudioTranscriptionConfig where
  payload : String
deriving DecidableEq, Repr

/-- Opaque stand-in for `*event.Event`. -/
structure Event where
  payload : String
deriving DecidableEq, Repr

/-- Opaque stand-in for Go `error`. -/
structure GoError where
  message : String
deriving DecidableEq, Repr

-- § agent hierarchy (Name, Description, ParentAgent, RootAgent, SubAgents)

/-- Identity of an agent: name, description and the names of its ancestors, nearest first. -/
structure AgentNode where
  name : String
  description : String
  ancestors : List String
deriving DecidableEq, Repr

/-- `ParentAgent()`: the nearest ancestor, `none` for nil. -/
def AgentNode.parent? (a : AgentNode) : Option String := a.ancestors.head?

/-- Last element of a list, defaulting to `d` on the empty list. -/
def lastOr (d : String) : List String → String
  | [] => d
  | x :: xs => lastOr x xs

/-- `RootAgent()`: the farthest ancestor, or the agent itself when it has none. -/
def AgentNode.rootName (a : AgentNode) : String := lastOr a.name a.ancestors

/-- Depth of an agent in the hierarchy (0 for a root). -/
def AgentNode.depth (a : AgentNode) : Nat := a.ancestors.length

/-- Attach a new sub-agent `n`/`d` under `p`. -/
def AgentNode.child (p : AgentNode) (n d : String) : AgentNode :=
  ⟨n, d, p.name :: p.ancestors⟩

/-- S1: name and description are always available; a fresh top-level agent has no parent. -/
theorem s1_fresh_agent_has_no_parent (n d : String) :
    (AgentNode.mk n d []).name = n ∧ (AgentNode.mk n d []).description = d ∧
      (AgentNode.mk n d []).parent? = none := ⟨rfl, rfl, rfl⟩

/-- S2: an agent without a parent is its own root. -/
theorem s2_parentless_is_root (a : AgentNode) (h : a.parent? = none) : a.rootName = a.name := by
  cases a with
  | mk n d anc =>
    cases anc with
    | nil => rfl
    | cons x xs => simp [AgentNode.parent?] at h

/-- S3: a sub-agent attached under `p` reports `p` as its parent. -/
theorem s3_child_parent (p : AgentNode) (n d : String) :
    (p.child n d).parent? = some p.name := rfl

/-- S4: a sub-agent has the same root as its parent. -/
theorem s4_child_root (p : AgentNode) (n d : String) :
    (p.child n d).rootName = p.rootName := rfl

/-- S5: a sub-agent is exactly one level deeper than its parent. -/
theorem s5_child_depth (p : AgentNode) (n d : String) :
    (p.child n d).depth = p.depth + 1 := rfl

/-- `SubAgents()` contract: every listed agent sits directly under `p`. -/
def WellParented (p : AgentNode) (subs : List AgentNode) : Prop :=
  ∀ s ∈ subs, s.parent? = some p.name ∧ s.rootName = p.rootName

/-- S6: a `SubAgents()` list built by attaching children is well-parented. -/
theorem s6_attached_subagents_well_parented (p : AgentNode) (specs : List (String × String)) :
    WellParented p (specs.map fun nd => p.child nd.1 nd.2) := by
  intro s hs
  obtain ⟨nd, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨rfl, rfl⟩

-- § event streams (Run, RunLive)

/-- A Go `iter.Seq2[α, β]`, observed as the finite list of pairs it would yield. -/
def Seq2 (α β : Type) := List (α × β)

/-- Go range-over-func: pairs are passed to `yield` until it returns false; that pair was delivered. -/
def deliver {α β : Type} (yield : α → β → Bool) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: rest => if yield a b then (a, b) :: deliver yield rest else [(a, b)]

/-- The behavioural part of the `Agent` interface. -/
structure AgentSpec (Ctx : Type) where
  node : AgentNode
  subAgents : List AgentNode
  run : Ctx → Seq2 (Option Event) (Option GoError)
  runLive : List Ctx → Seq2 (Option Event) (Option GoError)

/-- Delivered pairs always form a prefix of the produced pairs. -/
theorem deliver_prefix {α β : Type} (yield : α → β → Bool) (s : List (α × β)) :
    ∃ t, deliver yield s ++ t = s := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases hy : yield a b = true
    · obtain ⟨t, ht⟩ := ih
      exact ⟨t, by simp [deliver, hy, ht]⟩
    · exact ⟨rest, by simp [deliver, hy]⟩

/-- S7: whatever `Run` or `RunLive` produces, the consumer sees a prefix of it. -/
theorem s7_run_streams_prefix {Ctx : Type} (ag : AgentSpec Ctx) (c : Ctx) (cs : List Ctx)
    (yield : Option Event → Option GoError → Bool) :
    (∃ t, deliver yield (ag.run c) ++ t = ag.run c) ∧
      (∃ t, deliver yield (ag.runLive cs) ++ t = ag.runLive cs) :=
  ⟨deliver_prefix yield _, deliver_prefix yield _⟩

/-- S8: if `yield` never returns false, every pair is delivered. -/
theorem s8_deliver_all {α β : Type} (yield : α → β → Bool) (hy : ∀ a b, yield a b = true)
    (s : List (α × β)) : deliver yield s = s := by
  induction s with
  | nil => rfl
  | cons p rest ih => obtain ⟨a, b⟩ := p; simp [deliver, hy, ih]

/-- S9: the first `yield` returning false stops iteration right after that pair. -/
theorem s9_deliver_stop {α β : Type} (yield : α → β → Bool) (a : α) (b : β)
    (rest : List (α × β)) (hy : yield a b = false) : deliver yield ((a, b) :: rest) = [(a, b)] := by
  simp [deliver, hy]

-- § InvocationContext

/-- `InvocationContext`; the `Agent` field is represented by the agent's identity node. -/
structure InvocationContext (RC : Type) where
  invocationID : String
  branch : String
  agent : Option AgentNode
  endInvocation : Bool
  userContent : Option GenaiContent
  runConfig : Option RC

/-- Go zero value `InvocationContext{}`. -/
def InvocationContext.zero (RC : Type) : InvocationContext RC :=
  ⟨"", "", none, false, none, none⟩

/-- Set `EndInvocation = true`. -/
def InvocationContext.finish {RC : Type} (c : InvocationContext RC) : InvocationContext RC :=
  { c with endInvocation := true }

/-- S10: the zero context is not ended and carries no user content and no run config. -/
theorem s10_zero_context (RC : Type) :
    (InvocationContext.zero RC).endInvocation = false ∧
      (InvocationContext.zero RC).userContent = none ∧
        (InvocationContext.zero RC).runConfig = none := ⟨rfl, rfl, rfl⟩

/-- S11a: ending an invocation leaves every other field untouched. -/
theorem s11_finish_frame {RC : Type} (c : InvocationContext RC) :
    c.finish.invocationID = c.invocationID ∧ c.finish.branch = c.branch ∧
      c.finish.agent = c.agent ∧ c.finish.userContent = c.userContent ∧
        c.finish.runConfig = c.runConfig ∧ c.finish.endInvocation = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- S11b: ending an invocation is idempotent. -/
theorem s11_finish_idempotent {RC : Type} (c : InvocationContext RC) :
    c.finish.finish = c.finish := rfl

-- § StreamingMode

/-- The three named `StreamingMode` constants. -/
inductive StreamingMode
  | none
  | sse
  | bidi
deriving DecidableEq, Repr

/-- Underlying Go string of each constant. -/
def StreamingMode.wire : StreamingMode → String
  | .none => "none"
  | .sse => "sse"
  | .bidi => "bidi"

/-- Decode a Go string into a named mode. -/
def StreamingMode.ofWire? : String → Option StreamingMode
  | "none" => some .none
  | "sse" => some .sse
  | "bidi" => some .bidi
  | _ => Option.none

/-- S12a: decoding inverts encoding. -/
theorem s12_wire_roundtrip (m : StreamingMode) : StreamingMode.ofWire? m.wire = some m := by
  cases m <;> rfl

/-- S12b: distinct modes have distinct wire strings. -/
theorem s12_wire_injective (m₁ m₂ : StreamingMode) (h : m₁.wire = m₂.wire) : m₁ = m₂ := by
  have := congrArg StreamingMode.ofWire? h
  rw [s12_wire_roundtrip, s12_wire_roundtrip] at this
  exact Option.some.inj this

/-- S12c: there are exactly three named modes. -/
theorem s12_exactly_three (m : StreamingMode) : m = .none ∨ m = .sse ∨ m = .bidi := by
  cases m <;> simp

/-- S13: the zero `StreamingMode` (empty string) is none of the named modes. -/
theorem s13_zero_mode_unnamed : StreamingMode.ofWire? "" = Option.none := rfl

-- § RunConfig

/-- `RunConfig`; `StreamingMode` is kept as its raw Go string so the zero value is representable. -/
structure RunConfig where
  speechConfig : Option SpeechConfig
  outputAudioTranscriptionConfig : Option AudioTranscriptionConfig
  responseModalities : List String
  streamingMode : String
  saveInputBlobsAsArtifacts : Bool
  supportCFC : Bool
  maxLLMCalls : Int

/-- Go zero value `RunConfig{}`. -/
def RunConfig.zero : RunConfig := ⟨none, none, [], "", false, false, 0⟩

/-- S14: the zero `RunConfig` is empty in every field. -/
theorem s14_zero_run_config :
    RunConfig.zero.speechConfig = none ∧ RunConfig.zero.outputAudioTranscriptionConfig = none ∧
      RunConfig.zero.responseModalities = [] ∧ RunConfig.zero.saveInputBlobsAsArtifacts = false ∧
        RunConfig.zero.supportCFC = false ∧ RunConfig.zero.maxLLMCalls = 0 ∧
          StreamingMode.ofWire? RunConfig.zero.streamingMode = Option.none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- § NewInvocationID

/-- `uuid.NewString()` text form of 32 hex digits: 8-4-4-4-12 groups joined by hyphens. -/
def uuidChars (h : List Char) : List Char :=
  h.take 8 ++ '-' :: (h.drop 8).take 4 ++ '-' :: (h.drop 12).take 4 ++
    '-' :: (h.drop 16).take 4 ++ '-' :: (h.drop 20).take 12

/-- S15: an invocation ID is 36 characters long. -/
theorem s15_invocation_id_length (h : List Char) (hl : h.length = 32) :
    (uuidChars h).length = 36 := by
  simp [uuidChars, List.length_take, List.length_drop]; omega

/-- The five groups reassemble the 32 digits. -/
theorem uuid_groups_reassemble (h : List Char) (hl : h.length = 32) :
    h.take 8 ++ (h.drop 8).take 4 ++ (h.drop 12).take 4 ++ (h.drop 16).take 4 ++
      (h.drop 20).take 12 = h := by
  have e5 : (h.drop 20).take 12 = h.drop 20 := List.take_of_length_le (by simp; omega)
  have s : ∀ (n k : Nat), (h.drop n).take k ++ h.drop (n + k) = h.drop n := by
    intro n k; rw [← List.drop_drop]; exact List.take_append_drop k (h.drop n)
  rw [e5, List.append_assoc, List.append_assoc, List.append_assoc, s 16 4, s 12 4, s 8 4,
    List.take_append_drop]

/-- S16a: removing the hyphens recovers the 32 hex digits. -/
theorem s16_strip_hyphens (h : List Char) (hl : h.length = 32) (hd : ∀ c ∈ h, c ≠ '-') :
    (uuidChars h).filter (fun c => c != '-') = h := by
  have key : ∀ l : List Char, (∀ c ∈ l, c ∈ h) → l.filter (fun c => c != '-') = l := by
    intro l hl; rw [List.filter_eq_self]; intro c hc; simpa using hd c (hl c hc)
  have tk : ∀ n k, ∀ c ∈ (h.drop n).take k, c ∈ h := fun n k c hc =>
    List.mem_of_mem_drop (List.mem_of_mem_take hc)
  have t8 : ∀ c ∈ h.take 8, c ∈ h := fun c hc => List.mem_of_mem_take hc
  simp only [uuidChars, List.filter_append, List.filter_cons, bne_self_eq_false,
    Bool.false_eq_true, ite_false, key _ t8, key _ (tk 8 4), key _ (tk 12 4), key _ (tk 16 4),
    key _ (tk 20 12)]
  simpa [List.append_assoc] using uuid_groups_reassemble h hl

/-- S16b: an invocation ID contains exactly four hyphens. -/
theorem s16_four_hyphens (h : List Char) (hl : h.length = 32) (hd : ∀ c ∈ h, c ≠ '-') :
    (uuidChars h).length = ((uuidChars h).filter (fun c => c != '-')).length + 4 := by
  rw [s16_strip_hyphens h hl hd, s15_invocation_id_length h hl, hl]

/-- S17: distinct 128-bit values give distinct invocation IDs. -/
theorem s17_invocation_id_injective (a b : List Char) (ha : a.length = 32) (hb : b.length = 32)
    (da : ∀ c ∈ a, c ≠ '-') (db : ∀ c ∈ b, c ≠ '-') (e : uuidChars a = uuidChars b) : a = b := by
  rw [← s16_strip_hyphens a ha da, ← s16_strip_hyphens b hb db, e]

end EinsteinOS.AgentInvocationContext



## FILE: /mnt/user-data/outputs/RunnerSessionEntry.lean
/-!
# MODULE: runner_session_entry
SOURCES: reference@eee4c74bbef9:runner.go
Formal model of the top-level `Runner` interface of package `adk`: an application name plus a
`Run` entry point that, for a user and a session, turns one new message and an optional
`*agent.RunConfig` into an `iter.Seq2[*event.Event, error]` stream. `RunLive` is still a TODO upstream.

## Source semantics
R1. A runner exposes the name of the application it serves (`AppName`).
R2. With `RunLive` absent, a runner is determined by `AppName` and `Run` alone.
R3. `Run` returns a `Seq2` stream: the consumer sees a prefix of what is produced.
R4. If the consumer never stops, it sees the whole stream; stopping ends delivery after that pair.
R5. The stream's length never exceeds what the producer yields.
R6. `Run` receives `*agent.RunConfig`, the same type agents read from `InvocationContext.RunConfig`;
    the reference adaptor passes it through unchanged, including nil.
R7. The adaptor places the new message into `UserContent` and starts with `EndInvocation = false`.
R8. The adaptor's stream is exactly the root agent's stream for that context.

## Form template identifiers
Runner → `Runner`; Runner.AppName → `Runner.appName`; Runner.Run → `Runner.run`
(arguments userID, sessionID, newMessage, runConfig; `context.Context` is not modelled);
*agent.RunConfig → `Option RC`; iter.Seq2 consumption → `deliver`;
reference adaptor (template only, not in source) → `Runner.ofAgent`, building `InvocationContext`.
-/

namespace EinsteinOS.RunnerSessionEntry

-- § opaque external types

/-- Opaque stand-in for `*genai.Content`. -/
structure GenaiContent where
  payload : String
deriving DecidableEq, Repr

/-- Opaque stand-in for `*event.Event`. -/
structure Event where
  payload : String
deriving DecidableEq, Repr

/-- Opaque stand-in for Go `error`. -/
structure GoError where
  message : String
deriving DecidableEq, Repr

/-- A Go `iter.Seq2`, observed as the finite list of pairs it would yield. -/
abbrev Seq2 (α β : Type) := List (α × β)

/-- Go range-over-func consumption: deliver until `yield` returns false (that pair included). -/
def deliver {α β : Type} (yield : α → β → Bool) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: rest => if yield a b then (a, b) :: deliver yield rest else [(a, b)]

-- § Runner interface

/-- The `Runner` interface (`RunConfig` type kept abstract as `RC`). -/
structure Runner (RC : Type) where
  appName : String
  run : (userID sessionID : String) → GenaiContent → Option RC →
    Seq2 (Option Event) (Option GoError)

/-- R1: a runner reports the application name it was built with. -/
theorem r1_app_name {RC : Type} (n : String) (f : String → String → GenaiContent → Option RC →
    Seq2 (Option Event) (Option GoError)) : (Runner.mk n f).appName = n := rfl

/-- R2: a runner is determined by its `AppName` and `Run`. -/
theorem r2_runner_ext {RC : Type} (r s : Runner RC) (h1 : r.appName = s.appName)
    (h2 : r.run = s.run) : r = s := by
  cases r; cases s; simp_all

-- § stream consumption

/-- R3: delivered pairs form a prefix of the produced stream. -/
theorem r3_deliver_prefix {α β : Type} (yield : α → β → Bool) (s : List (α × β)) :
    ∃ t, deliver yield s ++ t = s := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases hy : yield a b = true
    · obtain ⟨t, ht⟩ := ih
      exact ⟨t, by simp [deliver, hy, ht]⟩
    · exact ⟨rest, by simp [deliver, hy]⟩

/-- R3 for runners: whatever `Run` yields, the caller sees a prefix of it. -/
theorem r3_run_prefix {RC : Type} (r : Runner RC) (u s : String) (m : GenaiContent)
    (c : Option RC) (yield : Option Event → Option GoError → Bool) :
    ∃ t, deliver yield (r.run u s m c) ++ t = r.run u s m c :=
  r3_deliver_prefix yield _

/-- R4a: a consumer that never stops sees the whole stream. -/
theorem r4_deliver_all {α β : Type} (yield : α → β → Bool) (hy : ∀ a b, yield a b = true)
    (s : List (α × β)) : deliver yield s = s := by
  induction s with
  | nil => rfl
  | cons p rest ih => obtain ⟨a, b⟩ := p; simp [deliver, hy, ih]

/-- R4b: stopping ends delivery right after the rejected pair. -/
theorem r4_deliver_stop {α β : Type} (yield : α → β → Bool) (a : α) (b : β)
    (rest : List (α × β)) (hy : yield a b = false) : deliver yield ((a, b) :: rest) = [(a, b)] := by
  simp [deliver, hy]

/-- R5: the consumer never sees more pairs than were produced. -/
theorem r5_deliver_length {α β : Type} (yield : α → β → Bool) (s : List (α × β)) :
    (deliver yield s).length ≤ s.length := by
  obtain ⟨t, ht⟩ := r3_deliver_prefix yield s
  have := congrArg List.length ht
  simp at this; omega

-- § reference adaptor (template)

/-- The agent-side context the adaptor builds (mirrors `agent.InvocationContext`). -/
structure InvocationContext (RC : Type) where
  invocationID : String
  endInvocation : Bool
  userContent : Option GenaiContent
  runConfig : Option RC

/-- Reference adaptor: serve one root agent; `newID` plays `agent.NewInvocationID`. -/
def Runner.ofAgent {RC : Type} (app : String) (newID : String → String → String)
    (agentRun : InvocationContext RC → Seq2 (Option Event) (Option GoError)) : Runner RC where
  appName := app
  run u s m c := agentRun ⟨newID u s, false, some m, c⟩

/-- The context the adaptor hands to the agent. -/
def adaptorContext {RC : Type} (newID : String → String → String) (u s : String)
    (m : GenaiContent) (c : Option RC) : InvocationContext RC :=
  ⟨newID u s, false, some m, c⟩

/-- R6a: the run config reaches the agent unchanged. -/
theorem r6_run_config_passthrough {RC : Type} (newID : String → String → String) (u s : String)
    (m : GenaiContent) (c : Option RC) : (adaptorContext newID u s m c).runConfig = c := rfl

/-- R6b: a nil run config stays nil. -/
theorem r6_nil_run_config {RC : Type} (newID : String → String → String) (u s : String)
    (m : GenaiContent) : (adaptorContext (RC := RC) newID u s m none).runConfig = none := rfl

/-- R7: the new message becomes `UserContent` and the invocation starts un-ended. -/
theorem r7_user_content {RC : Type} (newID : String → String → String) (u s : String)
    (m : GenaiContent) (c : Option RC) :
    (adaptorContext newID u s m c).userContent = some m ∧
      (adaptorContext newID u s m c).endInvocation = false := ⟨rfl, rfl⟩

/-- R8: the adaptor's stream is exactly the agent's stream for that context. -/
theorem r8_stream_is_agent_stream {RC : Type} (app : String) (newID : String → String → String)
    (agentRun : InvocationContext RC → Seq2 (Option Event) (Option GoError))
    (u s : String) (m : GenaiContent) (c : Option RC) :
    (Runner.ofAgent app newID agentRun).run u s m c = agentRun (adaptorContext newID u s m c) :=
  rfl

end EinsteinOS.RunnerSessionEntry



## FILE: /mnt/user-data/outputs/GoModuleChecksums.lean
/-!
# MODULE: go_module_checksums
SOURCES: reference@eee4c74bbef9:go.sum
Formal model of the Go module checksum database of the snapshot: every line of `go.sum` is
encoded as a structured entry, the encoding is proved to reproduce the file byte-for-byte, and the
invariants Go's module system guarantees for this file are proved over the full 128 entries.

## Source semantics
G1. Each line has three space-separated fields: module path, version (suffixed "/go.mod" when the
    hash covers only the go.mod file), and an "h1:" hash; the encoded entries reproduce all 128 lines.
G2. The kind of a line (module content vs. go.mod only) is recovered from its version suffix.
G3. An "h1:" hash is the base64 text of a 32-byte SHA-256 digest: 44 ASCII bytes ending in one "=".
G4. The file holds 128 entries over 43 module paths; 19 entries hash module content.
G5. Every module-content hash is accompanied by the go.mod hash of the same module version.
G6. Each module path has at most one module-content hash (one selected version per module).
G7. No entry appears twice.
G8. Entries are ordered by module path.
G9. The external imports of `agent/agent.go` and `runner.go` are pinned by content hash:
    github.com/google/uuid v1.6.0 and google.golang.org/genai v1.6.0.
G10. The main module github.com/google/adk-go does not appear in its own go.sum.

## Form template identifiers
go.sum line → `Entry` (path, version, kind, digest); "/go.mod" suffix → `Kind.gomod`, none → `Kind.zip`;
line text → `Entry.render`; whole file → `goSum`, raw text → `goSumLines`;
h1 digest length → `base64Len 32` (checked as `utf8ByteSize`, base64 being ASCII); selected (built) versions → `selected`.
-/

namespace EinsteinOS.GoModuleChecksums

-- § entry format

/-- What an `h1:` hash covers: the module's file tree, or only its go.mod file. -/
inductive Kind
  | zip
  | gomod
deriving DecidableEq, Repr

/-- One go.sum line; `digest` is the base64 text after `h1:`. -/
structure Entry where
  path : String
  version : String
  kind : Kind
  digest : String
deriving DecidableEq, Repr

/-- Version-field suffix of each kind. -/
def Kind.suffix : Kind → String
  | .zip => ""
  | .gomod => "/go.mod"

/-- Recover a kind from a version-field suffix. -/
def Kind.ofSuffix (s : String) : Kind := if s = "/go.mod" then .gomod else .zip

/-- The three space-separated fields of a line. -/
def Entry.fields (e : Entry) : List String :=
  [e.path, e.version ++ e.kind.suffix, "h1:" ++ e.digest]

/-- The line text exactly as Go writes it. -/
def Entry.render (e : Entry) : String :=
  e.path ++ " " ++ e.version ++ e.kind.suffix ++ " h1:" ++ e.digest

/-- Number of base64 characters for `n` bytes (with padding). -/
def base64Len (n : Nat) : Nat := 4 * ((n + 2) / 3)

/-- Number of `=` padding characters for `n` bytes. -/
def base64Pad (n : Nat) : Nat := (3 - n % 3) % 3

-- § file content

/-- go.sum entries 1–16. -/
def goSum0 : List Entry := [
  ⟨"cloud.google.com/go", "v0.26.0", .gomod, "aQUYkXzVsufM+DwF1aE+0xfcU+56JwCaLick0ClmMTw="⟩,
  ⟨"cloud.google.com/go", "v0.116.0", .zip, "B3fRrSDkLRt5qSHWe40ERJvhvnQwdZiHu0bJOpldweE="⟩,
  ⟨"cloud.google.com/go", "v0.116.0", .gomod, "cEPSRWPzZEswwdr9BxE6ChEn01dWlTaF05LiC2Xs70U="⟩,
  ⟨"cloud.google.com/go/auth", "v0.9.3", .zip, "VOEUIAADkkLtyfr3BLa3R8Ed/j6w1jTBmARx+wb5w5U="⟩,
  ⟨"cloud.google.com/go/auth", "v0.9.3", .gomod, "7z6VY+7h3KUdRov5F1i8NDP5ZzWKYmEPO842BgCsmTk="⟩,
  ⟨"cloud.google.com/go/compute/metadata", "v0.5.0", .zip, "Zr0eK8JbFv6+Wi4ilXAR8FJ3wyNdpxHKJNPos6LTZOY="⟩,
  ⟨"cloud.google.com/go/compute/metadata", "v0.5.0", .gomod, "aHnloV2TPI38yx4s9+wAZhHykWvVCfu7hQbF+9CWoiY="⟩,
  ⟨"github.com/BurntSushi/toml", "v0.3.1", .gomod, "xHWCNGjB5oqiDr8zfno3MHue2Ht5sIBksp03qcyfWMU="⟩,
  ⟨"github.com/census-instrumentation/opencensus-proto", "v0.2.1", .gomod, "f6KPmirojxKA12rnyqOA5BBL4O983OfeGPqjHWSTneU="⟩,
  ⟨"github.com/client9/misspell", "v0.3.4", .gomod, "qj6jICC3Q7zFZvVWo7KLAzC3yx5G7kyvSDkc90ppPyw="⟩,
  ⟨"github.com/cncf/udpa/go", "v0.0.0-20191209042840-269d4d468f6f", .gomod, "M8M6+tZqaGXZJjfX53e64911xZQV5JYwmTeXPW+k8Sc="⟩,
  ⟨"github.com/davecgh/go-spew", "v1.1.0", .gomod, "J7Y8YcW2NihsgmVo/mv3lAwl/skON4iLHjSsI+c5H38="⟩,
  ⟨"github.com/davecgh/go-spew", "v1.1.1", .gomod, "J7Y8YcW2NihsgmVo/mv3lAwl/skON4iLHjSsI+c5H38="⟩,
  ⟨"github.com/envoyproxy/go-control-plane", "v0.9.0", .gomod, "YTl/9mNaCwkRvm6d1a2C3ymFceY/DCBVvsKhRF0iEA4="⟩,
  ⟨"github.com/envoyproxy/go-control-plane", "v0.9.1-0.20191026205805-5f8ba28d4473", .gomod, "YTl/9mNaCwkRvm6d1a2C3ymFceY/DCBVvsKhRF0iEA4="⟩,
  ⟨"github.com/envoyproxy/go-control-plane", "v0.9.4", .gomod, "6rpuAdCZL397s3pYoYcLgu1mIlRU8Am5FuJP05cCM98="⟩
]

/-- go.sum entries 17–32. -/
def goSum1 : List Entry := [
  ⟨"github.com/envoyproxy/protoc-gen-validate", "v0.1.0", .gomod, "iSmxcyjqTsJpI2R4NaDN7+kN2VEUnK/pcBlmesArF7c="⟩,
  ⟨"github.com/golang/glog", "v0.0.0-20160126235308-23def4e6c14b", .gomod, "SBH7ygxi8pfUlaOkMMuAQtPIUF8ecWP5IEl/CR7VP2Q="⟩,
  ⟨"github.com/golang/groupcache", "v0.0.0-20200121045136-8c9f03a8e57e", .gomod, "cIg4eruTrX1D+g88fzRXU5OdNfaM+9IcxsU14FzY7Hc="⟩,
  ⟨"github.com/golang/groupcache", "v0.0.0-20210331224755-41bb18bfe9da", .zip, "oI5xCqsCo564l8iNU+DwB5epxmsaqB+rhGL0m5jtYqE="⟩,
  ⟨"github.com/golang/groupcache", "v0.0.0-20210331224755-41bb18bfe9da", .gomod, "cIg4eruTrX1D+g88fzRXU5OdNfaM+9IcxsU14FzY7Hc="⟩,
  ⟨"github.com/golang/mock", "v1.1.1", .gomod, "oTYuIxOrZwtPieC+H1uAHpcLFnEyAGVDL/k47Jfbm0A="⟩,
  ⟨"github.com/golang/protobuf", "v1.2.0", .gomod, "6lQm79b+lXiMfvg/cZm0SGofjICqVBUtrP5yJMmIC1U="⟩,
  ⟨"github.com/golang/protobuf", "v1.3.2", .gomod, "6lQm79b+lXiMfvg/cZm0SGofjICqVBUtrP5yJMmIC1U="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.0-rc.1", .gomod, "ceaxUfeHdC40wWswd/P6IGgMaK3YpKi5j83Wpe3EHw8="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.0-rc.1.0.20200221234624-67d41d38c208", .gomod, "xKAWHe0F5eneWXFV3EuXVDTCmh+JuBKY0li0aMyXATA="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.0-rc.2", .gomod, "LlEzMj4AhA7rCAGe4KMBDvJI+AwstrUpVNzEA03Pprs="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.0-rc.4.0.20200313231945-b860323f09d0", .gomod, "WU3c8KckQ9AFe+yFwt9sWVRKCVIyN9cPHBJSNnbL67w="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.0", .gomod, "jodUvKwWbYaEsadDk5Fwe5c77LiNKVO9IDvqG2KuDX0="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.1", .gomod, "U8fpvMrcmy5pZrNK1lt4xCsGvpyWQ/VVv6QDs8UjoX8="⟩,
  ⟨"github.com/golang/protobuf", "v1.4.3", .gomod, "oDoupMAO8OvCJWAcko0GGGIgR6R6ocIYbsSw735rRwI="⟩,
  ⟨"github.com/google/go-cmp", "v0.2.0", .gomod, "oXzfMopK8JAjlY9xF4vHSVASa0yLyX7SntLO5aqRK0M="⟩
]

/-- go.sum entries 33–48. -/
def goSum2 : List Entry := [
  ⟨"github.com/google/go-cmp", "v0.3.0", .gomod, "8QqcDgzrUqlUb/G2PQTWiueGozuR1884gddMywk6iLU="⟩,
  ⟨"github.com/google/go-cmp", "v0.3.1", .gomod, "8QqcDgzrUqlUb/G2PQTWiueGozuR1884gddMywk6iLU="⟩,
  ⟨"github.com/google/go-cmp", "v0.4.0", .gomod, "v8dTdLbMG2kIc/vJvl+f65V22dbkXbowE6jgT/gNBxE="⟩,
  ⟨"github.com/google/go-cmp", "v0.5.0", .gomod, "v8dTdLbMG2kIc/vJvl+f65V22dbkXbowE6jgT/gNBxE="⟩,
  ⟨"github.com/google/go-cmp", "v0.5.3", .gomod, "v8dTdLbMG2kIc/vJvl+f65V22dbkXbowE6jgT/gNBxE="⟩,
  ⟨"github.com/google/go-cmp", "v0.6.0", .zip, "ofyhxvXcZhMsU5ulbFiLKl/XBFqE1GSq7atu8tAmTRI="⟩,
  ⟨"github.com/google/go-cmp", "v0.6.0", .gomod, "17dUlkBOakJ0+DkrSSNjCkIjxS6bF9zb3elmeNGIjoY="⟩,
  ⟨"github.com/google/s2a-go", "v0.1.8", .zip, "zZDs9gcbt9ZPLV0ndSyQk6Kacx2g/X+SKYovpnz3SMM="⟩,
  ⟨"github.com/google/s2a-go", "v0.1.8", .gomod, "6iNWHTpQ+nfNRN5E00MSdfDwVesa8hhS32PhPO8deJA="⟩,
  ⟨"github.com/google/uuid", "v1.1.2", .gomod, "TIyPZe4MgqvfeYDBFedMoGGpEw/LqOeaOT+nhxU+yHo="⟩,
  ⟨"github.com/google/uuid", "v1.6.0", .zip, "NIvaJDMOsjHA8n1jAhLSgzrAzy1Hgr+hNrb57e+94F0="⟩,
  ⟨"github.com/google/uuid", "v1.6.0", .gomod, "TIyPZe4MgqvfeYDBFedMoGGpEw/LqOeaOT+nhxU+yHo="⟩,
  ⟨"github.com/googleapis/enterprise-certificate-proxy", "v0.3.4", .zip, "XYIDZApgAnrN1c855gTgghdIA6Stxb52D5RnLI1SLyw="⟩,
  ⟨"github.com/googleapis/enterprise-certificate-proxy", "v0.3.4", .gomod, "YKe7cfqYXjKGpGvmSg28/fFvhNzinZQm8DGnaburhGA="⟩,
  ⟨"github.com/gorilla/websocket", "v1.5.3", .zip, "saDtZ6Pbx/0u+bgYQ3q96pZgCzfhKXGPqt7kZ72aNNg="⟩,
  ⟨"github.com/gorilla/websocket", "v1.5.3", .gomod, "YR8l580nyteQvAITg2hZ9XVh4b55+EU/adAjf1fMHhE="⟩
]

/-- go.sum entries 49–64. -/
def goSum3 : List Entry := [
  ⟨"github.com/pmezard/go-difflib", "v1.0.0", .gomod, "iKH77koFhYxTK1pcRnkKkqfTogsbg7gZNVY4sRDYZ/4="⟩,
  ⟨"github.com/prometheus/client_model", "v0.0.0-20190812154241-14fe0d1b01d4", .gomod, "xMI15A0UPsDsEKsMN9yxemIoYk6Tm2C1GtYGdfGttqA="⟩,
  ⟨"github.com/stretchr/objx", "v0.1.0", .gomod, "HFkY916IF+rwdDfMAkV7OtwuqBVzrE8GR6GFx+wExME="⟩,
  ⟨"github.com/stretchr/objx", "v0.4.0", .gomod, "YvHI0jy2hoMjB+UWwv71VJQ9isScKT/TqJzVSSt89Yw="⟩,
  ⟨"github.com/stretchr/objx", "v0.5.0", .gomod, "Yh+to48EsGEfYuaHDzXPcE3xhTkx73EhmCGUpEOglKo="⟩,
  ⟨"github.com/stretchr/testify", "v1.7.1", .gomod, "6Fq8oRcR53rry900zMqJjRRixrwX3KX962/h/Wwjteg="⟩,
  ⟨"github.com/stretchr/testify", "v1.8.0", .gomod, "yNjHg4UonilssWZ8iaSj1OCr/vHnekPRkoO+kdMU+MU="⟩,
  ⟨"github.com/stretchr/testify", "v1.8.1", .gomod, "w2LPCIKwWwSfY2zedu0+kehJoqGctiVI29o6fzry7u4="⟩,
  ⟨"go.opencensus.io", "v0.24.0", .zip, "y73uSU6J157QMP2kn2r30vwW1A2W2WFwSCGnAVxeaD0="⟩,
  ⟨"go.opencensus.io", "v0.24.0", .gomod, "vNK8G9p7aAivkbmorf4v+7Hgx+Zs0yY+0fOtgBfjQKo="⟩,
  ⟨"golang.org/x/crypto", "v0.0.0-20190308221718-c2843e01d9a2", .gomod, "djNgcEr1/C05ACkg1iLfiJU5Ep61QUkGW8qpdssI0+w="⟩,
  ⟨"golang.org/x/crypto", "v0.0.0-20200622213623-75b288015ac9", .gomod, "LzIPMQfyMNhhGPhUkYOs5KpL4U8rLKemX1yGLhDgUto="⟩,
  ⟨"golang.org/x/crypto", "v0.27.0", .zip, "GXm2NjJrPaiv/h1tb2UH8QfgC/hOf/+z0p6PT8o1w7A="⟩,
  ⟨"golang.org/x/crypto", "v0.27.0", .gomod, "1Xngt8kV6Dvbssa53Ziq6Eqn0HqbZi5Z6R0ZpwQzt70="⟩,
  ⟨"golang.org/x/exp", "v0.0.0-20190121172915-509febef88a4", .gomod, "CJ0aWSM057203Lf6IL+f9T1iT9GByDxfZKAQTCR3kQA="⟩,
  ⟨"golang.org/x/lint", "v0.0.0-20181026193005-c67002cb31c3", .gomod, "UVdnD1Gm6xHRNCYTkRU2/jEulfH38KcIWyp/GAMgvoE="⟩
]

/-- go.sum entries 65–80. -/
def goSum4 : List Entry := [
  ⟨"golang.org/x/lint", "v0.0.0-20190227174305-5b3e6a55c961", .gomod, "wehouNa3lNwaWXcvxsM5YxQ5yQlVC4a0KAMCusXpPoU="⟩,
  ⟨"golang.org/x/lint", "v0.0.0-20190313153728-d0100b6bd8b3", .gomod, "6SW0HCj/g11FgYtHlgUYUwCkIfeOF89ocIRzGO/8vkc="⟩,
  ⟨"golang.org/x/net", "v0.0.0-20180724234803-3673e40ba225", .gomod, "mL1N/T3taQHkDXs73rZJwtUhF3w3ftmwwsq0BUmARs4="⟩,
  ⟨"golang.org/x/net", "v0.0.0-20180826012351-8a410e7b638d", .gomod, "mL1N/T3taQHkDXs73rZJwtUhF3w3ftmwwsq0BUmARs4="⟩,
  ⟨"golang.org/x/net", "v0.0.0-20190213061140-3a22650c66bd", .gomod, "mL1N/T3taQHkDXs73rZJwtUhF3w3ftmwwsq0BUmARs4="⟩,
  ⟨"golang.org/x/net", "v0.0.0-20190311183353-d8887717615a", .gomod, "t9HGtf8HONx5eT2rtn7q6eTqICYqUVnKs3thJo3Qplg="⟩,
  ⟨"golang.org/x/net", "v0.0.0-20190404232315-eb5bcb51f2a3", .gomod, "t9HGtf8HONx5eT2rtn7q6eTqICYqUVnKs3thJo3Qplg="⟩,
  ⟨"golang.org/x/net", "v0.0.0-20201110031124-69a78807bb2b", .gomod, "sp8m0HH+o8qH0wwXwYZr8TS3Oi6o0r6Gce1SSxlDquU="⟩,
  ⟨"golang.org/x/net", "v0.29.0", .zip, "5ORfpBpCs4HzDYoodCDBbwHzdR5UrLBZ3sOnUJmFoHo="⟩,
  ⟨"golang.org/x/net", "v0.29.0", .gomod, "gLkgy8jTGERgjzMic6DS9+SP0ajcu6Xu3Orq/SpETg0="⟩,
  ⟨"golang.org/x/oauth2", "v0.0.0-20180821212333-d2e6202438be", .gomod, "N/0e6XlmueqKjAGxoOufVs8QHGRruUQn6yWY3a++T0U="⟩,
  ⟨"golang.org/x/sync", "v0.0.0-20180314180146-1d60e4601c6f", .gomod, "RxMgew5VJxzue5/jJTE5uejpjVlOe/izrB70Jof72aM="⟩,
  ⟨"golang.org/x/sync", "v0.0.0-20181108010431-42b317875d0f", .gomod, "RxMgew5VJxzue5/jJTE5uejpjVlOe/izrB70Jof72aM="⟩,
  ⟨"golang.org/x/sync", "v0.0.0-20190423024810-112230192c58", .gomod, "RxMgew5VJxzue5/jJTE5uejpjVlOe/izrB70Jof72aM="⟩,
  ⟨"golang.org/x/sync", "v0.8.0", .zip, "3NFvSEYkUoMifnESzZl15y791HH1qU2xm6eCJU5ZPXQ="⟩,
  ⟨"golang.org/x/sync", "v0.8.0", .gomod, "Czt+wKu1gCyEFDUtn0jG5QVvpJ6rzVqr5aXyt9drQfk="⟩
]

/-- go.sum entries 81–96. -/
def goSum5 : List Entry := [
  ⟨"golang.org/x/sys", "v0.0.0-20180830151530-49385e6e1522", .gomod, "STP8DvDyc/dI5b8T5hshtkjS+E42TnysNCUPdjciGhY="⟩,
  ⟨"golang.org/x/sys", "v0.0.0-20190215142949-d0b11bdaac8a", .gomod, "STP8DvDyc/dI5b8T5hshtkjS+E42TnysNCUPdjciGhY="⟩,
  ⟨"golang.org/x/sys", "v0.0.0-20190412213103-97732733099d", .gomod, "h1NjWce9XRLGQEsW7wpKNCjG9DtNlClVuFLEZdDNbEs="⟩,
  ⟨"golang.org/x/sys", "v0.0.0-20200930185726-fdedc70b468f", .gomod, "h1NjWce9XRLGQEsW7wpKNCjG9DtNlClVuFLEZdDNbEs="⟩,
  ⟨"golang.org/x/sys", "v0.25.0", .zip, "r+8e+loiHxRqhXVl6ML1nO3l1+oFoWbnlu2Ehimmi34="⟩,
  ⟨"golang.org/x/sys", "v0.25.0", .gomod, "/VUhepiaJMQUp4+oa/7Zr1D23ma6VTLIYjOOTFZPUcA="⟩,
  ⟨"golang.org/x/text", "v0.3.0", .gomod, "NqM8EUOU14njkJ3fqMW+pc6Ldnwhi/IjpwHt7yyuwOQ="⟩,
  ⟨"golang.org/x/text", "v0.3.3", .gomod, "5Zoc/QRtKVWzQhOtBMvqHzDpF6irO9z98xDceosuGiQ="⟩,
  ⟨"golang.org/x/text", "v0.18.0", .zip, "XvMDiNzPAl0jr17s6W9lcaIhGUfUORdGCNsuLmPG224="⟩,
  ⟨"golang.org/x/text", "v0.18.0", .gomod, "BuEKDfySbSR4drPmRPG/7iBdf8hvFMuRexcpahXilzY="⟩,
  ⟨"golang.org/x/tools", "v0.0.0-20180917221912-90fa682c2a6e", .gomod, "n7NCudcB/nEzxVGmLbDWY5pfWTLqBcC2KZ6jyYvM4mQ="⟩,
  ⟨"golang.org/x/tools", "v0.0.0-20190114222345-bf090417da8b", .gomod, "n7NCudcB/nEzxVGmLbDWY5pfWTLqBcC2KZ6jyYvM4mQ="⟩,
  ⟨"golang.org/x/tools", "v0.0.0-20190226205152-f727befe758c", .gomod, "9Yl7xja0Znq3iFh3HoIrodX9oNMXvdceNzlUR8zjMvY="⟩,
  ⟨"golang.org/x/tools", "v0.0.0-20190311212946-11955173bddd", .gomod, "LCzVGOaR6xXOjkQ3onu1FJEFr0SW1gC7cKk1uF8kGRs="⟩,
  ⟨"golang.org/x/tools", "v0.0.0-20190524140312-2c0ae7006135", .gomod, "RgjU9mgBXZiqYHBnxXauZ1Gv1EHHAz9KjViQ78xBX0Q="⟩,
  ⟨"golang.org/x/xerrors", "v0.0.0-20191204190536-9bdfabe68543", .gomod, "I/5z698sn9Ka8TeJc9MKroUUfqBBauWjQqLJ2OPfmY0="⟩
]

/-- go.sum entries 97–112. -/
def goSum6 : List Entry := [
  ⟨"google.golang.org/appengine", "v1.1.0", .gomod, "EbEs0AVv82hx2wNQdGPgUI5lhzA/G0D9YwlJXL52JkM="⟩,
  ⟨"google.golang.org/appengine", "v1.4.0", .gomod, "xpcJRLb0r/rnEns0DIKYYv+WjYCduHsrkT7/EB5XEv4="⟩,
  ⟨"google.golang.org/genai", "v1.6.0", .zip, "aG0J3QF/Ad2GsjHvY8LjRp9hiDl4hvLJN98YwkLDqFE="⟩,
  ⟨"google.golang.org/genai", "v1.6.0", .gomod, "TyfOKRz/QyCaj6f/ZDt505x+YreXnY40l2I6k8TvgqY="⟩,
  ⟨"google.golang.org/genproto", "v0.0.0-20180817151627-c66870c02cf8", .gomod, "JiN7NxoALGmiZfu7CAH4rXhgtRTLTxftemlI0sWmxmc="⟩,
  ⟨"google.golang.org/genproto", "v0.0.0-20190819201941-24fa4b261c55", .gomod, "DMBHOl98Agz4BDEuKkezgsaosCRResVns1a3J2ZsMNc="⟩,
  ⟨"google.golang.org/genproto", "v0.0.0-20200526211855-cb27e3aa2013", .gomod, "NbSheEEYHJ7i3ixzK3sjbqSGDJWnxyFXZblF3eUsNvo="⟩,
  ⟨"google.golang.org/genproto/googleapis/rpc", "v0.0.0-20240903143218-8af14fe29dc1", .zip, "pPJltXNxVzT4pK9yD8vR9X75DaWYYmLGMsEvBfFQZzQ="⟩,
  ⟨"google.golang.org/genproto/googleapis/rpc", "v0.0.0-20240903143218-8af14fe29dc1", .gomod, "UqMtugtsSgubUsoxbuAoiCXvqvErP7Gf0so0mK9tHxU="⟩,
  ⟨"google.golang.org/grpc", "v1.19.0", .gomod, "mqu4LbDTu4XGKhr4mRzUsmM4RtVoemTSY81AxZiDr8c="⟩,
  ⟨"google.golang.org/grpc", "v1.23.0", .gomod, "Y5yQAOtifL1yxbo5wqy6BxZv8vAUGQwXBOALyacEbxg="⟩,
  ⟨"google.golang.org/grpc", "v1.25.1", .gomod, "c3i+UQWmh7LiEpx4sFZnkU36qjEYZ0imhYfXVyQciAY="⟩,
  ⟨"google.golang.org/grpc", "v1.27.0", .gomod, "qbnxyOmOxrQa7FizSgH+ReBfzJrCY1pSN7KXBS8abTk="⟩,
  ⟨"google.golang.org/grpc", "v1.33.2", .gomod, "JMHMWHQWaTccqQQlmk3MJZS+GWXOdAesneDmEnv2fbc="⟩,
  ⟨"google.golang.org/grpc", "v1.66.2", .zip, "3QdXkuq3Bkh7w+ywLdLvM56cmGvQHUMZpiCzt6Rqaoo="⟩,
  ⟨"google.golang.org/grpc", "v1.66.2", .gomod, "s3/l6xSSCURdVfAnL+TqCNMyTDAGN6+lZeVxnZR128Y="⟩
]

/-- go.sum entries 113–128. -/
def goSum7 : List Entry := [
  ⟨"google.golang.org/protobuf", "v0.0.0-20200109180630-ec00e32a8dfd", .gomod, "DFci5gLYBciE7Vtevhsrf46CRTquxDuWsQurQQe4oz8="⟩,
  ⟨"google.golang.org/protobuf", "v0.0.0-20200221191635-4d8936d0db64", .gomod, "kwYJMbMJ01Woi6D6+Kah6886xMZcty6N08ah7+eCXa0="⟩,
  ⟨"google.golang.org/protobuf", "v0.0.0-20200228230310-ab0ca4ff8a60", .gomod, "cfTl7dwQJ+fmap5saPgwCLgHXTUD7jkjRqWcaiX5VyM="⟩,
  ⟨"google.golang.org/protobuf", "v1.20.1-0.20200309200217-e05f789c0967", .gomod, "A+miEFZTKqfCUM6K7xSMQL9OKL/b6hQv+e19PK+JZNE="⟩,
  ⟨"google.golang.org/protobuf", "v1.21.0", .gomod, "47Nbq4nVaFHyn7ilMalzfO3qCViNmqZ2kzikPIcrTAo="⟩,
  ⟨"google.golang.org/protobuf", "v1.22.0", .gomod, "EGpADcykh3NcUnDUJcl1+ZksZNG86OlYog2l/sGQquU="⟩,
  ⟨"google.golang.org/protobuf", "v1.23.0", .gomod, "EGpADcykh3NcUnDUJcl1+ZksZNG86OlYog2l/sGQquU="⟩,
  ⟨"google.golang.org/protobuf", "v1.23.1-0.20200526195155-81db48ad09cc", .gomod, "EGpADcykh3NcUnDUJcl1+ZksZNG86OlYog2l/sGQquU="⟩,
  ⟨"google.golang.org/protobuf", "v1.25.0", .gomod, "9JNX74DMeImyA3h4bdi1ymwjUzf21/xIlbajtzgsN7c="⟩,
  ⟨"google.golang.org/protobuf", "v1.34.2", .zip, "6xV6lTsCfpGD21XK49h7MhtcApnLqkfYgPcdHftf6hg="⟩,
  ⟨"google.golang.org/protobuf", "v1.34.2", .gomod, "qYOHts0dSfpeUzUFpOMr/WGzszTmLH+DiWniOlNbLDw="⟩,
  ⟨"gopkg.in/check.v1", "v0.0.0-20161208181325-20d25e280405", .gomod, "Co6ibVJAznAaIkqp8huTwlJQCZ016jof/cbN4VW5Yz0="⟩,
  ⟨"gopkg.in/yaml.v3", "v3.0.0-20200313102051-9f266ea9e77c", .gomod, "K4uyk7z7BCEPqu6E+C64Yfv1cQ7kz7rIZviUmN+EgEM="⟩,
  ⟨"gopkg.in/yaml.v3", "v3.0.1", .gomod, "K4uyk7z7BCEPqu6E+C64Yfv1cQ7kz7rIZviUmN+EgEM="⟩,
  ⟨"honnef.co/go/tools", "v0.0.0-20190102054323-c2f93a96b099", .gomod, "rf3lG4BRIbNafJWhAfAdb/ePZxsR/4RtNHQocxwk9r4="⟩,
  ⟨"honnef.co/go/tools", "v0.0.0-20190523083050-ea95bdfd59fc", .gomod, "rf3lG4BRIbNafJWhAfAdb/ePZxsR/4RtNHQocxwk9r4="⟩
]

/-- go.sum lines 1–16, verbatim. -/
def goSumLines0 : List String := [
  "cloud.google.com/go v0.26.0/go.mod h1:aQUYkXzVsufM+DwF1aE+0xfcU+56JwCaLick0ClmMTw=",
  "cloud.google.com/go v0.116.0 h1:B3fRrSDkLRt5qSHWe40ERJvhvnQwdZiHu0bJOpldweE=",
  "cloud.google.com/go v0.116.0/go.mod h1:cEPSRWPzZEswwdr9BxE6ChEn01dWlTaF05LiC2Xs70U=",
  "cloud.google.com/go/auth v0.9.3 h1:VOEUIAADkkLtyfr3BLa3R8Ed/j6w1jTBmARx+wb5w5U=",
  "cloud.google.com/go/auth v0.9.3/go.mod h1:7z6VY+7h3KUdRov5F1i8NDP5ZzWKYmEPO842BgCsmTk=",
  "cloud.google.com/go/compute/metadata v0.5.0 h1:Zr0eK8JbFv6+Wi4ilXAR8FJ3wyNdpxHKJNPos6LTZOY=",
  "cloud.google.com/go/compute/metadata v0.5.0/go.mod h1:aHnloV2TPI38yx4s9+wAZhHykWvVCfu7hQbF+9CWoiY=",
  "github.com/BurntSushi/toml v0.3.1/go.mod h1:xHWCNGjB5oqiDr8zfno3MHue2Ht5sIBksp03qcyfWMU=",
  "github.com/census-instrumentation/opencensus-proto v0.2.1/go.mod h1:f6KPmirojxKA12rnyqOA5BBL4O983OfeGPqjHWSTneU=",
  "github.com/client9/misspell v0.3.4/go.mod h1:qj6jICC3Q7zFZvVWo7KLAzC3yx5G7kyvSDkc90ppPyw=",
  "github.com/cncf/udpa/go v0.0.0-20191209042840-269d4d468f6f/go.mod h1:M8M6+tZqaGXZJjfX53e64911xZQV5JYwmTeXPW+k8Sc=",
  "github.com/davecgh/go-spew v1.1.0/go.mod h1:J7Y8YcW2NihsgmVo/mv3lAwl/skON4iLHjSsI+c5H38=",
  "github.com/davecgh/go-spew v1.1.1/go.mod h1:J7Y8YcW2NihsgmVo/mv3lAwl/skON4iLHjSsI+c5H38=",
  "github.com/envoyproxy/go-control-plane v0.9.0/go.mod h1:YTl/9mNaCwkRvm6d1a2C3ymFceY/DCBVvsKhRF0iEA4=",
  "github.com/envoyproxy/go-control-plane v0.9.1-0.20191026205805-5f8ba28d4473/go.mod h1:YTl/9mNaCwkRvm6d1a2C3ymFceY/DCBVvsKhRF0iEA4=",
  "github.com/envoyproxy/go-control-plane v0.9.4/go.mod h1:6rpuAdCZL397s3pYoYcLgu1mIlRU8Am5FuJP05cCM98="
]

/-- go.sum lines 17–32, verbatim. -/
def goSumLines1 : List String := [
  "github.com/envoyproxy/protoc-gen-validate v0.1.0/go.mod h1:iSmxcyjqTsJpI2R4NaDN7+kN2VEUnK/pcBlmesArF7c=",
  "github.com/golang/glog v0.0.0-20160126235308-23def4e6c14b/go.mod h1:SBH7ygxi8pfUlaOkMMuAQtPIUF8ecWP5IEl/CR7VP2Q=",
  "github.com/golang/groupcache v0.0.0-20200121045136-8c9f03a8e57e/go.mod h1:cIg4eruTrX1D+g88fzRXU5OdNfaM+9IcxsU14FzY7Hc=",
  "github.com/golang/groupcache v0.0.0-20210331224755-41bb18bfe9da h1:oI5xCqsCo564l8iNU+DwB5epxmsaqB+rhGL0m5jtYqE=",
  "github.com/golang/groupcache v0.0.0-20210331224755-41bb18bfe9da/go.mod h1:cIg4eruTrX1D+g88fzRXU5OdNfaM+9IcxsU14FzY7Hc=",
  "github.com/golang/mock v1.1.1/go.mod h1:oTYuIxOrZwtPieC+H1uAHpcLFnEyAGVDL/k47Jfbm0A=",
  "github.com/golang/protobuf v1.2.0/go.mod h1:6lQm79b+lXiMfvg/cZm0SGofjICqVBUtrP5yJMmIC1U=",
  "github.com/golang/protobuf v1.3.2/go.mod h1:6lQm79b+lXiMfvg/cZm0SGofjICqVBUtrP5yJMmIC1U=",
  "github.com/golang/protobuf v1.4.0-rc.1/go.mod h1:ceaxUfeHdC40wWswd/P6IGgMaK3YpKi5j83Wpe3EHw8=",
  "github.com/golang/protobuf v1.4.0-rc.1.0.20200221234624-67d41d38c208/go.mod h1:xKAWHe0F5eneWXFV3EuXVDTCmh+JuBKY0li0aMyXATA=",
  "github.com/golang/protobuf v1.4.0-rc.2/go.mod h1:LlEzMj4AhA7rCAGe4KMBDvJI+AwstrUpVNzEA03Pprs=",
  "github.com/golang/protobuf v1.4.0-rc.4.0.20200313231945-b860323f09d0/go.mod h1:WU3c8KckQ9AFe+yFwt9sWVRKCVIyN9cPHBJSNnbL67w=",
  "github.com/golang/protobuf v1.4.0/go.mod h1:jodUvKwWbYaEsadDk5Fwe5c77LiNKVO9IDvqG2KuDX0=",
  "github.com/golang/protobuf v1.4.1/go.mod h1:U8fpvMrcmy5pZrNK1lt4xCsGvpyWQ/VVv6QDs8UjoX8=",
  "github.com/golang/protobuf v1.4.3/go.mod h1:oDoupMAO8OvCJWAcko0GGGIgR6R6ocIYbsSw735rRwI=",
  "github.com/google/go-cmp v0.2.0/go.mod h1:oXzfMopK8JAjlY9xF4vHSVASa0yLyX7SntLO5aqRK0M="
]

/-- go.sum lines 33–48, verbatim. -/
def goSumLines2 : List String := [
  "github.com/google/go-cmp v0.3.0/go.mod h1:8QqcDgzrUqlUb/G2PQTWiueGozuR1884gddMywk6iLU=",
  "github.com/google/go-cmp v0.3.1/go.mod h1:8QqcDgzrUqlUb/G2PQTWiueGozuR1884gddMywk6iLU=",
  "github.com/google/go-cmp v0.4.0/go.mod h1:v8dTdLbMG2kIc/vJvl+f65V22dbkXbowE6jgT/gNBxE=",
  "github.com/google/go-cmp v0.5.0/go.mod h1:v8dTdLbMG2kIc/vJvl+f65V22dbkXbowE6jgT/gNBxE=",
  "github.com/google/go-cmp v0.5.3/go.mod h1:v8dTdLbMG2kIc/vJvl+f65V22dbkXbowE6jgT/gNBxE=",
  "github.com/google/go-cmp v0.6.0 h1:ofyhxvXcZhMsU5ulbFiLKl/XBFqE1GSq7atu8tAmTRI=",
  "github.com/google/go-cmp v0.6.0/go.mod h1:17dUlkBOakJ0+DkrSSNjCkIjxS6bF9zb3elmeNGIjoY=",
  "github.com/google/s2a-go v0.1.8 h1:zZDs9gcbt9ZPLV0ndSyQk6Kacx2g/X+SKYovpnz3SMM=",
  "github.com/google/s2a-go v0.1.8/go.mod h1:6iNWHTpQ+nfNRN5E00MSdfDwVesa8hhS32PhPO8deJA=",
  "github.com/google/uuid v1.1.2/go.mod h1:TIyPZe4MgqvfeYDBFedMoGGpEw/LqOeaOT+nhxU+yHo=",
  "github.com/google/uuid v1.6.0 h1:NIvaJDMOsjHA8n1jAhLSgzrAzy1Hgr+hNrb57e+94F0=",
  "github.com/google/uuid v1.6.0/go.mod h1:TIyPZe4MgqvfeYDBFedMoGGpEw/LqOeaOT+nhxU+yHo=",
  "github.com/googleapis/enterprise-certificate-proxy v0.3.4 h1:XYIDZApgAnrN1c855gTgghdIA6Stxb52D5RnLI1SLyw=",
  "github.com/googleapis/enterprise-certificate-proxy v0.3.4/go.mod h1:YKe7cfqYXjKGpGvmSg28/fFvhNzinZQm8DGnaburhGA=",
  "github.com/gorilla/websocket v1.5.3 h1:saDtZ6Pbx/0u+bgYQ3q96pZgCzfhKXGPqt7kZ72aNNg=",
  "github.com/gorilla/websocket v1.5.3/go.mod h1:YR8l580nyteQvAITg2hZ9XVh4b55+EU/adAjf1fMHhE="
]

/-- go.sum lines 49–64, verbatim. -/
def goSumLines3 : List String := [
  "github.com/pmezard/go-difflib v1.0.0/go.mod h1:iKH77koFhYxTK1pcRnkKkqfTogsbg7gZNVY4sRDYZ/4=",
  "github.com/prometheus/client_model v0.0.0-20190812154241-14fe0d1b01d4/go.mod h1:xMI15A0UPsDsEKsMN9yxemIoYk6Tm2C1GtYGdfGttqA=",
  "github.com/stretchr/objx v0.1.0/go.mod h1:HFkY916IF+rwdDfMAkV7OtwuqBVzrE8GR6GFx+wExME=",
  "github.com/stretchr/objx v0.4.0/go.mod h1:YvHI0jy2hoMjB+UWwv71VJQ9isScKT/TqJzVSSt89Yw=",
  "github.com/stretchr/objx v0.5.0/go.mod h1:Yh+to48EsGEfYuaHDzXPcE3xhTkx73EhmCGUpEOglKo=",
  "github.com/stretchr/testify v1.7.1/go.mod h1:6Fq8oRcR53rry900zMqJjRRixrwX3KX962/h/Wwjteg=",
  "github.com/stretchr/testify v1.8.0/go.mod h1:yNjHg4UonilssWZ8iaSj1OCr/vHnekPRkoO+kdMU+MU=",
  "github.com/stretchr/testify v1.8.1/go.mod h1:w2LPCIKwWwSfY2zedu0+kehJoqGctiVI29o6fzry7u4=",
  "go.opencensus.io v0.24.0 h1:y73uSU6J157QMP2kn2r30vwW1A2W2WFwSCGnAVxeaD0=",
  "go.opencensus.io v0.24.0/go.mod h1:vNK8G9p7aAivkbmorf4v+7Hgx+Zs0yY+0fOtgBfjQKo=",
  "golang.org/x/crypto v0.0.0-20190308221718-c2843e01d9a2/go.mod h1:djNgcEr1/C05ACkg1iLfiJU5Ep61QUkGW8qpdssI0+w=",
  "golang.org/x/crypto v0.0.0-20200622213623-75b288015ac9/go.mod h1:LzIPMQfyMNhhGPhUkYOs5KpL4U8rLKemX1yGLhDgUto=",
  "golang.org/x/crypto v0.27.0 h1:GXm2NjJrPaiv/h1tb2UH8QfgC/hOf/+z0p6PT8o1w7A=",
  "golang.org/x/crypto v0.27.0/go.mod h1:1Xngt8kV6Dvbssa53Ziq6Eqn0HqbZi5Z6R0ZpwQzt70=",
  "golang.org/x/exp v0.0.0-20190121172915-509febef88a4/go.mod h1:CJ0aWSM057203Lf6IL+f9T1iT9GByDxfZKAQTCR3kQA=",
  "golang.org/x/lint v0.0.0-20181026193005-c67002cb31c3/go.mod h1:UVdnD1Gm6xHRNCYTkRU2/jEulfH38KcIWyp/GAMgvoE="
]

/-- go.sum lines 65–80, verbatim. -/
def goSumLines4 : List String := [
  "golang.org/x/lint v0.0.0-20190227174305-5b3e6a55c961/go.mod h1:wehouNa3lNwaWXcvxsM5YxQ5yQlVC4a0KAMCusXpPoU=",
  "golang.org/x/lint v0.0.0-20190313153728-d0100b6bd8b3/go.mod h1:6SW0HCj/g11FgYtHlgUYUwCkIfeOF89ocIRzGO/8vkc=",
  "golang.org/x/net v0.0.0-20180724234803-3673e40ba225/go.mod h1:mL1N/T3taQHkDXs73rZJwtUhF3w3ftmwwsq0BUmARs4=",
  "golang.org/x/net v0.0.0-20180826012351-8a410e7b638d/go.mod h1:mL1N/T3taQHkDXs73rZJwtUhF3w3ftmwwsq0BUmARs4=",
  "golang.org/x/net v0.0.0-20190213061140-3a22650c66bd/go.mod h1:mL1N/T3taQHkDXs73rZJwtUhF3w3ftmwwsq0BUmARs4=",
  "golang.org/x/net v0.0.0-20190311183353-d8887717615a/go.mod h1:t9HGtf8HONx5eT2rtn7q6eTqICYqUVnKs3thJo3Qplg=",
  "golang.org/x/net v0.0.0-20190404232315-eb5bcb51f2a3/go.mod h1:t9HGtf8HONx5eT2rtn7q6eTqICYqUVnKs3thJo3Qplg=",
  "golang.org/x/net v0.0.0-20201110031124-69a78807bb2b/go.mod h1:sp8m0HH+o8qH0wwXwYZr8TS3Oi6o0r6Gce1SSxlDquU=",
  "golang.org/x/net v0.29.0 h1:5ORfpBpCs4HzDYoodCDBbwHzdR5UrLBZ3sOnUJmFoHo=",
  "golang.org/x/net v0.29.0/go.mod h1:gLkgy8jTGERgjzMic6DS9+SP0ajcu6Xu3Orq/SpETg0=",
  "golang.org/x/oauth2 v0.0.0-20180821212333-d2e6202438be/go.mod h1:N/0e6XlmueqKjAGxoOufVs8QHGRruUQn6yWY3a++T0U=",
  "golang.org/x/sync v0.0.0-20180314180146-1d60e4601c6f/go.mod h1:RxMgew5VJxzue5/jJTE5uejpjVlOe/izrB70Jof72aM=",
  "golang.org/x/sync v0.0.0-20181108010431-42b317875d0f/go.mod h1:RxMgew5VJxzue5/jJTE5uejpjVlOe/izrB70Jof72aM=",
  "golang.org/x/sync v0.0.0-20190423024810-112230192c58/go.mod h1:RxMgew5VJxzue5/jJTE5uejpjVlOe/izrB70Jof72aM=",
  "golang.org/x/sync v0.8.0 h1:3NFvSEYkUoMifnESzZl15y791HH1qU2xm6eCJU5ZPXQ=",
  "golang.org/x/sync v0.8.0/go.mod h1:Czt+wKu1gCyEFDUtn0jG5QVvpJ6rzVqr5aXyt9drQfk="
]

/-- go.sum lines 81–96, verbatim. -/
def goSumLines5 : List String := [
  "golang.org/x/sys v0.0.0-20180830151530-49385e6e1522/go.mod h1:STP8DvDyc/dI5b8T5hshtkjS+E42TnysNCUPdjciGhY=",
  "golang.org/x/sys v0.0.0-20190215142949-d0b11bdaac8a/go.mod h1:STP8DvDyc/dI5b8T5hshtkjS+E42TnysNCUPdjciGhY=",
  "golang.org/x/sys v0.0.0-20190412213103-97732733099d/go.mod h1:h1NjWce9XRLGQEsW7wpKNCjG9DtNlClVuFLEZdDNbEs=",
  "golang.org/x/sys v0.0.0-20200930185726-fdedc70b468f/go.mod h1:h1NjWce9XRLGQEsW7wpKNCjG9DtNlClVuFLEZdDNbEs=",
  "golang.org/x/sys v0.25.0 h1:r+8e+loiHxRqhXVl6ML1nO3l1+oFoWbnlu2Ehimmi34=",
  "golang.org/x/sys v0.25.0/go.mod h1:/VUhepiaJMQUp4+oa/7Zr1D23ma6VTLIYjOOTFZPUcA=",
  "golang.org/x/text v0.3.0/go.mod h1:NqM8EUOU14njkJ3fqMW+pc6Ldnwhi/IjpwHt7yyuwOQ=",
  "golang.org/x/text v0.3.3/go.mod h1:5Zoc/QRtKVWzQhOtBMvqHzDpF6irO9z98xDceosuGiQ=",
  "golang.org/x/text v0.18.0 h1:XvMDiNzPAl0jr17s6W9lcaIhGUfUORdGCNsuLmPG224=",
  "golang.org/x/text v0.18.0/go.mod h1:BuEKDfySbSR4drPmRPG/7iBdf8hvFMuRexcpahXilzY=",
  "golang.org/x/tools v0.0.0-20180917221912-90fa682c2a6e/go.mod h1:n7NCudcB/nEzxVGmLbDWY5pfWTLqBcC2KZ6jyYvM4mQ=",
  "golang.org/x/tools v0.0.0-20190114222345-bf090417da8b/go.mod h1:n7NCudcB/nEzxVGmLbDWY5pfWTLqBcC2KZ6jyYvM4mQ=",
  "golang.org/x/tools v0.0.0-20190226205152-f727befe758c/go.mod h1:9Yl7xja0Znq3iFh3HoIrodX9oNMXvdceNzlUR8zjMvY=",
  "golang.org/x/tools v0.0.0-20190311212946-11955173bddd/go.mod h1:LCzVGOaR6xXOjkQ3onu1FJEFr0SW1gC7cKk1uF8kGRs=",
  "golang.org/x/tools v0.0.0-20190524140312-2c0ae7006135/go.mod h1:RgjU9mgBXZiqYHBnxXauZ1Gv1EHHAz9KjViQ78xBX0Q=",
  "golang.org/x/xerrors v0.0.0-20191204190536-9bdfabe68543/go.mod h1:I/5z698sn9Ka8TeJc9MKroUUfqBBauWjQqLJ2OPfmY0="
]

/-- go.sum lines 97–112, verbatim. -/
def goSumLines6 : List String := [
  "google.golang.org/appengine v1.1.0/go.mod h1:EbEs0AVv82hx2wNQdGPgUI5lhzA/G0D9YwlJXL52JkM=",
  "google.golang.org/appengine v1.4.0/go.mod h1:xpcJRLb0r/rnEns0DIKYYv+WjYCduHsrkT7/EB5XEv4=",
  "google.golang.org/genai v1.6.0 h1:aG0J3QF/Ad2GsjHvY8LjRp9hiDl4hvLJN98YwkLDqFE=",
  "google.golang.org/genai v1.6.0/go.mod h1:TyfOKRz/QyCaj6f/ZDt505x+YreXnY40l2I6k8TvgqY=",
  "google.golang.org/genproto v0.0.0-20180817151627-c66870c02cf8/go.mod h1:JiN7NxoALGmiZfu7CAH4rXhgtRTLTxftemlI0sWmxmc=",
  "google.golang.org/genproto v0.0.0-20190819201941-24fa4b261c55/go.mod h1:DMBHOl98Agz4BDEuKkezgsaosCRResVns1a3J2ZsMNc=",
  "google.golang.org/genproto v0.0.0-20200526211855-cb27e3aa2013/go.mod h1:NbSheEEYHJ7i3ixzK3sjbqSGDJWnxyFXZblF3eUsNvo=",
  "google.golang.org/genproto/googleapis/rpc v0.0.0-20240903143218-8af14fe29dc1 h1:pPJltXNxVzT4pK9yD8vR9X75DaWYYmLGMsEvBfFQZzQ=",
  "google.golang.org/genproto/googleapis/rpc v0.0.0-20240903143218-8af14fe29dc1/go.mod h1:UqMtugtsSgubUsoxbuAoiCXvqvErP7Gf0so0mK9tHxU=",
  "google.golang.org/grpc v1.19.0/go.mod h1:mqu4LbDTu4XGKhr4mRzUsmM4RtVoemTSY81AxZiDr8c=",
  "google.golang.org/grpc v1.23.0/go.mod h1:Y5yQAOtifL1yxbo5wqy6BxZv8vAUGQwXBOALyacEbxg=",
  "google.golang.org/grpc v1.25.1/go.mod h1:c3i+UQWmh7LiEpx4sFZnkU36qjEYZ0imhYfXVyQciAY=",
  "google.golang.org/grpc v1.27.0/go.mod h1:qbnxyOmOxrQa7FizSgH+ReBfzJrCY1pSN7KXBS8abTk=",
  "google.golang.org/grpc v1.33.2/go.mod h1:JMHMWHQWaTccqQQlmk3MJZS+GWXOdAesneDmEnv2fbc=",
  "google.golang.org/grpc v1.66.2 h1:3QdXkuq3Bkh7w+ywLdLvM56cmGvQHUMZpiCzt6Rqaoo=",
  "google.golang.org/grpc v1.66.2/go.mod h1:s3/l6xSSCURdVfAnL+TqCNMyTDAGN6+lZeVxnZR128Y="
]

/-- go.sum lines 113–128, verbatim. -/
def goSumLines7 : List String := [
  "google.golang.org/protobuf v0.0.0-20200109180630-ec00e32a8dfd/go.mod h1:DFci5gLYBciE7Vtevhsrf46CRTquxDuWsQurQQe4oz8=",
  "google.golang.org/protobuf v0.0.0-20200221191635-4d8936d0db64/go.mod h1:kwYJMbMJ01Woi6D6+Kah6886xMZcty6N08ah7+eCXa0=",
  "google.golang.org/protobuf v0.0.0-20200228230310-ab0ca4ff8a60/go.mod h1:cfTl7dwQJ+fmap5saPgwCLgHXTUD7jkjRqWcaiX5VyM=",
  "google.golang.org/protobuf v1.20.1-0.20200309200217-e05f789c0967/go.mod h1:A+miEFZTKqfCUM6K7xSMQL9OKL/b6hQv+e19PK+JZNE=",
  "google.golang.org/protobuf v1.21.0/go.mod h1:47Nbq4nVaFHyn7ilMalzfO3qCViNmqZ2kzikPIcrTAo=",
  "google.golang.org/protobuf v1.22.0/go.mod h1:EGpADcykh3NcUnDUJcl1+ZksZNG86OlYog2l/sGQquU=",
  "google.golang.org/protobuf v1.23.0/go.mod h1:EGpADcykh3NcUnDUJcl1+ZksZNG86OlYog2l/sGQquU=",
  "google.golang.org/protobuf v1.23.1-0.20200526195155-81db48ad09cc/go.mod h1:EGpADcykh3NcUnDUJcl1+ZksZNG86OlYog2l/sGQquU=",
  "google.golang.org/protobuf v1.25.0/go.mod h1:9JNX74DMeImyA3h4bdi1ymwjUzf21/xIlbajtzgsN7c=",
  "google.golang.org/protobuf v1.34.2 h1:6xV6lTsCfpGD21XK49h7MhtcApnLqkfYgPcdHftf6hg=",
  "google.golang.org/protobuf v1.34.2/go.mod h1:qYOHts0dSfpeUzUFpOMr/WGzszTmLH+DiWniOlNbLDw=",
  "gopkg.in/check.v1 v0.0.0-20161208181325-20d25e280405/go.mod h1:Co6ibVJAznAaIkqp8huTwlJQCZ016jof/cbN4VW5Yz0=",
  "gopkg.in/yaml.v3 v3.0.0-20200313102051-9f266ea9e77c/go.mod h1:K4uyk7z7BCEPqu6E+C64Yfv1cQ7kz7rIZviUmN+EgEM=",
  "gopkg.in/yaml.v3 v3.0.1/go.mod h1:K4uyk7z7BCEPqu6E+C64Yfv1cQ7kz7rIZviUmN+EgEM=",
  "honnef.co/go/tools v0.0.0-20190102054323-c2f93a96b099/go.mod h1:rf3lG4BRIbNafJWhAfAdb/ePZxsR/4RtNHQocxwk9r4=",
  "honnef.co/go/tools v0.0.0-20190523083050-ea95bdfd59fc/go.mod h1:rf3lG4BRIbNafJWhAfAdb/ePZxsR/4RtNHQocxwk9r4="
]

/-- The 128 entries of go.sum, in file order. -/
def goSum : List Entry :=
  goSum0 ++ goSum1 ++ goSum2 ++ goSum3 ++ goSum4 ++ goSum5 ++ goSum6 ++ goSum7

/-- The 128 lines of go.sum, verbatim. -/
def goSumLines : List String :=
  goSumLines0 ++ goSumLines1 ++ goSumLines2 ++ goSumLines3 ++ goSumLines4 ++ goSumLines5 ++
    goSumLines6 ++ goSumLines7

/-- Entries that hash module content: the versions actually built. -/
def selected : List Entry := goSum.filter (fun e => e.kind == .zip)

-- § G1 line format

/-- G1a: every line has exactly three fields. -/
theorem g1_three_fields (e : Entry) : e.fields.length = 3 := rfl

/-- G1b: the third field always carries the `h1:` algorithm tag. -/
theorem g1_h1_tag (e : Entry) : e.fields[2]? = some ("h1:" ++ e.digest) := rfl

/-- G1c, lines 1–16: the encoded entries reproduce the file. -/
theorem g1_render_block0 : goSum0.map Entry.render = goSumLines0 := by decide +kernel

/-- G1c, lines 17–32: the encoded entries reproduce the file. -/
theorem g1_render_block1 : goSum1.map Entry.render = goSumLines1 := by decide +kernel

/-- G1c, lines 33–48: the encoded entries reproduce the file. -/
theorem g1_render_block2 : goSum2.map Entry.render = goSumLines2 := by decide +kernel

/-- G1c, lines 49–64: the encoded entries reproduce the file. -/
theorem g1_render_block3 : goSum3.map Entry.render = goSumLines3 := by decide +kernel

/-- G1c, lines 65–80: the encoded entries reproduce the file. -/
theorem g1_render_block4 : goSum4.map Entry.render = goSumLines4 := by decide +kernel

/-- G1c, lines 81–96: the encoded entries reproduce the file. -/
theorem g1_render_block5 : goSum5.map Entry.render = goSumLines5 := by decide +kernel

/-- G1c, lines 97–112: the encoded entries reproduce the file. -/
theorem g1_render_block6 : goSum6.map Entry.render = goSumLines6 := by decide +kernel

/-- G1c, lines 113–128: the encoded entries reproduce the file. -/
theorem g1_render_block7 : goSum7.map Entry.render = goSumLines7 := by decide +kernel

/-- G1c: the encoded entries reproduce all 128 lines of the file. -/
theorem g1_render_is_file : goSum.map Entry.render = goSumLines := by
  simp only [goSum, goSumLines, List.map_append, g1_render_block0, g1_render_block1,
    g1_render_block2, g1_render_block3, g1_render_block4, g1_render_block5, g1_render_block6,
    g1_render_block7]

-- § G2 kinds

/-- G2: the kind is recovered from the version suffix. -/
theorem g2_kind_roundtrip (k : Kind) : Kind.ofSuffix k.suffix = k := by
  cases k <;> decide

-- § G3 hash shape

/-- G3a: a 32-byte SHA-256 digest is 44 base64 characters with one padding `=`. -/
theorem g3_sha256_base64 : base64Len 32 = 44 ∧ base64Pad 32 = 1 := by decide

/-- G3b: every digest in the file is 44 bytes of (single-byte, ASCII) base64 text. -/
theorem g3_digest_length : goSum.all (fun e => e.digest.utf8ByteSize == base64Len 32) = true := by
  decide +kernel

/-- G3c: every digest ends in exactly one `=`. -/
theorem g3_digest_padding :
    goSum.all (fun e => e.digest.endsWith "=" && !e.digest.endsWith "==") = true := by
  decide +kernel

-- § G4 size

/-- G4: 128 entries, 43 module paths, 19 module-content hashes. -/
theorem g4_counts :
    goSum.length = 128 ∧ (goSum.map Entry.path).eraseDups.length = 43 ∧ selected.length = 19 := by
  decide +kernel

-- § G5 companions

/-- G5: each module-content hash has the go.mod hash of the same version beside it. -/
theorem g5_gomod_companion :
    selected.all (fun z => goSum.any (fun g =>
      g.path == z.path && g.version == z.version && g.kind == .gomod)) = true := by
  decide +kernel

-- § G6 one selected version

/-- G6: no module path has two module-content hashes. -/
theorem g6_one_version_per_path : (selected.map Entry.path).Nodup := by decide +kernel

-- § G7 uniqueness

/-- G7: no entry appears twice. -/
theorem g7_no_duplicates : goSum.Nodup := by decide +kernel

-- § G8 ordering

/-- G8: entries are ordered by module path. -/
theorem g8_sorted_by_path : (goSum.map Entry.path).Pairwise (fun a b => a ≤ b) := by
  decide +kernel

-- § G9 direct imports

/-- G9: the source's external imports are pinned by content hash. -/
theorem g9_direct_imports_pinned :
    selected.any (fun e => e.path == "github.com/google/uuid" && e.version == "v1.6.0") = true ∧
      selected.any (fun e => e.path == "google.golang.org/genai" && e.version == "v1.6.0") = true := by
  decide +kernel

-- § G10 main module

/-- G10: the main module is not listed in its own checksum file. -/
theorem g10_main_module_absent : goSum.all (fun e => e.path != "github.com/google/adk-go") = true := by
  decide +kernel

end EinsteinOS.GoModuleChecksums




[LIGHT FILES — structure only, no LAYER 1a/1b]
  event/event.go (33 lines)
  adk.go (4 lines)
  .github/workflows/go.yml (29 lines)
  go.mod (28 lines)
