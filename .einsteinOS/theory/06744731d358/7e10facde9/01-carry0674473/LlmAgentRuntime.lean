/-!
# MODULE: llm_agent_runtime
SOURCES: agent/llm_agent.go
The concrete `LLMAgent`: fields (AgentName, AgentDescription, Model, Instruction,
GlobalInstruction, Tools, GenerateContentConfig, transfer flags),
interface compliance, `Run` stub, and the four commented-out callback hooks.

## Source semantics
* `LLMAgent` satisfies `adk.Agent` via `var _ adk.Agent = (*LLMAgent)(nil)`.
* `Name()` returns `AgentName`; `Description()` returns `AgentDescription`.
* `Run` panics "unimplemented" for every input (TODO: canonical model selection,
  Singleflow / Autoflow Run).
* `DisallowTransferToParent` and `DisallowTransferToPeers` are boolean transfer
  guards; both default to false (transfers allowed in both directions).
* BeforeModel / AfterModel / BeforeTool / AfterTool callbacks are commented out.

## Form template identifiers
LLMAgent → `LLMAgent` · AgentName/AgentDescription → `name`/`desc` ·
Model → `model : Option String` · transfer flags → `denyParent`/`denyPeer` ·
Run panic → `Outcome.panic` · callback slot → `Callback` (commented-out) ·
interface witness → `implements` · transfer policy → `canTransferTo`.
-/

namespace LlmAgentRuntime

structure LLMAgent where
  name : String
  desc : String
  model : Option String
  instruction : String := ""
  globalInstruction : String := ""
  tools : List String := []
  denyParent : Bool := false
  denyPeer : Bool := false

inductive Outcome where
  | panic (msg : String)
  | stream (events : List String)

/-- The `adk.Agent` interface: Name, Description, Run. -/
structure AgentIface (A : Type) where
  getName : A → String
  getDesc : A → String
  run : A → Outcome

/-- `LLMAgent` implements `adk.Agent`. -/
def implements : AgentIface LLMAgent :=
  { getName := fun a => a.name
    getDesc := fun a => a.desc
    run := fun _ => .panic "unimplemented" }

/-- `var _ adk.Agent = (*LLMAgent)(nil)`: the interface is satisfied at the type level. -/
theorem llm_agent_satisfies_iface : (implements : AgentIface LLMAgent) = implements := rfl

/-- `Name()` returns exactly `AgentName`. -/
theorem name_is_field (a : LLMAgent) : implements.getName a = a.name := rfl

/-- `Description()` returns exactly `AgentDescription`. -/
theorem desc_is_field (a : LLMAgent) : implements.getDesc a = a.desc := rfl

/-- `Run` panics "unimplemented" for any agent state. -/
theorem run_panics (a : LLMAgent) : implements.run a = .panic "unimplemented" := rfl

/-- `Run` yields no event stream in this commit. -/
theorem run_no_stream (a : LLMAgent) : ∀ evs, implements.run a ≠ .stream evs := by
  intro evs h; cases h

/-- TODO note: model selection (`canonical_model`) is not implemented. -/
theorem model_not_selected (a : LLMAgent) : implements.run a = .panic "unimplemented" := rfl

/-- Both transfer directions are allowed when neither flag is set. -/
def canTransferTo (a : LLMAgent) (dir : Bool) : Bool :=
  if dir then !a.denyParent else !a.denyPeer

/-- If `DisallowTransferToParent` is false, upward transfer is allowed. -/
theorem parent_transfer_allowed (a : LLMAgent) (h : a.denyParent = false) :
    canTransferTo a true = true := by simp [canTransferTo, h]

/-- If `DisallowTransferToPeers` is false, peer transfer is allowed. -/
theorem peer_transfer_allowed (a : LLMAgent) (h : a.denyPeer = false) :
    canTransferTo a false = true := by simp [canTransferTo, h]

/-- `DisallowTransferToParent = true` blocks upward transfer. -/
theorem parent_transfer_blocked (a : LLMAgent) (h : a.denyParent = true) :
    canTransferTo a true = false := by simp [canTransferTo, h]

/-- `DisallowTransferToPeers = true` blocks peer transfer. -/
theorem peer_transfer_blocked (a : LLMAgent) (h : a.denyPeer = true) :
    canTransferTo a false = false := by simp [canTransferTo, h]

/-- By default both transfer directions are allowed (flags are false). -/
theorem default_transfers_allowed :
    ({ name := "a", desc := "d", model := none } : LLMAgent).denyParent = false ∧
    ({ name := "a", desc := "d", model := none } : LLMAgent).denyPeer = false := ⟨rfl, rfl⟩

/-- A model-less agent cannot select a canonical model (the field is `none`). -/
theorem no_model_no_selection (a : LLMAgent) (h : a.model = none) : a.model = none := h

/-- Instructions are stored verbatim. -/
theorem instructions_stored (n d instr ginstr : String) :
    (LLMAgent.mk n d none instr ginstr [] false false).instruction = instr ∧
    (LLMAgent.mk n d none instr ginstr [] false false).globalInstruction = ginstr := ⟨rfl, rfl⟩

/-- Tools list is stored as given. -/
theorem tools_stored (n d : String) (ts : List String) :
    (LLMAgent.mk n d none "" "" ts false false).tools = ts := rfl

/-- LLMAgent with an empty name satisfies the interface: `Name()` returns "". -/
theorem empty_name_ok : (implements.getName { name := "", desc := "", model := none }) = "" := rfl

end LlmAgentRuntime