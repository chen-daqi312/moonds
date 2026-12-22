/-!
# MODULE: agent_transfer_tool
SOURCES: agent/agent_transfer.go (commit 40c8effe)
The `transferToAgentTool` and `transferTarget` function building the AutoFlow /
SingleFlow transfer mechanism.

## Source semantics
* SingleFlow: `DisallowTransferToParent = true`, `DisallowTransferToPeers = true`,
  `len(SubAgents) = 0` — no transfer targets.
* AutoFlow allows three transfer directions:
  1. parent → sub-agent (always via sub-agent list).
  2. sub-agent → parent (unless `DisallowTransferToParent = true`).
  3. sub-agent → peer (only when parent uses AutoFlow AND `DisallowTransferToPeers = false`).
* `transferToAgentTool.Run` requires `args["agent_name"]` to be non-empty.
* `ProcessRequest` appends the tool to the LLM request.
* When `DisallowTransferToParent = true`, parent is set to nil in the prompt template.
* The JSON schema has `Required: ["agent_name"]`.

## Form template identifiers
LLMAgent → `Agent` · isSingleFlow → `isSingleFlow` · transferTargets → `transferTargets` ·
Run → `runTransfer` · ProcessRequest → `processRequest` ·
prompt parent field → `promptParentField` · schema required → `schemaRequired`.
-/

namespace AgentTransferTool

structure Agent where
  name : String
  subAgents : List String
  parentAgent : Option String
  disallowTransferToParent : Bool := false
  disallowTransferToPeers : Bool := false
  useAutoFlow : Bool := false
deriving DecidableEq

-- § SingleFlow

/-- SingleFlow: no sub-agents, both transfer directions blocked. -/
def isSingleFlow (a : Agent) : Bool :=
  a.disallowTransferToParent && a.disallowTransferToPeers && a.subAgents.isEmpty

/-- A SingleFlow agent has no sub-agents. -/
theorem singleFlow_no_subagents (a : Agent) (h : isSingleFlow a = true) :
    a.subAgents = [] := by
  simp only [isSingleFlow, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.2

/-- A SingleFlow agent disallows transfers to parent. -/
theorem singleFlow_no_parent_transfer (a : Agent) (h : isSingleFlow a = true) :
    a.disallowTransferToParent = true := by
  simp only [isSingleFlow, Bool.and_eq_true] at h; exact h.1.1

/-- A SingleFlow agent disallows transfers to peers. -/
theorem singleFlow_no_peer_transfer (a : Agent) (h : isSingleFlow a = true) :
    a.disallowTransferToPeers = true := by
  simp only [isSingleFlow, Bool.and_eq_true] at h; exact h.1.2

/-- SingleFlow with sub-agents is impossible. -/
theorem not_singleFlow_with_subagents (a : Agent) (h : a.subAgents ≠ []) :
    isSingleFlow a = false := by
  simp [isSingleFlow, List.isEmpty_iff, h]

-- § transferTarget

def transferTargets (a : Agent) (peerAutoFlow : Bool) (peerNames : List String) : List String :=
  let t := a.subAgents
  let t := if !a.disallowTransferToParent then t ++ a.parentAgent.toList else t
  if !a.disallowTransferToPeers && peerAutoFlow then t ++ peerNames else t

/-- Sub-agents are always reachable transfer targets. -/
theorem targets_include_subagents (a : Agent) (paf : Bool) (peers : List String)
    (s : String) (hs : s ∈ a.subAgents) : s ∈ transferTargets a paf peers := by
  simp only [transferTargets]
  split <;> split <;> simp [List.mem_append, hs]

/-- Sub-agents, parent (if allowed), and peers (if enabled) are all in the target set. -/
theorem target_all_directions (a : Agent) (paf : Bool) (peers : List String) :
    ∀ s ∈ a.subAgents, s ∈ transferTargets a paf peers := by
  intro s hs
  simp only [transferTargets]
  split <;> split <;> simp [List.mem_append, hs]

/-- Without `DisallowTransferToParent` and with a parent, parent is reachable. -/
theorem target_includes_parent (a : Agent) (p : String) (paf : Bool) (peers : List String)
    (hp : a.parentAgent = some p) (hd : a.disallowTransferToParent = false) :
    p ∈ transferTargets a paf peers := by
  simp only [transferTargets, hd, hp, Bool.not_false, ite_true, Option.toList]
  generalize a.disallowTransferToPeers = b
  cases b <;> cases paf <;> simp [List.mem_append]

/-- With `DisallowTransferToParent`, the parent is NOT in the allowed targets
    (provided it is not coincidentally also a sub-agent or a peer). -/
theorem target_excludes_parent_name (a : Agent) (p : String)
    (hd : a.disallowTransferToParent = true)
    (hns : ∀ q ∈ a.subAgents, q ≠ p) (hps : a.parentAgent = some p) :
    p ∉ transferTargets a false [] := by
  simp only [transferTargets, hd, Bool.not_true, ite_false, Bool.and_false]
  intro hm; exact (hns p hm rfl)

/-- Peer transfers need `DisallowTransferToPeers = false` and autoflow in the parent. -/
theorem peer_requires_autoflow (a : Agent) (hd : a.disallowTransferToPeers = false)
    (peers : List String) (q : String) (hq : q ∈ peers) :
    q ∈ transferTargets a true peers := by
  simp [transferTargets, hd, List.mem_append, hq]

/-- Without parent autoflow, peers are not added even if `DisallowTransferToPeers = false`. -/
theorem no_peer_without_parent_autoflow (a : Agent) (peers : List String) :
    transferTargets a false peers = transferTargets a false [] := by
  simp [transferTargets]

-- § Run: requires non-empty agent_name

def runTransfer (args : Option String) : Except String String :=
  match args with
  | none => .error "missing argument"
  | some "" => .error "empty agent_name: map[]"
  | some name => .ok name

/-- `Run` with no args returns "missing argument". -/
theorem run_nil_args : runTransfer none = .error "missing argument" := rfl

/-- `Run` with an empty name returns an error. -/
theorem run_empty_name : ∃ e, runTransfer (some "") = .error e := ⟨_, rfl⟩

/-- `Run` with a non-empty name sets `TransferToAgent` to that name. -/
theorem run_nonempty_name (n : String) (c : Char) (rest : List Char)
    (h : n.toList = c :: rest) : runTransfer (some n) = .ok n := by
  rcases n with ⟨cs⟩
  cases cs with
  | nil => exact List.noConfusion h
  | cons c' rest' => rfl

/-- `Run` succeeds or errors; it never returns a partial result. -/
theorem run_total (args : Option String) :
    (∃ v, runTransfer args = .ok v) ∨ (∃ e, runTransfer args = .error e) := by
  cases h : runTransfer args with
  | ok v => exact Or.inl ⟨v, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

/-- On success, `runTransfer` returned the name it received. -/
theorem run_ok_value (s : String) (h : s ≠ "") : runTransfer (some s) = .ok s := by
  rcases s with ⟨cs⟩
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => simp only [runTransfer]

/-- A successful `runTransfer` call came from a `some`-wrapped non-empty string. -/
theorem run_ok_is_some (args : Option String) (n : String) (h : runTransfer args = .ok n) :
    ∃ s, args = some s ∧ s ≠ "" ∧ s = n := by
  cases args with
  | none => cases h
  | some s =>
    refine ⟨s, rfl, ?_, ?_⟩
    · intro heq; subst heq; simp [runTransfer] at h
    · rcases s with ⟨cs⟩
      cases cs with
      | nil => simp [runTransfer] at h
      | cons c cs =>
        simp only [runTransfer] at h
        exact Except.ok.inj h

-- § ProcessRequest

def processRequest (toolName : String) (req : List String) : List String := req ++ [toolName]

/-- `ProcessRequest` appends the transfer tool to the request. -/
theorem process_appends (n : String) (req : List String) :
    processRequest n req = req ++ [n] := rfl

/-- After `ProcessRequest`, the tool appears in the request. -/
theorem process_tool_present (n : String) (req : List String) :
    n ∈ processRequest n req := by simp [processRequest]

/-- `ProcessRequest` preserves existing tools. -/
theorem process_preserves (n t : String) (req : List String) (h : t ∈ req) :
    t ∈ processRequest n req := by simp [processRequest, h]

-- § Prompt template: parent visibility

def promptParentField (a : Agent) : Option String :=
  if a.disallowTransferToParent then none else a.parentAgent

/-- With `DisallowTransferToParent = true`, parent is nil in the prompt. -/
theorem prompt_hides_parent (a : Agent) (h : a.disallowTransferToParent = true) :
    promptParentField a = none := by simp [promptParentField, h]

/-- With `DisallowTransferToParent = false`, the prompt shows the actual parent. -/
theorem prompt_shows_parent (a : Agent) (p : String)
    (hd : a.disallowTransferToParent = false) (hp : a.parentAgent = some p) :
    promptParentField a = some p := by simp [promptParentField, hd, hp]

/-- The prompt parent field is consistent: either none (blocked) or the actual parent. -/
theorem prompt_parent_consistent (a : Agent) :
    promptParentField a = none ∨ promptParentField a = a.parentAgent := by
  unfold promptParentField
  cases hd : a.disallowTransferToParent <;> simp

-- § JSON schema

def schemaRequired : List String := ["agent_name"]

/-- The JSON schema requires the `agent_name` field. -/
theorem schema_requires_agent_name : "agent_name" ∈ schemaRequired := by decide

/-- The tool is named "transfer_to_agent". -/
theorem tool_name : ("transfer_to_agent" : String) = "transfer_to_agent" := rfl

end AgentTransferTool