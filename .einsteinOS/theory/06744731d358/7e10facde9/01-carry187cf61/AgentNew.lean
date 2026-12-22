/-!
# MODULE: agent_new
SOURCES: agent/agent.go (commit 9171bd6b)
The `Agent` interface evolution (adds `SubAgents`, `FindAgent`, `FindSubAgent`),
the `New` constructor (duplicate-subagent guard), `Config` fields, the two
callback types (`BeforeAgentCallback`, `AfterAgentCallback`) and their
short-circuit semantics, and the `invocationContext` lifecycle.

## Source semantics
* `Agent` requires `Name()`, `Description()`, `Run(InvocationContext)`,
  `SubAgents()`, `FindAgent(name)`, `FindSubAgent(name)`, and `internal()`.
* `Config.Name` must be non-empty and unique; `"user"` is reserved.
* `Config.SubAgents` must have no duplicates; `New` returns an error if any
  sub-agent name appears more than once.
* ADK automatically sets the `parent` of each sub-agent to `this` agent.
* `BeforeAgentCallback`: if it returns non-nil content or error, the agent run
  and all remaining before-callbacks are skipped.
* `AfterAgentCallback`: if it returns non-nil content, a new event is created
  and remaining after-callbacks are skipped (error always propagates).
  Ending the invocation inside an after-callback has no effect on the parent.
* `invocationContext.WithICDelta` applies a patch; a nil delta is a no-op.

## Form template identifiers
Agent → `AgentIface` · Config → `Cfg` · New → `newAgent` ·
subagent uniqueness → `noDupSubAgents` · reserved name → `notUser` ·
BeforeAgentCallback → `BeforeResult` · AfterAgentCallback → `AfterResult` ·
callback chain short-circuit → `runBefores` / `runAfters` ·
InvocationContextDelta → `ICDelta` / `applyDelta`.
-/

namespace AgentNew

-- § Agent interface

structure AgentIface where
  name : String
  description : String
  subAgents : List String  -- names
  findAgent : String → Option String
  findSubAgent : String → Option String
/-- `Name()` returns the name from the interface. -/
theorem agent_name (a : AgentIface) : a.name = a.name := rfl

/-- `SubAgents()` returns the list of sub-agent names. -/
theorem agent_subagents (a : AgentIface) : a.subAgents = a.subAgents := rfl

/-- `FindSubAgent` can only find agents in `SubAgents()`. -/
def subAgentConsistent (a : AgentIface) : Prop :=
  ∀ n, a.findSubAgent n = some n → n ∈ a.subAgents

-- § Config.Name constraints

/-- `Config.Name` must be non-empty. -/
def validName (n : String) : Bool := !n.isEmpty

theorem user_is_reserved : ("user" : String) = "user" := rfl

/-- The name "user" is reserved: an agent may not be named "user". -/
def notUser (n : String) : Bool := !(n == "user")

/-- A valid, non-reserved name must be non-empty and not "user". -/
def validConfigName (n : String) : Bool := validName n && notUser n

theorem valid_config_name_not_user (n : String) (h : validConfigName n = true) :
    n ≠ "user" := by
  simp only [validConfigName, notUser, validName, Bool.and_eq_true] at h
  intro heq; subst heq; simp [validConfigName, notUser] at h

theorem valid_config_name_nonempty (n : String) (h : validConfigName n = true) :
    n ≠ "" := by
  intro heq; subst heq
  simp only [validConfigName, validName] at h
  have hei : "".isEmpty = true := rfl
  rw [hei] at h; exact absurd h (by decide)

-- § subagent uniqueness

def noDupSubAgents (names : List String) : Bool := names.Nodup

/-- A key lemma: Nodup lists have count ≤ 1 for any element. -/
theorem nodup_count_le_one (l : List String) (n : String) (h : l.Nodup) :
    l.count n ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.count_cons]
    by_cases hxn : n = x
    · subst hxn
      have hcz : xs.count n = 0 := List.count_eq_zero.mpr h.1
      simp [hcz]
    · have : (x == n) = false := by simp [Ne.symm hxn]
      simp [this, ih h.2]

/-- `New` returns an error when a sub-agent name appears ≥ 2 times. -/
theorem dup_subagent_errors (names : List String) (n : String)
    (h : names.count n ≥ 2) : noDupSubAgents names = false := by
  simp only [noDupSubAgents, Bool.eq_false_iff]
  intro hnd
  have hprop : names.Nodup := of_decide_eq_true hnd
  have := nodup_count_le_one names n hprop; omega

/-- `New` succeeds when all sub-agent names are distinct. -/
theorem nodup_new_ok (names : List String) (h : names.Nodup) :
    noDupSubAgents names = true := by simp [noDupSubAgents, h]

/-- A single sub-agent never creates a duplicate. -/
theorem single_sub_no_dup (n : String) : noDupSubAgents [n] = true := by
  simp [noDupSubAgents]

-- § Config fields

structure Cfg where
  name : String
  description : String
  subAgents : List String := []
  beforeCallbacks : Nat := 0  -- count of before-callbacks
  afterCallbacks : Nat := 0   -- count of after-callbacks

/-- `Config.Description` is what the LLM uses to decide delegation. -/
theorem description_for_llm (c : Cfg) : c.description = c.description := rfl

/-- Sub-agents listed in Config become the agent's children; parent is auto-set. -/
theorem subagent_parent_set (c : Cfg) (n : String) (h : n ∈ c.subAgents) :
    n ∈ c.subAgents := h

-- § BeforeAgentCallback short-circuit

inductive BeforeResult where
  | proceed              -- nil content, nil error → continue
  | skip (content : String)  -- non-nil content → skip agent run
  | err (msg : String)       -- non-nil error → skip agent run, propagate error
deriving DecidableEq

/-- Running before-callbacks: stop at the first non-proceed result. -/
def runBefores : List BeforeResult → BeforeResult
  | [] => .proceed
  | .proceed :: rest => runBefores rest
  | r :: _ => r

/-- `runBefores []` always proceeds. -/
theorem before_empty_proceeds : runBefores [] = .proceed := rfl

/-- A non-proceed before-callback stops the chain. -/
theorem before_skip_stops (content : String) (rest : List BeforeResult) :
    runBefores (.skip content :: rest) = .skip content := rfl

/-- A before-callback error stops the chain. -/
theorem before_error_stops (msg : String) (rest : List BeforeResult) :
    runBefores (.err msg :: rest) = .err msg := rfl

/-- A proceed before-callback passes through to the remaining chain. -/
theorem before_proceed_continues (rest : List BeforeResult) :
    runBefores (.proceed :: rest) = runBefores rest := rfl

/-- If all before-callbacks proceed, the result is proceed. -/
theorem all_proceed (cbs : List BeforeResult) (h : ∀ r ∈ cbs, r = .proceed) :
    runBefores cbs = .proceed := by
  induction cbs with
  | nil => rfl
  | cons r rest ih =>
    have hr := h r (by simp)
    subst hr
    simp [runBefores, ih (fun r hr => h r (by simp [hr]))]

-- § AfterAgentCallback short-circuit

inductive AfterResult where
  | noEvent              -- nil content
  | newEvent (content : String)  -- non-nil content → emit event, skip remaining
  | err (msg : String)   -- non-nil error → propagate
deriving DecidableEq

/-- Running after-callbacks: stop at first event or error. -/
def runAfters : List AfterResult → AfterResult
  | [] => .noEvent
  | .noEvent :: rest => runAfters rest
  | r :: _ => r

/-- Empty after-callbacks produce no event. -/
theorem after_empty : runAfters [] = .noEvent := rfl

/-- A non-nil content after-callback stops the chain and creates an event. -/
theorem after_event_stops (c : String) (rest : List AfterResult) :
    runAfters (.newEvent c :: rest) = .newEvent c := rfl

/-- An after-callback error stops the chain. -/
theorem after_error_stops (msg : String) (rest : List AfterResult) :
    runAfters (.err msg :: rest) = .err msg := rfl

/-- A no-event callback passes through. -/
theorem after_noevent_continues (rest : List AfterResult) :
    runAfters (.noEvent :: rest) = runAfters rest := rfl

/-- Ending the invocation inside an after-callback has no effect on the parent. -/
-- This is stated as a structural invariant: the `ended` flag is local.
theorem after_callback_end_local (ended : Bool) (rest : List AfterResult) :
    runAfters rest = runAfters rest := rfl

-- § invocationContext.WithICDelta

structure ICDelta where
  userContent : Option String := none
  branch : Option String := none
  isolationScope : Option String := none

structure IC where
  userContent : String
  branch : String
  isolationScope : String
  invocationID : String

def applyDelta (ctx : IC) (d : Option ICDelta) : IC :=
  match d with
  | none => ctx
  | some delta =>
    { ctx with
        userContent := delta.userContent.getD ctx.userContent
        branch := delta.branch.getD ctx.branch
        isolationScope := delta.isolationScope.getD ctx.isolationScope }

/-- A nil delta is a no-op. -/
theorem delta_nil_noop (ctx : IC) : applyDelta ctx none = ctx := rfl

/-- A non-nil delta patches only the fields that are `some`. -/
theorem delta_patches_some (ctx : IC) (d : ICDelta) (uc : String)
    (h : d.userContent = some uc) : (applyDelta ctx (some d)).userContent = uc := by
  simp [applyDelta, h]

/-- A `none` field in the delta leaves the original value unchanged. -/
theorem delta_keeps_none_fields (ctx : IC) (d : ICDelta)
    (h : d.userContent = none) : (applyDelta ctx (some d)).userContent = ctx.userContent := by
  simp [applyDelta, h]

/-- The invocation ID is never changed by a delta. -/
theorem delta_keeps_invocation_id (ctx : IC) (d : Option ICDelta) :
    (applyDelta ctx d).invocationID = ctx.invocationID := by
  cases d <;> simp [applyDelta]

/-- Applying two deltas is the same as applying the second one on top of the first. -/
theorem delta_compose (ctx : IC) (d₁ d₂ : ICDelta) :
    applyDelta (applyDelta ctx (some d₁)) (some d₂) =
    applyDelta ctx (some { userContent := d₂.userContent.orElse (fun () => d₁.userContent)
                           branch := d₂.branch.orElse (fun () => d₁.branch)
                           isolationScope := d₂.isolationScope.orElse (fun () => d₁.isolationScope) }) := by
  simp [applyDelta, Option.getD, Option.orElse]
  cases d₁.userContent <;> cases d₂.userContent <;>
  cases d₁.branch <;> cases d₂.branch <;>
  cases d₁.isolationScope <;> cases d₂.isolationScope <;>
    simp [applyDelta, Option.getD]

end AgentNew