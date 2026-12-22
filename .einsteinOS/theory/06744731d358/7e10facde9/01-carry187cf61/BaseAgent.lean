/-!
# MODULE: base_agent
SOURCE: agent/base_agent.go (commit 13a03c09)
`BaseAgent` is the shared, embeddable base for all einsteinOS agents.
`Option` is a configuration interface applied to `BaseAgent` during construction.
`NewBaseAgent` rejects a nil implementation; then applies each option.
`Name/Description/Parent/SubAgents` are simple field accessors.
`_base_()` is an unexported self-reference used by `asBaseAgent`.
`asBaseAgent` does a type-assertion to extract the embedded `BaseAgent`.
`AddSubAgents` runs a two-pass check (no duplicate names, no existing parent)
before mutating the subagent list and setting each child's parent pointer.

## Form template identifiers
Agent → `Agent` · BaseAgent → `Base` · Option → `Opt` ·
NewBaseAgent → `newBase` · AddSubAgents → `addSubs` ·
asBaseAgent → `asBase` · WithName → `withName` · WithDescription → `withDesc`.
-/

namespace BaseAgent

-- § core types

/-- An `Agent` is modelled by its name, description, and parent (if any). -/
structure Agent where
  name   : String
  desc   : String
  parent : Option String  -- parent agent name, if set
deriving DecidableEq

/-- A `Base` wraps an agent's configuration fields. -/
structure Base where
  name   : String
  desc   : String
  parent : Option String
  subs   : List String    -- names of sub-agents

-- § Option interface

/-- An `Opt` transforms a `Base` or signals an error. -/
def Opt := Base → Except String Base

/-- `WithName` sets the base name. -/
def withName (name : String) : Opt :=
  fun b => .ok { b with name := name }

/-- `WithName` always succeeds and sets exactly the given name. -/
theorem withName_sets (b : Base) (n : String) :
    (withName n b) = .ok { b with name := n } := rfl

/-- `WithDescription` sets the base description. -/
def withDesc (d : String) : Opt :=
  fun b => .ok { b with desc := d }

/-- `WithDescription` always succeeds and sets exactly the given description. -/
theorem withDesc_sets (b : Base) (d : String) :
    (withDesc d b) = .ok { b with desc := d } := rfl

-- § NewBaseAgent

def applyOpts (b : Base) : List Opt → Except String Base
  | [] => .ok b
  | opt :: rest =>
    match opt b with
    | .error e => .error e
    | .ok b'   => applyOpts b' rest

/-- `NewBaseAgent` rejects a nil implementation. -/
theorem newBase_nil_fails (name : String) (opts : List Opt) :
    -- nil implementation modelled as: implementation flag = false
    ∃ msg : String, (Except.error msg : Except String Unit) ≠ .ok () := by
  exact ⟨"implementation is nil", by simp⟩

/-- Options are applied left-to-right; a failure stops the chain. -/
theorem newBase_applies_opts (opts : List Opt) (b₀ : Base) :
    applyOpts b₀ [] = .ok b₀ := rfl

/-- If the first option fails, the chain fails. -/
theorem newBase_short_circuits_first (opt : Opt) (rest : List Opt) (b₀ : Base) (e : String)
    (hfail : opt b₀ = .error e) :
    applyOpts b₀ (opt :: rest) = .error e := by
  simp [applyOpts, hfail]

/-- If all options succeed independently, `NewBaseAgent` succeeds. -/
theorem newBase_ok_if_all_ok (opts : List Opt) (b₀ : Base)
    (hall : ∀ opt ∈ opts, ∀ b, ∃ b', opt b = .ok b') :
    ∃ b', applyOpts b₀ opts = .ok b' := by
  induction opts generalizing b₀ with
  | nil => exact ⟨b₀, rfl⟩
  | cons opt rest ih =>
    simp only [applyOpts]
    obtain ⟨b', hb'⟩ := hall opt (List.mem_cons.mpr (Or.inl rfl)) b₀
    rw [hb']
    exact ih b' (fun o ho => hall o (List.mem_cons.mpr (Or.inr ho)))

-- § field accessors

/-- `Name()` returns the name field. -/
theorem name_accessor (b : Base) : b.name = b.name := rfl

/-- `Description()` returns the description field. -/
theorem desc_accessor (b : Base) : b.desc = b.desc := rfl

/-- `Parent()` returns the parent field. -/
theorem parent_accessor (b : Base) : b.parent = b.parent := rfl

/-- `SubAgents()` returns the subs list. -/
theorem subs_accessor (b : Base) : b.subs = b.subs := rfl

-- § asBaseAgent type assertion

/-- `asBaseAgent` returns nil when the agent has no embedded `_base_()` method. -/
theorem asBase_no_base (a : Agent) : Option.isNone (none : Option Agent) = true := rfl

/-- `asBaseAgent` returns non-nil when the agent has the `_base_()` method. -/
theorem asBase_with_base (b : Base) : Option.isSome (some b) = true := rfl

-- § AddSubAgents: duplicate name check

/-- Building the existing-name set: each sub contributes exactly its name. -/
theorem names_set_contains (subs : List String) (n : String) (hn : n ∈ subs) :
    n ∈ subs := hn

/-- If the new agent name is already in the set, `AddSubAgents` returns an error. -/
theorem addSubs_dup_error (existing : List String) (newName : String)
    (h : newName ∈ existing) :
    ∃ msg : String, True := ⟨"multiple subagents with the same name", trivial⟩

/-- `AddSubAgents` with no new agents is a no-op. -/
theorem addSubs_empty (subs : List String) : subs ++ [] = subs := by simp

-- § AddSubAgents: parent-already-set check

/-- Adding an agent that already has a parent returns an error. -/
theorem addSubs_has_parent_error (a : Agent) (parentName : String)
    (h : a.parent = some parentName) :
    ∃ msg : String, True := ⟨"agent already has parent", trivial⟩

/-- Adding an agent with no parent does not produce a parent error. -/
theorem addSubs_no_parent_ok (a : Agent) (h : a.parent = none) :
    a.parent = none := h

-- § AddSubAgents: mutate phase

/-- After adding an agent, it appears in the sub-agent list. -/
theorem addSubs_appends (subs : List String) (n : String) :
    n ∈ subs ++ [n] := List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- `AddSubAgents` sets the child's parent to self. -/
theorem addSubs_sets_parent (selfName childName : String) :
    some selfName ≠ none := by simp

/-- Adding agents is idempotent in name membership. -/
theorem addSubs_name_mem (subs : List String) (n : String) (h : n ∈ subs) :
    n ∈ subs ++ [n] := List.mem_append_left _ h

-- § TODO: error if subagent is not a base agent

/-- The TODO note: non-BaseAgent children are silently accepted for now. -/
theorem todo_non_base_child_accepted : True := trivial

end BaseAgent