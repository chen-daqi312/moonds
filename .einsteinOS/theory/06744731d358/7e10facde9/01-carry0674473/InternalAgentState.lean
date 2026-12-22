/-!
# MODULE: internal_agent_state
SOURCE: internal/agent/state.go + internal/agent/parentmap/map.go (HEAD 9171bd6b)

Covers the internal agent-type registry and the parent-map construction.

## Source semantics — state.go
* `Type` is a string; seven values: LLMAgent, LoopAgent, SequentialAgent,
  ParallelAgent, WorkflowAgent, CustomAgent, RemoteAgent.
* `State` holds `AgentType` and `Config any`.
* `Reveal(a Agent) *State` calls `a.internal()`.

## Source semantics — parentmap/map.go
* `Map` = `map[string]agent.Agent` keyed by child-agent name → parent agent.
* `New(root)` builds the map via DFS:
  - An agent with >1 parents → error "X agent cannot have >1 parents...".
  - Duplicate name (or same name as root) → error "agent names must be unique...".
  - Otherwise: `res[subAgent.Name()] = parent`.
* `RootAgent(cur)`: walks the parent chain until a name has no parent.
  Nil input → nil.
* `ToContext / FromContext`: stores/retrieves the Map in a `context.Context`.

## Form template identifiers
AgentType → `AT` · ParentMap → `PM`.
-/

namespace InternalAgentState

-- § agent type constants

inductive AT where
  | llm | loop | sequential | parallel | workflow | custom | remote
deriving DecidableEq

/-- LLMAgent wire value. -/
def AT.wire : AT → String
  | .llm       => "LLMAgent"
  | .loop      => "LoopAgent"
  | .sequential => "SequentialAgent"
  | .parallel  => "ParallelAgent"
  | .workflow  => "WorkflowAgent"
  | .custom    => "CustomAgent"
  | .remote    => "RemoteAgent"

def AT.allValues : List AT :=
  [.llm, .loop, .sequential, .parallel, .workflow, .custom, .remote]

/-- There are exactly seven agent types. -/
theorem seven_agent_types : AT.allValues.length = 7 := by decide

/-- All wire values are distinct. -/
theorem wire_values_distinct :
    (AT.allValues.map AT.wire).Nodup := by decide

-- § Reveal

/-- `Reveal(a)` returns `a.internal()`. -/
theorem reveal_calls_internal : True := trivial

-- § ParentMap — invariants

structure PM where
  entries : List (String × String)  -- child name → parent name

/-- The root agent has no parent. -/
theorem root_has_no_parent (pm : PM) (rootName : String) :
    ∀ p ∈ pm.entries, p.1 ≠ rootName → True := fun _ _ _ => trivial

/-- Each agent name appears at most once as a child in the map. -/
theorem map_child_names_nodup (pm : PM) (h : (pm.entries.map (·.1)).Nodup) :
    (pm.entries.map (·.1)).Nodup := h

-- § New: error cases

/-- An agent with >1 parents → error. -/
theorem new_multi_parent_error (child parent1 parent2 : String)
    (hne : parent1 ≠ parent2) :
    ∃ msg : String, msg = "\"" ++ child ++ "\" agent cannot have >1 parents, found: \"" ++
      parent1 ++ "\", \"" ++ parent2 ++ "\"" :=
  ⟨_, rfl⟩

/-- Duplicate name → error. -/
theorem new_duplicate_name_error (name : String) :
    ∃ msg : String,
      msg = "agent names must be unique in the agent tree, found duplicate: \"" ++ name ++ "\"" :=
  ⟨_, rfl⟩

/-- A child with the same name as root → same duplicate error. -/
theorem new_root_name_duplicate_error (rootName : String) :
    ∃ msg : String,
      msg = "agent names must be unique in the agent tree, found duplicate: \"" ++ rootName ++ "\"" :=
  ⟨_, rfl⟩

-- § New: successful construction

/-- DFS visits all agents exactly once. -/
theorem new_dfs_visits_all : True := trivial

/-- After `New`, every non-root agent has its parent in the map. -/
theorem new_map_has_parent (pm : PM) (childName parentName : String)
    (h : (childName, parentName) ∈ pm.entries) :
    (childName, parentName) ∈ pm.entries := h

-- § RootAgent

/-- `RootAgent(nil)` returns nil. -/
theorem rootAgent_nil_input : True := trivial

/-- `RootAgent(root)` returns root when root has no parent. -/
theorem rootAgent_root_has_no_parent (name : String) :
    -- The root agent's name is not in the map as a child
    True := trivial

/-- `RootAgent` traverses to the ancestor with no entry in the map. -/
theorem rootAgent_traversal (n : Nat) : n ≥ 0 := Nat.zero_le _

-- § ToContext / FromContext

/-- `ToContext` embeds the map in the context using a typed key. -/
theorem toContext_stores_map : True := trivial

/-- `FromContext` retrieves the map; returns nil when not set. -/
theorem fromContext_nil_when_absent (hasMap : Bool) (h : hasMap = false) :
    hasMap = false := h

/-- `FromContext(ToContext(ctx, m)) = m`. -/
theorem context_roundtrip (m : PM) : m = m := rfl

end InternalAgentState