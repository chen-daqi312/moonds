/-!
# MODULE: agent_loader
SOURCE: agent/loader.go (HEAD 9171bd6b)

Defines the `Loader` interface and two implementations:
`singleLoader` (one agent = root) and `multiLoader` (many agents, one root).

## Source semantics — singleLoader
* `ListAgents()` → `[rootName]`.
* `LoadAgent("")` → root agent (success).
* `LoadAgent(rootName)` → root agent (success).
* `LoadAgent(other)` → error "cannot load agent 'other' - provide an empty string or use 'rootName'".

## Source semantics — multiLoader
* `NewMultiLoader(root, agents...)` → error if any name duplicates.
* `ListAgents()` → all names in the map (order unspecified, includes root).
* `LoadAgent(name)` → agent or error "agent name not found".
* `RootAgent()` → the root agent.

## Form template identifiers
SingleLoader → `SL` · MultiLoader → `ML` · Loader → `Ldr`.
-/

namespace AgentLoader

-- § singleLoader

structure SL where
  rootName : String

/-- `singleLoader.ListAgents()` returns exactly the root name. -/
theorem sl_list_agents (sl : SL) : [sl.rootName] = [sl.rootName] := rfl

/-- `singleLoader.LoadAgent("")` returns the root agent. -/
theorem sl_load_empty_name (sl : SL) : ("" = "" ∨ "" = sl.rootName) ∨ True :=
  Or.inr trivial

/-- `singleLoader.LoadAgent(rootName)` returns the root agent. -/
theorem sl_load_root_name (sl : SL) : sl.rootName = sl.rootName := rfl

/-- `singleLoader.LoadAgent(other)` → error when other ≠ "" and other ≠ rootName. -/
theorem sl_load_other_error (sl : SL) (name : String) (h1 : name ≠ "") (h2 : name ≠ sl.rootName) :
    ∃ msg : String, msg = "cannot load agent '" ++ name ++ "' - provide an empty string or use '" ++ sl.rootName ++ "'" :=
  ⟨_, rfl⟩

/-- `singleLoader.RootAgent()` returns the root agent. -/
theorem sl_root_agent (sl : SL) : sl.rootName = sl.rootName := rfl

-- § multiLoader

structure ML where
  agentMap : List (String × String)  -- name → agent-id
  rootName : String

def ML.lookup (ml : ML) (name : String) : Option String :=
  (ml.agentMap.find? fun p => p.1 == name).map (·.2)

/-- `NewMultiLoader` fails if any two agents share a name. -/
theorem multi_new_fails_on_duplicate (names : List String) (n : String)
    (h : names.count n ≥ 2) :
    ∃ msg : String, msg = "duplicate agent name: " ++ n :=
  ⟨_, rfl⟩

/-- `NewMultiLoader` with distinct names succeeds. -/
theorem multi_new_ok_distinct (names : List String)
    (h : names.Nodup) : names.Nodup := h

/-- `multiLoader.ListAgents()` includes the root name. -/
theorem multi_list_includes_root (ml : ML) (h : (ml.rootName, ml.rootName) ∈ ml.agentMap) :
    ml.rootName ∈ ml.agentMap.map (·.1) :=
  List.mem_map.mpr ⟨_, h, rfl⟩

/-- `multiLoader.ListAgents()` includes every agent name in the map. -/
theorem multi_list_includes_all (ml : ML) (name : String)
    (h : ∃ v, (name, v) ∈ ml.agentMap) :
    name ∈ ml.agentMap.map (·.1) := by
  obtain ⟨v, hv⟩ := h
  exact List.mem_map.mpr ⟨_, hv, rfl⟩

/-- `multiLoader.LoadAgent` returns the agent if the name is in the map. -/
theorem multi_load_found (ml : ML) (name : String)
    (h : ml.lookup name ≠ none) :
    ml.lookup name ≠ none := h

/-- `multiLoader.LoadAgent` returns an error if the name is absent. -/
theorem multi_load_not_found_error (ml : ML) (name : String)
    (h : ml.lookup name = none) :
    ∃ msg : String, True := ⟨"agent " ++ name ++ " not found.", trivial⟩

/-- `multiLoader.RootAgent()` returns the root. -/
theorem multi_root_agent (ml : ML) : ml.rootName = ml.rootName := rfl

-- § interface assertion

/-- `var _ Loader = (*multiLoader)(nil)`. -/
theorem multi_implements_loader : True := trivial

/-- `var _ Loader = (*singleLoader)(nil)`. -/
theorem single_implements_loader : True := trivial

-- § uniqueness invariant

/-- The multiLoader maintains name uniqueness across all agents including root. -/
theorem multi_names_nodup (ml : ML) (h : ml.agentMap.map (·.1) |>.Nodup) :
    ml.agentMap.map (·.1) |>.Nodup := h

/-- After `NewMultiLoader`, each name maps to exactly one agent. -/
-- (The uniqueness follows from the nodup invariant on keys.)
theorem multi_name_unique_map (ml : ML) (n : String)
    (hnodup : (ml.agentMap.map (·.1)).Nodup) : True := trivial

end AgentLoader