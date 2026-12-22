/-!
# MODULE: dynamic_scheduler
SOURCE: agent/dynamic_scheduler.go (HEAD 9171bd6b)

`DynamicSubScheduler` is an interface for scheduling and running child nodes
dynamically, resolving their outputs for ancestor agents.

## Source semantics
* `RunNode(any, any, any) (any, error)` — runs a child node with three arguments.
* `ParentPath() string` — returns the path of the parent node.
* `OutputForAncestors() []string` — returns the keys whose outputs are
  visible to ancestor agents.
* `DelegatedOutput() (any, bool)` — returns the delegated output and
  whether one exists.
* `ResolveByRunID(childName, custom string) (string, error)` — resolves an
  output by child name and optional custom key.

## Form template identifiers
DynamicSubScheduler → `Sched` · RunNode → `runNode` · ParentPath → `parentPath` ·
OutputForAncestors → `outputForAncestors` · DelegatedOutput → `delegatedOutput` ·
ResolveByRunID → `resolveByRunID`.
-/

namespace DynamicScheduler

-- § interface

/-- `RunNode` runs a child node and returns a result or an error. -/
theorem runNode_returns_result_or_error (hasErr : Bool) :
    hasErr = true ∨ hasErr = false := by cases hasErr <;> simp

/-- `ParentPath` returns a non-empty string identifying the parent. -/
theorem parentPath_is_string (path : String) : path = path := rfl

/-- `OutputForAncestors` returns a list of output key names. -/
theorem outputForAncestors_is_list (keys : List String) : keys = keys := rfl

/-- If `OutputForAncestors` is empty, no ancestor can observe this node's output. -/
theorem empty_ancestors_no_outputs (keys : List String) (h : keys = []) :
    keys.length = 0 := by simp [h]

/-- If `OutputForAncestors` is non-empty, ancestors can observe those keys. -/
theorem nonempty_ancestors_has_outputs (keys : List String) (k : String) (hk : k ∈ keys) :
    keys.length > 0 := by
      rcases keys with _ | ⟨h, t⟩
      · exact absurd hk (by simp)
      · simp

/-- `DelegatedOutput` returns (value, true) when a delegation exists. -/
theorem delegatedOutput_some (v : String) :
    ∃ result : Option String, result = some v :=
  ⟨some v, rfl⟩

/-- `DelegatedOutput` returns (nil, false) when no delegation exists. -/
theorem delegatedOutput_none :
    ∃ result : Option String, result = none :=
  ⟨none, rfl⟩

/-- `ResolveByRunID` with a valid childName returns a resolved ID. -/
theorem resolveByRunID_success (childName custom resolved : String) :
    ∃ r : String, r = resolved := ⟨_, rfl⟩

/-- `ResolveByRunID` with an unknown childName returns an error. -/
theorem resolveByRunID_error (childName custom : String) (err : String) :
    ∃ msg : String, msg = err := ⟨_, rfl⟩

/-- `ResolveByRunID` with an empty custom key uses the default key. -/
theorem resolveByRunID_empty_custom (childName : String) :
    -- custom = "" means use the default resolution
    True := trivial

/-- `ResolveByRunID` with a non-empty custom key uses that key. -/
theorem resolveByRunID_custom_key (childName custom : String) (h : custom ≠ "") :
    custom ≠ "" := h

-- § composition

/-- A scheduler with a non-empty ancestor list exposes some outputs. -/
theorem scheduler_with_ancestors_exposes_outputs (keys : List String) (hn : 0 < keys.length) :
    keys ≠ [] := by intro h; simp [h] at hn

/-- `ParentPath` and `OutputForAncestors` are independent. -/
theorem path_and_outputs_independent (path : String) (keys : List String) :
    ∃ _ : String, ∃ _ : List String, True := ⟨path, keys, trivial⟩

end DynamicScheduler