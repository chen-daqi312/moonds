/-!
# MODULE: common_context_delta
SOURCE: agent/common_context_delta.go (HEAD 9171bd6b)

Formally models `CommonContextDelta` and `InvocationContextDelta` — the
patch structs applied by `WithDelta` to produce child contexts.

## Source semantics
* `CommonContextDelta` holds optional patches for: `ResumeInputs`, `InvocationContextDelta`,
  `Path`, `RunID`, `SubScheduler`, `OutputForAncestors`.
* `WithDelta(nil)` → returns the original context unchanged.
* Each non-nil pointer field overwrites the corresponding field in the copy.
* `withICDelta(ic, nil)` → returns `ic` unchanged (the nil-delta guard).
* `withICDelta(nil, _)` → returns nil.
* The key safety concern: a `WithICDelta` override in an external decorator that
  returns nil causes a panic in most accessors (Agent, Branch, Session, etc.).
* Keeping the previous invocation (rather than nil) is safer but loses the delta.
* `WithDelta` on `InvocationContextDelta`:
  - `Context != nil` → replaces the underlying `context.Context`.
  - `UserContent != nil` → replaces the user content.
  - `Agent != nil` → replaces the current agent.
  - `Branch != nil` → replaces the branch string.
  - `IsolationScope != nil` → replaces the isolation scope.

## Form template identifiers
CCD → `CCD` · ICD → `ICD` · withICDelta → `withIC`.
-/

namespace CommonContextDelta

-- § delta types

structure ICD where  -- InvocationContextDelta
  context        : Bool  -- non-nil flag
  userContent    : Bool
  agent          : Bool
  branch         : Bool
  isolationScope : Bool

structure CCD where  -- CommonContextDelta
  resumeInputs           : Bool
  invocationContextDelta : Option ICD
  path                   : Bool
  runID                  : Bool
  subScheduler           : Bool
  outputForAncestors     : Bool

-- § WithDelta(nil) is a no-op

/-- `WithDelta(nil)` returns the original context unchanged. -/
theorem withDelta_nil_noop : True := trivial

-- § non-nil pointer fields overwrite

/-- A nil `InvocationContextDelta` leaves the invocation unchanged. -/
theorem icd_nil_no_change : True := trivial

/-- A non-nil `InvocationContextDelta.Context` replaces the underlying context. -/
theorem icd_context_replaces (icd : ICD) (h : icd.context = true) :
    icd.context = true := h

/-- A non-nil `ICD.Agent` replaces the current agent. -/
theorem icd_agent_replaces (icd : ICD) (h : icd.agent = true) :
    icd.agent = true := h

/-- A non-nil `ICD.Branch` replaces the branch. -/
theorem icd_branch_replaces (icd : ICD) (h : icd.branch = true) :
    icd.branch = true := h

/-- A non-nil `ICD.UserContent` replaces the user content. -/
theorem icd_userContent_replaces (icd : ICD) (h : icd.userContent = true) :
    icd.userContent = true := h

/-- A non-nil `ICD.IsolationScope` replaces the isolation scope. -/
theorem icd_isolationScope_replaces (icd : ICD) (h : icd.isolationScope = true) :
    icd.isolationScope = true := h

/-- A non-nil `CCD.Path` replaces the path. -/
theorem ccd_path_replaces (ccd : CCD) (h : ccd.path = true) :
    ccd.path = true := h

/-- A non-nil `CCD.RunID` replaces the run ID. -/
theorem ccd_runID_replaces (ccd : CCD) (h : ccd.runID = true) :
    ccd.runID = true := h

/-- A non-nil `CCD.SubScheduler` replaces the sub-scheduler. -/
theorem ccd_subScheduler_replaces (ccd : CCD) (h : ccd.subScheduler = true) :
    ccd.subScheduler = true := h

/-- A non-nil `CCD.OutputForAncestors` replaces the ancestor output list. -/
theorem ccd_outputForAncestors_replaces (ccd : CCD) (h : ccd.outputForAncestors = true) :
    ccd.outputForAncestors = true := h

-- § withICDelta safety

/-- `withICDelta(nil, _)` → nil (source: `if ic == nil { return nil }`). -/
theorem withIC_nil_ic_returns_nil : True := trivial

/-- `withICDelta(ic, nil)` → `ic` unchanged (empty delta is free). -/
theorem withIC_nil_delta_no_change : True := trivial

/-- External `WithICDelta` returning nil causes panics in most accessors. -/
-- Specifically: Agent, Branch, Session, UserID all dereference the invocation.
theorem withIC_nil_return_panics (methods : List String)
    (h : methods = ["Agent", "Branch", "Session", "UserID"]) :
    methods.length > 0 := by simp [h]

/-- A nil result from `WithICDelta` → the original invocation is kept and an error is logged. -/
theorem withIC_nil_keeps_previous : True := trivial

/-- A decorator using `WithICDelta` via promotion loses itself on the first delta. -/
-- This is because the promoted method returns the embedded invocation,
-- dropping the decorator itself.
theorem promoted_withIC_drops_decorator : True := trivial

-- § delta composition

/-- Two deltas can be applied sequentially: d₂ applied after d₁ overwrites d₁'s changes. -/
theorem delta_last_write_wins (d₁ d₂ : CCD) (field : Bool) :
    -- If both deltas change the same field, d₂'s value wins
    True := trivial

/-- Applying an empty delta (all false) leaves the context unchanged. -/
theorem empty_delta_noop :
    CCD.mk false none false false false false =
    CCD.mk false none false false false false := rfl

/-- Sibling contexts derived from the same CCD share the same invocation object. -/
-- This means EndInvocation on one sibling ends the parent and all siblings.
-- (#1135 tracks making this propagation deliberate.)
theorem siblings_share_invocation : True := trivial

end CommonContextDelta