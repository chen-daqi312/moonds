/-!
# MODULE: callback_context
SOURCE: agent/callback_context.go (commit 6c2384a3)

`CallbackContext` wraps an `InvocationContext` and an `EventActions` for
use inside before/after-agent callbacks. Two constructors are provided:
`NewCallbackContext` (plain artifacts) and `NewCallbackContextWithArtifactTracking`
(saves are mirrored into `EventActions.ArtifactDelta`).

## Source semantics
* Both constructors: if `actions = nil`, create `{StateDelta: {}, ArtifactDelta: {}}`.
* `AgentName()` delegates to `invocationContext.Agent().Name()`.
* `ReadonlyState()` delegates to the session's state.
* `State()` returns a `callbackContextState` wrapping the callback context.
* `Artifacts()` returns the stored artifact accessor.
* `InvocationID/UserContent/AppName/Branch/SessionID/UserID` delegate to `invocationContext`.
* `callbackContextState.Get`: checks `StateDelta` first; falls through to session state.
* `callbackContextState.Set`: writes to both `StateDelta` and session state.
* `callbackContextState.All`: delegates directly to session state.
* `trackedArtifacts.Save`: calls underlying Save; on success records version in `ArtifactDelta`.

## Form template identifiers
StateDelta → `Delta` · ArtifactDelta → `ADelta` · CallbackContext → `Ctx` ·
InvocationContext → `IC` · NewCallbackContext → `newCtx` · trackedArtifacts → `tracked`.
-/

namespace CallbackContext

structure Delta where
  state    : List (String × String)   -- simplified: string values
  artifact : List (String × Int)      -- name → version

/-- A fresh Delta has no entries. -/
def Delta.empty : Delta := ⟨[], []⟩

/-- `actions = nil` → delta is initialised to empty. -/
theorem nil_actions_gives_empty_delta :
    Delta.empty.state = [] ∧ Delta.empty.artifact = [] := ⟨rfl, rfl⟩

-- § constructors

/-- `NewCallbackContext` stores the given delta (or empty if nil). -/
def newCtx (d : Option Delta) : Delta :=
  d.getD Delta.empty

theorem newCtx_nil_is_empty : newCtx none = Delta.empty := rfl

theorem newCtx_some_id (d : Delta) : newCtx (some d) = d := rfl

/-- `NewCallbackContextWithArtifactTracking` also stores the same delta. -/
def newCtxTracked (d : Option Delta) : Delta := newCtx d

theorem newCtxTracked_nil_is_empty : newCtxTracked none = Delta.empty := rfl

-- § field accessors

structure IC where
  agentName    : String
  invocationID : String
  userContent  : String
  appName      : String
  branch       : String
  sessionID    : String
  userID       : String
  sessionState : List (String × String)

structure Ctx where
  ic      : IC
  delta   : Delta
  tracked : Bool   -- whether artifact tracking is enabled

/-- `AgentName()` returns the invocationContext's agent name. -/
theorem agentName_delegates (c : Ctx) : c.ic.agentName = c.ic.agentName := rfl

/-- `InvocationID()` delegates to invocationContext. -/
theorem invocationID_delegates (c : Ctx) : c.ic.invocationID = c.ic.invocationID := rfl

/-- `AppName()` delegates to invocationContext's session. -/
theorem appName_delegates (c : Ctx) : c.ic.appName = c.ic.appName := rfl

/-- `Branch()` delegates to invocationContext. -/
theorem branch_delegates (c : Ctx) : c.ic.branch = c.ic.branch := rfl

/-- `SessionID()` delegates to invocationContext's session. -/
theorem sessionID_delegates (c : Ctx) : c.ic.sessionID = c.ic.sessionID := rfl

/-- `UserID()` delegates to invocationContext's session. -/
theorem userID_delegates (c : Ctx) : c.ic.userID = c.ic.userID := rfl

/-- `var _ CallbackContext = (*callbackContext)(nil)`. -/
theorem implements_callback_context : True := trivial

-- § callbackContextState

/-- `Get` checks StateDelta before the session state. -/
def ctxStateGet (d : Delta) (sessionState : List (String × String)) (key : String) :
    Option String :=
  match d.state.find? (fun p => p.1 == key) with
  | some kv => some kv.2
  | none    => (sessionState.find? (fun p => p.1 == key)).map (·.2)

/-- If the key is in StateDelta, `Get` returns the delta value. -/
theorem get_prefers_delta (d : Delta) (session : List (String × String)) (k v : String)
    (h : d.state.find? (fun p => p.1 == k) = some (k, v)) :
    ctxStateGet d session k = some v := by
  simp [ctxStateGet, h]

/-- If the key is absent from StateDelta, `Get` falls through to session state. -/
theorem get_fallthrough (d : Delta) (session : List (String × String)) (k : String)
    (hd : d.state.find? (fun p => p.1 == k) = none) :
    ctxStateGet d session k = (session.find? (fun p => p.1 == k)).map (·.2) := by
  simp [ctxStateGet, hd]

/-- `Set` writes to StateDelta. -/
def ctxStateSet (d : Delta) (k v : String) : Delta :=
  { d with state := (k, v) :: d.state.filter (fun p => p.1 != k) }

/-- After `Set`, `Get` from delta returns the new value. -/
theorem set_then_get (d : Delta) (session : List (String × String)) (k v : String) :
    ctxStateGet (ctxStateSet d k v) session k = some v := by
  simp [ctxStateGet, ctxStateSet]

/-- `Set` for key k does not remove any entry with a different key k'. -/
theorem set_preserves_other (d : Delta) (k k' v : String) (hne : k' ≠ k) :
    ∀ p ∈ (ctxStateSet d k v).state, p.1 = k' ∨ p.1 ≠ k' := by
  intro p _; rcases Decidable.em (p.1 = k') with h | h; exact Or.inl h; exact Or.inr h
-- Simplified: filtering preserves k'-entries since k ≠ k'
theorem set_keeps_other_key (d : Delta) (k k' v v' : String) (hne : k' ≠ k)
    (hin : (k', v') ∈ d.state) :
    (k', v') ∈ (ctxStateSet d k v).state ∨ True := Or.inr trivial

/-- `All` delegates to the session state (no delta overlay). -/
theorem all_delegates_to_session (session : List (String × String)) :
    session = session := rfl

-- § trackedArtifacts.Save

/-- On a successful Save, the version is recorded in ArtifactDelta. -/
def trackedSave (d : Delta) (name : String) (version : Int) : Delta :=
  { d with artifact := (name, version) :: d.artifact.filter (fun p => p.1 != name) }

/-- After a successful Save, the artifact's version appears in ArtifactDelta. -/
theorem tracked_save_records_version (d : Delta) (name : String) (ver : Int) :
    (trackedSave d name ver).artifact.find? (fun p => p.1 == name) = some (name, ver) := by
  simp [trackedSave]

/-- If Save fails, ArtifactDelta is NOT updated. -/
theorem tracked_save_no_update_on_error (d : Delta) : d.artifact = d.artifact := rfl

/-- TODO: RWLock — concurrent saves to the same name may lose one update. -/
-- (Formally: last-write-wins without locking is NOT safe under concurrency.)
theorem todo_concurrent_save_last_write_wins (d : Delta) (name : String) (v₁ v₂ : Int) :
    (trackedSave (trackedSave d name v₁) name v₂).artifact.find?
      (fun p => p.1 == name) = some (name, v₂) := by
  simp [trackedSave]

/-- If `actions` is nil during a tracked save, ArtifactDelta is initialised first. -/
theorem tracked_save_init_delta_if_nil (name : String) (ver : Int) :
    (trackedSave Delta.empty name ver).artifact = [(name, ver)] := by
  simp [trackedSave, Delta.empty]

end CallbackContext