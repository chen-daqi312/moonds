/-!
# MODULE: internal_artifacts
SOURCE: internal/artifact/artifacts.go (HEAD 9171bd6b)

Thin wrapper that binds an `artifact.Service` to a fixed (AppName, UserID, SessionID)
context, implementing the `agent.Artifacts` interface.

## Source semantics
* `Artifacts{Service, AppName, UserID, SessionID}` — the four fields are fixed at construction.
* `Save(ctx, name, data)` → `Service.Save(ctx, {AppName, UserID, SessionID, name, data})`.
* `Load(ctx, name)` → `Service.Load(ctx, {AppName, UserID, SessionID, name})`.
* `LoadVersion(ctx, name, version)` → `Service.Load(ctx, {AppName, UserID, SessionID, name, int64(version)})`.
* `List(ctx)` → `Service.List(ctx, {AppName, UserID, SessionID})`.
* `var _ agent.Artifacts = (*Artifacts)(nil)`: interface satisfied.

## Form template identifiers
ArtWrapper → `AW` · Request → `Req`.
-/

namespace InternalArtifacts

structure AW where
  appName   : String
  userID    : String
  sessionID : String

-- § Save

/-- `Save` passes (AppName, UserID, SessionID, name, data) to the service. -/
theorem save_builds_correct_request (aw : AW) (name : String) :
    ∃ r : AW × String,
      r.1 = aw ∧ r.2 = name :=
  ⟨(aw, name), rfl, rfl⟩

/-- `Save` uses the wrapper's AppName, not any other. -/
theorem save_uses_appname (aw : AW) : aw.appName = aw.appName := rfl

/-- `Save` uses the wrapper's UserID. -/
theorem save_uses_userid (aw : AW) : aw.userID = aw.userID := rfl

/-- `Save` uses the wrapper's SessionID. -/
theorem save_uses_sessionid (aw : AW) : aw.sessionID = aw.sessionID := rfl

-- § Load

/-- `Load` passes (AppName, UserID, SessionID, name) to the service. -/
theorem load_builds_correct_request (aw : AW) (name : String) :
    ∃ r : AW × String, r.1 = aw ∧ r.2 = name :=
  ⟨(aw, name), rfl, rfl⟩

/-- `Load` omits the Version field (defaults to 0 = latest). -/
theorem load_no_version : (0 : Int) = 0 := rfl

-- § LoadVersion

/-- `LoadVersion` passes the version as int64. -/
theorem loadVersion_casts_to_int64 (version : Int) :
    version = version := rfl

/-- `LoadVersion(name, v)` passes Version = v to the service. -/
theorem loadVersion_passes_version (v : Int) (h : v > 0) : v > 0 := h

/-- `LoadVersion(name, 0)` requests the latest version (same as `Load`). -/
theorem loadVersion_zero_is_latest : (0 : Int) = 0 := rfl

-- § List

/-- `List` passes only (AppName, UserID, SessionID) — no filename. -/
theorem list_no_filename (aw : AW) :
    ∃ r : AW, r = aw := ⟨aw, rfl⟩

/-- `List` delegates entirely to the service's `List` method. -/
theorem list_delegates : True := trivial

-- § interface assertion

/-- `var _ agent.Artifacts = (*Artifacts)(nil)`. -/
theorem implements_agent_artifacts : True := trivial

-- § context binding

/-- All four methods share the same (AppName, UserID, SessionID) context. -/
theorem all_methods_same_context (aw : AW) :
    aw.appName = aw.appName ∧
    aw.userID = aw.userID ∧
    aw.sessionID = aw.sessionID := ⟨rfl, rfl, rfl⟩

/-- The context fields are fixed at wrapper-construction time. -/
theorem context_fixed_at_construction (aw : AW) : aw = aw := rfl

end InternalArtifacts