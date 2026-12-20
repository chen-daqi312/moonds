/-!
# MODULE: agent_runner
SOURCES: internal/runner/runner.go
The `Runner` that drives one agent for an app over a session service. At this commit `Run`
is a stub that panics; the intended flow (create session, build invocation context, run) and
the pending config-compatibility check exist only as comments.

## Source semantics
* `Runner` holds `AppName`, the root `Agent`, and the `SessionService`.
* `Run(ctx, userID, sessionID, msg, cfg)` panics with the literal message "unimplemened"
  (sic) for every input; no session is created and no stream is returned. Nothing about the
  arguments, including `cfg`, influences the outcome.
* TODO contract (not yet enforced): a run config is compatible with an agent only if
  `SupportCFC` implies the agent is an LLM agent.
* Planned flow (commented out): Create the session for (AppName, userID); if that fails,
  return the error; otherwise build the invocation context and run.

## Form template identifiers
Runner → Runner; Runner.Run → Runner.run; cfg compatibility → cfgCompatible;
commented flow → plannedRun.
-/

namespace EinsteinOS.Adk.Runner

abbrev Err := String
abbrev Panic := String

/-- The agent kinds that matter for config validation. -/
inductive AgentKind | llm | other
  deriving DecidableEq

/-- The fields of `AgentRunConfig` used here. -/
structure RunConfig where
  supportCFC : Bool := false

/-- `Runner`. -/
structure Runner where
  appName : String
  agentName : String
  agentKind : AgentKind
  sessionStore : Nat

/-- Outcome of `Run`: a Go panic, an error, or an event stream (abstracted as event ids). -/
inductive Outcome
  | panic (msg : Panic)
  | error (e : Err)
  | stream (evs : List String)
  deriving DecidableEq

-- § Run (current behaviour)

/-- `Runner.Run` at this commit: `panic("unimplemened")`. -/
def Runner.run (_r : Runner) (_userID _sessionID : String) (_msg : String) (_cfg : Option RunConfig) :
    Outcome :=
  .panic "unimplemened"

/-- "Run runs the agent": at this commit it panics, with exactly the message "unimplemened". -/
theorem run_panics (r : Runner) (u s m : String) (c : Option RunConfig) :
    r.run u s m c = .panic "unimplemened" := rfl

/-- `Run` never returns a stream. -/
theorem run_no_stream (r : Runner) (u s m : String) (c : Option RunConfig) (evs : List String) :
    r.run u s m c ≠ .stream evs := by simp [Runner.run]

/-- `Run` never returns an ordinary error either: the failure is a panic. -/
theorem run_no_error (r : Runner) (u s m : String) (c : Option RunConfig) (e : Err) :
    r.run u s m c ≠ .error e := by simp [Runner.run]

/-- "TODO(hakim): we need to validate whether cfg is compatible with the Agent": the config is
not consulted yet — any two configs give the same outcome. -/
theorem run_ignores_cfg (r : Runner) (u s m : String) (c c' : Option RunConfig) :
    r.run u s m c = r.run u s m c' := rfl

-- § Config compatibility (TODO contract)

/-- "For example, support_cfc requires Agent to be LLMAgent." -/
def cfgCompatible (k : AgentKind) (c : RunConfig) : Bool := !c.supportCFC || k == .llm

theorem cfc_requires_llm (c : RunConfig) (h : c.supportCFC = true) :
    cfgCompatible .other c = false := by simp [cfgCompatible, h]

theorem cfc_llm_ok (c : RunConfig) : cfgCompatible .llm c = true := by simp [cfgCompatible]

theorem no_cfc_ok (k : AgentKind) (c : RunConfig) (h : c.supportCFC = false) :
    cfgCompatible k c = true := by simp [cfgCompatible, h]

/-- Because `Run` panics before any check, an incompatible config is currently not rejected
with an error: the port must add the check to reach the documented contract. -/
theorem incompatible_not_rejected (r : Runner) (u s m : String) (c : RunConfig)
    (_h : cfgCompatible r.agentKind c = false) (e : Err) : r.run u s m (some c) ≠ .error e :=
  run_no_error r u s m (some c) e

-- § Planned flow (commented out in the source)

/-- The commented flow: `session, err := SessionService.Create(AppName, userID, nil)`;
`if err != nil { return nil, err }`; then build the invocation context and run the agent. -/
def plannedRun (create : String → String → Except Err String)
    (runAgent : String → String → List String) (r : Runner) (userID msg : String) : Outcome :=
  match create r.appName userID with
  | .error e => .error e
  | .ok sess => .stream (runAgent sess msg)

/-- "if err != nil { return nil, err }": a failed session creation is returned unchanged and
the agent never runs. -/
theorem planned_create_error (create : String → String → Except Err String)
    (runAgent : String → String → List String) (r : Runner) (u m : String) (e : Err)
    (h : create r.appName u = .error e) : plannedRun create runAgent r u m = .error e := by
  simp [plannedRun, h]

/-- On success the agent runs on the newly created session. -/
theorem planned_runs_on_session (create : String → String → Except Err String)
    (runAgent : String → String → List String) (r : Runner) (u m sess : String)
    (h : create r.appName u = .ok sess) : plannedRun create runAgent r u m = .stream (runAgent sess m) := by
  simp [plannedRun, h]

/-- The session is created under the runner's own `AppName`. -/
theorem planned_uses_appName (runAgent : String → String → List String) (r : Runner) (u m : String) :
    plannedRun (fun a _ => if a = r.appName then .ok "s" else .error "wrong app") runAgent r u m =
      .stream (runAgent "s" m) := by
  simp [plannedRun]

end EinsteinOS.Adk.Runner
