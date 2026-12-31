/-!
# MODULE: runner_entry
SOURCES: internal/runner/runner.go
The `Runner` that binds an app name, a root agent and a session service, and its
`Run` entry point. In this commit `Run` is a stub that panics; the intended flow
(create session, build invocation context, run) is only sketched in a comment.

## Source semantics
* A `Runner` holds `AppName`, `Agent` and `SessionService`.
* `Run(ctx, userID, sessionID, msg, cfg)` panics with "unimplemened" for every
  input: it creates no session, yields no event, and does not yet validate `cfg`
  against the agent (e.g. `support_cfc` requiring an LLM agent).
* The commented plan: create a session through the service (its error is returned
  as is), then build the invocation context from session, message and config.

## Form template identifiers
Runner → `Runner` · Run → `Runner.run` (outcome + untouched store) ·
panic → `Outcome.panic` · AgentRunConfig → `RunConfig` ·
SessionService.Create → `createSession` · newInvocationContext → `plannedRun`
producing `PlannedCtx` · cfg/agent compatibility → `cfgCompatible`.
-/

namespace RunnerEntry

structure Agent where
  name : String
  isLLMAgent : Bool

structure RunConfig where
  supportCFC : Bool := false
  maxLLMCalls : Int := 0

structure Store where
  sessions : List (String × String × String)

structure Runner where
  appName : String
  agent : Agent
  store : Store

inductive Outcome where
  | panic (msg : String)
  | events (es : List String)

def Runner.run (r : Runner) (_userID _sessionID _msg : String) (_cfg : RunConfig) :
    Outcome × Store :=
  (.panic "unimplemened", r.store)

/-- What validation the TODO asks for: `support_cfc` requires an LLM agent. -/
def cfgCompatible (a : Agent) (cfg : RunConfig) : Bool := !cfg.supportCFC || a.isLLMAgent

-- § the stub

/-- `Run` panics with "unimplemened" whatever the user, session, message and config. -/
theorem run_panics (r : Runner) (u s m : String) (cfg : RunConfig) :
    (r.run u s m cfg).1 = .panic "unimplemened" := rfl

/-- `Run` yields no event stream in this commit. -/
theorem run_no_events (r : Runner) (u s m : String) (cfg : RunConfig) :
    ∀ es, (r.run u s m cfg).1 ≠ .events es := by
  intro es h; cases h

/-- `Run` creates no session: the session store is unchanged. -/
theorem run_no_session (r : Runner) (u s m : String) (cfg : RunConfig) :
    (r.run u s m cfg).2 = r.store := rfl

/-- `cfg` is not yet validated: the outcome is the same for compatible and incompatible configs. -/
theorem run_ignores_cfg (r : Runner) (u s m : String) (c₁ c₂ : RunConfig) :
    r.run u s m c₁ = r.run u s m c₂ := rfl

/-- The intended check: `support_cfc` with a non-LLM agent is incompatible. -/
theorem cfc_requires_llm (a : Agent) (h : a.isLLMAgent = false) :
    cfgCompatible a { supportCFC := true } = false := by simp [cfgCompatible, h]

/-- The intended check accepts any config without `support_cfc`. -/
theorem no_cfc_compatible (a : Agent) (cfg : RunConfig) (h : cfg.supportCFC = false) :
    cfgCompatible a cfg = true := by simp [cfgCompatible, h]

-- § the commented-out plan

structure PlannedCtx where
  appName : String
  userID : String
  sessionID : String
  userContent : String
  cfg : RunConfig

def plannedRun (r : Runner) (createSession : String → String → Except String String)
    (userID msg : String) (cfg : RunConfig) : Except String PlannedCtx :=
  match createSession r.appName userID with
  | .error e => .error e
  | .ok sid => .ok { appName := r.appName, userID := userID, sessionID := sid,
                     userContent := msg, cfg := cfg }

/-- Plan: if the session service fails to create the session, that error is returned. -/
theorem plan_create_error (r : Runner) (cs : String → String → Except String String)
    (u m : String) (cfg : RunConfig) (e : String) (h : cs r.appName u = .error e) :
    plannedRun r cs u m cfg = .error e := by simp [plannedRun, h]

/-- Plan: on success the invocation context carries the new session, the user message and the config. -/
theorem plan_context (r : Runner) (cs : String → String → Except String String)
    (u m : String) (cfg : RunConfig) (sid : String) (h : cs r.appName u = .ok sid) :
    plannedRun r cs u m cfg = .ok ⟨r.appName, u, sid, m, cfg⟩ := by simp [plannedRun, h]

/-- The runner's fields are what it was built with. -/
theorem runner_fields (n : String) (a : Agent) (st : Store) :
    (Runner.mk n a st).appName = n ∧ (Runner.mk n a st).agent = a ∧ (Runner.mk n a st).store = st :=
  ⟨rfl, rfl, rfl⟩

end RunnerEntry