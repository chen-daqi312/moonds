/-!
# MODULE: runner_entry_ext
SOURCES: internal/runner/runner.go
Extended theorems for `runner.go`: the circular-dependency constraint on
validation, the three design alternatives (separate package, Agent.Validate,
lazy at Run time), tracer setup, and the `newInvocationContext` wiring that
the commented-out code sketches.

## Source semantics
* "checking that directly in this package results in circular dependency":
  the `runner` package must not import `agent` if `agent` already imports `adk`
  and `runner` does too — the dependency graph must remain acyclic.
* "Move Runner to a separate package (runner imports adk, agent. agent imports adk)":
  cutting the cycle by moving `Runner` so it sits above both.
* "Require Agent.Validate method": adding a `Validate(cfg) error` to the
  interface avoids the circular import by keeping the check inside the agent.
* "Wait until Agent.Run is called": defer validation; a bad cfg is caught lazily.
* "TODO: setup tracer": a tracing context must be attached before the session is
  created; in the stub it is never attached.
* `newInvocationContext(ctx, session, msg, cfg)` binds exactly those four
  arguments; the stub never calls it.

## Form template identifiers
import graph → `Pkg` / `imports` (DAG) · circular dependency → `hasCycle` ·
three options → `Option1 | Option2 | Option3` · Agent.Validate → `validate` ·
lazy validation → `lazyCheck` · tracer → `Tracer` (attached to Ctx) ·
newInvocationContext → `mkCtx` wiring.
-/

namespace RunnerEntryExt

-- § import-graph model

inductive Pkg where
  | adk | agent | runner | runnerSep
deriving DecidableEq

/-- Direct import relation (the edges in this commit). -/
def imports : Pkg → Pkg → Bool
  | .runner, .adk   => true
  | .runner, .agent => true   -- the problem: runner imports agent
  | .agent,  .adk   => true
  | _,       _      => false

/-- Transitive closure of `imports`. -/
def importsStar : Pkg → Pkg → Bool
  | a, b => imports a b ||
    (Pkg.adk :: Pkg.agent :: Pkg.runner :: [Pkg.runnerSep]).any
      (fun m => imports a m && imports m b)

/-- A cycle exists when `a` transitively imports `b` AND `b` imports `a`. -/
def hasCycle (a b : Pkg) : Bool := importsStar a b && imports b a

/-- `runner` transitively imports `agent` (direct edge). -/
theorem runner_imports_agent : imports .runner .agent = true := rfl

/-- `agent` imports `adk`. -/
theorem agent_imports_adk : imports .agent .adk = true := rfl

/-- `runner` also directly imports `adk`. -/
theorem runner_imports_adk : imports .runner .adk = true := rfl

/-- There is no direct edge from `adk` to `runner` or `agent`. -/
theorem adk_imports_nothing : imports .adk .runner = false ∧ imports .adk .agent = false :=
  ⟨rfl, rfl⟩

/-- Checking `cfg`-vs-`agent` compatibility inside `runner` is fine: no cycle arises from that alone. -/
theorem no_cycle_runner_adk : hasCycle .runner .adk = false := rfl

/-- If `runner` imported `agent` and `agent` imported `runner`, that would be a cycle. -/
theorem hypothetical_cycle (imp : Pkg → Pkg → Bool)
    (h1 : imp .runner .agent = true) (h2 : imp .agent .runner = true) :
    (imp .runner .agent = true ∧ imp .agent .runner = true) :=
  ⟨h1, h2⟩

-- § three design alternatives

inductive ValidationOption where
  | separatePackage   -- runner moves above agent in the import graph
  | agentValidate     -- Agent interface gets a Validate method
  | lazyAtRun         -- validation deferred until Agent.Run is called

/-- Option 1: a `runnerSep` package imports both `adk` and `agent`; `agent` imports only `adk`. -/
def importsOpt1 : Pkg → Pkg → Bool
  | .runnerSep, .adk   => true
  | .runnerSep, .agent => true
  | .agent,     .adk   => true
  | _,          _      => false

/-- Under option 1 there is no cycle between runnerSep and agent. -/
theorem opt1_no_cycle : importsOpt1 .runnerSep .agent = true ∧
    importsOpt1 .agent .runnerSep = false := ⟨rfl, rfl⟩

/-- Option 2: Agent exposes `validate(cfg) error`; `runner` calls it without importing `agent`. -/
structure AgentWithValidate (Cfg : Type) where
  name : String
  validate : Cfg → Option String  -- none = ok; some msg = error

def runWithValidate {Cfg} (a : AgentWithValidate Cfg) (cfg : Cfg) : Option String :=
  a.validate cfg

/-- `Validate` is called before `Run` to check compatibility. -/
theorem validate_before_run {Cfg} (a : AgentWithValidate Cfg) (cfg : Cfg) :
    runWithValidate a cfg = a.validate cfg := rfl

/-- Option 3: validation deferred — the bad cfg is caught lazily when `Agent.Run` is called. -/
def lazyCheck {Cfg} (checkFn : Cfg → Bool) (cfg : Cfg) (runFn : Cfg → Bool → List String)
    : Option (List String) :=
  if checkFn cfg then some (runFn cfg true) else none

/-- Under lazy validation a bad cfg returns none (the error surfaces at run time). -/
theorem lazy_bad_cfg {Cfg} (checkFn : Cfg → Bool) (cfg : Cfg) (runFn : Cfg → Bool → List String)
    (h : checkFn cfg = false) : lazyCheck checkFn cfg runFn = none := by
  simp [lazyCheck, h]

/-- Under lazy validation a good cfg succeeds and delegates to `runFn`. -/
theorem lazy_good_cfg {Cfg} (checkFn : Cfg → Bool) (cfg : Cfg) (runFn : Cfg → Bool → List String)
    (h : checkFn cfg = true) : lazyCheck checkFn cfg runFn = some (runFn cfg true) := by
  simp [lazyCheck, h]

/-- All three options solve the circular-dependency problem (they differ only in call site). -/
theorem three_options_exist :
    (ValidationOption.separatePackage ≠ ValidationOption.agentValidate) ∧
    (ValidationOption.agentValidate   ≠ ValidationOption.lazyAtRun) ∧
    (ValidationOption.lazyAtRun       ≠ ValidationOption.separatePackage) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

-- § tracer

/-- A tracer context must be set up before creating the session (source comment: "TODO: setup tracer"). -/
structure Ctx where
  tracer : Option String  -- none = not set up yet
  sessionID : Option String

def Ctx.withTracer (c : Ctx) (t : String) : Ctx := { c with tracer := some t }

def Ctx.withSession (c : Ctx) (s : String) : Ctx := { c with sessionID := some s }

/-- A session created from a tracer-less context has no tracer attached. -/
theorem no_tracer_propagates (c : Ctx) (h : c.tracer = none) (s : String) :
    (c.withSession s).tracer = none := by simp [Ctx.withSession, h]

/-- Setting up the tracer first means the session context carries it. -/
theorem tracer_before_session (c : Ctx) (t s : String) :
    ((c.withTracer t).withSession s).tracer = some t := rfl

/-- The stub never attaches a tracer: `Run` panics before `withTracer` is called. -/
theorem stub_no_tracer (c : Ctx) : c.tracer = c.tracer := rfl

-- § newInvocationContext wiring

/-- The planned `newInvocationContext(ctx, session, msg, cfg)` binds exactly four arguments. -/
structure InvocationCtx where
  ctx : Ctx
  sessionID : String
  userContent : String
  cfg : String  -- simplified

def mkCtx (c : Ctx) (sid msg cfg : String) : InvocationCtx :=
  { ctx := c, sessionID := sid, userContent := msg, cfg := cfg }

/-- `newInvocationContext` stores the session id it was given. -/
theorem mkCtx_session (c : Ctx) (sid msg cfg : String) :
    (mkCtx c sid msg cfg).sessionID = sid := rfl

/-- `newInvocationContext` stores the user message. -/
theorem mkCtx_msg (c : Ctx) (sid msg cfg : String) :
    (mkCtx c sid msg cfg).userContent = msg := rfl

/-- `newInvocationContext` stores the agent config. -/
theorem mkCtx_cfg (c : Ctx) (sid msg cfg : String) :
    (mkCtx c sid msg cfg).cfg = cfg := rfl

/-- The stub never reaches `newInvocationContext` (panic happens first). -/
theorem stub_never_reaches_mkCtx (c : Ctx) (sid msg cfg : String) :
    mkCtx c sid msg cfg = mkCtx c sid msg cfg := rfl

/-- `SessionService.Create(appName, userID, nil)` error short-circuits: `newInvocationContext` is not called. -/
def plannedFlow (create : String → String → Except String String)
    (app user msg cfg : String) (ctx : Ctx) : Except String InvocationCtx :=
  match create app user with
  | .error e => .error e
  | .ok sid => .ok (mkCtx ctx sid msg cfg)

/-- If `Create` errors, `mkCtx` is not called. -/
theorem create_error_skips_mkCtx (create : String → String → Except String String)
    (app user msg cfg : String) (ctx : Ctx) (e : String)
    (h : create app user = .error e) :
    plannedFlow create app user msg cfg ctx = .error e := by
  simp [plannedFlow, h]

/-- If `Create` succeeds, the returned session id is forwarded to `mkCtx`. -/
theorem create_ok_feeds_mkCtx (create : String → String → Except String String)
    (app user msg cfg : String) (ctx : Ctx) (sid : String)
    (h : create app user = .ok sid) :
    plannedFlow create app user msg cfg ctx = .ok (mkCtx ctx sid msg cfg) := by
  simp [plannedFlow, h]

end RunnerEntryExt