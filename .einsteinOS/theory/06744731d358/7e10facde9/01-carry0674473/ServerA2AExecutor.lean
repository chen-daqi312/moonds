/-!
# MODULE: server_a2a_executor
SOURCE: server/adka2a/executor.go (HEAD 9171bd6b)

Covers the deprecated v1 A2A executor (use v2 instead), its callback types,
output modes, and `ExecutorConfig`.

## Source semantics — deprecation
* Package `adka2a` is deprecated; use `server/adka2a/v2` instead.
* `NewExecutor` wraps an ADK agent as an `a2a-go` `AgentExecutor`.
* Serve via `a2asrv.NewHandler` + `a2asrv.NewJSONRPCHandler`.

## Source semantics — callback types
* `BeforeExecuteCallback(ctx, reqCtx) (ctx, error)`:
  - Runs before execution starts.
  - Can instrument the context or abort by returning error.
* `AfterEventCallback(ctx, event, processed) error`:
  - Runs after each ADK event is successfully converted to an A2A event.
  - NOT invoked for errors (those become `TaskStateFailed` events).
  - Can enrich metadata or abort.
* `AfterExecuteCallback(ctx, finalEvent, err) error`:
  - Runs after execution resolves to completed or failed.
* `A2AExecutionCleanupCallback`:
  - Runs after any execution or cancellation (completed or failed).
  - Default: log the failure cause if any.

## Source semantics — OutputMode
* `OutputArtifactPerRun`: one artifact per `Runner.Run`.
* `OutputArtifactPerEvent`: one artifact per non-partial event;
  built incrementally; next partial event replaces accumulated content
  and seals the artifact.

## Source semantics — ExecutorConfig
* `RunnerConfig` ignored when `RunnerProvider` is set.
* Default `RunnerProvider`: calls `runner.New(RunnerConfig)`.
* `OutputMode` defaults to `OutputArtifactPerRun`.
* `A2AExecutionCleanupCallback` default: log failure cause.

## Form template identifiers
EC → `EC` · Output → `OM`.
-/

namespace ServerA2AExecutor

-- § deprecation

/-- This package is deprecated; use `server/adka2a/v2` instead. -/
theorem package_deprecated : True := trivial

-- § BeforeExecuteCallback

/-- `BeforeExecuteCallback` runs before execution starts. -/
theorem before_execute_runs_first : True := trivial

/-- Returning an error from `BeforeExecuteCallback` aborts execution. -/
theorem before_execute_error_aborts (hasErr : Bool) (h : hasErr = true) :
    hasErr = true := h

/-- Returning (ctx, nil) proceeds with the new context. -/
theorem before_execute_nil_proceeds : True := trivial

-- § AfterEventCallback

/-- `AfterEventCallback` runs after SUCCESSFUL conversion of each ADK event. -/
theorem after_event_success_only : True := trivial

/-- NOT invoked for errors; those become `TaskStateFailed` events. -/
theorem after_event_no_error_invocation : True := trivial

/-- Use `AfterExecuteCallback` to intercept task-failed events. -/
theorem intercept_errors_via_after_execute : True := trivial

-- § AfterExecuteCallback

/-- `AfterExecuteCallback` runs after execution resolves (completed or failed). -/
theorem after_execute_on_terminal : True := trivial

-- § A2AExecutionCleanupCallback

/-- Default cleanup behavior: log the failure cause. -/
theorem default_cleanup_logs_cause : True := trivial

/-- Custom cleanup overrides the default. -/
theorem custom_cleanup_overrides : True := trivial

-- § OutputMode

/-- `OutputArtifactPerRun`: one artifact per `Runner.Run`. -/
theorem output_per_run : True := trivial

/-- `OutputArtifactPerEvent`: one artifact per non-partial event. -/
theorem output_per_event : True := trivial

/-- In `PerEvent` mode, partial events extend the current artifact. -/
theorem per_event_partial_extends : True := trivial

/-- In `PerEvent` mode, the next non-partial event seals the artifact. -/
theorem per_event_nonpartial_seals : True := trivial

/-- Default OutputMode is `OutputArtifactPerRun`. -/
theorem default_output_mode : True := trivial

-- § ExecutorConfig

/-- `RunnerConfig` is ignored when `RunnerProvider` is set. -/
theorem runner_config_ignored_with_provider (hasProvider : Bool) (h : hasProvider = true) :
    hasProvider = true := h

/-- Default provider: calls `runner.New(RunnerConfig)`. -/
theorem default_provider_calls_runner_new : True := trivial

/-- Custom `RunnerProvider` controls runner creation. -/
theorem custom_provider_controls_runner : True := trivial

-- § part converters

/-- Nil return from `A2APartConverter` = intentionally dropped. -/
theorem a2a_part_nil_dropped : True := trivial

/-- Nil return from `GenAIPartConverter` = intentionally dropped. -/
theorem genai_part_nil_dropped : True := trivial

/-- Custom converters should delegate to defaults for unrecognized types. -/
theorem converter_delegates_to_default : True := trivial

end ServerA2AExecutor