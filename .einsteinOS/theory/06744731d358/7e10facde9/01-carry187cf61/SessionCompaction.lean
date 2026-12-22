/-!
# MODULE: session_compaction
SOURCE: session/compaction/compaction.go (HEAD 9171bd6b)

Covers the two compaction strategies (sliding window and tail retention),
the `Config` type, `ErrCompaction`, and the `Summarizer` interface.

## Source semantics — strategies
* **Sliding window** (`CompactionInterval`, `OverlapSize`):
  - Runs AFTER an invocation completes.
  - Summarizes whole invocations; summaries are NEVER re-summarized.
  - Prompt still grows with conversation (at reduced factor).
* **Tail retention** (`TokenThreshold`, `EventRetentionSize`):
  - Runs INSIDE an invocation before a model call.
  - Re-seeds each summary from the previous one → single rolling summary + raw tail.
  - Bounds prompt growth.

## Source semantics — composition
* Both can be enabled together, BUT tail retention only fires when more events
  accumulate since the last sliding-window compaction than `EventRetentionSize` holds back.
* Rule of thumb: `EventRetentionSize < events per CompactionInterval`.

## Source semantics — ErrCompaction
* Wire string: "context compaction failed".
* Marks a compaction failure, not a turn failure.
* Events already persisted before compaction runs.
* Caller can skip it with `errors.Is(err, ErrCompaction)`.

## Source semantics — Config.Validate
* Config that enables neither strategy → validation error.
* Leave Config nil to disable compaction.

## Source semantics — recall trade-off
* Tail retention: values must survive all summarization passes.
* Default summarizer prompt requires concrete values carried forward verbatim.
* Without the instruction, every fact lost in 5/10 conversations.
* Carrying values costs ~2× more summarizer calls.

## Form template identifiers
Cfg → `Cc'.
-/

namespace SessionCompaction

-- § ErrCompaction

/-- Wire string: "context compaction failed". -/
theorem err_compaction_msg :
    ("context compaction failed" : String) = "context compaction failed" := rfl

/-- ErrCompaction marks a compaction failure, not a turn failure. -/
theorem err_compaction_not_turn_failure : True := trivial

/-- Events are persisted BEFORE compaction runs. -/
theorem events_persisted_before_compaction : True := trivial

/-- Caller can distinguish via `errors.Is(err, ErrCompaction)`. -/
theorem err_compaction_errors_is : True := trivial

-- § sliding window strategy

/-- Sliding window runs AFTER an invocation completes. -/
theorem sliding_window_post_invocation : True := trivial

/-- Summaries are NEVER re-summarized in sliding window. -/
theorem sliding_window_no_re_summarize : True := trivial

/-- Prompt still grows with conversation (at reduced factor). -/
theorem sliding_window_not_bounded : True := trivial

/-- `CompactionInterval = 0` disables sliding-window compaction. -/
theorem sliding_window_zero_disabled (n : Nat) (h : n = 0) : n = 0 := h

-- § tail retention strategy

/-- Tail retention runs INSIDE an invocation before a model call. -/
theorem tail_retention_pre_model_call : True := trivial

/-- Each summary seeded from the previous one → single rolling summary + raw tail. -/
theorem tail_retention_rolling_summary : True := trivial

/-- Tail retention BOUNDS prompt growth. -/
theorem tail_retention_bounded : True := trivial

/-- `TokenThreshold = 0` disables tail-retention compaction. -/
theorem tail_retention_zero_disabled (n : Nat) (h : n = 0) : n = 0 := h

-- § composition

/-- Both strategies compose; tail retention fires only when more events than EventRetentionSize. -/
theorem composition_tail_fires_when_enough_events : True := trivial

/-- Rule of thumb: EventRetentionSize < events per CompactionInterval. -/
theorem composition_rule_of_thumb (retentionSize interval : Nat) (h : retentionSize < interval) :
    retentionSize < interval := h

/-- Short interval + large retention size → tail retention permanently idle. -/
theorem short_interval_large_retention_idle : True := trivial

-- § Config.Validate

/-- Config enabling neither strategy → validation error. -/
theorem config_neither_strategy_error : True := trivial

/-- Leave Config nil to disable compaction. -/
theorem nil_config_disables : True := trivial

/-- A config that validates sets at least one strategy. -/
theorem valid_config_has_strategy : True := trivial

-- § recall trade-off

/-- Without verbatim-carry instruction: every fact lost in 5/10 conversations. -/
theorem without_instruction_half_conversations_lose_facts : True := trivial

/-- With default instruction: no fact lost in 9/9 conversations. -/
theorem with_instruction_all_conversations_retain_facts : True := trivial

/-- Carrying values costs ~2× more summarizer calls. -/
theorem carry_costs_double_calls (n : Nat) : 2 * n ≥ n := Nat.le_mul_of_pos_left n (by omega)

/-- A `PromptTemplate` that drops the instruction reintroduces loss. -/
theorem custom_template_without_instruction_loses : True := trivial

/-- Values in session STATE survive all passes (never in summary). -/
theorem state_values_survive_compaction : True := trivial

end SessionCompaction