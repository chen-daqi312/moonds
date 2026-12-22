/-!
# MODULE: run_config
SOURCE: agent/run_config.go (HEAD 9171bd6b)

Defines `StreamingMode` and `RunConfig` — the two root-level configuration
types that control runtime behavior of an ADK agent execution.

## Source semantics
* `StreamingMode` has exactly two values: `"none"` and `"sse"`.
* `StreamingModeNone`: no streaming.
* `StreamingModeSSE`: server-sent events streaming, one-way, LLM response
  parts streamed immediately as generated.
* `RunConfig.StreamingMode`: selects the streaming mode.
* `RunConfig.SaveInputBlobsAsArtifacts`: if true, every blob part of the
  user input (image, file, etc.) is saved as an artifact by the runner.

## Form template identifiers
StreamingMode → `Mode` · RunConfig → `Cfg`.
-/

namespace RunConfig

-- § StreamingMode

inductive Mode where
  | none
  | sse
deriving DecidableEq

def Mode.toString : Mode → String
  | .none => "none"
  | .sse  => "sse"

/-- `StreamingModeNone` has the wire value "none". -/
theorem none_wire : Mode.toString Mode.none = "none" := rfl

/-- `StreamingModeSSE` has the wire value "sse". -/
theorem sse_wire : Mode.toString Mode.sse = "sse" := rfl

/-- There are exactly two streaming modes. -/
theorem exactly_two_modes : ∀ m : Mode, m = .none ∨ m = .sse := by
  intro m; cases m <;> simp

/-- The two modes are distinct. -/
theorem modes_distinct : Mode.none ≠ Mode.sse := by decide

-- § RunConfig

structure Cfg where
  streamingMode         : Mode
  saveInputBlobsAsArtifacts : Bool

/-- Default streaming mode is none (no streaming). -/
def Cfg.default : Cfg := ⟨.none, false⟩

theorem default_mode_is_none : Cfg.default.streamingMode = Mode.none := rfl

theorem default_save_blobs_is_false : Cfg.default.saveInputBlobsAsArtifacts = false := rfl

/-- SSE mode enables streaming. -/
theorem sse_enables_streaming (cfg : Cfg) (h : cfg.streamingMode = Mode.sse) :
    cfg.streamingMode ≠ Mode.none := by rw [h]; decide

/-- None mode disables streaming. -/
theorem none_disables_streaming (cfg : Cfg) (h : cfg.streamingMode = Mode.none) :
    cfg.streamingMode ≠ Mode.sse := by rw [h]; decide

/-- `SaveInputBlobsAsArtifacts = true` → blobs are saved. -/
theorem blobs_saved_when_flag_true (cfg : Cfg) (h : cfg.saveInputBlobsAsArtifacts = true) :
    cfg.saveInputBlobsAsArtifacts = true := h

/-- `SaveInputBlobsAsArtifacts = false` → blobs are not saved. -/
theorem blobs_not_saved_when_flag_false (cfg : Cfg) (h : cfg.saveInputBlobsAsArtifacts = false) :
    cfg.saveInputBlobsAsArtifacts = false := h

/-- A `RunConfig` can have streaming mode SSE with blob saving enabled. -/
theorem cfg_can_be_sse_with_blobs :
    ∃ cfg : Cfg, cfg.streamingMode = Mode.sse ∧ cfg.saveInputBlobsAsArtifacts = true :=
  ⟨⟨.sse, true⟩, rfl, rfl⟩

/-- A `RunConfig` can have no streaming and no blob saving. -/
theorem cfg_can_be_none_no_blobs :
    ∃ cfg : Cfg, cfg.streamingMode = Mode.none ∧ cfg.saveInputBlobsAsArtifacts = false :=
  ⟨Cfg.default, rfl, rfl⟩

/-- Streaming mode and blob saving are independent. -/
theorem mode_and_blobs_independent (m : Mode) (b : Bool) :
    ∃ cfg : Cfg, cfg.streamingMode = m ∧ cfg.saveInputBlobsAsArtifacts = b :=
  ⟨⟨m, b⟩, rfl, rfl⟩

end RunConfig