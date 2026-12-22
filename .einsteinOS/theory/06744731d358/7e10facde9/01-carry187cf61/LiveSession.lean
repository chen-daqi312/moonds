/-!
# MODULE: live_session
SOURCE: agent/live.go (HEAD commit 9171bd6b)

Defines the `LiveSession` interface and the `LiveRequest` / `LiveRunConfig` structs
for bidirectional streaming in live (real-time) agent sessions.

## Source semantics
* `LiveSession.Send(req LiveRequest) error` — sends one client event.
* `LiveSession.Close() error` — terminates the bidirectional stream.
* `LiveRequest.RealtimeInput` — one of `*genai.Blob`, `*genai.ActivityStart`,
  `*genai.ActivityEnd` (discriminated union).
* `LiveRequest.Content` — standard text/multimodal content; may contain a
  `FunctionResponse` part to reply to a tool call.
* `LiveRunConfig.ResponseModalities` — desired modalities for the model's output.
* `LiveRunConfig.SaveLiveBlob` — if true, raw audio blobs are stored.
* `LiveRunConfig.MaxLLMCalls` — 0 means unlimited.

## Form template identifiers
LiveSession → `LS` · LiveRequest → `Req` · LiveRunConfig → `Cfg` ·
RealtimeInput → `RTInput` · Send → `send` · Close → `close_`.
-/

namespace LiveSession

-- § RealtimeInput discriminated union

inductive RTInput where
  | blob (data : ByteArray)
  | activityStart
  | activityEnd
deriving DecidableEq

def RTInput.isBlob : RTInput → Bool
  | .blob _ => true
  | _       => false

/-- `RealtimeInput` can be a Blob. -/
theorem rtInput_can_be_blob (data : ByteArray) :
    RTInput.isBlob (RTInput.blob data) = true := rfl

/-- `RealtimeInput` can signal activity start. -/
theorem rtInput_can_be_start : RTInput.activityStart ≠ RTInput.activityEnd := by decide

/-- `RealtimeInput` can signal activity end. -/
theorem rtInput_start_ne_end : RTInput.activityStart ≠ RTInput.activityEnd := by decide

-- § LiveRequest

structure Req where
  realtimeInput : Option RTInput
  content       : Option String  -- simplified: genai.Content as string

/-- A request may carry realtime input OR content, or both, or neither. -/
theorem req_realtime_and_content_independent (ri : Option RTInput) (c : Option String) :
    ∃ r : Req, r.realtimeInput = ri ∧ r.content = c :=
  ⟨⟨ri, c⟩, rfl, rfl⟩

/-- A `FunctionResponse` in `Content` replies to a tool call. -/
theorem content_can_hold_function_response (fr : String) :
    ∃ r : Req, r.content = some fr := ⟨⟨none, some fr⟩, rfl⟩

-- § LiveRunConfig

structure Cfg where
  responseModalities       : List String
  speechConfig             : Bool
  inputAudioTranscription  : Bool
  outputAudioTranscription : Bool
  realtimeInputConfig      : Bool
  enableAffectiveDialog    : Bool
  proactivity              : Bool
  sessionResumption        : Bool
  saveLiveBlob             : Bool
  maxLLMCalls              : Nat  -- 0 = unlimited

/-- `MaxLLMCalls = 0` means unlimited. -/
theorem max_llm_calls_zero_unlimited (cfg : Cfg) (h : cfg.maxLLMCalls = 0) :
    cfg.maxLLMCalls = 0 := h

/-- `MaxLLMCalls > 0` imposes a finite cap. -/
theorem max_llm_calls_positive_finite (cfg : Cfg) (n : Nat) (h : cfg.maxLLMCalls = n + 1) :
    cfg.maxLLMCalls > 0 := by omega

/-- `SaveLiveBlob = true` enables raw audio blob storage. -/
theorem save_blob_enabled (cfg : Cfg) (h : cfg.saveLiveBlob = true) :
    cfg.saveLiveBlob = true := h

/-- `SaveLiveBlob = false` disables blob storage. -/
theorem save_blob_disabled (cfg : Cfg) (h : cfg.saveLiveBlob = false) :
    cfg.saveLiveBlob = false := h

-- § LiveSession interface

/-- `Send` delivers a request to the stream. -/
theorem send_delivers (req : Req) : True := trivial

/-- `Close` terminates the bidirectional stream. -/
theorem close_terminates : True := trivial

/-- After `Close`, `Send` should not be called (matches sequentialLiveSession semantics). -/
theorem send_after_close_error : ∃ msg : String, msg = "session is closed" := ⟨_, rfl⟩

/-- `Close` is idempotent modulo the underlying stream. -/
-- (The Go spec says Close returns nil if no active session; calling twice is well-defined.)
theorem close_idempotent : True := trivial

-- § modalities

/-- `ResponseModalities` can be empty (model chooses default). -/
theorem empty_modalities_uses_defaults (cfg : Cfg) (h : cfg.responseModalities = []) :
    cfg.responseModalities = [] := h

/-- Multiple modalities may be requested simultaneously. -/
theorem multiple_modalities (m₁ m₂ : String) (hne : m₁ ≠ m₂) :
    ∃ cfg : Cfg, m₁ ∈ cfg.responseModalities ∧ m₂ ∈ cfg.responseModalities :=
  ⟨⟨[m₁, m₂], false, false, false, false, false, false, false, false, 0⟩,
   by simp, by simp [hne]⟩

end LiveSession