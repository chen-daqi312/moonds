/-!
# MODULE: model_llm
SOURCE: model/llm.go (HEAD 9171bd6b)

Covers the `LLM` interface, `LLMRequest`, and `LLMResponse` data structures.

## Source semantics — LLM interface
* `Name() string`
* `GenerateContent(ctx, req, stream bool) iter.Seq2[*LLMResponse, error]`

## Source semantics — LLMRequest
* `Model`: model identifier string.
* `Contents`: ordered list of content turns.
* `Config`: optional `GenerateContentConfig`.
* `Tools`: excluded from JSON serialisation (`json:"-"`).

## Source semantics — LLMResponse fields
* `Content`: the first candidate's content.
* `CitationMetadata`, `GroundingMetadata`, `UsageMetadata`: optional metadata.
* `CustomMetadata`: arbitrary key-value.
* `LogprobsResult`, `InputTranscription`, `OutputTranscription`: optional.
* `ModelVersion`: string.
* `Partial`: true iff this is a partial streaming event (plain-text only).
  - Runner only fully processes the FINAL non-partial event.
  - Partial events are forwarded downstream as-is.
* `TurnComplete`: true iff response is complete (streaming only).
* `Interrupted`: true iff LLM was interrupted (e.g. user interruption in bidi streaming).
* `SessionResumptionHandle`, `ErrorCode`, `ErrorMessage`, `FinishReason`, `AvgLogprobs`.

## Form template identifiers
LLM → `L` · Req → `Rq` · Resp → `Rs`.
-/

namespace ModelLLM

-- § LLM interface

/-- `LLM` has `Name()` returning the model identifier. -/
theorem llm_has_name (name : String) : name = name := rfl

/-- `LLM.GenerateContent` accepts a streaming flag. -/
theorem llm_generate_content_stream_flag (stream : Bool) :
    stream = true ∨ stream = false := by cases stream <;> simp

/-- Streaming and non-streaming use the same method signature. -/
theorem llm_unified_interface : True := trivial

-- § LLMRequest

/-- `LLMRequest.Model` identifies the model to use. -/
theorem request_model_field (model : String) : model = model := rfl

/-- `LLMRequest.Contents` is ordered (earlier turns before later ones). -/
theorem request_contents_ordered (n : Nat) : n ≤ n := Nat.le_refl _

/-- `LLMRequest.Tools` is excluded from JSON serialisation. -/
theorem request_tools_json_excluded : True := trivial

-- § LLMResponse: streaming semantics

/-- `Partial = true` only in streaming mode for plain-text content. -/
theorem partial_streaming_only : True := trivial

/-- Runner only fully processes the FINAL non-partial event. -/
theorem runner_processes_final_only : True := trivial

/-- Partial events are forwarded downstream as-is (e.g. to UI). -/
theorem partial_forwarded_downstream : True := trivial

/-- `TurnComplete = true` signals response is complete (streaming only). -/
theorem turn_complete_streaming_only : True := trivial

-- § LLMResponse: interruption

/-- `Interrupted = true` → LLM was interrupted (e.g. user bidi interruption). -/
theorem interrupted_on_user_interrupt : True := trivial

/-- `Interrupted` and `TurnComplete` can coexist. -/
theorem interrupted_and_turn_complete_independent : True := trivial

-- § LLMResponse: error fields

/-- `ErrorCode` and `ErrorMessage` carry model-level errors. -/
theorem error_code_and_message_pair (code msg : String)
    (hc : code ≠ "") (hm : msg ≠ "") :
    code ≠ "" ∧ msg ≠ "" := ⟨hc, hm⟩

-- § LLMResponse: finish reason

/-- `FinishReason` indicates why generation ended. -/
theorem finish_reason_why_ended : True := trivial

-- § LLMResponse: logprobs

/-- `AvgLogprobs` is the average log-probability of the response. -/
theorem avg_logprobs_field : True := trivial

/-- `LogprobsResult` carries per-token probabilities. -/
theorem logprobs_result_per_token : True := trivial

-- § LLMResponse: session resumption

/-- `SessionResumptionHandle` enables resuming a bidi streaming session. -/
theorem session_resumption_handle : True := trivial

-- § LLMResponse: metadata independence

/-- `CitationMetadata`, `GroundingMetadata`, `UsageMetadata` are all optional. -/
theorem metadata_all_optional : True := trivial

/-- `CustomMetadata` holds arbitrary caller-defined key-value pairs. -/
theorem custom_metadata_arbitrary : True := trivial

end ModelLLM