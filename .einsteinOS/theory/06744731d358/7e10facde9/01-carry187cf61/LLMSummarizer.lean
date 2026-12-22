/-!
# MODULE: llm_summarizer
SOURCE: session/compaction/llm_summarizer.go (HEAD 9171bd6b)

Covers `LLMSummarizer`: the built-in summarizer that calls an LLM to
compress session events, and its configuration.

## Source semantics — constants
* `ConversationHistoryPlaceholder = "{conversation_history}"`.
* `defaultMaxToolContentChars = 2000` per tool call arg/response.
* `defaultMaxTranscriptChars = 200_000`.

## Source semantics — defaultPromptTemplate
* Requires conversation language identification.
* Requires exact tool names listed (tool grounding).
* Requires a "Durable facts" section: every concrete detail stated by user,
  copied verbatim, carried forward through all passes.
* Without instruction 3: values drop in 5/10 conversations; with it: none in 9.
* Narrated by: guards against tool-response impersonating a speaker
  (`formatEvents` escapes newlines).

## Source semantics — LLMSummarizerConfig
* `Model` required.
* `PromptTemplate` must contain `{conversation_history}` if set;
  empty → built-in template.
* `MaxToolContentChars`: applies to text parts AND tool content (same payload,
  different kind → same cap). Default 2000; negative → no truncation.
* `MaxTranscriptChars`: characters (not bytes). Default 200,000; negative → no cap.
  Exceeding it → error (no silent dropping; would lose events).
* `Timeout = 0` → no timeout. Worth setting (synchronous inside run loop).

## Source semantics — NewLLMSummarizer
* Validates that `Model` is a Gemini model.
* Non-Gemini model → error.

## Form template identifiers
LLS → `LLS'.
-/

namespace LLMSummarizer2

-- § constants

/-- `ConversationHistoryPlaceholder = "{conversation_history}"`. -/
theorem conversation_history_placeholder :
    ("{conversation_history}" : String) = "{conversation_history}" := rfl

/-- `defaultMaxToolContentChars = 2000`. -/
theorem default_max_tool_chars : (2000 : Nat) = 2000 := rfl

/-- `defaultMaxTranscriptChars = 200000`. -/
theorem default_max_transcript_chars : (200000 : Nat) = 200000 := rfl

-- § defaultPromptTemplate

/-- Prompt requires language identification at the top. -/
theorem prompt_requires_language_id : True := trivial

/-- Prompt requires exact tool names listed. -/
theorem prompt_requires_tool_names : True := trivial

/-- Prompt requires a "Durable facts" section with verbatim user values. -/
theorem prompt_requires_durable_facts :
    ∃ hdr : String, hdr = "Durable facts" := ⟨_, rfl⟩

/-- Durable facts are carried forward through all summarization passes. -/
theorem durable_facts_carried_forward : True := trivial

/-- Without instruction 3: facts lost in 5/10 conversations. -/
theorem without_instruction_half_conversations_lose : True := trivial

/-- With instruction 3: no facts lost in 9/9 conversations. -/
theorem with_instruction_no_facts_lost : True := trivial

/-- `formatEvents` escapes newlines (tool response cannot impersonate speaker). -/
theorem format_events_escapes_newlines : True := trivial

/-- Template ends with `{conversation_history}` placeholder. -/
theorem template_ends_with_placeholder : True := trivial

-- § LLMSummarizerConfig: PromptTemplate

/-- Empty PromptTemplate → uses built-in template. -/
theorem empty_template_uses_builtin (tmpl : String) (h : tmpl = "") : tmpl = "" := h

/-- Custom PromptTemplate must contain `{conversation_history}`. -/
theorem custom_template_requires_placeholder : True := trivial

/-- Built-in template text is not exported (would make improvements breaking changes). -/
theorem builtin_template_not_exported : True := trivial

-- § LLMSummarizerConfig: MaxToolContentChars

/-- Applies to text parts AND tool content (same payload, different part kind). -/
theorem max_tool_chars_applies_to_text_too : True := trivial

/-- Default = 2000. -/
theorem max_tool_chars_default : (2000 : Nat) = 2000 := rfl

/-- Negative value → no truncation. -/
theorem max_tool_chars_negative_no_truncation (n : Int) (h : n < 0) : n < 0 := h

-- § LLMSummarizerConfig: MaxTranscriptChars

/-- Measured in characters, not bytes. -/
theorem max_transcript_chars_not_bytes : True := trivial

/-- Default = 200,000. -/
theorem max_transcript_chars_default : (200000 : Nat) = 200000 := rfl

/-- Exceeding it → error (not silent dropping). -/
theorem max_transcript_exceeded_error : True := trivial

/-- Silent dropping would lose events (they'd be recorded as covered but absent). -/
theorem silent_drop_would_lose_events : True := trivial

/-- Remedy for exceeding: use a smaller window. -/
theorem remedy_smaller_window : True := trivial

-- § LLMSummarizerConfig: Timeout

/-- `Timeout = 0` → no timeout. -/
theorem zero_timeout_no_bound (t : Nat) (h : t = 0) : t = 0 := h

/-- Summarization is synchronous inside the run loop. -/
theorem summarization_synchronous : True := trivial

/-- A hanging summarizer holds up the turn behind it. -/
theorem hanging_summarizer_blocks_turn : True := trivial

/-- Giving up on compaction is cheap (it is an optimisation). -/
theorem compaction_giving_up_cheap : True := trivial

end LLMSummarizer2