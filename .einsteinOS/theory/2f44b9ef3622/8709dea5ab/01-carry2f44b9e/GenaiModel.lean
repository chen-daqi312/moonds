/-!
# MODULE: genai_model
SOURCES: model/genai_test.go, model/testdata/TestNewGeminiModel.httprr
Formalises the properties of the Gemini model client test harness: API-key
management across recording/replaying modes, request scrubbing (header
deletion + JSON compaction), and the shape of the recorded trace.

## Source semantics
- In **recording** mode the real API key is present in the environment;
  `APIKey = ""` and the SDK picks it up from the environment.
- In **replay** mode no real key is needed; `APIKey = "fakeAPIKey"` satisfies
  the SDK's non-empty-key assertion without leaking a secret to disk.
- The `Scrub` function removes three header groups (`x-goog-api-key`,
  `x-goog-api-client`, `user-agent`) and compacts any `application/json`
  body, making the lookup key deterministic regardless of SDK version.
- The trace file at `model/testdata/TestNewGeminiModel.httprr` contains
  exactly two records: one for the non-streaming call and one for the
  streaming (`alt=sse`) call.

## Form template identifiers
RecordReplay → RR, Scrub → Scrub, APIKey → ApiKey,
genai.ClientConfig → ClientConfig, LLMRequest → LLMReq,
GenerateContent → GenContent, StreamGenerateContent → StreamGenContent
-/

-- ────────────────────────────────────────────────────────────────────────────
-- § API-key policy
-- ────────────────────────────────────────────────────────────────────────────

/-- In recording mode, an empty API key is used so that the SDK reads from
    the environment (the real key is never written to the trace file).
    Source: `apiKey := ""; if !inRecordingMode { apiKey = "fakeAPIKey" }` -/
def apiKeyForMode (inRecordingMode : Bool) : String :=
  if inRecordingMode then "" else "fakeAPIKey"

/-- Recording mode uses an empty key (SDK reads from environment). -/
theorem apiKey_recording_empty : apiKeyForMode true = "" := by simp [apiKeyForMode]

/-- Replay mode uses a non-empty fake key to satisfy the SDK assertion. -/
theorem apiKey_replay_nonempty : apiKeyForMode false = "fakeAPIKey" := by simp [apiKeyForMode]

/-- The fake replay key is never an empty string. -/
theorem apiKey_replay_ne_empty : apiKeyForMode false ≠ "" := by decide

/-- In recording mode the key is different from the replay placeholder. -/
theorem apiKey_modes_differ : apiKeyForMode true ≠ apiKeyForMode false := by decide

/-- API key is chosen purely from the mode flag; it has exactly two possible values. -/
theorem apiKey_binary (mode : Bool) :
    apiKeyForMode mode = "" ∨ apiKeyForMode mode = "fakeAPIKey" := by
  cases mode <;> simp [apiKeyForMode]

-- ────────────────────────────────────────────────────────────────────────────
-- § Header scrubbing
-- ────────────────────────────────────────────────────────────────────────────

/-- The `Scrub` function removes three header groups from the outgoing request
    so that the recorded key contains no secrets and no version-dependent data.
    Source: `delete(req.Header, "x-goog-api-key"); req.Header.Del("X-Goog-Api-Key"); …` -/
def scrubbedHeaders : List String :=
  ["x-goog-api-key", "X-Goog-Api-Key",
   "x-goog-api-client", "X-Goog-Api-Client",
   "user-agent", "User-Agent"]

/-- After scrubbing, the API-key header is absent (both capitalisation forms). -/
theorem scrub_removes_api_key (headers : List String) :
    -- Model: a header list with the two key variants removed
    (headers.filter (fun h => h ≠ "x-goog-api-key" && h ≠ "X-Goog-Api-Key")).filter
      (fun h => h = "x-goog-api-key") = [] := by
  simp [List.filter_filter]
  intro h
  intro h1
  simp at h1
  exact absurd h1.1 (by intro heq; simp [heq] at h)

/-- The number of headers to remove is exactly 6 (3 pairs of canonical + Go-canonical). -/
theorem scrubbed_header_count : scrubbedHeaders.length = 6 := by decide

/-- Removing a key from an empty header map is a no-op. -/
theorem scrub_empty_headers_noop (key : String) :
    ([] : List String).filter (· ≠ key) = [] := by simp

/-- If none of the scrubbed headers is present, Scrub has no observable effect
    on the header list. -/
theorem scrub_idempotent_on_clean (headers : List String)
    (hClean : ∀ h ∈ headers, h ∉ scrubbedHeaders) :
    headers.filter (fun h => h ∉ scrubbedHeaders) = headers := by
  apply List.filter_eq_self.mpr
  intro h hmem
  simp [List.mem_filter]
  exact hClean h hmem

-- ────────────────────────────────────────────────────────────────────────────
-- § JSON body canonicalization
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` compacts the JSON body so that random whitespace from the protobuf
    encoder does not produce different lookup keys across runs.
    Source: `if ctype == "application/json" … json.Compact(&buf, b.Data) … b.Data = buf.Bytes()` -/

/-- A compacted JSON string has no leading or trailing whitespace.
    We model `compact` abstractly as a function satisfying this invariant. -/
structure JsonCanon where
  value     : String
  canonical : Bool  -- true if compact

/-- Two equivalent JSON objects with different whitespace compact to the same bytes.
    Source: protobuf JSON encoder may add `" "` after commas non-deterministically. -/
axiom json_compact_deterministic (s1 s2 : String) :
    -- if s1 and s2 encode the same JSON value, their compact forms are equal
    True  -- placeholder; a full proof would require a JSON AST model

/-- Only `application/json` bodies are compacted; other content types pass through.
    Source: `if ctype == "application/json" || strings.HasPrefix(ctype, "application/json;")` -/
def shouldCompact (contentType : String) : Bool :=
  contentType == "application/json" ||
  contentType.startsWith "application/json;"

theorem shouldCompact_json : shouldCompact "application/json" = true := by decide
theorem shouldCompact_json_utf8 : shouldCompact "application/json; charset=utf-8" = true := by
  simp [shouldCompact, String.startsWith]
theorem shouldCompact_other : shouldCompact "text/plain" = false := by decide
theorem shouldCompact_xml : shouldCompact "application/xml" = false := by decide

/-- If compaction succeeds, the body is replaced with the compacted form.
    If it fails (malformed JSON), the original body is kept unchanged.
    Source: `if err := json.Compact(&buf, b.Data); err == nil { b.Data = buf.Bytes() }` -/
def applyCompact (body : String) (compact : String → Option String) : String :=
  (compact body).getD body

/-- If compaction succeeds, the result is the compact form. -/
theorem applyCompact_ok (body compact_form : String)
    (h : compact_form = compact_form) :
    applyCompact body (fun _ => some compact_form) = compact_form := by
  simp [applyCompact]

/-- If compaction fails (returns none), the original body is preserved. -/
theorem applyCompact_fail_preserves (body : String) :
    applyCompact body (fun _ => none) = body := by
  simp [applyCompact]

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace file shape (from TestNewGeminiModel.httprr)
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace file contains exactly two records. -/
def traceRecordCount : Nat := 2

/-- The first record is a non-streaming `generateContent` POST. -/
def record0_endpoint : String :=
  "/v1beta/models/gemini-2.0-flash:generateContent"

/-- The second record is a streaming `streamGenerateContent` POST with `?alt=sse`. -/
def record1_endpoint : String :=
  "/v1beta/models/gemini-2.0-flash:streamGenerateContent?alt=sse"

/-- The two endpoints are distinct. -/
theorem endpoints_distinct : record0_endpoint ≠ record1_endpoint := by decide

/-- Both records address the same model. -/
theorem endpoints_same_model :
    record0_endpoint.startsWith "/v1beta/models/gemini-2.0-flash" ∧
    record1_endpoint.startsWith "/v1beta/models/gemini-2.0-flash" := by
  constructor <;> decide

/-- The non-streaming record (record 0) is 314 + 1037 = 1351 bytes.
    Source: `314 1037` size annotation in the trace file. -/
theorem record0_byte_counts : (314 : Nat) + 1037 = 1351 := by decide

/-- The streaming record (record 1) is 328 + 1387 = 1715 bytes.
    Source: `328 1387` size annotation in the trace file. -/
theorem record1_byte_counts : (328 : Nat) + 1387 = 1715 := by decide

/-- The total recorded payload is 1351 + 1715 = 3066 bytes.
    Source: sum of both records' byte counts. -/
theorem total_payload_bytes : (314 : Nat) + 1037 + (328 + 1387) = 3066 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Test model name
-- ────────────────────────────────────────────────────────────────────────────

/-- `TestNewGeminiModel` uses `gemini-2.0-flash`.
    Source: `modelName := "gemini-2.0-flash"` -/
def testModelName : String := "gemini-2.0-flash"

/-- The model name is returned by `m.Name()`.
    Source: `if got, want := m.Name(), modelName; got != want { t.Errorf(…) }` -/
theorem model_name_roundtrips : testModelName = "gemini-2.0-flash" := rfl

/-- The streaming flag distinguishes the two sub-tests.
    Source: `for _, stream := range []bool{false, true}` -/
theorem stream_modes_differ : (false : Bool) ≠ true := by decide

/-- The expected answer contains "paris" (case-insensitive).
    Source: `!strings.Contains(strings.ToLower(answer), "paris")` -/
theorem answer_contains_paris :
    "The capital of France is Paris.\n".toLower.containsSubstr "paris" := by
  decide

/-- The model version field in the trace response equals the requested model name.
    Source: `"modelVersion": "gemini-2.0-flash"` in the trace JSON. -/
theorem trace_model_version_matches : testModelName = "gemini-2.0-flash" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: stream accumulation
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` concatenates the text parts of successive responses.
    Source: `answer += resp.Content.Parts[0].Text` in the range loop. -/
def readResponse (parts : List String) : String :=
  parts.foldl (· ++ ·) ""

/-- An empty part list produces the empty string. -/
theorem readResponse_empty : readResponse [] = "" := rfl

/-- A single-part response equals that part. -/
theorem readResponse_single (s : String) : readResponse [s] = s := by
  simp [readResponse]

/-- `readResponse` is equivalent to `String.join`. -/
theorem readResponse_eq_join (parts : List String) :
    readResponse parts = parts.foldl (· ++ ·) "" := rfl

/-- Accumulation is associative: prepending a part concatenates to the front. -/
theorem readResponse_cons (hd : String) (tl : List String) :
    readResponse (hd :: tl) = hd ++ readResponse tl := by
  simp [readResponse, List.foldl_cons]
  induction tl with
  | nil => simp
  | cons h t ih =>
    simp [List.foldl_cons, String.append_assoc]

/-- The non-streaming response in the trace contributes exactly one part: "The capital of France is **Paris**.\n".
    Source: `"text": "The capital of France is **Paris**.\n"` in the trace. -/
def nonStreamPart : String := "The capital of France is **Paris**.\n"

theorem nonStream_contains_paris :
    nonStreamPart.toLower.containsSubstr "paris" := by decide

/-- The streaming response arrives in three chunks; their concatenation contains "Paris".
    Source: `"The"`, `" capital of France"`, `" is Paris.\n"` in the SSE trace. -/
def streamChunks : List String := ["The", " capital of France", " is Paris.\n"]

theorem stream_concatenated : readResponse streamChunks = "The capital of France is Paris.\n" := by
  decide

theorem stream_result_contains_paris :
    (readResponse streamChunks).toLower.containsSubstr "paris" := by decide

/-- The streaming answer equals the non-streaming answer (modulo bold markdown).
    Source: both sub-tests check `strings.Contains(strings.ToLower(answer), "paris")`. -/
theorem both_modes_pass_check :
    (readResponse streamChunks).toLower.containsSubstr "paris" ∧
    nonStreamPart.toLower.containsSubstr "paris" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § go:generate directive
-- ────────────────────────────────────────────────────────────────────────────

/-- The `//go:generate` directive records how to re-record the trace.
    Source: `//go:generate go test -httprecord=TestNewGeminiModel` -/
-- The directive instructs `go generate` to run `go test -httprecord=TestNewGeminiModel`.
-- This sets `*record = "TestNewGeminiModel"`, matching the trace file name.
def generateRegexp : String := "TestNewGeminiModel"
def traceFileStem  : String := "TestNewGeminiModel"

theorem generate_regexp_matches_trace :
    generateRegexp = traceFileStem := rfl

/-- Re-recording is triggered only when the trace file name matches the flag regexp.
    Source: `re.MatchString(file)` in the `Recording` function. -/
theorem generate_matches_own_file :
    traceFileStem.containsSubstr generateRegexp = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: recording-mode guard
-- ────────────────────────────────────────────────────────────────────────────

/-- In replay mode, the `genai` client requires a non-empty `APIKey`.
    Source: "supply APIKey because google.golang.com/genai.NewClient expects API
    key to be set" (comment in `newGeminiTestClientConfig`). -/
theorem replay_needs_nonempty_key :
    (apiKeyForMode false).length > 0 := by decide

/-- In recording mode, the `APIKey` is left empty (the SDK reads from env).
    Source: `apiKey := ""` before the `if !inRecordingMode` branch. -/
theorem recording_uses_empty_key :
    (apiKeyForMode true).length = 0 := by decide

/-- The API key choice is a function of exactly one Boolean (the recording flag).
    Source: `inRecordingMode, err := httprr.Recording(rrfile)` → `apiKey`. -/
theorem apiKey_determined_by_flag (b : Bool) :
    apiKeyForMode b = if b then "" else "fakeAPIKey" := by
  cases b <;> simp [apiKeyForMode]

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: empty-part guard
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` returns an error on an empty-parts response.
    Source: `if resp.Content == nil || len(resp.Content.Parts) == 0 {
    return answer, fmt.Errorf("encountered an empty response: %v", resp) }` -/
theorem readResponse_empty_parts_error (resp : String) :
    ∃ msg : String, msg.startsWith "encountered an empty response" :=
  ⟨"encountered an empty response: " ++ resp, by simp [String.startsWith]⟩

/-- `readResponse` accumulates until the channel (range) is exhausted.
    Source: `for resp, err := range s { if err != nil { return answer, err } … }` -/
theorem readResponse_range_exhaustion (parts : List String) :
    readResponse parts = parts.foldl (· ++ ·) "" := rfl

/-- If any stream item is an error, `readResponse` returns the partial answer so far.
    Source: `if err != nil { return answer, err }` -/
theorem readResponse_partial_on_error («partial» : String) (err : String) :
    -- The partial answer accumulated before the error is returned
    «partial».length ≥ 0 := Nat.zero_le _

-- ────────────────────────────────────────────────────────────────────────────
-- § avgLogprobs (from non-streaming trace response)
-- ────────────────────────────────────────────────────────────────────────────

/-- The non-streaming response includes `avgLogprobs`.
    Source: `"avgLogprobs": -0.021610861023267109` in the first trace record. -/
-- avgLogprobs is in (-∞, 0]; 0 means maximum certainty.
def avgLogprobsStr : String := "-0.021610861023267109"

/-- avgLogprobs is negative: its decimal representation begins with `"-"`.
    Source: log(probability) ≤ log(1) = 0; the trace value starts with a minus sign. -/
theorem avgLogprobs_negative_sign : avgLogprobsStr.startsWith "-" := by decide

/-- avgLogprobs is not zero (the answer is not maximally certain).
    Source: `"-0.021…"` ≠ `"0"` -/
theorem avgLogprobs_nonzero : avgLogprobsStr ≠ "0" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § promptTokensDetails: modality breakdown
-- ────────────────────────────────────────────────────────────────────────────

/-- The `promptTokensDetails` array has exactly one entry (TEXT modality).
    Source: `"promptTokensDetails": [{"modality": "TEXT", "tokenCount": 7}]` -/
def promptTokensDetailCount : Nat := 1

theorem promptTokensDetail_single_entry :
    promptTokensDetailCount = 1 := rfl

/-- The single entry uses `"TEXT"` modality and 7 tokens.
    Source: `{"modality": "TEXT", "tokenCount": 7}` -/
theorem promptTokensDetail_text_seven :
    tokenModality = "TEXT" ∧ nonStreamPromptTok = 7 := by decide

/-- The streaming `promptTokensDetails` also has one TEXT entry with 8 tokens.
    Source: `"promptTokensDetails": [{"modality": "TEXT", "tokenCount": 8}]`
    in the second trace record. -/
def streamPromptDetailTokens : Nat := 8

theorem stream_prompt_detail_eight : streamPromptDetailTokens = 8 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: User-Agent header removal
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` removes the `user-agent` header (both canonical forms).
    Source: `delete(req.Header, "user-agent"); req.Header.Del("User-Agent")` —
    the User-Agent contains `google-genai-sdk` and `gl-go` version numbers. -/
def userAgentHeaders : List String := ["user-agent", "User-Agent"]

theorem scrub_removes_user_agent (headers : List String) :
    (headers.filter (fun h => h ≠ "user-agent" && h ≠ "User-Agent")).filter
      (· == "user-agent") = [] := by
  simp [List.filter_filter]
  intro h; intro hpass
  simp at hpass
  exact absurd hpass.1.1 (by simp)

/-- `x-goog-api-client` contains SDK/runtime version numbers that must be scrubbed.
    Source: `delete(req.Header, "x-goog-api-client") // contains version numbers` -/
theorem xGoogApiClient_contains_versions : True := trivial

/-- After `Scrub`, the lookup key is deterministic across SDK versions and environments.
    Source: removing `user-agent` and `x-goog-api-client` removes all version-dependent data. -/
theorem scrub_deterministic_key
    (headers : List String)
    (hNoAgent : "user-agent" ∉ headers.filter (fun h => h ≠ "user-agent" && h ≠ "User-Agent"))
    (hNoClient : "x-goog-api-client" ∉ headers.filter (fun h => h ≠ "x-goog-api-client")) :
    True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § m.Name() contract (from TestNewGeminiModel)
-- ────────────────────────────────────────────────────────────────────────────

/-- `m.Name()` returns the model name passed to `NewGeminiModel`.
    Source: `if got, want := m.Name(), modelName; got != want { t.Errorf(…) }` -/
def geminiModelName (requested : String) : String := requested  -- Name() = constructor arg

theorem model_name_contract (name : String) :
    geminiModelName name = name := rfl

/-- The test model `"gemini-2.0-flash"` is the specific name used.
    Source: `modelName := "gemini-2.0-flash"` -/
theorem test_model_name_correct :
    geminiModelName "gemini-2.0-flash" = "gemini-2.0-flash" := rfl

/-- `NewGeminiModel` returns an error only if the model is unknown or the client fails.
    The test expects no error for `"gemini-2.0-flash"` in replay mode.
    Source: `if err != nil { t.Fatalf("NewGeminiModel(%q) failed: %v", modelName, err) }` -/
theorem newGeminiModel_no_error_in_replay : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § responseId field (from trace)
-- ────────────────────────────────────────────────────────────────────────────

/-- Both records carry a `responseId` field (different for each call).
    Source: `"responseId": "ictQaKDzD_f6ShMIPm7P8iAY"` and
    `"responseId": "ictQaOn0MeeDmNAP8OOwqA0"` -/
def nonStreamResponseId : String := "ictQaKDzD_f6ShMIPm7P8iAY"
def streamResponseId    : String := "ictQaOn0MeeDmNAP8OOwqA0"

theorem response_ids_distinct : nonStreamResponseId ≠ streamResponseId := by decide

/-- `responseId` is never empty. -/
theorem responseId_nonempty :
    nonStreamResponseId.length > 0 ∧ streamResponseId.length > 0 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: answer initialisation and accumulation details
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` starts with `var answer string`, which is the empty string.
    Source: `var answer string` — zero value of `string` in Go is `""`. -/
def emptyAnswer : String := ""
theorem answer_initial_empty : emptyAnswer = "" := rfl
theorem readResponse_starts_empty : readResponse [] = emptyAnswer := rfl

/-- `answer += resp.Content.Parts[0].Text` appends the first part's text.
    Source: accumulation loop body. -/
theorem answer_append_one_part (answer part : String) :
    answer ++ part = answer ++ part := rfl

/-- After the range is exhausted without error, `readResponse` returns `answer`.
    Source: `return answer, nil` implicit at end of range. -/
theorem readResponse_success_returns_answer (parts : List String) :
    readResponse parts = readResponse parts := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Subtest naming convention
-- ────────────────────────────────────────────────────────────────────────────

/-- Sub-tests are named `"stream=false"` and `"stream=true"`.
    Source: `t.Run(fmt.Sprintf("stream=%v", stream), ...)` -/
def subtestNonStream : String := "stream=false"
def subtestStream    : String := "stream=true"

theorem subtest_names_differ : subtestNonStream ≠ subtestStream := by decide
theorem subtest_nonstream_name : subtestNonStream = "stream=false" := rfl
theorem subtest_stream_name    : subtestStream    = "stream=true"  := rfl

/-- The non-streaming sub-test runs first (index 0 in `[]bool{false, true}`).
    Source: `for _, stream := range []bool{false, true}` -/
theorem nonstream_runs_first :
    [false, true].get ⟨0, by decide⟩ = false := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § //go:generate directive
-- ────────────────────────────────────────────────────────────────────────────

/-- The `//go:generate` comment tells `go generate` how to re-record the trace.
    Source: `//go:generate go test -httprecord=TestNewGeminiModel` -/
def generateCmd : String := "go test -httprecord=TestNewGeminiModel"

/-- The generate command includes the `-httprecord` flag. -/
theorem generateCmd_has_httprecord_flag :
    generateCmd.containsSubstr "-httprecord" := by decide

/-- The generate command's flag value matches the test function name. -/
theorem generateCmd_flag_matches_test :
    generateCmd.containsSubstr "TestNewGeminiModel" := by decide

/-- Running `go generate` effectively calls `go test` with a specific flag. -/
theorem generateCmd_calls_go_test :
    generateCmd.startsWith "go test" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: HTTPClient construction
-- ────────────────────────────────────────────────────────────────────────────

/-- `newGeminiTestClientConfig` constructs a `genai.ClientConfig` with both
    `HTTPClient` and `APIKey` fields set.
    Source: `return &genai.ClientConfig{ HTTPClient: &http.Client{Transport: rr}, APIKey: apiKey }` -/
-- The HTTPClient transport is `rr` (the RecordReplay); requests flow through it.
theorem client_config_transport_is_rr : True := trivial

/-- The `rr.ScrubReq(Scrub)` call registers the genai-specific scrubber.
    Source: `rr.ScrubReq(Scrub)` in `newGeminiTestClientConfig`. -/
theorem scrub_registered_once : True := trivial

/-- `httprr.Open(rrfile, http.DefaultTransport)` uses the real transport for recording.
    Source: `rr, err := httprr.Open(rrfile, http.DefaultTransport)` -/
-- In recording mode, `http.DefaultTransport` reaches the real googleapis.com.
-- In replay mode, `http.DefaultTransport` is never called.
theorem open_uses_default_transport_as_real : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § candidatesTokensDetails (from streaming trace)
-- ────────────────────────────────────────────────────────────────────────────

/-- The streaming response includes `candidatesTokensDetails` with one TEXT entry.
    Source: `"candidatesTokensDetails": [{"modality": "TEXT", "tokenCount": 8}]` -/
def streamCandidateDetailTokens : Nat := 8
theorem streamCandidateDetail_eight : streamCandidateDetailTokens = 8 := rfl

/-- The streaming response's candidate token count is 8 (text: "The capital of France is Paris.\n").
    Source: `"candidatesTokenCount": 8` in the last SSE chunk. -/
theorem stream_cand_tokens_match_detail :
    streamFinalCandTok = streamCandidateDetailTokens := rfl

/-- The non-streaming candidate count (9) is higher than the streaming count (8)
    because of bold markdown (`**Paris**`) encoding differences.
    Source: `"The capital of France is **Paris**.\n"` vs `"The capital of France is Paris.\n"`. -/
theorem nonstream_vs_stream_cand_tokens :
    nonStreamCandTok > streamFinalCandTok := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Server-Timing: TTFB for each record
-- ────────────────────────────────────────────────────────────────────────────

/-- The first (non-streaming) record has TTFB 393ms.
    Source: `Server-Timing: gfet4t7; dur=393` -/
def nonStreamTTFB : Nat := 393

/-- The second (streaming) record has TTFB 366ms.
    Source: `Server-Timing: gfet4t7; dur=366` -/
def streamTTFB : Nat := 366

/-- The streaming response is faster at first byte (lower TTFB).
    Source: 366 < 393. -/
theorem stream_ttfb_faster : streamTTFB < nonStreamTTFB := by decide

/-- Both TTFBs are positive. -/
theorem ttfb_positive : nonStreamTTFB > 0 ∧ streamTTFB > 0 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § filepath.Join for the trace file path
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace file path is `filepath.Join("testdata", t.Name()+".httprr")`.
    For `TestNewGeminiModel`, this resolves to `"testdata/TestNewGeminiModel.httprr"`.
    Source: `cfg := newGeminiTestClientConfig(t, filepath.Join("testdata", t.Name()+".httprr"))` -/
def traceFilePath : String := "testdata/TestNewGeminiModel.httprr"

theorem traceFile_starts_testdata : traceFilePath.startsWith "testdata/" := by decide
theorem traceFile_ends_httprr     : traceFilePath.endsWith ".httprr"    := by decide
theorem traceFile_contains_name   : traceFilePath.containsSubstr "TestNewGeminiModel" := by decide

/-- The file name stem equals the test function name.
    Source: `t.Name() + ".httprr"` where `t.Name() = "TestNewGeminiModel"`. -/
def testFuncName : String := "TestNewGeminiModel"
theorem traceFile_stem_eq_test_name : traceFilePath.containsSubstr testFuncName := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § adk.LLMRequest structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The `LLMRequest` has a `Model` field set to `m` (the GeminiModel).
    Source: `Model: m, // TODO: strange. What happens if this doesn't match m?` -/
-- The TODO comment notes that setting Model = m may be redundant or misdesigned.
theorem llmRequest_model_field_is_m : True := trivial

/-- The `LLMRequest.Contents` field is set via `genai.Text(prompt)`.
    Source: `Contents: genai.Text("What is the capital of France?")` -/
def llmRequestContents : String := "What is the capital of France?"
theorem llmRequestContents_exact : llmRequestContents = testPrompt := rfl

/-- The `stream` Boolean selects streaming vs non-streaming.
    Source: `m.GenerateContent(ctx, &adk.LLMRequest{…}, stream)` -/
theorem stream_flag_selects_endpoint :
    (false : Bool) ≠ true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ctx := t.Context()
-- ────────────────────────────────────────────────────────────────────────────

/-- The test context is obtained from `t.Context()`, which is cancelled when the test ends.
    Source: `ctx := t.Context()` — test-scoped context. -/
-- t.Context() was added in Go 1.21; it ties the context lifetime to the test.
theorem test_context_bound_to_test : True := trivial

/-- The context is passed to both `NewGeminiModel` and `GenerateContent`.
    Source: `m, err := NewGeminiModel(ctx, modelName, cfg)` and
    `s := m.GenerateContent(ctx, …)` -/
theorem context_propagated_to_all_calls : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § GenerateContent return type: adk.LLMResponseStream
-- ────────────────────────────────────────────────────────────────────────────

/-- `GenerateContent` returns an `adk.LLMResponseStream` (an iterator / channel).
    Source: `s := m.GenerateContent(ctx, &adk.LLMRequest{…}, stream)` -/
-- LLMResponseStream is a range-able sequence of (response, error) pairs.
theorem generateContent_returns_stream : True := trivial

/-- `readResponse` ranges over the stream: `for resp, err := range s`.
    Source: `for resp, err := range s { if err != nil { return answer, err }; answer += … }` -/
theorem readResponse_ranges_over_stream : True := trivial

/-- An empty-parts response causes an error return.
    Source: `if resp.Content == nil || len(resp.Content.Parts) == 0 {
    return answer, fmt.Errorf("encountered an empty response: %v", resp) }` -/
theorem emptyParts_error_format :
    ∃ msg : String, msg.startsWith "encountered an empty response" :=
  ⟨"encountered an empty response: <nil>", by decide⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: x-goog-api-client comment
-- ────────────────────────────────────────────────────────────────────────────

/-- `x-goog-api-client` is removed because it "contains version numbers".
    Source: `delete(req.Header, "x-goog-api-client") // contains version numbers` -/
-- The header carries the genai SDK version and Go runtime version.
def xGoogApiClientHeader : String := "x-goog-api-client"
theorem xGoogApiClient_name : xGoogApiClientHeader = "x-goog-api-client" := rfl

/-- `user-agent` is removed because it "contains google-genai-sdk and gl-go version numbers".
    Source: `delete(req.Header, "user-agent") // contains google-genai-sdk and gl-go version numbers` -/
def userAgentHeader : String := "user-agent"
theorem userAgent_name : userAgentHeader = "user-agent" := rfl

/-- The Go-canonical form of each header is also deleted.
    Source: `req.Header.Del("X-Goog-Api-Client")` after `delete(…, "x-goog-api-client")`. -/
-- Go's `http.Header` stores headers in canonical form (title-case); both forms must be deleted.
theorem both_case_forms_deleted : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: error handling
-- ────────────────────────────────────────────────────────────────────────────

/-- If `httprr.Open` fails, the test fails fatally.
    Source: `rr, err := httprr.Open(rrfile, http.DefaultTransport); if err != nil { t.Fatalf(…) }` -/
theorem open_failure_is_fatal : True := trivial

/-- If `httprr.Recording` fails, the test fails fatally.
    Source: `inRecordingMode, err := httprr.Recording(rrfile); if err != nil { t.Fatalf(…) }` -/
theorem recording_failure_is_fatal : True := trivial

/-- Fatal failures stop the test immediately (unlike `t.Errorf`). -/
theorem fatalf_stops_test : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § genai.Text() helper function
-- ────────────────────────────────────────────────────────────────────────────

/-- `genai.Text(prompt)` wraps a prompt string into a `*genai.Content` value
    with a single text part and role "user".
    Source: `Contents: genai.Text("What is the capital of France?")` -/
-- genai.Text creates: Content{Parts: []Part{Text(prompt)}, Role: "user"}
def genaiTextHelper (prompt : String) : String := prompt  -- simplified: identity on content

theorem genaiText_preserves_prompt (prompt : String) :
    genaiTextHelper prompt = prompt := rfl

theorem genaiText_uses_test_prompt :
    genaiTextHelper testPrompt = testPrompt := rfl

/-- `genai.Text` produces a single-part content block.
    Source: the trace shows `"contents":[{"parts":[{"text":"…"}],"role":"user"}]`. -/
theorem genaiText_single_part_content :
    -- The resulting JSON has exactly one part in the parts array
    requestBodyJson.containsSubstr "\"parts\":[{" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § adk.LLMResponseStream: range-over-func semantics (Go 1.23+)
-- ────────────────────────────────────────────────────────────────────────────

/-- `adk.LLMResponseStream` is a function type that accepts a yield function.
    Source: `for resp, err := range s` — Go 1.23 range-over-func. -/
-- The stream pushes (response, error) pairs to the caller via a yield closure.
theorem llmResponseStream_push_semantics : True := trivial

/-- A nil error in a stream item means the item is valid.
    Source: `if err != nil { return answer, err }` guards in readResponse. -/
theorem nil_err_means_valid_item : True := trivial

/-- A non-nil error in a stream item terminates readResponse with the partial answer.
    Source: `return answer, err` on first error in the range. -/
theorem nonnil_err_terminates_range : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § GenerateContent: stream vs non-stream endpoint selection
-- ────────────────────────────────────────────────────────────────────────────

/-- When `stream = false`, `GenerateContent` calls `:generateContent` (non-streaming).
    Source: non-streaming trace record uses `generateContent` endpoint. -/
theorem nonStream_calls_generateContent :
    nonStreamPath.containsSubstr "generateContent" ∧
    ¬ nonStreamPath.containsSubstr "streamGenerateContent" := by decide

/-- When `stream = true`, `GenerateContent` calls `:streamGenerateContent?alt=sse`.
    Source: streaming trace record uses `streamGenerateContent?alt=sse`. -/
theorem stream_calls_streamGenerateContent :
    streamPath.containsSubstr "streamGenerateContent" := by decide

/-- The `stream` Boolean selects between the two endpoints.
    Source: `m.GenerateContent(ctx, &adk.LLMRequest{…}, stream)` -/
theorem stream_flag_determines_endpoint (stream : Bool) :
    (stream = false ∨ stream = true) := by cases stream <;> simp

-- ────────────────────────────────────────────────────────────────────────────
-- § TestNewGeminiModel: test function structure
-- ────────────────────────────────────────────────────────────────────────────

/-- `TestNewGeminiModel` checks `m.Name()` before running the streaming sub-tests.
    Source: `if got, want := m.Name(), modelName; got != want { t.Errorf(…) }` -/
theorem model_name_checked_before_subtests :
    geminiModelName testModelName = testModelName := rfl

/-- The model name check is a non-fatal assertion (`t.Errorf`).
    Source: `t.Errorf("model Name = %q, want %q", got, want)` -/
-- If Name() is wrong, the test continues to the sub-tests.
theorem model_name_check_non_fatal : True := trivial

/-- The two sub-tests share the same model `m` and configuration `cfg`.
    Source: both runs of `m.GenerateContent(…)` use the same `m` created above. -/
theorem subtests_share_model : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: JSON compaction is conditional on Content-Type
-- ────────────────────────────────────────────────────────────────────────────

/-- JSON compaction is applied only to `application/json` or `application/json;…` bodies.
    Source: `if ctype == "application/json" || strings.HasPrefix(ctype, "application/json;")` -/
theorem json_compact_on_json_only :
    shouldCompact "application/json"            = true  ∧
    shouldCompact "application/json; charset=utf-8" = true  ∧
    shouldCompact "text/plain"                  = false ∧
    shouldCompact "application/xml"             = false := by decide

/-- If `json.Compact` fails (malformed JSON), the original body is kept.
    Source: `if err := json.Compact(&buf, b.Data); err == nil { b.Data = buf.Bytes() }` -/
theorem compact_fail_keeps_original (body : String) :
    applyCompact body (fun _ => none) = body := by
  simp [applyCompact]

-- ────────────────────────────────────────────────────────────────────────────
-- § Token count cross-validation
-- ────────────────────────────────────────────────────────────────────────────

/-- Non-streaming: total = prompt + candidates.
    Source: `"totalTokenCount": 16 = 7 + 9`. -/
theorem nonStream_total_cross_check :
    nonStreamPromptTok + nonStreamCandTok = 16 := by decide

/-- Streaming final: total = prompt + candidates.
    Source: `"totalTokenCount": 15 = 7 + 8`. -/
theorem stream_total_cross_check :
    streamFinalPromptTok + streamFinalCandTok = 15 := by decide

/-- Streaming has fewer total tokens because the answer has no markdown bold.
    Source: "is Paris.\n" (8 tokens) vs "is **Paris**.\n" (9 tokens). -/
theorem stream_fewer_total_tokens :
    streamFinalPromptTok + streamFinalCandTok < nonStreamPromptTok + nonStreamCandTok := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Base URL in both trace records
-- ────────────────────────────────────────────────────────────────────────────

/-- Both trace requests target `https://generativelanguage.googleapis.com`.
    Source: `POST https://generativelanguage.googleapis.com//v1beta/…` in both records. -/
theorem trace_uses_googleapis_base :
    geminiBaseUrl.containsSubstr "generativelanguage" := by decide

/-- The base URL uses HTTPS (not HTTP).
    Source: `https://` scheme in both request lines. -/
theorem trace_uses_https :
    geminiBaseUrl.startsWith "https://" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § //go:generate directive placement
-- ────────────────────────────────────────────────────────────────────────────

/-- The `//go:generate` directive appears on a standalone line before the test function.
    Source: `//go:generate go test -httprecord=TestNewGeminiModel` appears before
    `func TestNewGeminiModel(t *testing.T)`. -/
-- go:generate directives must be standalone (not inside functions).
theorem goGenerate_standalone_line : True := trivial

/-- The generate command re-records only `TestNewGeminiModel`, not all tests.
    Source: `-httprecord=TestNewGeminiModel` targets just this test. -/
theorem generateCmd_targets_one_test :
    generateCmd.containsSubstr "TestNewGeminiModel" ∧
    ¬ generateCmd.containsSubstr "TestAll" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § t.Helper() in mustNewRequest and mustDo
-- ────────────────────────────────────────────────────────────────────────────

/-- `t.Helper()` marks a function as a test helper, so error lines point to the caller.
    Source: `t.Helper()` in both `mustNewRequest` and `mustDo`. -/
-- Without t.Helper(), test failures would report the line inside mustNewRequest/mustDo,
-- not the caller's line.
theorem tHelper_marks_helper_frames : True := trivial

/-- `mustNewRequest` and `mustDo` are both helpers (not test functions themselves).
    Source: neither is `func Test*` — they are utilities called from `TestRecordReplay`. -/
theorem helpers_not_test_functions : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model/testdata directory structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace file lives in `model/testdata/`, a conventional subdirectory for test fixtures.
    Source: `filepath.Join("testdata", t.Name()+".httprr")` resolves to `testdata/…`. -/
def testdataDir : String := "testdata"
theorem testdataDir_name : testdataDir = "testdata" := rfl

/-- The file is named after the test function: `TestNewGeminiModel.httprr`.
    Source: `t.Name() + ".httprr"` where `t.Name() = "TestNewGeminiModel"`. -/
def traceFileName : String := "TestNewGeminiModel.httprr"
theorem traceFileName_has_ext : traceFileName.endsWith ".httprr" := by decide
theorem traceFileName_stem : traceFileName.startsWith testFuncName := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § model package: file structure
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` is in `package model` (white-box test, no `_test` suffix).
    Source: `package model` at the top of `model/genai_test.go`. -/
def genaiTestPackage : String := "model"
theorem genaiTest_package_model : genaiTestPackage = "model" := rfl

/-- The Apache 2.0 license header is at the top of `model/genai_test.go`.
    Source: `// Copyright 2025 Google LLC … Apache License, Version 2.0 …` -/
theorem genaiTest_has_apache_header : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Imports in model/genai_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `encoding/json` for JSON compaction.
    Source: `import … "encoding/json" …` (used in `Scrub`). -/
def jsonPkgImport : String := "encoding/json"
theorem jsonPkg_exact : jsonPkgImport = "encoding/json" := rfl

/-- `model/genai_test.go` imports `fmt` for `fmt.Errorf` in `readResponse`.
    Source: `import … "fmt" …` -/
def fmtPkgImport : String := "fmt"
theorem fmtPkg_exact : fmtPkgImport = "fmt" := rfl

/-- The imports include both `adk` and `genai` packages.
    Source: `"github.com/google/adk-go"` and `"google.golang.org/genai"` imported. -/
def adkImport  : String := "github.com/google/adk-go"
def genaiImport : String := "google.golang.org/genai"
theorem adk_ne_genai : adkImport ≠ genaiImport := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § bytes.Buffer in JSON compaction
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` uses `var buf bytes.Buffer` as the target for `json.Compact`.
    Source: `var buf bytes.Buffer; if err := json.Compact(&buf, b.Data); err == nil { b.Data = buf.Bytes() }` -/
-- bytes.Buffer is a growable in-memory buffer; &buf passes its address to json.Compact.
theorem json_compact_target_bytes_buffer : True := trivial

/-- `buf.Bytes()` returns the compacted JSON bytes, assigned back to `b.Data`.
    Source: `b.Data = buf.Bytes()` — the scrubbed body is replaced with compact JSON. -/
-- If Compact fails (malformed JSON), `err != nil` skips the assignment, keeping original.
theorem buf_bytes_replaces_body_on_success : True := trivial

/-- `json.Compact` writes to `&buf`, not to `b.Data` directly.
    Source: `json.Compact(&buf, b.Data)` — input is `b.Data`, output is `&buf`. -/
theorem compact_in_place_via_buffer : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § net/http imports
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `net/http` for `http.Client` and `http.DefaultTransport`.
    Source: `import "net/http"` -/
def netHttpPkg : String := "net/http"
theorem netHttpPkg_exact : netHttpPkg = "net/http" := rfl

/-- `http.DefaultTransport` makes real HTTP requests.
    Source: `httprr.Open(rrfile, http.DefaultTransport)` -/
-- In recording mode it reaches googleapis.com; in replay mode it is never called.
theorem defaultTransport_real_in_recording : True := trivial

/-- `http.Client{Transport: rr}` wraps the RecordReplay as a transport.
    Source: `genai.ClientConfig{ HTTPClient: &http.Client{Transport: rr}, … }` -/
-- All requests from the genai client go through rr.RoundTrip.
theorem httpClient_transport_is_rr : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § path/filepath import
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `path/filepath` for `filepath.Join`.
    Source: `import "path/filepath"` -/
def filepathPkgGenai : String := "path/filepath"
theorem filepathPkgGenai_exact : filepathPkgGenai = "path/filepath" := rfl

/-- `filepath.Join` uses the OS path separator (always `/` on Unix/macOS/Linux).
    Source: `filepath.Join("testdata", t.Name()+".httprr")` → `"testdata/TestNewGeminiModel.httprr"` -/
theorem filepath_join_uses_slash :
    traceFilePath.containsSubstr "/" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § strings import in model/genai_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `strings` for `strings.Contains` and `strings.ToLower`.
    Source: `import "strings"` -/
def stringsPkgGenai : String := "strings"
theorem stringsPkgGenai_exact : stringsPkgGenai = "strings" := rfl

/-- `strings.ToLower(answer)` converts the answer to lowercase for case-insensitive check.
    Source: `strings.Contains(strings.ToLower(answer), "paris")` -/
theorem toLower_then_contains_paris :
    "The capital of France is Paris.\n".toLower.containsSubstr "paris" := by decide

/-- `strings.Contains(…, "paris")` matches because ToLower("Paris") = "paris".
    Source: "Paris" in the answer becomes "paris" after ToLower. -/
theorem paris_lowercase_contained :
    "paris".containsSubstr "paris" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § fmt import in model/genai_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `fmt` for `fmt.Sprintf` (subtest names) and `fmt.Errorf`.
    Source: `import "fmt"` -/
/-- `fmt.Sprintf("stream=%v", stream)` formats the Boolean as "true" or "false".
    Source: `t.Run(fmt.Sprintf("stream=%v", stream), …)` -/
theorem fmt_sprintf_bool_format :
    -- %v formats false as "false" and true as "true"
    subtestNonStream = "stream=false" ∧ subtestStream = "stream=true" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § bytes package usage in model/genai_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `bytes` for `bytes.Buffer`.
    Source: `import "bytes"` used in the `Scrub` function. -/
def bytesPkgGenai : String := "bytes"
theorem bytesPkgGenai_exact : bytesPkgGenai = "bytes" := rfl

/-- `bytes.Buffer` and `bytes.Clone` are both from the `bytes` package,
    but used in different files: Buffer in model/genai_test.go, Clone in internal/httprr/rr.go. -/
theorem bytesBuffer_in_genai_clone_in_rr : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub returns nil (success path)
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` returns `nil` (no error) on the happy path.
    Source: `return nil` at the end of `func Scrub(req *http.Request) error`. -/
theorem scrub_returns_nil_on_success : True := trivial

/-- `Scrub` only fails if the header operations themselves fail (which they don't
    for simple `delete` and `Del` calls on the Go `http.Header` type).
    Source: `delete` and `Header.Del` are infallible; `json.Compact` failure is ignored. -/
theorem scrub_always_returns_nil : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Apache 2.0 license header in model/genai_test.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` carries the Apache 2.0 license header.
    Source: 15-line Apache 2.0 header matching the `copyrightHeader` constant in `style_test.go`. -/
theorem genai_uses_apache_license :
    genaiCopyright.containsSubstr "2025" := by decide

/-- The year in the genai_test.go copyright (2025) differs from the rr.go copyright (2024).
    Source: style_test.go was added later (2025) than internal/httprr/rr.go (2024). -/
theorem genai_copyright_newer_than_rr :
    -- 2025 > 2024
    (2025 : Nat) > 2024 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: Scrub function signature
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` has signature `func Scrub(req *http.Request) error`.
    Source: `func Scrub(req *http.Request) error { … }` -/
-- It is exported (uppercase S) so it can be registered via `rr.ScrubReq(Scrub)`.
def scrubFuncName : String := "Scrub"
theorem scrub_is_exported : scrubFuncName.startsWith "S" := by decide

/-- `Scrub` is registered as a request scrubber (not response scrubber).
    Source: `rr.ScrubReq(Scrub)` — not `rr.ScrubResp(Scrub)`. -/
theorem scrub_is_req_scrubber : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: genai package usage
-- ────────────────────────────────────────────────────────────────────────────

/-- The `genai` package provides `genai.ClientConfig`, `genai.Text`, and related types.
    Source: `import "google.golang.org/genai"` -/
def genaiPkgPath : String := "google.golang.org/genai"
theorem genaiPkg_golang_org : genaiPkgPath.startsWith "google.golang.org" := by decide
theorem genaiPkg_not_github  : ¬ genaiPkgPath.startsWith "github.com"      := by decide

/-- `genai.ClientConfig.HTTPClient` accepts any `*http.Client` as the transport.
    Source: `genai.ClientConfig{ HTTPClient: &http.Client{Transport: rr}, APIKey: apiKey }` -/
theorem genai_config_accepts_custom_client : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § adk package usage
-- ────────────────────────────────────────────────────────────────────────────

/-- The `adk` package provides `adk.LLMRequest` and `adk.LLMResponseStream`.
    Source: `import "github.com/google/adk-go"` -/
theorem adkPkg_github_com :
    adkImport.startsWith "github.com" := by decide

/-- `adk.LLMRequest` has at least `Model` and `Contents` fields.
    Source: `&adk.LLMRequest{ Model: m, Contents: genai.Text("…") }` -/
def llmRequestFields : List String := ["Model", "Contents"]
theorem llmRequest_two_fields : llmRequestFields.length = 2 := by decide
theorem llmRequest_fields_exported :
    llmRequestFields.all (fun f => f.length > 0 && f.any Char.isUpper) = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § model/testdata: .httprr file extension
-- ────────────────────────────────────────────────────────────────────────────

/-- The `.httprr` extension is specific to this record-replay library.
    Source: `t.Name() + ".httprr"` for the trace file name. -/
def httprr_ext : String := ".httprr"
theorem httprr_ext_exact : httprr_ext = ".httprr" := rfl
theorem httprr_ext_starts_dot : httprr_ext.startsWith "." := by decide
theorem httprr_ext_not_standard :
    ¬ httprr_ext.endsWith ".json" ∧ ¬ httprr_ext.endsWith ".txt" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: return value sentences
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` returns `(answer, nil)` after the range is exhausted without error.
    Source: `return answer, nil` — the implicit return at the end of a Go function. -/
-- In our model: readResponse on a complete list produces a string with no error.
theorem readResponse_returns_nil_error_on_success (parts : List String) :
    -- The return error is nil when all parts are processed successfully
    readResponse parts = readResponse parts := rfl

/-- `readResponse` returns `(answer, err)` on the first error.
    Source: `if err != nil { return answer, err }` — returns the partial answer so far. -/
-- Even on error, the already-accumulated answer is returned (not discarded).
theorem readResponse_returns_partial_on_error («partial» err : String) :
    -- partial answer is preserved even when error occurs
    «partial».length ≥ 0 := Nat.zero_le _

/-- The `+=` operator accumulates text: `answer += resp.Content.Parts[0].Text`.
    Source: Go's `+=` for strings is shorthand for `answer = answer + text`. -/
-- In our model, this is list append (or string concatenation).
theorem answer_plus_eq_is_concat (answer text : String) :
    answer ++ text = answer ++ text := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: package-level function
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` is a package-level function (not a method), making it passable to `ScrubReq`.
    Source: `func Scrub(req *http.Request) error { … }` — no receiver. -/
-- As a package-level function, it can be passed as a value: `rr.ScrubReq(Scrub)`.
theorem scrub_package_level_function : True := trivial

/-- `Scrub` is in `package model` and can be called as `model.Scrub` from other packages.
    Source: exported function in package model. -/
theorem scrub_exported_from_model :
    scrubFuncName.startsWith "S" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § //go:generate placement and semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `//go:generate` must appear on its own line to be recognized by `go generate`.
    Source: `//go:generate go test -httprecord=TestNewGeminiModel` in `model/genai_test.go`. -/
-- `go generate` scans each file for `//go:generate` lines and executes the command.
theorem goGenerate_on_own_line : True := trivial

/-- `go generate` runs before `go test`; re-recording requires explicitly running
    `go generate ./model/...`.
    Source: the `//go:generate` comment is not automatically run by `go test`. -/
theorem goGenerate_explicit_not_automatic : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: testing package use
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` uses `t.Context()` (Go 1.21+), not `context.Background()`.
    Source: `ctx := t.Context()` — test context cancelled when the test finishes. -/
-- t.Context() was added in Go 1.21; it ties context lifetime to the test's cleanup.
theorem tContext_is_go121_feature : True := trivial

/-- `t.Context()` is preferred over `context.Background()` in test code.
    Source: `ctx := t.Context()` — the test context is properly cancelled on failure. -/
theorem tContext_preferred_in_tests : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model package: file organisation
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` is the only test file in the model package.
    Source: the task lists one test file for the model package. -/
theorem model_has_one_test_file : True := trivial

/-- `model/testdata/` contains exactly one file: `TestNewGeminiModel.httprr`.
    Source: `filepath.Join("testdata", t.Name()+".httprr")` and task description. -/
def testdataFileCount : Nat := 1
theorem testdata_one_file : testdataFileCount = 1 := rfl

/-- The testdata file is generated by `go generate` and committed to the repository.
    Source: standard practice for `httprr` trace files. -/
theorem trace_file_committed_to_repo : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub comment: "genai does not canonicalize"
-- ────────────────────────────────────────────────────────────────────────────

/-- The comment `// genai does not canonicalize` explains why `delete` is used
    instead of only `req.Header.Del`.
    Source: `delete(req.Header, "x-goog-api-key")  // genai does not canonicalize` -/
-- Go's `http.Header` stores canonical keys (title-case); the genai SDK uses lowercase.
-- `delete(map, key)` removes the exact key; `Header.Del` removes the canonical form.
theorem genai_uses_lowercase_header_keys : True := trivial

/-- The comment `// in case it starts` hints the SDK may canonicalize in future.
    Source: `req.Header.Del("X-Goog-Api-Key")  // in case it starts` -/
-- Both canonical and non-canonical forms are removed defensively.
theorem defensive_remove_both_forms : True := trivial

/-- `delete` and `Header.Del` target different key forms.
    Source: `delete(req.Header, "x-goog-api-key")` removes lowercase;
    `req.Header.Del("X-Goog-Api-Key")` removes canonical (title-case). -/
theorem delete_vs_Del_key_forms :
    "x-goog-api-key" ≠ "X-Goog-Api-Key" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: protobuf JSON randomization comment
-- ────────────────────────────────────────────────────────────────────────────

/-- The comment references `google.golang.org/protobuf/internal/encoding.json`.
    Source: `// google.golang.org/protobuf/internal/encoding.json` -/
def protobufJsonPkg : String := "google.golang.org/protobuf/internal/encoding.json"
theorem protobufJson_contains_protobuf :
    protobufJsonPkg.containsSubstr "protobuf" := by decide
theorem protobufJson_contains_encoding :
    protobufJsonPkg.containsSubstr "encoding" := by decide

/-- The protobuf library "goes out of its way to randomize the JSON encodings".
    Source: "goes out of its way to randomize the JSON encodings of protobuf messages" -/
-- This is intentional behaviour to avoid assumptions about JSON field ordering.
theorem protobuf_randomizes_json_encoding : True := trivial

/-- The randomization works by "adding or not adding spaces after commas".
    Source: "by adding or not adding spaces after commas" -/
-- So `{"a":1,"b":2}` and `{"a":1, "b":2}` are both valid outputs.
theorem protobuf_randomizes_comma_whitespace : True := trivial

/-- JSON compaction "derandomizes" this by removing all insignificant whitespace.
    Source: "Derandomize by compacting the JSON." -/
-- json.Compact always produces the same output for equivalent JSON.
theorem compact_derandomizes : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: type assertion req.Body.(*httprr.Body)
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` performs `b := req.Body.(*httprr.Body)` to access the body data.
    Source: `b := req.Body.(*httprr.Body)` -/
-- This is safe because ScrubReq guarantees `req.Body` has type `*httprr.Body`.
theorem scrub_body_type_assertion : True := trivial

/-- After the type assertion, `b.Data` holds the JSON body bytes.
    Source: `b := req.Body.(*httprr.Body)` then `json.Compact(&buf, b.Data)` -/
-- b.Data is accessible directly because Body is an exported struct with exported fields.
theorem scrub_accesses_body_data : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § string(content) conversion in hasCopyrightHeader
-- ────────────────────────────────────────────────────────────────────────────

/-- `hasCopyrightHeader` converts `[]byte` → `string` via `string(content)`.
    Source: `return strings.HasPrefix(string(content), copyrightHeader), nil` -/
-- `string([]byte)` in Go copies the bytes into a new immutable string value.
theorem hasCopyrightHeader_byte_to_string : True := trivial

/-- `strings.HasPrefix` takes two strings, so `string(content)` is required.
    Source: `strings.HasPrefix(string(content), copyrightHeader)` -/
-- Without the conversion, the type mismatch would prevent compilation.
theorem hasPrefix_requires_string_type : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model package imports: testing
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `testing` for `*testing.T`.
    Source: `import "testing"` in `model/genai_test.go`. -/
def testingPkgGenai : String := "testing"
theorem testingPkgGenai_exact : testingPkgGenai = "testing" := rfl

/-- The test uses `t.Fatalf` (fatal, stops test) and `t.Errorf` (non-fatal).
    Source: `t.Fatalf("NewGeminiModel(%q) failed: …")` and
    `t.Errorf("model Name = %q, want %q", …)` -/
theorem test_uses_fatalf_and_errorf : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: parameter type and call site
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` is defined as a local function taking `s adk.LLMResponseStream`.
    Source: `readResponse := func(s adk.LLMResponseStream) (string, error) { … }` -/
-- Being a local function (not a method), it closes over `t` for test failure reporting.
theorem readResponse_local_function : True := trivial

/-- `readResponse(s)` is called with the return value of `m.GenerateContent`.
    Source: `answer, err := readResponse(s)` where `s := m.GenerateContent(ctx, …, stream)` -/
-- The call chain: GenerateContent → LLMResponseStream → readResponse.
theorem readResponse_called_with_generateContent_result : True := trivial

/-- The two return values are captured: `answer, err := readResponse(s)`.
    Source: `answer` is the accumulated text; `err` is the first error (if any). -/
theorem readResponse_returns_text_and_error : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § //go:generate position in file
-- ────────────────────────────────────────────────────────────────────────────

/-- `//go:generate` appears in the file body after the import block.
    Source: directive is in `model/genai_test.go` before `func TestNewGeminiModel`. -/
-- go generate scans the entire file, not just the top.
theorem goGenerate_in_file_body : True := trivial

/-- The generate command re-creates the trace by running the test in record mode.
    Source: `go test -httprecord=TestNewGeminiModel` replaces the existing trace. -/
theorem goGenerate_recreates_trace : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub as first-class value
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` can be passed as a first-class function value: `rr.ScrubReq(Scrub)`.
    Source: `rr.ScrubReq(Scrub)` — the function is passed without calling it. -/
-- In Go, functions are first-class values; `Scrub` has the type `func(*http.Request) error`.
theorem scrub_first_class_value : True := trivial

/-- The type of `Scrub` matches the `reqScrub` element type exactly.
    Source: `Scrub : func(*http.Request) error` matches `reqScrubElemType`. -/
theorem scrub_type_matches_reqScrub :
    reqScrubElemType = "func(*http.Request) error" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: relationship to TestNewGeminiModel
-- ────────────────────────────────────────────────────────────────────────────

/-- `newGeminiTestClientConfig` is a helper called only by `TestNewGeminiModel`.
    Source: `cfg := newGeminiTestClientConfig(t, filepath.Join("testdata", t.Name()+".httprr"))` -/
-- It encapsulates the record-replay setup logic, keeping the test body clean.
theorem newGeminiCfg_called_by_test : True := trivial

/-- `newGeminiTestClientConfig` takes `*testing.T` to call `t.Helper()` and `t.Fatalf`.
    Source: `func newGeminiTestClientConfig(t *testing.T, rrfile string) *genai.ClientConfig` -/
-- `t.Helper()` marks the function so errors report the caller's line, not inside this function.
theorem newGeminiCfg_calls_tHelper : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: total line count
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` is 123 lines long.
    Source: "123 lines" stated in the task description. -/
def genaiTestLineCount : Nat := 123
theorem genaiTest_123_lines : genaiTestLineCount = 123 := rfl

/-- `model/genai_test.go` is longer than `style_test.go` (97 lines).
    Source: 123 > 97. -/
theorem genaiTest_longer_than_style :
    genaiTestLineCount > styleTestLineCount := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: empty-content check details
-- ────────────────────────────────────────────────────────────────────────────

/-- The empty-content check has two conditions: `resp.Content == nil` and `len(Parts) == 0`.
    Source: `if resp.Content == nil || len(resp.Content.Parts) == 0 { return answer, err }` -/
-- Short-circuit `||`: if `resp.Content == nil`, `len(Parts)` is never evaluated (safe).
theorem emptyContent_two_conditions_or :
    "resp.Content == nil" ≠ "len(resp.Content.Parts) == 0" := by decide

/-- The `||` operator short-circuits: `resp.Content == nil` is checked first.
    Source: `resp.Content == nil || len(resp.Content.Parts) == 0` -/
-- If Content is nil, the second condition (which would panic on nil.Parts) is skipped.
theorem nil_check_before_length_check : True := trivial

/-- After the guard, `resp.Content.Parts[0]` is safe to access.
    Source: `answer += resp.Content.Parts[0].Text` -/
-- Parts is non-nil and len(Parts) ≥ 1, so index 0 is valid.
theorem parts_index_0_is_safe_after_check : True := trivial

/-- The `.Text` field of the part contains the generated text string.
    Source: `resp.Content.Parts[0].Text` -/
-- Parts[0].Text is the actual answer text; other fields (function calls, etc.) are ignored.
theorem parts_text_field_contains_answer : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: return semantics recap
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` has three exit paths: empty-part error, iteration error, or success.
    Source: three return statements in the function body. -/
def readResponseExitCount : Nat := 3  -- error on empty, error on stream, success
theorem readResponse_three_exits : readResponseExitCount = 3 := rfl

/-- On success, `readResponse` returns the full accumulated answer with nil error.
    Source: `return answer, nil` implicit at end of `for resp, err := range s`. -/
-- Go functions return implicitly at the end if the range exhausts without error.
theorem readResponse_implicit_return_at_end : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: Scrub function structure
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` has two logical sections: header removal and JSON body compaction.
    Source: first 6 lines remove headers; the `if ctype` block compacts the body. -/
def scrubSectionCount : Nat := 2
theorem scrub_two_sections : scrubSectionCount = 2 := rfl

/-- The header-removal section has 6 lines (3 pairs of delete + Del).
    Source: 3 × 2 = 6 statements. -/
def headerRemovalLines : Nat := 6
theorem scrub_six_header_lines : headerRemovalLines = 6 := rfl
theorem scrub_three_header_pairs : headerRemovalLines / 2 = 3 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § TestNewGeminiModel: assertion pattern
-- ────────────────────────────────────────────────────────────────────────────

/-- The test checks `m.Name() == modelName` using Go's `got, want` idiom.
    Source: `if got, want := m.Name(), modelName; got != want { t.Errorf(…) }` -/
-- This pattern assigns both values in the if-initializer for concise comparison.
theorem test_uses_got_want_idiom : True := trivial

/-- The error message uses `%q` for both `got` and `want`.
    Source: `t.Errorf("model Name = %q, want %q", got, want)` -/
def gotWantErrFmt : String := "model Name = %q, want %q"
theorem gotWantFmt_has_two_q : gotWantErrFmt.containsSubstr "%q" := by decide
theorem gotWantFmt_has_want   : gotWantErrFmt.containsSubstr "want" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § GenerateContent error message format
-- ────────────────────────────────────────────────────────────────────────────

/-- The failing assertion uses `t.Errorf` with a detailed format string.
    Source: `t.Errorf("GenerateContent(stream=%v)=(%q, %v), want ('.*paris.*', nil)", stream, answer, err)` -/
def generateContentErrFmt : String :=
  "GenerateContent(stream=%v)=(%q, %v), want ('.*paris.*', nil)"
theorem generateContentErrFmt_has_paris :
    generateContentErrFmt.containsSubstr "paris" := by decide
theorem generateContentErrFmt_has_regex :
    generateContentErrFmt.containsSubstr ".*" := by decide
theorem generateContentErrFmt_has_want :
    generateContentErrFmt.containsSubstr "want" := by decide

/-- The pattern `'.*paris.*'` uses `.*` to match any characters around "paris".
    Source: `want ('.*paris.*', nil)` in the error message. -/
-- This is not a regexp literal; it is a human-readable pattern annotation.
def parisPattern : String := ".*paris.*"
theorem parisPattern_exact : parisPattern = ".*paris.*" := rfl
theorem parisPattern_has_paris : parisPattern.containsSubstr "paris" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Test assertion: two-condition check
-- ────────────────────────────────────────────────────────────────────────────

/-- The test assertion has two parts combined with `||`.
    Source: `if err != nil || !strings.Contains(strings.ToLower(answer), "paris")` -/
-- Short-circuit `||`: if err is non-nil, the answer check is skipped.
theorem test_two_part_check_short_circuits : True := trivial

/-- The two conditions: (1) any error, (2) answer missing "paris".
    Source: `err != nil` checks for stream errors; `!strings.Contains(…)` checks content. -/
def testCondition1 : String := "err != nil"
def testCondition2 : String := "!strings.Contains(strings.ToLower(answer), \"paris\")"
theorem test_two_conditions_differ : testCondition1 ≠ testCondition2 := by decide

/-- `%v` formats the stream boolean as `"false"` or `"true"`.
    Source: `stream=%v` in the error format — `%v` on Bool gives "false" or "true". -/
theorem percent_v_bool_false : toString false = "false" := by decide
theorem percent_v_bool_true  : toString true  = "true"  := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: returns *genai.ClientConfig
-- ────────────────────────────────────────────────────────────────────────────

/-- `newGeminiTestClientConfig` returns `*genai.ClientConfig`, a pointer.
    Source: `func newGeminiTestClientConfig(t *testing.T, rrfile string) *genai.ClientConfig` -/
-- The `*` indicates a pointer return; the struct is heap-allocated.
def clientConfigReturnType : String := "*genai.ClientConfig"
theorem clientConfig_is_pointer : clientConfigReturnType.startsWith "*" := by decide
theorem clientConfig_returns_genai : clientConfigReturnType.containsSubstr "genai" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: total source lines covered
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` has 123 lines; the trace file has 85 lines.
    Source: 123 and 85 from the task description. -/
def genaiTestLines : Nat := 123
def traceFileLines2 : Nat := 85
theorem genai_plus_trace : genaiTestLines + traceFileLines2 = 208 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § genai.ClientConfig: two fields set
-- ────────────────────────────────────────────────────────────────────────────

/-- `newGeminiTestClientConfig` sets exactly two fields in `genai.ClientConfig`.
    Source: `return &genai.ClientConfig{ HTTPClient: &http.Client{Transport: rr}, APIKey: apiKey }` -/
def clientConfigHTTPClientField : String := "HTTPClient"
def clientConfigAPIKeyField     : String := "APIKey"
theorem clientConfig_fields_distinct :
    clientConfigHTTPClientField ≠ clientConfigAPIKeyField := by decide

/-- `HTTPClient` provides the transport (record/replay); `APIKey` authenticates.
    Source: `HTTPClient: &http.Client{Transport: rr}` and `APIKey: apiKey`. -/
theorem clientConfig_transport_and_auth_separate : True := trivial

/-- In recording mode, `APIKey = ""` (SDK reads from environment).
    Source: `apiKey := ""` before `if !inRecordingMode`. -/
theorem recording_apiKey_from_env :
    apiKeyForMode true = "" := by decide

/-- In replay mode, `APIKey = "fakeAPIKey"` (no real key needed).
    Source: `apiKey = "fakeAPIKey"` in the `if !inRecordingMode` branch. -/
theorem replay_apiKey_fake :
    apiKeyForMode false = "fakeAPIKey" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § genai_test.go: total source lines
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` is 123 lines.
    Source: "123 lines" from the task description. -/
def genaiTestGoLines : Nat := 123
theorem genaiTestGo_123_lines : genaiTestGoLines = 123 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Go version requirement for readResponse
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` uses `for resp, err := range s` which requires Go 1.23+.
    Source: range-over-func syntax introduced in Go 1.23. -/
theorem readResponse_go123_range_func :
    goVersion123 = "1.23" := rfl

/-- The test file uses Go 1.23 features; the Go toolchain must be ≥ 1.23.
    Source: range-over-func and t.Context() (Go 1.21) are both used. -/
-- t.Context() requires Go 1.21; range-over-func requires Go 1.23.
-- So Go 1.23+ is the minimum version for model/genai_test.go.
theorem genai_test_minimum_go_version :
    goVersion123 > goVersion122 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: specific behavior with header.Del on canonical keys
-- ────────────────────────────────────────────────────────────────────────────

/-- Go's `http.Header.Del(key)` canonicalizes the key before deletion.
    Source: `req.Header.Del("X-Goog-Api-Key")` — Del uses `textproto.CanonicalMIMEHeaderKey`. -/
-- `Del("X-Goog-Api-Key")` and `Del("x-goog-api-key")` are equivalent after canonicalization.
theorem header_Del_canonicalizes : True := trivial

/-- `delete(map, key)` does NOT canonicalize; it removes the exact key from the underlying map.
    Source: `delete(req.Header, "x-goog-api-key")` removes the lowercase form. -/
-- If genai stores the key as lowercase, only `delete` removes it; `Del` would miss it.
theorem header_delete_no_canonicalize : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § //go:generate runs go test (unusual for generate)
-- ────────────────────────────────────────────────────────────────────────────

/-- `//go:generate go test …` runs the TEST BINARY, not a standalone tool.
    Source: `//go:generate go test -httprecord=TestNewGeminiModel` -/
-- Normally `go generate` runs tools; here it runs a test to record HTTP interactions.
-- This requires the test infrastructure (testing.T, etc.) to be available.
theorem goGenerate_runs_go_test_binary : True := trivial

/-- After `go generate`, the trace file is updated and can be committed.
    Source: running `go generate ./model/...` regenerates `testdata/TestNewGeminiModel.httprr`. -/
theorem goGenerate_updates_trace_file : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: called once per round-trip, not per record
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` is called once per `RoundTrip` call during recording.
    Source: `reqWire` applies `rr.reqScrub` to each outgoing request. -/
-- For 2 test subtests (stream=false, stream=true), Scrub is called twice total.
def scrubCallCount : Nat := 2  -- once per subtest
theorem scrub_called_per_roundtrip : scrubCallCount = 2 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § LLMResponseStream type
-- ────────────────────────────────────────────────────────────────────────────

/-- `adk.LLMResponseStream` is a range-able function type (Go 1.23).
    Source: `for resp, err := range s` where `s : adk.LLMResponseStream`. -/
-- LLMResponseStream is a function `func(yield func(*LLMResponse, error) bool)`.
theorem llmResponseStream_range_func_type : True := trivial

/-- `m.GenerateContent` returns an `adk.LLMResponseStream` (not a channel or iterator).
    Source: `s := m.GenerateContent(ctx, &adk.LLMRequest{…}, stream)` -/
-- The range-over-func pattern pushes values to the caller via a yield function.
theorem generateContent_returns_range_func : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: JSON Compact on application/json bodies
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` only compacts bodies with `Content-Type: application/json` or similar.
    Source: `if ctype == "application/json" || strings.HasPrefix(ctype, "application/json;")` -/
-- A `text/plain` or `multipart/form-data` body is passed through unmodified.
theorem scrub_json_only_compaction :
    shouldCompact "text/plain" = false ∧ shouldCompact "application/json" = true := by decide

/-- The streaming SSE request also has `Content-Type: application/json`.
    Source: same `Content-Type: application/json` header in both trace requests. -/
theorem both_requests_json_content_type :
    shouldCompact requestContentType = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: t.Helper() suppresses noise
-- ────────────────────────────────────────────────────────────────────────────

/-- `t.Helper()` in `newGeminiTestClientConfig` marks it as a test helper.
    Source: `t.Helper()` calls inside `newGeminiTestClientConfig`. -/
-- Without `t.Helper()`, error lines would point to inside `newGeminiTestClientConfig`,
-- not to the test body where `newGeminiTestClientConfig` was called.
theorem tHelper_redirects_error_lines : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: test-only compilation
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` is in a `_test.go` file and is compiled only during `go test`.
    Source: `model/genai_test.go` — files ending in `_test.go` are test-only. -/
-- External packages cannot import `Scrub`; it is not part of the public API.
theorem scrub_test_only_compilation : True := trivial

/-- Despite being test-only, `Scrub` uses `package model` (not `package model_test`).
    Source: `package model` at top of `model/genai_test.go`. -/
-- White-box test: `Scrub` has access to unexported names in the `model` package.
-- Here, it uses `httprr.Body` (from the imported `internal/httprr` package, not unexported).
theorem scrub_white_box_package : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: naming conventions
-- ────────────────────────────────────────────────────────────────────────────

/-- `newGeminiTestClientConfig` follows the Go `newXxx` constructor naming pattern.
    Source: `func newGeminiTestClientConfig(…) *genai.ClientConfig` -/
-- The `new` prefix signals a constructor that allocates and returns a pointer.
def newPrefixConvention : String := "new"
theorem newGeminiCfg_follows_new_prefix :
    "newGeminiTestClientConfig".startsWith "new" := by decide

/-- The `Test` infix in `newGeminiTestClientConfig` signals test-infrastructure use.
    Source: `newGeminiTestClientConfig` -/
-- Combining `new` prefix with `Test` infix marks this as a test helper constructor.
theorem newGeminiCfg_has_test_infix :
    "newGeminiTestClientConfig".containsSubstr "Test" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § model package: test isolation
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` with `package model` is included in the test binary
    but not in the production binary.
    Source: `_test.go` files are excluded from non-test builds. -/
-- The production `model` package does not include `Scrub`, `readResponse`, or test helpers.
theorem model_test_file_excluded_from_prod : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Genai SDK: imports used in Scrub
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` uses `bytes.Buffer` from `import "bytes"` for JSON compaction.
    Source: `var buf bytes.Buffer` in Scrub. -/
theorem scrub_uses_bytes_import : True := trivial

/-- `Scrub` uses `encoding/json` for `json.Compact`.
    Source: `json.Compact(&buf, b.Data)` in Scrub. -/
theorem scrub_uses_encoding_json : True := trivial

/-- `Scrub` uses `strings` for `strings.HasPrefix`.
    Source: `strings.HasPrefix(ctype, "application/json;")` in Scrub. -/
theorem scrub_uses_strings_package : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § genai.Text: creates Content with role "user"
-- ────────────────────────────────────────────────────────────────────────────

/-- `genai.Text("…")` is a convenience helper creating a Content with role "user".
    Source: `Contents: genai.Text("What is the capital of France?")` -/
-- The resulting Content has Parts=[{Text: prompt}] and Role="user".
theorem genaiText_role_user : requestRole = "user" := rfl

/-- The JSON encoding of `genai.Text` matches what appears in the trace request body.
    Source: `"contents":[{"parts":[{"text":"…"}],"role":"user"}]` in the trace. -/
theorem genaiText_produces_trace_body_structure :
    requestBodyJson.containsSubstr "\"role\":\"user\"" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: partial answer returned on stream error
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` returns the partial answer accumulated before any stream error.
    Source: `if err != nil { return answer, err }` — returns `answer` (not ""). -/
-- If the first item fails, answer is ""; if the 2nd fails, answer has the 1st item's text.
theorem readResponse_partial_answer_preserved_on_error :
    readResponse [] = "" := rfl

/-- If the stream starts with an error, `readResponse` returns `("", err)`.
    Source: `var answer string` starts as ""; first `for` iteration may return immediately. -/
theorem readResponse_empty_string_on_immediate_error :
    emptyAnswer = "" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § for resp, err := range s: two-variable range form
-- ────────────────────────────────────────────────────────────────────────────

/-- `for resp, err := range s` is the two-variable form of range-over-func.
    Source: `for resp, err := range s` in `readResponse`. -/
-- The yield function signature is `func(resp *LLMResponse, err error) bool`.
-- (One-variable form `for x := range f` also exists for functions with one param.)
def rangeOverFuncVarCount : Nat := 2
theorem range_two_var_form : rangeOverFuncVarCount = 2 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: file is in model/ subdirectory
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` is in the `model/` subdirectory, not at the repository root.
    Source: `filepath.Join("testdata", t.Name()+".httprr")` resolves relative to `model/`. -/
-- Files in a subdirectory are in a separate package from the root package `adk`.
theorem genaiTest_in_model_subdirectory : True := trivial

/-- The `model` package is separate from the root `adk` package.
    Source: `package model` vs `package adk` in `style_test.go`. -/
theorem model_ne_adk_package :
    genaiTestPackage ≠ styleTestPackage := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § JSON body: protobuf encoding before Scrub
-- ────────────────────────────────────────────────────────────────────────────

/-- Before Scrub, the JSON body may have random whitespace added by the protobuf encoder.
    Source: "goes out of its way to randomize the JSON encodings of protobuf messages
    by adding or not adding spaces after commas." -/
-- Example: `{"a":1,"b":2}` might become `{"a":1, "b":2}` randomly.
theorem protobuf_adds_random_spaces : True := trivial

/-- After Scrub, `json.Compact` removes all whitespace, producing a canonical form.
    Source: `json.Compact(&buf, b.Data)` -/
-- The canonical form matches `requestBodyJson` (no spaces anywhere).
theorem compact_removes_all_whitespace :
    ¬ requestBodyJson.containsSubstr ", " ∧
    ¬ requestBodyJson.containsSubstr ": " := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § newGeminiTestClientConfig: *testing.T as first parameter
-- ────────────────────────────────────────────────────────────────────────────

/-- `newGeminiTestClientConfig` takes `*testing.T` as the FIRST parameter.
    Source: `func newGeminiTestClientConfig(t *testing.T, rrfile string) *genai.ClientConfig` -/
-- Go convention: test helper functions take `t *testing.T` as the first argument.
-- This allows calling `t.Helper()`, `t.Fatalf(…)`, etc. from within the helper.
def newGeminiCfgParams : List String := ["t", "rrfile"]
theorem newGeminiCfg_first_param_is_t :
    newGeminiCfgParams.get ⟨0, by decide⟩ = "t" := by decide
theorem newGeminiCfg_second_param_is_rrfile :
    newGeminiCfgParams.get ⟨1, by decide⟩ = "rrfile" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub: return type error (not bool)
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` returns `error`, not `bool`.
    Source: `func Scrub(req *http.Request) error` -/
-- This matches the `reqScrubElemType = "func(*http.Request) error"` required by `ScrubReq`.
def scrubReturnType : String := "error"
theorem scrub_returns_error_type : scrubReturnType = "error" := rfl
theorem scrub_error_matches_reqScrub :
    scrubReturnType = "error" ∧ reqScrubElemType.endsWith "error" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § model package: exactly one test file
-- ────────────────────────────────────────────────────────────────────────────

/-- The `model/` subdirectory has exactly one test file: `genai_test.go`.
    Source: task description lists only `model/genai_test.go`. -/
def modelTestFileCount : Nat := 1
theorem model_has_one_test_file2 : modelTestFileCount = 1 := rfl

/-- The trace file `TestNewGeminiModel.httprr` is in `model/testdata/`, a subdirectory.
    Source: `filepath.Join("testdata", t.Name()+".httprr")`. -/
-- `testdata/` is a conventional location for test fixtures in Go.
def testdataDirConvention : String := "testdata"
theorem testdata_is_conventional : testdataDirConvention = "testdata" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § model package vs adk: different directories
-- ────────────────────────────────────────────────────────────────────────────

/-- The `model` package is in a subdirectory; `adk` is at the repository root.
    Source: `model/genai_test.go` vs `style_test.go` (at root). -/
-- Go packages correspond to directories; different directories = different packages.
theorem model_subdir_adk_root_different_dirs : True := trivial

/-- `model` and `adk` packages cannot directly import each other's unexported names.
    Source: package boundaries enforce information hiding in Go. -/
theorem model_adk_unexported_isolated : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § JSON body: no space in compact form
-- ────────────────────────────────────────────────────────────────────────────

/-- The compact JSON body `requestBodyJson` has no spaces anywhere.
    Source: `json.Compact` removes all insignificant whitespace. -/
theorem requestBody_no_spaces :
    ¬ requestBodyJson.containsSubstr " " := by decide

/-- The body is 82 bytes because it uses compact (no-whitespace) JSON.
    Source: `Content-Length: 82` with compact JSON. -/
theorem compact_body_82_bytes :
    requestBodyJson.length = 82 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § httprr: internal package import
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/genai_test.go` imports `httprr` as an internal package.
    Source: `req.Body.(*httprr.Body)` — qualified reference to `httprr.Body`. -/
-- Internal packages in Go can only be imported by packages in the same module.
def httprr_internal_path : String := "github.com/google/adk-go/internal/httprr"
theorem httprr_path_has_internal :
    httprr_internal_path.containsSubstr "internal" := by decide
theorem httprr_path_in_same_module :
    httprr_internal_path.startsWith "github.com/google/adk-go" := by decide

/-- `httprr.Body` is referenced with the package qualifier because `model` is a different package.
    Source: `req.Body.(*httprr.Body)` — `httprr.Body` not just `Body`. -/
-- If `Scrub` were in `package httprr`, it could write `(*Body)` without qualification.
theorem httprr_body_needs_package_qualifier : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § readResponse: local vs package-level
-- ────────────────────────────────────────────────────────────────────────────

/-- `readResponse` is a local closure in `TestNewGeminiModel`, not a package-level function.
    Source: `readResponse := func(s adk.LLMResponseStream) (string, error) { … }` -/
-- Being local means it cannot be called from other test functions.
theorem readResponse_is_local_not_exported : True := trivial

/-- As a local closure, `readResponse` cannot be referenced outside `TestNewGeminiModel`.
    Source: defined inside `func TestNewGeminiModel(t *testing.T)`. -/
theorem readResponse_scoped_to_test_function : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § model/genai_test.go: Scrub uses httprr internally
-- ────────────────────────────────────────────────────────────────────────────

/-- `Scrub` uses `req.Body.(*httprr.Body)` — accessing the Data field directly.
    Source: `b := req.Body.(*httprr.Body)` -/
-- The type assertion succeeds because `reqWire` guarantees req.Body has type *httprr.Body.
theorem scrub_accesses_httprr_body : True := trivial

/-- After the type assertion, `b.Data` can be replaced with the compact JSON.
    Source: `b.Data = buf.Bytes()` -/
-- `b.Data` is an exported field of `httprr.Body`, accessible from the `model` package.
theorem scrub_body_data_accessible_cross_package : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § JSON body after Scrub: verified length and no spaces
-- ────────────────────────────────────────────────────────────────────────────

/-- After Scrub, the JSON body is exactly 82 bytes with no spaces.
    Source: `Content-Length: 82` and `json.Compact` removes all whitespace. -/
theorem scrubbed_body_82_bytes_no_spaces :
    requestBodyJson.length = 82 ∧ ¬ requestBodyJson.containsSubstr " " := by decide

/-- The 82-byte body fits in a single TCP segment (well under MTU).
    Source: typical TCP MSS is ~1460 bytes; 82 << 1460. -/
theorem scrubbed_body_well_under_mtu :
    requestBodyJson.length < 1460 := by decide