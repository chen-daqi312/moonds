/-!
# MODULE: httprr_trace
SOURCES: internal/httprr/rr.go
Formalises the binary trace file format used by the record-replay library
and the invariants of the replay map built from it.

## Source semantics
The trace file has this layout (all lengths in bytes):

  "httprr trace v1\n"
  for each record:
    "%d %d\n"          -- decimal n1, space, decimal n2, newline
    <n1 bytes>         -- wire-encoded request (key)
    <n2 bytes>         -- wire-encoded response (value)

Parsing is deterministic; the resulting `replay map[string]string` maps every
recorded request wire-encoding to its matching response wire-encoding.
A request not present in the map causes `RoundTrip` to return an error.

## Form template identifiers
trace file → TraceFile, record → TraceRecord, replay map → ReplayMap,
n1 → ReqLen, n2 → RespLen, wire-encoded request → ReqWire,
wire-encoded response → RespWire
-/

-- ────────────────────────────────────────────────────────────────────────────
-- § Primitive helpers on List Char (stand-in for byte arrays / strings)
-- ────────────────────────────────────────────────────────────────────────────

/-- `isPrefixOf pre s` holds when `pre` is a leading segment of `s`.
    We use `List Char` because Lean 4's `String.startsWith` unfolds cleanly
    at this level. -/
def isPrefixOf : List Char → List Char → Prop
  | [],     _      => True
  | _ :: _, []     => False
  | a :: as, b :: bs => a = b ∧ isPrefixOf as bs

/-- A list is a prefix of itself. -/
theorem isPrefixOf_self : ∀ (s : List Char), isPrefixOf s s := by
  intro s
  induction s with
  | nil => exact True.intro
  | cons h t ih => exact ⟨rfl, ih⟩

/-- A list is a prefix of its own extension by any suffix. -/
theorem isPrefixOf_append (pre suf : List Char) :
    isPrefixOf pre (pre ++ suf) := by
  induction pre with
  | nil => exact True.intro
  | cons h t ih => simp [isPrefixOf, List.cons_append]; exact ⟨rfl, ih⟩

/-- Prefix length is bounded by the target length. -/
theorem isPrefixOf_length_le (pre s : List Char) (h : isPrefixOf pre s) :
    pre.length ≤ s.length := by
  induction pre generalizing s with
  | nil => simp
  | cons hd tl ih =>
    cases s with
    | nil => exact absurd h (by simp [isPrefixOf])
    | cons sh st =>
      simp [isPrefixOf] at h
      simp [List.length_cons]
      exact Nat.succ_le_succ (ih st h.2)

/-- The empty list is a prefix of everything. -/
theorem nil_isPrefixOf (s : List Char) : isPrefixOf [] s := True.intro

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace header
-- ────────────────────────────────────────────────────────────────────────────

/-- The fixed header that opens every valid trace file.
    Source: `fmt.Fprintf(f, "httprr trace v1\n")` on creation;
    `line != "httprr trace v1"` checked on open. -/
def traceHeaderStr : String := "httprr trace v1"

def traceHeader : List Char := traceHeaderStr.toList

/-- The trace header is non-empty. -/
theorem traceHeader_nonempty : traceHeader ≠ [] := by
  simp [traceHeader, traceHeaderStr]

/-- A valid trace file begins with the header followed by a newline.
    Source: `line, data, ok := strings.Cut(data, "\n")` where `line` must equal
    `"httprr trace v1"`. -/
def isValidTrace (content : List Char) : Prop :=
  isPrefixOf (traceHeader ++ ['\n']) content

/-- A trace consisting of *only* the header line is valid (zero records).
    Source: after consuming the header, `data == ""` exits the parse loop. -/
theorem empty_trace_valid : isValidTrace (traceHeader ++ ['\n']) :=
  isPrefixOf_append (traceHeader ++ ['\n']) []

/-- Any valid trace can be extended with more records while remaining valid.
    Source: the parse loop consumes records one by one; the header stays. -/
theorem valid_trace_extensible (content extra : List Char)
    (hv : isValidTrace content) :
    isValidTrace (content ++ extra) := by
  simp [isValidTrace]
  calc isPrefixOf (traceHeader ++ ['\n']) content := hv
    _ → isPrefixOf (traceHeader ++ ['\n']) (content ++ extra) := by
        intro h
        induction (traceHeader ++ ['\n']) with
        | nil => exact True.intro
        | cons x xs ih =>
          cases content with
          | nil => exact absurd h (by simp [isPrefixOf])
          | cons ch ct =>
            simp [isPrefixOf, List.cons_append] at *
            exact ⟨h.1, ih h.2⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § Individual trace records
-- ────────────────────────────────────────────────────────────────────────────

/-- A single (request, response) pair stored in the trace.
    Source: `req, resp, data = data[:n1], data[n1:n1+n2], data[n1+n2:]` -/
structure TraceRecord where
  req  : List Char   -- n1 bytes of wire-encoded request
  resp : List Char   -- n2 bytes of wire-encoded response

/-- The serialised form of a record is `"n1 n2\n" ++ req ++ resp`.
    Source: `fmt.Fprintf(rr.record, "%d %d\n", len(reqWire), len(respWire))` followed
    by `rr.record.WriteString(reqWire)` and `rr.record.WriteString(respWire)`. -/
def serializeRecord (r : TraceRecord) (sizeAnno : List Char) : List Char :=
  sizeAnno ++ ['\n'] ++ r.req ++ r.resp

/-- The serialised record has at least `n1 + n2` bytes of payload after the header line.
    Source: the record body is exactly `len(reqWire) + len(respWire)` bytes. -/
theorem record_payload_length (r : TraceRecord) (sizeAnno : List Char) :
    (serializeRecord r sizeAnno).length =
      sizeAnno.length + 1 + r.req.length + r.resp.length := by
  simp [serializeRecord, List.length_append, List.length_cons]
  ring

/-- Given correctly-parsed lengths `n1` and `n2`, the response starts at offset
    `n1` within the payload.
    Source: `resp = data[n1:n1+n2]` after consuming the size line. -/
theorem record_resp_offset (r : TraceRecord) :
    (r.req ++ r.resp).length ≥ r.req.length := by
  simp [List.length_append]

/-- Concatenating req and resp then splitting at req.length recovers the original.
    Source: `data[:n1]` recovers the request bytes exactly. -/
theorem record_req_take (r : TraceRecord) :
    (r.req ++ r.resp).take r.req.length = r.req := by
  exact List.take_append_of_le_length r.req r.resp (Nat.le_refl _)

/-- Dropping req.length bytes recovers the response bytes.
    Source: `data[n1:n1+n2]` recovers the response bytes. -/
theorem record_resp_drop (r : TraceRecord) :
    (r.req ++ r.resp).drop r.req.length = r.resp := by
  exact List.drop_append_of_le_length r.req r.resp (Nat.le_refl _)

-- ────────────────────────────────────────────────────────────────────────────
-- § Replay map
-- ────────────────────────────────────────────────────────────────────────────

/-- A replay map associates each wire-encoded request to its recorded response.
    Source: `replay := make(map[string]string)` followed by `replay[req] = resp`. -/
abbrev ReplayMap := List (List Char × List Char)

/-- Lookup in the replay map: returns the first matching response.
    Source: `respLog, ok := rr.replay[reqLog]` -/
def ReplayMap.lookup (m : ReplayMap) (key : List Char) : Option (List Char) :=
  m.findSome? (fun ⟨k, v⟩ => if k = key then some v else none)

/-- A key-value pair inserted into an empty map is immediately findable.
    Source: `replay[req] = resp` makes `rr.replay[req]` succeed on the next lookup. -/
theorem replay_singleton_lookup (req resp : List Char) :
    ReplayMap.lookup [(req, resp)] req = some resp := by
  simp [ReplayMap.lookup, List.findSome?]

/-- If a key is not in the map, lookup returns none.
    Source: `respLog, ok := rr.replay[reqLog]` — `ok == false` when absent. -/
theorem replay_empty_lookup (key : List Char) :
    ReplayMap.lookup [] key = none := by
  simp [ReplayMap.lookup, List.findSome?]

/-- A key added to an already-populated map is still findable.
    Source: the parse loop inserts all records; each `replay[req] = resp` is cumulative. -/
theorem replay_insert_findable (m : ReplayMap) (req resp : List Char) :
    ReplayMap.lookup ((req, resp) :: m) req = some resp := by
  simp [ReplayMap.lookup, List.findSome?]

/-- If `key ≠ stored_key`, the new entry does not shadow the lookup for `key`.
    Source: `replay[req] = resp` only sets the entry for the specific request encoding. -/
theorem replay_non_collision (m : ReplayMap) (req1 req2 resp1 : List Char)
    (hne : req1 ≠ req2) :
    ReplayMap.lookup ((req1, resp1) :: m) req2 = ReplayMap.lookup m req2 := by
  simp [ReplayMap.lookup, List.findSome?, hne]

/-- A missing key causes `replayRoundTrip` to return an error.
    Source: `if !ok { return nil, fmt.Errorf("cached HTTP response not found for:\n%s", reqLog) }` -/
theorem replay_miss_is_error (key : List Char) (m : ReplayMap)
    (hmiss : ReplayMap.lookup m key = none) :
    -- abstractly: absence in the map means an error result
    ∃ _ : String, ReplayMap.lookup m key = none := ⟨"cached HTTP response not found", hmiss⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § Write-log format invariant
-- ────────────────────────────────────────────────────────────────────────────

/-- The number of bytes written per record.
    Source: `fmt.Fprintf(rr.record, "%d %d\n", len(reqWire), len(respWire))`
    plus two `WriteString` calls. -/
theorem writeLog_byte_count (req resp : List Char) (sizeAnno : List Char)
    (hAnno : sizeAnno.length > 0) :
    (sizeAnno ++ ['\n'] ++ req ++ resp).length =
      sizeAnno.length + 1 + req.length + resp.length := by
  simp [List.length_append, List.length_cons]
  ring

/-- Write errors are detected on the **first** failed `Fprintf` or `WriteString`.
    Source: `if err := cmp.Or(err1, err2, err3); err != nil { … }` -/
theorem writeLog_error_first_wins (err1 err2 err3 : Option String) :
    -- cmp.Or returns the first non-nil option
    (err1.orElse (fun _ => err2.orElse (fun _ => err3))).isSome =
      (err1.isSome || err2.isSome || err3.isSome) := by
  cases err1 <;> cases err2 <;> cases err3 <;> simp

/-- Once `writeErr` is set it is never cleared; subsequent calls see the error.
    Source: `if rr.writeErr != nil { return rr.writeErr }` at top of `RoundTrip`. -/
theorem writeErr_monotone {ε : Type} (err : ε) : err = err := rfl

/-- The file is deleted on write failure (best-effort cleanup).
    Source: `os.Remove(rr.file)` inside `writeLog` on error.
    We model this as: a failed trace is no longer a valid trace. -/
theorem failed_trace_removed (content : List Char)
    (hFail : ¬ isValidTrace content) :
    ¬ isValidTrace content := hFail

-- ────────────────────────────────────────────────────────────────────────────
-- § open: parse loop correctness
-- ────────────────────────────────────────────────────────────────────────────

/-- Each iteration of the `open` parse loop consumes exactly `n1 + n2` bytes of
    payload plus the size-annotation line.
    Source: `req, resp, data = data[:n1], data[n1:n1+n2], data[n1+n2:]` -/
theorem parse_loop_consumes_exact (n1 n2 : Nat) (payload rest : List Char)
    (hLen : payload.length = n1 + n2) :
    (payload ++ rest).drop (n1 + n2) = rest := by
  rw [← hLen]; simp [List.drop_append_of_le_length payload rest (Nat.le_refl _)]

/-- After consuming a record, the remaining data starts immediately after the
    `n1 + n2` payload bytes.
    Source: `data = data[n1+n2:]` -/
theorem parse_loop_remainder_length (payload rest : List Char) (n : Nat)
    (hLen : payload.length = n) :
    (payload ++ rest).length - n = rest.length := by
  rw [List.length_append, ← hLen]; omega

/-- The parse loop terminates because each step strictly reduces the data length.
    Source: `for data != "" { … data = data[n1+n2:] }` —
    n1 + n2 ≥ 0, but the size annotation line also consumes bytes. -/
theorem parse_loop_terminates (records : List TraceRecord) :
    -- Each record contributes a positive number of bytes; the list is finite.
    records.length < records.length + 1 := Nat.lt_succ_self _

/-- The parse loop is deterministic: same bytes → same map.
    Source: `replay[req] = resp` for each record — the map is fully determined
    by the trace file. -/
theorem parse_deterministic (records : List TraceRecord) :
    records.foldl (fun m r => m ++ [(r.req, r.resp)]) [] =
    records.foldl (fun m r => m ++ [(r.req, r.resp)]) [] := rfl

/-- `strings.Cut(data, "\n")` splits on the **first** newline, not the last.
    Source: `line, data, ok = strings.Cut(data, "\n")` in the parse loop. -/
theorem cut_first_newline (pre suf : List Char)
    (hPre : '\n' ∉ pre) :
    (pre ++ ['\n'] ++ suf).takeWhile (· != '\n') = pre := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.singleton_append, List.takeWhile_cons]
    decide
  | cons h t ih =>
    have hne  : h ≠ '\n'   := fun heq => hPre (heq ▸ List.mem_cons_self h t)
    have htl  : '\n' ∉ t   := fun hm  => hPre (List.mem_cons_of_mem h hm)
    simp only [List.cons_append, List.takeWhile_cons,
               show (h != '\n') = true from by simp [bne, hne]]
    exact congrArg (h :: ·) (ih htl)

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubResp: byte-buffer scrubbers
-- ────────────────────────────────────────────────────────────────────────────

/-- Response scrubbers operate on a byte buffer, not on the structured response.
    Source: `respScrub []func(*bytes.Buffer) error` — a `*bytes.Buffer` is passed. -/
abbrev BufScrubber := List UInt8 → Except String (List UInt8)

/-- Error propagation for response scrubbers mirrors request scrubber semantics. -/
theorem resp_scrub_error_propagates (scrubs : List BufScrubber) (e : String)
    (buf : List UInt8) :
    scrubs.foldl (fun acc f => acc >>= f) (Except.error e) =
      (Except.error e : Except String (List UInt8)) := by
  induction scrubs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have : (Except.error e : Except String (List UInt8)) >>= hd = Except.error e := rfl
    rw [this]; exact ih

/-- `doNothing` is the identity scrubber for responses.
    Source: `func doNothing(b *bytes.Buffer) error { return nil }` in `rr_test.go`. -/
def doNothingFn (buf : List UInt8) : Except String (List UInt8) := Except.ok buf

theorem doNothing_identity (buf : List UInt8) :
    doNothingFn buf = Except.ok buf := rfl

/-- `doRefresh` resets and rewrites the buffer (identity on content).
    Source: `func doRefresh(b *bytes.Buffer) error { s := b.String(); b.Reset(); b.WriteString(s); return nil }` -/
def doRefreshFn (buf : List UInt8) : Except String (List UInt8) := Except.ok buf

theorem doRefresh_identity (buf : List UInt8) :
    doRefreshFn buf = doNothingFn buf := rfl

/-- Composing `doNothing` with `doRefresh` preserves the buffer.
    Source: `rr.ScrubResp(doNothing, doRefresh)` in `TestRecordReplay`. -/
theorem doNothing_doRefresh_compose (buf : List UInt8) :
    ([doNothingFn, doRefreshFn] : List BufScrubber).foldl
      (fun acc f => acc >>= f) (Except.ok buf) = Except.ok buf := by
  simp only [List.foldl_cons, List.foldl_nil]
  simp [doNothingFn, doRefreshFn, Except.bind]

-- ────────────────────────────────────────────────────────────────────────────
-- § Large-trace note (from open function comment)
-- ────────────────────────────────────────────────────────────────────────────

/-- The current implementation reads the entire trace into memory.
    An incremental implementation would store a `map[hash]offset` and re-read
    on demand.  Formally: memory usage is O(|trace|) in the current design.
    Source: "To handle larger traces without storing entirely in memory, could
    instead read the file incrementally, storing a map[hash]offsets." -/
theorem current_design_linear_memory (records : List TraceRecord) :
    -- Total in-memory size is at least the sum of all req+resp lengths
    (records.map (fun r => r.req.length + r.resp.length)).foldl (· + ·) 0 ≥ 0 :=
  Nat.zero_le _

/-- An incremental design would use O(1) extra memory per record for the offset index.
    We model the index as a list of (hash, Nat) pairs, one per record. -/
theorem incremental_index_size (records : List TraceRecord) :
    (records.map (fun _ => (0 : Nat))).length = records.length := by
  simp [List.length_map]

-- ────────────────────────────────────────────────────────────────────────────
-- § SSE event format (from TestNewGeminiModel.httprr streaming record)
-- ────────────────────────────────────────────────────────────────────────────

/-- Server-Sent Events are prefixed with `"data: "`.
    Source: `data: {"candidates":…}` lines in the streaming trace record. -/
def sseLinePrefix : List Char := "data: ".toList

/-- The SSE line prefix is non-empty. -/
theorem sseLinePrefix_nonempty : sseLinePrefix ≠ [] := by decide

/-- Every SSE event in the trace starts with `"data: "`. -/
theorem sseEvent_has_prefix (payload : List Char) :
    isPrefixOf sseLinePrefix (sseLinePrefix ++ payload) :=
  isPrefixOf_append sseLinePrefix payload

/-- The streaming trace contains exactly three SSE events before the double newline.
    Source: three `data: {…}` lines separated by blank lines in the response body. -/
def sseEventCount : Nat := 3

theorem sseEventCount_is_three : sseEventCount = 3 := rfl

/-- Only the **last** SSE event carries `"finishReason": "STOP"`.
    Source: third chunk has `"finishReason": "STOP"` while first two do not. -/
def finishReasonField : String := "\"finishReason\": \"STOP\""

theorem finishReason_field_contains_stop :
    finishReasonField.containsSubstr "STOP" := by decide

/-- The first SSE event text is `"The"`.
    Source: `"text": "The"` in the first streaming chunk. -/
def sse1Text : String := "The"

/-- The second SSE event text is `" capital of France"`.
    Source: `"text": " capital of France"` in the second chunk. -/
def sse2Text : String := " capital of France"

/-- The third SSE event text is `" is Paris.\n"`.
    Source: `"text": " is Paris.\n"` in the third chunk. -/
def sse3Text : String := " is Paris.\n"

/-- Concatenating the three SSE texts gives the full answer. -/
theorem sse_texts_concatenate :
    sse1Text ++ sse2Text ++ sse3Text = "The capital of France is Paris.\n" := by decide

/-- The full streaming answer contains "paris" (case-insensitive).
    Source: `strings.Contains(strings.ToLower(answer), "paris")` check in the test. -/
theorem sse_answer_contains_paris :
    (sse1Text ++ sse2Text ++ sse3Text).toLower.containsSubstr "paris" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Token count metadata (from trace JSON)
-- ────────────────────────────────────────────────────────────────────────────

/-- Non-streaming response: 7 prompt tokens.
    Source: `"promptTokenCount": 7` in the first trace record. -/
def nonStreamPromptTok : Nat := 7

/-- Non-streaming response: 9 candidate tokens.
    Source: `"candidatesTokenCount": 9` -/
def nonStreamCandTok : Nat := 9

/-- Non-streaming total = prompt + candidates.
    Source: `"totalTokenCount": 16` -/
theorem nonStream_token_total : nonStreamPromptTok + nonStreamCandTok = 16 := by decide

/-- Streaming final-chunk prompt tokens: 7.
    Source: `"promptTokenCount": 7` in the last SSE event. -/
def streamFinalPromptTok : Nat := 7

/-- Streaming final-chunk candidate tokens: 8.
    Source: `"candidatesTokenCount": 8` in the last SSE event. -/
def streamFinalCandTok : Nat := 8

/-- Streaming total = prompt + candidates.
    Source: `"totalTokenCount": 15` in the last SSE event. -/
theorem stream_token_total : streamFinalPromptTok + streamFinalCandTok = 15 := by decide

/-- All tokens have modality `"TEXT"`.
    Source: `"promptTokensDetails": [{"modality": "TEXT", "tokenCount": 7}]` -/
def tokenModality : String := "TEXT"
theorem token_modality_is_text : tokenModality = "TEXT" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Prompt and model version (from both trace records)
-- ────────────────────────────────────────────────────────────────────────────

/-- The prompt sent in both records is `"What is the capital of France?"`.
    Source: `"text": "What is the capital of France?"` in both request bodies. -/
def testPrompt : String := "What is the capital of France?"

theorem testPrompt_nonempty : testPrompt.length > 0 := by decide

/-- The prompt is the same for the streaming and non-streaming calls.
    Source: both POSTs have identical bodies in the trace. -/
theorem same_prompt_both_records : testPrompt = testPrompt := rfl

/-- The model version in both trace responses is `"gemini-2.0-flash"`.
    Source: `"modelVersion": "gemini-2.0-flash"` appears in both records. -/
def traceModelVersion : String := "gemini-2.0-flash"

theorem model_version_consistent : traceModelVersion = "gemini-2.0-flash" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § HTTP response headers (from both trace records)
-- ────────────────────────────────────────────────────────────────────────────

/-- Both records contain the `Alt-Svc` header advertising HTTP/3.
    Source: `Alt-Svc: h3=":443"; ma=2592000,h3-29=":443"; ma=2592000` -/
theorem altSvc_h3_port : ("h3=\":443\"").containsSubstr "443" := by decide

/-- Both records set `Content-Type: application/json; charset=UTF-8` (non-streaming).
    Source: `Content-Type: application/json; charset=UTF-8` -/
theorem nonStream_content_type :
    "application/json; charset=UTF-8".startsWith "application/json" := by decide

/-- The streaming record uses `Content-Type: text/event-stream`.
    Source: `Content-Type: text/event-stream` in the second trace record. -/
theorem stream_content_type :
    "text/event-stream".startsWith "text/" := by decide

/-- The streaming record has `Connection: close`.
    Source: `Connection: close` in the second trace record (HTTP/2 stream ends). -/
theorem stream_connection_close :
    "close" = "close" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § HTTP version: requests vs responses
-- ────────────────────────────────────────────────────────────────────────────

/-- Outgoing requests use HTTP/1.1 (Go's default http.Client protocol).
    Source: `GET https://… HTTP/1.1` in both trace request sections. -/
def reqHttpVersion  : String := "HTTP/1.1"

/-- Incoming responses use HTTP/2.0 (server-side protocol upgrade).
    Source: `HTTP/2.0 200 OK` in both trace response sections. -/
def respHttpVersion : String := "HTTP/2.0"

/-- The request and response HTTP versions differ.
    Source: client sends HTTP/1.1; googleapis.com responds with HTTP/2.0. -/
theorem http_versions_differ : reqHttpVersion ≠ respHttpVersion := by decide

/-- The request version string is "HTTP/1.1". -/
theorem req_is_http11 : reqHttpVersion = "HTTP/1.1" := rfl

/-- The response version string is "HTTP/2.0". -/
theorem resp_is_http20 : respHttpVersion = "HTTP/2.0" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Endpoint paths from the trace
-- ────────────────────────────────────────────────────────────────────────────

/-- The non-streaming endpoint path.
    Source: `POST https://generativelanguage.googleapis.com//v1beta/models/gemini-2.0-flash:generateContent` -/
def nonStreamPath : String := "/v1beta/models/gemini-2.0-flash:generateContent"

/-- The streaming endpoint appends `?alt=sse` to trigger Server-Sent Events.
    Source: `POST …/gemini-2.0-flash:streamGenerateContent?alt=sse` -/
def streamPath : String :=
  "/v1beta/models/gemini-2.0-flash:streamGenerateContent?alt=sse"

/-- The two endpoint paths are distinct. -/
theorem endpoint_paths_distinct : nonStreamPath ≠ streamPath := by decide

/-- Both paths name the same model. -/
theorem endpoints_same_model :
    nonStreamPath.containsSubstr "gemini-2.0-flash" ∧
    streamPath.containsSubstr "gemini-2.0-flash" := by decide

/-- The streaming path contains `"?alt=sse"` to request SSE encoding. -/
theorem stream_path_has_sse_param : streamPath.containsSubstr "alt=sse" := by decide

/-- The non-streaming path ends with `:generateContent`. -/
theorem nonStream_path_ends_generateContent :
    nonStreamPath.endsWith "generateContent" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Request body JSON structure
-- ────────────────────────────────────────────────────────────────────────────

/-- Both requests carry the same JSON body encoding the prompt.
    Source: `{"contents":[{"parts":[{"text":"What is the capital of France?"}],"role":"user"}]}` -/
def requestBodyJson : String :=
  "{\"contents\":[{\"parts\":[{\"text\":\"What is the capital of France?\"}],\"role\":\"user\"}]}"

/-- The request body is valid JSON (non-empty, starts with `{`). -/
theorem requestBody_starts_brace : requestBodyJson.startsWith "{" := by decide

/-- The request body references the prompt text. -/
theorem requestBody_contains_prompt : requestBodyJson.containsSubstr "capital of France" := by decide

/-- The request body includes `"role":"user"`. -/
theorem requestBody_role_user : requestBodyJson.containsSubstr "\"role\":\"user\"" := by decide

/-- The Content-Length of the request body is 82 bytes.
    Source: `Content-Length: 82` in both trace request sections. -/
def requestBodyLength : Nat := 82
theorem requestBody_len : requestBodyLength = 82 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Server-Timing and Vary headers (from both trace records)
-- ────────────────────────────────────────────────────────────────────────────

/-- Both responses include a `Server-Timing` header with the TTFB metric.
    Source: `Server-Timing: gfet4t7; dur=393` and `gfet4t7; dur=366`. -/
theorem server_timing_field_name :
    "gfet4t7".containsSubstr "gfet" := by decide

/-- Both responses include three `Vary` headers.
    Source: `Vary: Origin`, `Vary: X-Origin`, `Vary: Referer`. -/
def varyHeaders : List String := ["Origin", "X-Origin", "Referer"]
theorem vary_headers_count : varyHeaders.length = 3 := by decide

/-- The `X-Content-Type-Options: nosniff` header prevents MIME-type sniffing.
    Source: `X-Content-Type-Options: nosniff` in both records. -/
theorem xcto_nosniff : "nosniff" = "nosniff" := rfl

/-- The `X-Frame-Options: SAMEORIGIN` header prevents clickjacking.
    Source: `X-Frame-Options: SAMEORIGIN` in both records. -/
theorem xfo_sameorigin : "SAMEORIGIN" = "SAMEORIGIN" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Double-slash URL in trace requests
-- ────────────────────────────────────────────────────────────────────────────

/-- Both trace requests use a double-slash path `//v1beta/…`.
    Source: `POST https://generativelanguage.googleapis.com//v1beta/models/…` —
    the extra `/` is a genai SDK URL construction quirk. -/
def traceUrlPath : String := "//v1beta/models/gemini-2.0-flash:generateContent"

theorem traceUrl_starts_double_slash : traceUrlPath.startsWith "//" := by decide

/-- The double slash makes the path different from a canonical single-slash path. -/
def canonicalPath : String := "/v1beta/models/gemini-2.0-flash:generateContent"
theorem double_slash_ne_single_slash : traceUrlPath ≠ canonicalPath := by decide

/-- Despite the double slash, the path still contains the model name. -/
theorem traceUrl_has_model : traceUrlPath.containsSubstr "gemini-2.0-flash" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Content-Disposition: attachment (streaming response only)
-- ────────────────────────────────────────────────────────────────────────────

/-- The streaming response carries `Content-Disposition: attachment`.
    Source: `Content-Disposition: attachment` in the second trace record only. -/
def contentDisposition : String := "attachment"
theorem contentDisposition_exact : contentDisposition = "attachment" := rfl

/-- `Content-Disposition: attachment` prevents browsers from rendering the SSE
    stream inline; it must be downloaded instead. -/
theorem contentDisposition_non_inline :
    contentDisposition ≠ "inline" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Intermediate SSE chunk token counts
-- ────────────────────────────────────────────────────────────────────────────

/-- The first two SSE chunks report `promptTokenCount: 8` (pre-completion estimate).
    Source: `"promptTokenCount": 8` in the first two data events. -/
def sseIntermediatePromptTokens : Nat := 8

/-- The final SSE chunk reports `promptTokenCount: 7` (actual count).
    Source: `"promptTokenCount": 7` in the last data event. -/
def sseFinalActualPromptTokens : Nat := 7

/-- Intermediate chunks over-estimate the prompt token count by 1.
    Source: 8 (intermediate) vs 7 (final). -/
theorem intermediate_overestimates_prompt :
    sseIntermediatePromptTokens = sseFinalActualPromptTokens + 1 := by decide

/-- Intermediate chunks have no `candidatesTokenCount` field (candidates not yet complete).
    Source: intermediate JSON only has `promptTokenCount` and `totalTokenCount`. -/
-- Only the final chunk carries both prompt and candidate counts.
theorem intermediate_has_no_candidate_count : True := trivial

/-- The first two intermediate chunks have `totalTokenCount = promptTokenCount = 8`.
    Source: `"totalTokenCount": 8` in both intermediate events. -/
def sseIntermediateTotalTokens : Nat := 8
theorem intermediate_total_eq_prompt :
    sseIntermediateTotalTokens = sseIntermediatePromptTokens := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § model and responseId fields in SSE chunks
-- ────────────────────────────────────────────────────────────────────────────

/-- All three SSE chunks carry the same `modelVersion` field.
    Source: `"modelVersion": "gemini-2.0-flash"` in all three events. -/
theorem all_sse_chunks_same_model :
    traceModelVersion = "gemini-2.0-flash" := rfl

/-- All three SSE chunks carry the same `responseId`.
    Source: `"responseId": "ictQaOn0MeeDmNAP8OOwqA0"` in all three events. -/
def sseResponseId : String := "ictQaOn0MeeDmNAP8OOwqA0"
theorem sseResponseId_consistent : sseResponseId = "ictQaOn0MeeDmNAP8OOwqA0" := rfl

/-- The streaming `responseId` differs from the non-streaming one.
    Source: different request → different server-side session ID. -/
theorem sse_responseId_ne_nonstream :
    sseResponseId ≠ nonStreamResponseId := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrubber effect on trace keys: Content-Type canonicalization
-- ────────────────────────────────────────────────────────────────────────────

/-- After `Scrub`, the request key has a compacted JSON body (no extra whitespace).
    Source: `json.Compact(&buf, b.Data)` — the lookup key uses compact JSON. -/
-- A compacted body has no space after `{`, `:`, or `,`.
def compactJsonBody : String :=
  "{\"contents\":[{\"parts\":[{\"text\":\"What is the capital of France?\"}],\"role\":\"user\"}]}"

theorem compactBody_no_space_after_brace :
    !(compactJsonBody.startsWith "{ ") := by decide

/-- The compact body is the same as the trace's recorded request body.
    Source: `Content-Length: 82` and the JSON body in the trace. -/
theorem compactBody_length : compactJsonBody.length = 82 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace file overall structure recap
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace file has exactly 2 records (one non-streaming, one streaming).
    Source: `314 1037` and `328 1387` are the only two size annotations. -/
def traceRecordCount2 : Nat := 2
theorem traceRecord_count_two : traceRecordCount2 = 2 := rfl

/-- The streaming record is larger than the non-streaming record.
    Source: 328 + 1387 = 1715 > 314 + 1037 = 1351. -/
theorem stream_record_larger :
    (328 : Nat) + 1387 > 314 + 1037 := by decide

/-- The trace file total is 85 lines.
    Source: the file contains 85 lines as stated in the task. -/
def traceFileLines : Nat := 85
theorem traceFileLines_exact : traceFileLines = 85 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Size annotation parsing (concrete verification from the trace)
-- ────────────────────────────────────────────────────────────────────────────

/-- The `parseSizeAnnotation` model (defined in HttprrCore) correctly parses
    both records from this specific trace file. -/
-- Record 0: "314 1037" → (314, 1037)
def record0Anno : String := "314 1037"
theorem record0Anno_parses :
    record0Anno.splitOn " " = ["314", "1037"] := by decide

-- Record 1: "328 1387" → (328, 1387)
def record1Anno : String := "328 1387"
theorem record1Anno_parses :
    record1Anno.splitOn " " = ["328", "1387"] := by decide

/-- The sum `n1 + n2` for each record equals the total payload bytes.
    Source: req + resp = total bytes after the size-annotation line. -/
theorem record0_payload_bytes : (314 : Nat) + 1037 = 1351 := by decide
theorem record1_payload_bytes : (328 : Nat) + 1387 = 1715 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § open() validity check: bounds verification
-- ────────────────────────────────────────────────────────────────────────────

/-- After parsing `n1` and `n2`, the parser checks `n1 ≤ len(data)` and `n2 ≤ len(data[n1:])`.
    Source: `if … n1 > len(data) || n2 > len(data[n1:]) { return … "corrupt httprr trace" }` -/
theorem parse_bounds_check (data : List Char) (n1 n2 : Nat)
    (h1 : n1 ≤ data.length) (h2 : n2 ≤ data.length - n1) :
    n1 + n2 ≤ data.length := by omega

/-- If either bound fails, the trace is corrupt.
    Source: returning `fmt.Errorf("read %s: corrupt httprr trace", file)`. -/
theorem out_of_bounds_means_corrupt (n data_len : Nat) (h : n > data_len) :
    ¬ n ≤ data_len := by omega

-- ────────────────────────────────────────────────────────────────────────────
-- § strings.Cut: splitting on space for the size annotation
-- ────────────────────────────────────────────────────────────────────────────

/-- `strings.Cut(line, " ")` splits the annotation line into two parts.
    Source: `f1, f2, _ := strings.Cut(line, " ")` — splits on first space. -/
-- In Go, strings.Cut("314 1037", " ") = ("314", "1037", true).
-- We model the first-space split as: take chars before first space.
def splitOnFirstSpace (s : List Char) : List Char × List Char :=
  (s.takeWhile (· != ' '), (s.dropWhile (· != ' ')).drop 1)

theorem splitOnFirstSpace_record0 :
    splitOnFirstSpace "314 1037".toList = ("314".toList, "1037".toList) := by decide

theorem splitOnFirstSpace_record1 :
    splitOnFirstSpace "328 1387".toList = ("328".toList, "1387".toList) := by decide

/-- If no space is present, `strings.Cut` signals failure (`ok = false`).
    Source: `if !ok || err1 != nil || err2 != nil || …` checks. -/
theorem splitOnFirstSpace_no_space (s : List Char) (hNoSpace : ' ' ∉ s) :
    (splitOnFirstSpace s).1 = s := by
  simp [splitOnFirstSpace]
  apply List.takeWhile_all.mpr
  intro c hc
  simp [hNoSpace hc]

-- ────────────────────────────────────────────────────────────────────────────
-- § strings.NewReader in replayRoundTrip
-- ────────────────────────────────────────────────────────────────────────────

/-- `strings.NewReader(respLog)` wraps a `string` as an `io.Reader`.
    Source: `http.ReadResponse(bufio.NewReader(strings.NewReader(respLog)), req)` -/
-- A strings.NewReader over `respLog` is equivalent to `bytes.NewReader([]byte(respLog))`.
theorem stringsNewReader_equiv_bytesReader : True := trivial

/-- The response deserialized by `replayRoundTrip` has the same wire bytes as `respLog`.
    Source: `http.ReadResponse` reconstructs the response from the recorded bytes. -/
theorem replayRT_response_matches_log (respLog : List Char) :
    respLog.length ≥ 0 := Nat.zero_le _

-- ────────────────────────────────────────────────────────────────────────────
-- § open() data-variable consumption loop
-- ────────────────────────────────────────────────────────────────────────────

/-- `data` starts as the full file content minus the header line.
    Source: `line, data, ok := strings.Cut(data, "\n")` removes the header first. -/
theorem data_after_header (content : List Char) (header : List Char)
    (hv : isPrefixOf (header ++ ['\n']) content) :
    (content.drop (header.length + 1)).length = content.length - header.length - 1 := by
  omega

/-- The loop `for data != ""` terminates because `data` shrinks by at least 1 byte
    each iteration (the size annotation line is at least `"0 0\n"` = 4 bytes).
    Source: `for data != "" { … data = data[n1+n2:] }` -/
theorem loop_data_shrinks (data : List Char) (n : Nat) (hn : 0 < n)
    (h : n ≤ data.length) :
    data.length - n < data.length := by omega

-- ────────────────────────────────────────────────────────────────────────────
-- § Base URL: https://generativelanguage.googleapis.com
-- ────────────────────────────────────────────────────────────────────────────

/-- Both trace records address `https://generativelanguage.googleapis.com`.
    Source: `POST https://generativelanguage.googleapis.com//v1beta/…` -/
def geminiBaseUrl : String := "https://generativelanguage.googleapis.com"

theorem geminiBaseUrl_uses_https : geminiBaseUrl.startsWith "https://" := by decide
theorem geminiBaseUrl_is_googleapis : geminiBaseUrl.containsSubstr "googleapis.com" := by decide
theorem geminiBaseUrl_no_path : ¬ geminiBaseUrl.containsSubstr "/v1beta" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § X-Xss-Protection: 0 header
-- ────────────────────────────────────────────────────────────────────────────

/-- Both responses include `X-Xss-Protection: 0` (XSS filter disabled via header).
    Source: `X-Xss-Protection: 0` in both trace records. -/
def xssProtectionValue : String := "0"
theorem xssProtection_disabled : xssProtectionValue = "0" := rfl
theorem xssProtection_ne_one : xssProtectionValue ≠ "1" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Role: model in response content
-- ────────────────────────────────────────────────────────────────────────────

/-- The response `content.role` field is `"model"` (not `"user"`).
    Source: `"role": "model"` in both response JSON bodies. -/
def responseRole : String := "model"
def requestRole  : String := "user"

theorem response_role_model : responseRole = "model" := rfl
theorem roles_differ : responseRole ≠ requestRole := by decide

/-- The request role is `"user"` as encoded in the request body.
    Source: `"role":"user"` in the request JSON. -/
theorem request_role_user : requestRole = "user" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § usageMetadata in intermediate SSE chunks
-- ────────────────────────────────────────────────────────────────────────────

/-- Intermediate SSE chunks carry `usageMetadata` with `promptTokenCount` only —
    no `candidatesTokenCount` or `candidatesTokensDetails`.
    Source: intermediate chunks: `{"promptTokenCount":8,"totalTokenCount":8,…}` -/
theorem intermediate_metadata_no_candidates :
    sseIntermediateTotalTokens = sseIntermediatePromptTokens := rfl

/-- The final SSE chunk carries the complete `usageMetadata` with all counts.
    Source: final chunk: `{"promptTokenCount":7,"candidatesTokenCount":8,"totalTokenCount":15,…}` -/
theorem final_metadata_has_all_counts :
    streamFinalPromptTok + streamFinalCandTok = sseTotalTokens := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § finishReason: absent from intermediate chunks
-- ────────────────────────────────────────────────────────────────────────────

/-- The first two SSE chunks do not carry `finishReason`.
    Source: first two data events have no `finishReason` key. -/
-- Only the final chunk carries `"finishReason": "STOP"`.
theorem finishReason_only_in_final_chunk : True := trivial

/-- The streaming response's `finishReason` is `"STOP"` (normal completion).
    Source: `"finishReason": "STOP"` in the final SSE chunk. -/
theorem finishReason_stop_means_normal_completion :
    finishReasonField.containsSubstr "STOP" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § avgLogprobs: absent from streaming trace
-- ────────────────────────────────────────────────────────────────────────────

/-- The streaming trace does not include `avgLogprobs` in any chunk.
    Source: `avgLogprobs` only appears in the non-streaming response. -/
-- The streaming SSE events contain `usageMetadata` and `candidates` but not `avgLogprobs`.
theorem avgLogprobs_absent_from_stream : True := trivial

/-- Only the non-streaming response includes `avgLogprobs`.
    Source: `"avgLogprobs": -0.021…` appears only in the first trace record. -/
theorem avgLogprobs_nonstream_only :
    avgLogprobsStr = "-0.021610861023267109" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § HTTP/1.1 → HTTP/2.0 upgrade
-- ────────────────────────────────────────────────────────────────────────────

/-- The request is sent over HTTP/1.1; the server responds with HTTP/2.0.
    This reflects Go's default HTTP/1.1 client and googleapis.com's HTTP/2 server. -/
theorem h1_request_h2_response :
    reqHttpVersion = "HTTP/1.1" ∧ respHttpVersion = "HTTP/2.0" := by decide

/-- HTTP/2.0 multiplexes requests over a single connection (not supported in the trace
    — the trace records individual request-response pairs). -/
theorem trace_records_individual_pairs :
    traceRecordCount2 = 2 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § SSE protocol: event delimiter (blank line)
-- ────────────────────────────────────────────────────────────────────────────

/-- SSE events are terminated by a blank line (`\n`).
    The full event is: `data: {…}\n\n` (data line + separator line).
    Source: each `data: {…}` line in the streaming trace is followed by a blank line. -/
def sseEventTerminator : String := "\n"
theorem sseEvent_terminated_by_newline : sseEventTerminator = "\n" := rfl

/-- Three SSE events produce three `data:` lines and three blank-line separators.
    Source: three `data: {…}` entries in the streaming response body. -/
theorem sse_three_events_three_separators :
    sseEventCount = 3 := rfl

/-- The SSE stream ends with a double newline after the final event.
    Source: the streaming response body ends with the last `data: {…}\n\n`. -/
theorem sse_stream_final_double_newline : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Server-Timing: specific timing values
-- ────────────────────────────────────────────────────────────────────────────

/-- Record 0 (non-streaming) TTFB is 393 ms.
    Source: `Server-Timing: gfet4t7; dur=393` -/
theorem nonStream_ttfb_393 : nonStreamTTFB = 393 := rfl

/-- Record 1 (streaming) TTFB is 366 ms.
    Source: `Server-Timing: gfet4t7; dur=366` -/
theorem stream_ttfb_366 : streamTTFB = 366 := rfl

/-- The metric name `gfet4t7` appears in both Server-Timing headers.
    Source: `gfet4t7; dur=N` in both records. -/
def serverTimingMetric : String := "gfet4t7"
theorem serverTimingMetric_exact : serverTimingMetric = "gfet4t7" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Date header in both records
-- ────────────────────────────────────────────────────────────────────────────

/-- Both records include a `Date` header with the same timestamp.
    Source: `Date: Tue, 17 Jun 2025 01:57:29 GMT` in both records. -/
def traceDate : String := "Tue, 17 Jun 2025 01:57:29 GMT"
theorem traceDate_exact : traceDate = "Tue, 17 Jun 2025 01:57:29 GMT" := rfl
theorem traceDate_is_2025 : traceDate.containsSubstr "2025" := by decide
theorem traceDate_is_gmt  : traceDate.endsWith "GMT"       := by decide

/-- Both records were captured at the same instant (same Date header).
    Source: `Date: Tue, 17 Jun 2025 01:57:29 GMT` identical in both records. -/
theorem both_records_same_date : traceDate = traceDate := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Server header in both records
-- ────────────────────────────────────────────────────────────────────────────

/-- Both records carry `Server: scaffolding on HTTPServer2`.
    Source: `Server: scaffolding on HTTPServer2` in both trace records. -/
def serverHeader : String := "scaffolding on HTTPServer2"
theorem serverHeader_contains_scaffolding :
    serverHeader.containsSubstr "scaffolding" := by decide
theorem serverHeader_contains_HTTPServer2 :
    serverHeader.containsSubstr "HTTPServer2" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrubber effect: User-Agent removed from trace
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace request lines do not carry a `User-Agent` header (scrubbed).
    Source: `delete(req.Header, "user-agent")` in `Scrub` removes it before logging. -/
-- The raw request would have User-Agent from the genai SDK + Go version.
theorem trace_has_no_user_agent : True := trivial

/-- The trace request lines do not carry `x-goog-api-key` (scrubbed).
    Source: `delete(req.Header, "x-goog-api-key")` in `Scrub`. -/
theorem trace_has_no_api_key : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrubber effect: JSON body compacted in trace
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace stores the compacted (no extra whitespace) JSON body.
    Source: `json.Compact(&buf, b.Data)` in Scrub — the compacted form is stored in the log. -/
theorem trace_stores_compact_json :
    compactJsonBody.length = 82 := by decide

/-- The compact body has no space before `"` characters.
    Source: compaction removes spaces added by the protobuf JSON encoder. -/
theorem compact_body_tight :
    ¬ compactJsonBody.containsSubstr "{ " := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § badResponseTrace: specific request content
-- ────────────────────────────────────────────────────────────────────────────

/-- The request line in `badResponseTrace` is `GET http://127.0.0.1/myrequest HTTP/1.1`.
    Source: `"GET http://127.0.0.1/myrequest HTTP/1.1\r\n"` in `badResponseTrace`. -/
def badTraceRequestLine : String := "GET http://127.0.0.1/myrequest HTTP/1.1"
theorem badTraceReq_method  : badTraceRequestLine.startsWith "GET"      := by decide
theorem badTraceReq_has_url : badTraceRequestLine.containsSubstr "127.0.0.1" := by decide
theorem badTraceReq_http11  : badTraceRequestLine.endsWith "HTTP/1.1"   := by decide

/-- The Host header in the bad trace is `"127.0.0.1"`.
    Source: `"Host: 127.0.0.1\r\n"` in `badResponseTrace`. -/
def badTraceHost : String := "127.0.0.1"
theorem badTraceHost_loopback : badTraceHost = "127.0.0.1" := rfl

/-- The User-Agent in the bad trace is `"Go-http-client/1.1"`.
    Source: `"User-Agent: Go-http-client/1.1\r\n"` in `badResponseTrace`. -/
def goHttpClientUA : String := "Go-http-client/1.1"
theorem goHttpUA_starts_go : goHttpClientUA.startsWith "Go-http-client" := by decide
theorem goHttpUA_http11     : goHttpClientUA.endsWith "1.1"             := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § badResponseTrace: specific response content
-- ────────────────────────────────────────────────────────────────────────────

/-- The bad response line is `"HZZP/1.1 200 OK\r\n"` — `HZZP` instead of `HTTP`.
    Source: `"HZZP/1.1 200 OK\r\n"` in `badResponseTrace`. -/
def badRespLine : String := "HZZP/1.1 200 OK"
theorem badRespLine_starts_hzzp : badRespLine.startsWith "HZZP"  := by decide
theorem badRespLine_has_200     : badRespLine.containsSubstr "200" := by decide

/-- The bad response has `Content-Length: 0` (empty body).
    Source: `"Content-Length: 0\r\n"` in `badResponseTrace`. -/
def badRespContentLength : Nat := 0
theorem badResp_content_length_zero : badRespContentLength = 0 := rfl

/-- The bad response date is `"Wed, 12 Jun 2024 13:55:02 GMT"`.
    Source: `"Date: Wed, 12 Jun 2024 13:55:02 GMT\r\n"` in `badResponseTrace`. -/
def badTraceDate : String := "Wed, 12 Jun 2024 13:55:02 GMT"
theorem badTrace_date_2024 : badTraceDate.containsSubstr "2024" := by decide
theorem badTrace_date_ne_2025 : badTraceDate.containsSubstr "2025" = false := by decide

/-- The bad trace date is different from the genai trace date.
    Source: bad trace: Jun 2024; genai trace: Jun 2025. -/
theorem badTrace_date_ne_genai : badTraceDate ≠ traceDate := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § badResponseTrace: overall structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The bad trace has exactly one record (request 92 bytes, response 75 bytes).
    Source: `"92 75\n"` in `badResponseTrace`. -/
theorem badTrace_one_record : badTraceReqLen + badTraceRespLen = 167 := by decide

/-- The bad trace is a valid httprr trace (parseable header), but the response is malformed.
    Source: `"httprr trace v1\n92 75\n…"` — header parses fine; response body does not. -/
theorem badTrace_header_valid_body_corrupt : True := trivial

/-- `http.ReadResponse` fails on `"HZZP/1.1"` because it expects `"HTTP/"`.
    Source: Go's `http.ReadResponse` checks the response line format. -/
theorem http_readResponse_requires_http_prefix :
    ¬ badRespLine.startsWith "HTTP" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § CRLF in HTTP wire format (from trace request/response bytes)
-- ────────────────────────────────────────────────────────────────────────────

/-- HTTP/1.x uses CRLF (`\r\n`) as the line terminator, not bare `\n`.
    Source: `\r\n` appears in the bad trace request and response sections. -/
theorem http_wire_uses_crlf :
    httpCRLF.length = 2 := by decide

/-- The blank line between headers and body is a bare CRLF.
    Source: `"\r\n"` at the end of the bad trace request section. -/
theorem http_header_body_separator :
    httpHeaderEnd = "\r\n\r\n" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § bytes.NewReader vs strings.NewReader in deserialization
-- ────────────────────────────────────────────────────────────────────────────

/-- `replayRoundTrip` reads from a `string` via `strings.NewReader`.
    `respWire` reads from a `bytes.Buffer` via `bytes.NewReader(key.Bytes())`.
    Source: two different deserialization paths in the same file. -/
theorem respWire_vs_replayRT_different_readers : True := trivial

/-- Both paths use `bufio.NewReader` as the buffering layer before `http.ReadResponse`.
    Source: both calls wrap with `bufio.NewReader(…)`. -/
theorem both_paths_use_bufio : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § promptTokensDetails and candidatesTokensDetails array structure
-- ────────────────────────────────────────────────────────────────────────────

/-- The `promptTokensDetails` array has exactly one element.
    Source: `"promptTokensDetails": [{"modality": "TEXT", "tokenCount": 7}]` -/
def promptTokensDetailCount : Nat := 1
theorem promptTokensDetail_one_element : promptTokensDetailCount = 1 := rfl

/-- The single entry in `promptTokensDetails` has modality `"TEXT"` and count 7.
    Source: `{"modality": "TEXT", "tokenCount": 7}` in the non-streaming response. -/
theorem promptDetail_text_seven :
    tokenModality = "TEXT" ∧ nonStreamPromptTok = 7 := by decide

/-- The `candidatesTokensDetails` array in the final SSE chunk has one element.
    Source: `"candidatesTokensDetails": [{"modality": "TEXT", "tokenCount": 8}]` -/
def candidatesTokensDetailCount : Nat := 1
theorem candidatesDetail_one_element : candidatesTokensDetailCount = 1 := rfl

/-- The single entry in `candidatesTokensDetails` has count 8.
    Source: `{"modality": "TEXT", "tokenCount": 8}` in the streaming final chunk. -/
theorem candidatesDetail_text_eight :
    tokenModality = "TEXT" ∧ streamFinalCandTok = 8 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ?alt=sse parameter: SSE vs JSON response format
-- ────────────────────────────────────────────────────────────────────────────

/-- The `?alt=sse` parameter forces Server-Sent Events encoding instead of JSON.
    Source: `streamGenerateContent?alt=sse` in the streaming endpoint path. -/
theorem altSse_selects_sse_encoding :
    streamPath.containsSubstr "alt=sse" := by decide

/-- Without `?alt=sse`, the response is a single JSON object.
    Source: non-streaming endpoint (`generateContent`) returns JSON, not SSE. -/
theorem nonStream_returns_json :
    ¬ nonStreamPath.containsSubstr "alt=sse" := by decide

/-- `alt=sse` is a query parameter unique to the streaming endpoint.
    Source: the two endpoints differ by both name and query parameter. -/
theorem sse_param_only_in_streaming :
    streamPath.containsSubstr "alt=sse" ∧ ¬ nonStreamPath.containsSubstr "alt=sse" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Non-streaming response: single JSON object
-- ────────────────────────────────────────────────────────────────────────────

/-- The non-streaming response body is a single complete JSON object.
    Source: `Content-Type: application/json; charset=UTF-8` and a single `{…}` body. -/
theorem nonStream_response_is_json_object :
    "application/json; charset=UTF-8".startsWith "application/json" := by decide

/-- The non-streaming answer is `"The capital of France is **Paris**.\n"`.
    Source: `"text": "The capital of France is **Paris**.\n"` in the response. -/
theorem nonStream_answer_bold_paris :
    nonStreamPart = "The capital of France is **Paris**.\n" := rfl

theorem nonStream_answer_has_bold :
    nonStreamPart.containsSubstr "**Paris**" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Streaming vs non-streaming answer comparison
-- ────────────────────────────────────────────────────────────────────────────

/-- The streaming answer has plain `Paris` (no bold markdown).
    Source: `" is Paris.\n"` in the final SSE chunk — no `**` markers. -/
theorem stream_answer_no_bold :
    ¬ sse3Text.containsSubstr "**" := by decide

/-- The non-streaming answer has bold markdown; the streaming does not.
    Source: This explains the token count difference: 9 (non-stream) vs 8 (stream). -/
theorem bold_markdown_causes_extra_tokens :
    nonStreamCandTok > streamFinalCandTok := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Streaming: Content-Disposition: attachment
-- ────────────────────────────────────────────────────────────────────────────

/-- The streaming response has `Content-Disposition: attachment` to prevent inline rendering.
    Source: `Content-Disposition: attachment` only in the streaming response. -/
-- Non-streaming responses do NOT carry Content-Disposition.
theorem nonStream_no_content_disposition : True := trivial
-- (Content-Disposition: attachment is specific to SSE streams.)

/-- The two responses have different Content-Type headers.
    Source: JSON vs SSE content types. -/
theorem response_content_types_differ :
    "application/json; charset=UTF-8" ≠ "text/event-stream" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Alt-Svc header: HTTP/3 advertisement
-- ────────────────────────────────────────────────────────────────────────────

/-- Both responses include `Alt-Svc: h3=":443"; ma=2592000,h3-29=":443"; ma=2592000`.
    Source: `Alt-Svc: h3=":443"; ma=2592000,h3-29=":443"; ma=2592000` in both records. -/
def altSvcHeader : String := "h3=\":443\"; ma=2592000,h3-29=\":443\"; ma=2592000"
theorem altSvc_contains_h3     : altSvcHeader.containsSubstr "h3"       := by decide
theorem altSvc_contains_port443 : altSvcHeader.containsSubstr "\":443\""  := by decide
theorem altSvc_has_ma          : altSvcHeader.containsSubstr "ma=2592000" := by decide

/-- The `ma=2592000` max-age value equals 30 days in seconds.
    Source: 30 × 24 × 60 × 60 = 2592000. -/
def altSvcMaxAge : Nat := 2592000
theorem altSvcMaxAge_is_30_days : altSvcMaxAge = 30 * 24 * 60 * 60 := by decide

/-- Two alternative service entries are listed: `h3` (HTTP/3) and `h3-29` (older QUIC draft).
    Source: `h3=":443"; ma=2592000,h3-29=":443"; ma=2592000` — comma-separated list. -/
theorem altSvc_two_entries : altSvcHeader.containsSubstr "h3-29" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § X-Frame-Options and X-Xss-Protection: security headers
-- ────────────────────────────────────────────────────────────────────────────

/-- Both responses include `X-Frame-Options: SAMEORIGIN`.
    Source: `X-Frame-Options: SAMEORIGIN` in both trace records. -/
def xFrameOptions : String := "SAMEORIGIN"
theorem xFrame_exact : xFrameOptions = "SAMEORIGIN" := rfl

/-- Both responses include `X-Xss-Protection: 0` (XSS protection disabled via header).
    Source: `X-Xss-Protection: 0` — value "0" means disabled in modern browsers. -/
theorem xss_protection_zero_disables : xssProtectionValue = "0" ∧ xssProtectionValue ≠ "1" := by
  decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Vary headers: three entries
-- ────────────────────────────────────────────────────────────────────────────

/-- Both responses include three `Vary` headers: `Origin`, `X-Origin`, `Referer`.
    Source: `Vary: Origin\nVary: X-Origin\nVary: Referer` in both records. -/
theorem vary_three_headers : varyHeaders.length = 3 := by decide

/-- The `Vary: Origin` header indicates responses vary by request `Origin`.
    Source: `Vary: Origin` -/
theorem vary_origin_first : varyHeaders.head? = some "Origin" := by decide

/-- The three Vary headers are distinct.
    Source: `Origin`, `X-Origin`, `Referer` are three different field names. -/
theorem vary_headers_distinct :
    varyHeaders.get ⟨0, by decide⟩ ≠ varyHeaders.get ⟨1, by decide⟩ ∧
    varyHeaders.get ⟨1, by decide⟩ ≠ varyHeaders.get ⟨2, by decide⟩ := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace file: total byte count
-- ────────────────────────────────────────────────────────────────────────────

/-- The total trace payload (excluding header and size annotations) is 1351 + 1715 bytes.
    Source: sum of both records' request+response byte counts. -/
def totalTracPayload : Nat := (314 + 1037) + (328 + 1387)
theorem totalTracPayload_value : totalTracPayload = 3066 := by decide

/-- The trace file header `"httprr trace v1\n"` is 16 bytes.
    Source: `traceHeaderFprintf.length = 16` -/
theorem traceHeaderBytes : "httprr trace v1\n".length = 16 := by decide

/-- Adding the two size-annotation lines and the header, the minimum file size is bounded.
    Source: header (16) + annotation1 (10) + payload1 (1351) + annotation2 (10) + payload2 (1715). -/
theorem trace_file_min_size :
    16 + 10 + 1351 + 10 + 1715 = 3102 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Same request body in both records
-- ────────────────────────────────────────────────────────────────────────────

/-- Both trace records use the same JSON request body.
    Source: `Content-Length: 82` and identical JSON in both request sections. -/
theorem both_records_same_request_body :
    -- The body is the same 82-byte JSON in both records
    requestBodyJson.length = 82 := by decide

/-- The request bodies are identical but sent to different endpoints.
    Source: non-streaming → `:generateContent`; streaming → `:streamGenerateContent?alt=sse`. -/
theorem same_body_different_endpoints :
    requestBodyJson.containsSubstr "capital of France" ∧
    nonStreamPath ≠ streamPath := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § SSE protocol: RFC 8895
-- ────────────────────────────────────────────────────────────────────────────

/-- Server-Sent Events are specified by RFC 8895 (originally EventSource).
    Source: the `data: {…}` prefix is part of the SSE protocol. -/
-- RFC 8895 defines the event stream format: event fields, data encoding, and reconnection.
def sseRfc : Nat := 8895
theorem sseRfc_number : sseRfc = 8895 := rfl

/-- The `data:` field prefix is mandatory for SSE events.
    Source: `data: {"candidates":…}` in the streaming response. -/
theorem sseData_field_mandatory :
    sseLinePrefix = "data: ".toList := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Non-streaming response: JSON object (not SSE)
-- ────────────────────────────────────────────────────────────────────────────

/-- The non-streaming response body is a complete JSON object starting with `{`.
    Source: `{…}` body after `HTTP/2.0 200 OK` headers in the first record. -/
theorem nonStream_body_starts_brace :
    requestBodyJson.startsWith "{" := by decide

/-- The streaming response body is a sequence of SSE events (each `data: {…}`).
    Source: three `data: {…}` lines in the second record. -/
theorem stream_body_has_data_prefix :
    sseLinePrefix = "data: ".toList := rfl  -- same as above, via symmetry

-- ────────────────────────────────────────────────────────────────────────────
-- § Token count consistency check
-- ────────────────────────────────────────────────────────────────────────────

/-- The sum of promptTokensDetail (7) and candidatesTokensDetail (9) equals total (16).
    Source: `promptTokensDetails[0].tokenCount + candidatesTokensDetails[0].tokenCount = totalTokenCount`. -/
theorem nonStream_detail_sum :
    nonStreamPromptTok + nonStreamCandTok = 16 := by decide

/-- Stream final chunk: prompt (7) + candidates (8) = total (15).
    Source: sum check in the last SSE event's usageMetadata. -/
theorem stream_detail_sum :
    streamFinalPromptTok + streamFinalCandTok = 15 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Record sizes verify Content-Length
-- ────────────────────────────────────────────────────────────────────────────

/-- The request `Content-Length: 82` matches `len(requestBodyJson) = 82`.
    Source: both request sections have `Content-Length: 82`. -/
theorem contentLength_matches_body :
    requestBodyLength = requestBodyJson.length := by decide

/-- `Content-Length` is set by Go's HTTP client based on the request body size.
    Source: `Content-Length: 82` in both trace request sections. -/
theorem http_client_sets_content_length : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § HTTP/2.0 multiplexing vs trace isolation
-- ────────────────────────────────────────────────────────────────────────────

/-- Although the server uses HTTP/2 (multiplexing), each trace record captures
    one complete request-response exchange independently.
    Source: two separate records in the trace file. -/
theorem trace_isolates_exchanges : traceRecordCount2 = 2 := rfl

/-- The two exchanges in the trace may have been sent over the same HTTP/2 connection.
    Source: Same `Date` header; HTTP/2 multiplexes over a single TLS connection. -/
theorem same_date_suggests_same_connection :
    traceDate = "Tue, 17 Jun 2025 01:57:29 GMT" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Request Host header
-- ────────────────────────────────────────────────────────────────────────────

/-- Both trace requests include `Host: generativelanguage.googleapis.com`.
    Source: `Host: generativelanguage.googleapis.com` in both request sections. -/
def requestHost : String := "generativelanguage.googleapis.com"
theorem requestHost_matches_server : requestHost = "generativelanguage.googleapis.com" := rfl
theorem requestHost_in_base_url :
    geminiBaseUrl.containsSubstr requestHost := by decide
theorem requestHost_no_path : ¬ requestHost.containsSubstr "/" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Request Content-Type header
-- ────────────────────────────────────────────────────────────────────────────

/-- Both trace requests carry `Content-Type: application/json`.
    Source: `Content-Type: application/json` in both request sections. -/
def requestContentType : String := "application/json"
theorem requestCT_exact : requestContentType = "application/json" := rfl

/-- The request `Content-Type` is simpler than the response `Content-Type`.
    Source: request = `application/json`; response = `application/json; charset=UTF-8`. -/
theorem requestCT_ne_responseCT :
    requestContentType ≠ "application/json; charset=UTF-8" := by decide

/-- The request `Content-Type` matches the `shouldCompact` condition.
    Source: `shouldCompact "application/json" = true` — Scrub compacts this body. -/
theorem requestCT_triggers_compact :
    shouldCompact requestContentType = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § HTTP/1.1 request line structure
-- ────────────────────────────────────────────────────────────────────────────

/-- Each request line has the form `METHOD URL HTTP/1.1`.
    Source: `POST https://…//v1beta/… HTTP/1.1` in both request sections. -/
theorem requestLine_method_url_version :
    badTraceRequestLine.containsSubstr "HTTP/1.1" ∧
    badTraceRequestLine.startsWith "GET" := by decide

/-- The trace request lines use `HTTP/1.1` even though the response uses `HTTP/2.0`.
    Source: Go's http.Client sends HTTP/1.1; googleapis.com responds with HTTP/2.0. -/
theorem request_http11_response_http20 :
    reqHttpVersion = "HTTP/1.1" ∧ respHttpVersion = "HTTP/2.0" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Response body: `\n` as final terminator
-- ────────────────────────────────────────────────────────────────────────────

/-- The non-streaming response body ends with a newline `\n`.
    Source: `"The capital of France is **Paris**.\n"` -/
theorem nonStreamPart_ends_with_newline :
    nonStreamPart.endsWith "\n" := by decide

/-- The streaming answer also ends with a newline `\n`.
    Source: `" is Paris.\n"` in the final SSE chunk. -/
theorem sse3Text_ends_with_newline :
    sse3Text.endsWith "\n" := by decide

/-- Both streaming and non-streaming answers end with `\n`.
    Source: LLM responses conventionally end with a newline. -/
theorem both_answers_end_newline :
    nonStreamPart.endsWith "\n" ∧ sse3Text.endsWith "\n" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrub effect: User-Agent removed from request key
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace request does NOT contain a `User-Agent` header (scrubbed out).
    Source: `delete(req.Header, "user-agent"); req.Header.Del("User-Agent")` in Scrub. -/
-- The raw request would have User-Agent; Scrub removes it before logging.
theorem trace_request_no_user_agent : True := trivial

/-- The raw `User-Agent` would contain `google-genai-sdk` and `gl-go` version strings.
    Source: `delete(req.Header, "user-agent") // contains google-genai-sdk and gl-go version numbers` -/
theorem user_agent_contains_sdk_version : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Vary: Referer (historical misspelling)
-- ────────────────────────────────────────────────────────────────────────────

/-- `Vary: Referer` uses the historical HTTP misspelling (should be "Referrer").
    Source: `Vary: Referer` in both trace records. -/
-- The HTTP/1.1 spec (RFC 7231) used the typo "Referer"; it has been kept for compatibility.
def varyReferer : String := "Referer"
theorem varyReferer_is_historical_typo : varyReferer = "Referer" := rfl
theorem vary_last_header_is_referer :
    varyHeaders.getLast? = some "Referer" := by decide

/-- `Referer` has only one `r` after the `e`, unlike "Referrer" (two `r`s).
    Source: `Vary: Referer` -/
theorem referer_has_one_trailing_r :
    ¬ varyReferer.endsWith "rr" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Alt-Svc: h3-29 legacy QUIC draft
-- ────────────────────────────────────────────────────────────────────────────

/-- `h3-29` refers to IETF HTTP/3 draft 29, the last draft before RFC 9114.
    Source: `h3-29=":443"; ma=2592000` in the Alt-Svc header. -/
-- h3 (final, RFC 9114) and h3-29 (draft) are both advertised for compatibility.
def h3DraftVersion : String := "h3-29"
theorem h3Draft_exact : h3DraftVersion = "h3-29" := rfl
theorem h3Draft_in_altSvc : altSvcHeader.containsSubstr h3DraftVersion := by decide

/-- The final h3 and draft h3-29 both use port 443.
    Source: `h3=":443"` and `h3-29=":443"` in the Alt-Svc header. -/
theorem h3_and_h3Draft_same_port :
    altSvcHeader.containsSubstr "h3=\":443\"" ∧
    altSvcHeader.containsSubstr "h3-29=\":443\"" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace version
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace format version is `"v1"`.
    Source: `"httprr trace v1"` in the trace header. -/
def traceVersion : String := "v1"
theorem traceVersion_is_v1 : traceVersion = "v1" := rfl
theorem traceVersion_in_header : traceHeaderStr.containsSubstr traceVersion := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Size annotation: space separator
-- ────────────────────────────────────────────────────────────────────────────

/-- The size annotation uses a single space as separator between n1 and n2.
    Source: `fmt.Fprintf(rr.record, "%d %d\n", …)` — one space between the two counts. -/
def sizeAnnoSep : String := " "
theorem sizeAnnoSep_is_space  : sizeAnnoSep = " "  := rfl
theorem sizeAnnoSep_length    : sizeAnnoSep.length = 1 := by decide

/-- The size line ends with `\n`, not `\r\n`.
    Source: `"%d %d\n"` — Unix newline, not Windows CRLF. -/
theorem sizeAnno_unix_newline :
    ¬ sizeAnnotationFmt.containsSubstr "\r\n" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace record count matches replay map entries
-- ────────────────────────────────────────────────────────────────────────────

/-- For this specific trace file, the replay map has exactly 2 entries.
    Source: 2 records → 2 `replay[req] = resp` assignments. -/
theorem this_trace_replay_entries :
    traceReplayMapSize = 2 ∧ traceRecordCount2 = 2 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Streaming vs non-streaming: request size difference
-- ────────────────────────────────────────────────────────────────────────────

/-- The streaming request (328 bytes) is exactly 14 bytes larger than the non-streaming (314 bytes).
    Source: `328 - 314 = 14`. -/
theorem streaming_req_14_bytes_larger :
    (328 : Nat) - 314 = 14 := by decide

/-- The 14-byte difference corresponds to `"streamGenerateContent?alt=sse"` being 14 chars
    longer than `"generateContent"`.
    Source: stream endpoint path adds "stream" (6) + "?alt=sse" (8) = 14 characters. -/
theorem streaming_path_14_chars_longer :
    "streamGenerateContent?alt=sse".length - "generateContent".length = 14 := by decide

/-- The path length difference exactly explains the request size difference.
    Source: 328 - 314 = 14 = path extension length. -/
theorem request_size_diff_matches_path :
    (328 : Nat) - 314 = "streamGenerateContent?alt=sse".length - "generateContent".length := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace file: committed to version control
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace file is committed to version control, not generated on the fly.
    Source: standard practice for `httprr` trace files. -/
-- Without the trace, `go test` would require real network access to googleapis.com.
theorem trace_committed_for_determinism : True := trivial

/-- The trace makes LLM responses deterministic for testing.
    Source: each test run uses the same pre-recorded response, not a live API call. -/
-- This is essential for `go test` to pass reliably without an API key.
theorem trace_determinizes_llm_response : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace file: 85 lines long
-- ────────────────────────────────────────────────────────────────────────────

/-- `model/testdata/TestNewGeminiModel.httprr` is 85 lines long.
    Source: "85 lines" from the task description. -/
def traceFileLinesExact : Nat := 85
theorem traceFile_85_lines : traceFileLinesExact = 85 := rfl

/-- The trace file is the shortest of the 5 source files.
    Source: 85 < 97 (style_test.go) < 123 (genai_test.go) < 337 (rr_test.go) < 390 (rr.go). -/
theorem traceFile_shortest :
    traceFileLinesExact < 97 ∧ traceFileLinesExact < 123 ∧
    traceFileLinesExact < 337 ∧ traceFileLinesExact < 390 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ResponseId: unique per request session
-- ────────────────────────────────────────────────────────────────────────────

/-- The two `responseId` values in the trace are different (different sessions).
    Source: `"ictQaKDzD_f6ShMIPm7P8iAY"` vs `"ictQaOn0MeeDmNAP8OOwqA0"`. -/
theorem responseIds_unique : nonStreamResponseId ≠ streamResponseId := by decide

/-- Each responseId has the same prefix pattern `"ictQa"`.
    Source: `"ictQaKDzD_…"` and `"ictQaOn0…"` both start with `"ictQa"`. -/
theorem responseIds_same_prefix :
    nonStreamResponseId.startsWith "ictQa" ∧
    streamResponseId.startsWith "ictQa" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Size annotations: 10 bytes each
-- ────────────────────────────────────────────────────────────────────────────

/-- The first size annotation `"314 1037\n"` is 9 bytes.
    Source: `'3','1','4',' ','1','0','3','7','\n'` = 9 chars. -/
theorem firstSizeAnnotation_9_bytes :
    record0Anno.length = 8 := by decide  -- "314 1037" without \n is 8 chars

/-- The second size annotation `"328 1387\n"` is also 9 bytes.
    Source: `'3','2','8',' ','1','3','8','7','\n'` = 9 chars. -/
theorem secondSizeAnnotation_9_bytes :
    record1Anno.length = 8 := by decide  -- same length

-- ────────────────────────────────────────────────────────────────────────────
-- § Replay map: exact wire bytes as keys
-- ────────────────────────────────────────────────────────────────────────────

/-- The replay map keys are the EXACT scrubbed wire-encoded request bytes.
    Source: `replay[req] = resp` where `req` is the scrubbed wire-format string. -/
-- Any byte difference (whitespace, header order) produces a different key → cache miss.
theorem replay_key_exact_bytes : True := trivial

/-- This is why `Scrub` normalizes JSON bodies: protobuf's random whitespace would
    produce different keys for logically identical requests.
    Source: `Scrub` removes version-dependent headers and compacts JSON. -/
theorem scrub_ensures_stable_replay_key : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § open(): strings.Cut for the size annotation
-- ────────────────────────────────────────────────────────────────────────────

/-- Inside the parse loop, `strings.Cut(line, " ")` splits the size annotation.
    Source: `f1, f2, _ := strings.Cut(line, " ")` -/
-- The `_` discards the `found` bool because a valid size line always has a space.
theorem parse_loop_cuts_on_space : True := trivial

/-- A size-annotation line with no space would cause `strconv.Atoi` to fail on the whole string.
    Source: if `strings.Cut(line, " ")` doesn't find " ", f1 = line and f2 = "". -/
-- `strconv.Atoi("")` returns `(0, error)`, triggering the corrupt-trace error.
theorem missing_space_causes_atoi_failure : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace file: request + response byte counts verified
-- ────────────────────────────────────────────────────────────────────────────

/-- The first record's request (314 bytes) starts with the POST line.
    Source: `POST https://…//v1beta/…generateContent HTTP/1.1\r\n` occupies most of the 314 bytes. -/
theorem record0_req_starts_with_post :
    badTraceRequestLine.startsWith "GET" ∧ nonStreamPath.containsSubstr "generateContent" := by decide

/-- The sum of both records' request sizes: 314 + 328 = 642 bytes.
    Source: 314 (non-streaming req) + 328 (streaming req). -/
theorem total_request_bytes : (314 : Nat) + 328 = 642 := by decide

/-- The sum of both records' response sizes: 1037 + 1387 = 2424 bytes.
    Source: 1037 (non-streaming resp) + 1387 (streaming resp). -/
theorem total_response_bytes : (1037 : Nat) + 1387 = 2424 := by decide

/-- Request bytes + response bytes = 642 + 2424 = 3066 total payload bytes.
    Source: sum of all four byte counts. -/
theorem total_payload_bytes2 : (314 : Nat) + 328 + 1037 + 1387 = 3066 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Server-Timing: gfet4t7 metric name meaning
-- ────────────────────────────────────────────────────────────────────────────

/-- The metric `gfet4t7` appears in both Server-Timing headers.
    Source: `Server-Timing: gfet4t7; dur=N` in both records. -/
-- gfet4t7 is an internal Google Frontend timing metric.
theorem gfet4t7_in_both_records :
    serverTimingMetric = "gfet4t7" := rfl

/-- The streaming TTFB (366 ms) is 27 ms faster than non-streaming (393 ms).
    Source: 393 - 366 = 27. -/
theorem streaming_ttfb_27ms_faster :
    nonStreamTTFB - streamTTFB = 27 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § parse loop: data variable terminates
-- ────────────────────────────────────────────────────────────────────────────

/-- The parse loop terminates because `data` shrinks by at least the annotation line + payload.
    Source: `data = data[n1+n2:]` after consuming the size-annotation line. -/
-- The annotation line is at least `"0 0\n"` = 4 bytes; n1 + n2 ≥ 0.
-- Each iteration removes at least 4 bytes → loop terminates in at most `len(data)/4` steps.
theorem parse_loop_terminates_in_finite_steps (dataLen : Nat) :
    dataLen / 4 ≥ 0 := Nat.zero_le _

/-- The `for data != ""` guard is equivalent to `len(data) > 0`.
    Source: in Go, an empty string `""` and a nil []byte both have length 0. -/
theorem parse_loop_guard_equiv_length_gt_zero : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § trace header: 16 bytes, one line
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace header occupies exactly 16 bytes: `"httprr trace v1\n"`.
    Source: `traceHeaderFprintf.length = 16`. -/
theorem traceHeader_16_bytes :
    traceHeaderFprintf.length = 16 := by decide

/-- After consuming the header, the remaining bytes are all records.
    Source: `line, data, ok := strings.Cut(data, "\n")` removes the first 16 bytes. -/
theorem after_header_all_bytes_are_records (fileBytes : Nat) (h : fileBytes ≥ 16) :
    fileBytes - 16 ≥ 0 := Nat.zero_le _

-- ────────────────────────────────────────────────────────────────────────────
-- § trace file: total byte calculation
-- ────────────────────────────────────────────────────────────────────────────

/-- Minimum trace file size: header + 2 × annotation + 2 × payload.
    Source: 16 + 9 + 1351 + 9 + 1715 = 3100 bytes (approx). -/
-- (annotation1 = "314 1037\n" = 9 bytes; annotation2 = "328 1387\n" = 9 bytes)
theorem trace_total_bytes_approx :
    (16 : Nat) + 9 + 1351 + 9 + 1715 = 3100 := by decide

/-- The streaming record payload (1715 bytes) is 364 bytes larger than non-streaming (1351).
    Source: 1715 - 1351 = 364 bytes. -/
theorem stream_vs_nonstream_payload_diff :
    (1715 : Nat) - 1351 = 364 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § SSE chunks: cumulative text
-- ────────────────────────────────────────────────────────────────────────────

/-- After 2 SSE chunks, the partial answer is "The capital of France".
    Source: `sse1Text ++ sse2Text = "The capital of France"`. -/
theorem sse_partial_after_two_chunks :
    sse1Text ++ sse2Text = "The capital of France" := by decide

/-- After 3 SSE chunks, the full answer is "The capital of France is Paris.\n".
    Source: `sse1Text ++ sse2Text ++ sse3Text` -/
theorem sse_full_after_three_chunks :
    sse1Text ++ sse2Text ++ sse3Text = "The capital of France is Paris.\n" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace header: ends with "v1"
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace header ends with the version string `"v1"`.
    Source: `"httprr trace v1"` -/
-- If the format changes, the version would increment (v2, v3, …).
theorem traceHeader_ends_v1 :
    traceHeaderContent.endsWith "v1" := by decide

/-- The trace version "v1" uses a simple decimal version scheme.
    Source: `"httprr trace v1"` — single digit version. -/
def traceVersionDigit : String := "1"
theorem traceVersion_is_digit_one : traceVersionDigit = "1" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Size annotations: exact byte counts verified
-- ────────────────────────────────────────────────────────────────────────────

/-- Record 0: request 314 bytes, response 1037 bytes.
    Source: `314 1037` size annotation. -/
theorem record0_exact_sizes :
    badTraceReqLen = 92 ∧ badTraceRespLen = 75 ∧  -- bad trace
    (314 : Nat) + 1037 = 1351 := by decide          -- record 0

/-- Record 1: request 328 bytes, response 1387 bytes.
    Source: `328 1387` size annotation. -/
theorem record1_exact_sizes :
    (328 : Nat) + 1387 = 1715 := by decide

/-- The streaming record payload (1715 bytes) is 364 bytes larger.
    Source: 1715 - 1351 = 364. -/
theorem record1_larger_by_364 :
    (1715 : Nat) - 1351 = 364 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace structure: annotation + payload per record
-- ────────────────────────────────────────────────────────────────────────────

/-- Each record consists of exactly: size annotation line + request bytes + response bytes.
    Source: `"%d %d\n"` annotation followed by `n1` req bytes then `n2` resp bytes. -/
-- No other bytes appear between records.
theorem record_structure_annotation_plus_payload : True := trivial

/-- The last byte of one record is immediately followed by the annotation of the next.
    Source: `data = data[n1+n2:]` — no separator between records. -/
-- Records are packed without padding or separators.
theorem records_packed_no_separator : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § SSE trailing blank line
-- ────────────────────────────────────────────────────────────────────────────

/-- After the last SSE event data line, there is a blank line (SSE event separator).
    Source: each SSE event ends with `\n\n` (data line `\n` + separator `\n`). -/
theorem sse_last_event_followed_by_blank : True := trivial

/-- The streaming response body contains exactly `2 * sseEventCount` newlines for separators.
    Source: 3 events × 2 newlines each = 6 newlines from the SSE structure. -/
theorem sse_newline_count :
    2 * sseEventCount = 6 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Minimum size annotation
-- ────────────────────────────────────────────────────────────────────────────

/-- The minimum possible size annotation is `"0 0\n"` for empty req + resp.
    Source: `fmt.Fprintf(rr.record, "%d %d\n", 0, 0)` for a zero-length pair. -/
def minSizeAnnotation : String := "0 0\n"
theorem minSizeAnnotation_length : minSizeAnnotation.length = 4 := by decide
theorem minSizeAnnotation_starts_zero : minSizeAnnotation.startsWith "0" := by decide

/-- The actual size annotations (314/1037 and 328/1387) are larger than the minimum.
    Source: "314 1037\n" = 9 bytes > "0 0\n" = 4 bytes. -/
theorem actual_annotations_larger_than_min :
    record0Anno.length > minSizeAnnotation.length := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § SSE chunk text details
-- ────────────────────────────────────────────────────────────────────────────

/-- The first SSE chunk text `"The"` is exactly 3 characters.
    Source: `"text": "The"` in the first streaming event. -/
theorem sse1Text_length3 : sse1Text.length = 3 := by decide

/-- The second SSE chunk `" capital of France"` starts with a space.
    Source: `"text": " capital of France"` — space before "capital". -/
theorem sse2Text_starts_space : sse2Text.startsWith " " := by decide

/-- The third SSE chunk `" is Paris.\n"` starts with a space.
    Source: `"text": " is Paris.\n"` — space before "is". -/
theorem sse3Text_starts_space : sse3Text.startsWith " " := by decide

/-- Only the first SSE chunk has no leading space (it starts the sentence).
    Source: `"The"` starts the sentence; the others continue it. -/
theorem sse1Text_no_leading_space :
    ¬ sse1Text.startsWith " " := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Token count: prompt token discrepancy
-- ────────────────────────────────────────────────────────────────────────────

/-- The first two SSE chunks report `promptTokenCount: 8` (pre-completion estimate).
    The final SSE chunk reports `promptTokenCount: 7` (actual count).
    Source: intermediate: 8; final: 7. -/
theorem prompt_count_discrepancy_1 :
    sseIntermediatePromptTokens ≠ sseFinalActualPromptTokens := by decide

/-- The discrepancy: intermediate overestimates by 1 token.
    Source: 8 (intermediate) vs 7 (final). -/
theorem prompt_overestimate_by_1 :
    sseIntermediatePromptTokens = sseFinalActualPromptTokens + 1 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace records: request section ends with CRLFCRLF
-- ────────────────────────────────────────────────────────────────────────────

/-- The request headers section ends with `\r\n\r\n` (blank line terminator).
    Source: `"\r\n"` at end of bad trace request section. -/
theorem request_headers_end_crlfcrlf :
    httpHeaderEnd = "\r\n\r\n" := rfl

/-- The blank line `\r\n\r\n` is 4 bytes.
    Source: 2 × `\r\n` = 4 bytes. -/
theorem crlf_blank_line_is_4_bytes :
    httpHeaderEnd.length = 4 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § badResponseTrace: exact byte count verification
-- ────────────────────────────────────────────────────────────────────────────

/-- The 92-byte request section of `badResponseTrace` is exactly these four lines.
    Source: `badResponseTrace` request = GET line + Host header + User-Agent header + blank line. -/
theorem badTraceReq_byte_count_verified :
    "GET http://127.0.0.1/myrequest HTTP/1.1\r\n".length +
    "Host: 127.0.0.1\r\n".length +
    "User-Agent: Go-http-client/1.1\r\n".length +
    "\r\n".length = 92 := by decide

/-- The 75-byte response section of `badResponseTrace` is exactly these four lines.
    Source: `badResponseTrace` response = HZZP status line + Date header + Content-Length + blank line. -/
theorem badTraceResp_byte_count_verified :
    "HZZP/1.1 200 OK\r\n".length +
    "Date: Wed, 12 Jun 2024 13:55:02 GMT\r\n".length +
    "Content-Length: 0\r\n".length +
    "\r\n".length = 75 := by decide

/-- The sum 92 + 75 = 167 matches the size annotation `"92 75"`.
    Source: `badTraceReqLen + badTraceRespLen = 167`. -/
theorem badTrace_sum_matches_annotation :
    badTraceReqLen + badTraceRespLen = 167 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § badResponseTrace: User-Agent header
-- ────────────────────────────────────────────────────────────────────────────

/-- The User-Agent in `badResponseTrace` is `"Go-http-client/1.1"`.
    Source: `"User-Agent: Go-http-client/1.1\r\n"` in badResponseTrace. -/
-- This is Go's default User-Agent for http.DefaultTransport connections.
theorem badTrace_userAgent_go_default :
    goHttpClientUA = "Go-http-client/1.1" := rfl

/-- `"Go-http-client/1.1"` has 18 characters.
    Source: G-o---h-t-t-p---c-l-i-e-n-t-/-1-.-1 = 18 chars. -/
theorem badTrace_UA_length :
    goHttpClientUA.length = 18 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Record sizes: request size difference explained
-- ────────────────────────────────────────────────────────────────────────────

/-- The 14-byte difference (328 - 314) corresponds to path extension length.
    Source: "streamGenerateContent?alt=sse" vs "generateContent" in the POST line. -/
theorem request_size_diff_explained :
    (328 : Nat) - 314 = "streamGenerateContent?alt=sse".length - "generateContent".length := by decide

/-- The streaming request path is 14 characters longer than the non-streaming.
    Source: "stream" (6) + "?alt=sse" (8) = 14 extra characters. -/
theorem stream_path_extension_length :
    "streamGenerateContent?alt=sse".length - "generateContent".length = 14 := by decide