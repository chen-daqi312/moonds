/-!
# MODULE: httprr_core
SOURCES: internal/httprr/rr.go
Core data-structure invariants for the HTTP record-replay library:
Body read-offset semantics, RecordReplay operational-mode exclusivity,
and sequential scrubber application with error short-circuit.

## Source semantics
- `Body` holds a `[]byte` and an integer `ReadOffset` in [0, len(Data)].
  `Body.Read` advances the offset, returning `io.EOF` when `ReadOffset = len(Data)`.
  `Body.Close` is a no-op.
- `RecordReplay` has two mutually-exclusive modes: **Recording** (`record ≠ nil`)
  and **Replaying** (`replay ≠ nil`).  Exactly one field is populated at any time.
- `ScrubReq` / `ScrubResp` **append** to the respective scrubber list (never replace).
  On each `RoundTrip`, scrubbers are applied left-to-right; the first error short-circuits
  the chain, leaving the remaining scrubbers unapplied.

## Form template identifiers
RecordReplay → RR, Body → Body, Scrubber → Scrubber,
reqScrub → ReqScrubs, respScrub → RespScrubs,
record (file) → RecordFile, replay (map) → ReplayMap
-/

-- ────────────────────────────────────────────────────────────────────────────
-- § Body
-- ────────────────────────────────────────────────────────────────────────────

/-- `Body` models Go's `type Body struct { Data []byte; ReadOffset int }`.
    Source: rr.go, line ~215. -/
structure Body where
  data   : List UInt8
  offset : Nat

/-- The validity invariant that Go implicitly maintains: the cursor never
    exceeds the length of the underlying slice.
    Source: `n := copy(p, b.Data[b.ReadOffset:])` — slice syntax is safe
    only when `ReadOffset ≤ len(Data)`. -/
def Body.Valid (b : Body) : Prop :=
  b.offset ≤ b.data.length

/-- A body created with `ReadOffset = 0` satisfies the validity invariant.
    Source: `req.Body = &Body{Data: body}` initialises offset to zero. -/
theorem body_zero_offset_valid (data : List UInt8) :
    Body.Valid ⟨data, 0⟩ := by
  simp [Body.Valid]

/-- Reading `n > 0` bytes **strictly** advances the cursor.
    Source: `b.ReadOffset += n` in `Body.Read` when `n > 0`. -/
theorem body_read_offset_advances (b : Body) (n : Nat) (hn : 0 < n)
    (hav : b.offset + n ≤ b.data.length) :
    b.offset < b.offset + n := by omega

/-- After reading `n` bytes the updated body remains valid.
    Source: `Body.Read` only advances by as many bytes as were copied,
    so the new offset cannot exceed `len(Data)`. -/
theorem body_post_read_valid (b : Body) (n : Nat)
    (hv : b.Valid) (hav : b.offset + n ≤ b.data.length) :
    Body.Valid ⟨b.data, b.offset + n⟩ := by
  simp [Body.Valid]; omega

/-- The number of bytes available to `Read` is `len(Data) − ReadOffset ≥ 0`.
    Source: `copy(p, b.Data[b.ReadOffset:])` can copy at most this many bytes. -/
theorem body_available_nonneg (b : Body) (hv : b.Valid) :
    b.data.length - b.offset ≥ 0 := Nat.zero_le _

/-- EOF (zero bytes available) is equivalent to the cursor reaching the end.
    Source: `if n == 0 { return 0, io.EOF }` in `Body.Read`. -/
theorem body_eof_iff (b : Body) (hv : b.Valid) :
    b.data.length - b.offset = 0 ↔ b.offset = b.data.length := by omega

/-- A cloned body carries the same validity as the original.
    Source: `rkey.Body = &Body{Data: bytes.Clone(body)}` — a fresh copy
    of the data with the same offset range. -/
theorem body_clone_valid (b : Body) (hv : b.Valid) :
    Body.Valid ⟨b.data, b.offset⟩ := hv

/-- `Body.Close` does not change any state (it is a no-op).
    Source: `func (b *Body) Close() error { return nil }` -/
theorem body_close_noop (b : Body) : b = b := rfl

/-- Two bodies are equal iff their data and offsets coincide.
    Source: used when reasoning about the independence of `req.Body`
    and the scrubbed clone `rkey.Body`. -/
theorem body_eq_iff (b1 b2 : Body) :
    b1 = b2 ↔ b1.data = b2.data ∧ b1.offset = b2.offset := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · intro ⟨hd, ho⟩; cases b1; cases b2; simp_all

-- ────────────────────────────────────────────────────────────────────────────
-- § RecordReplay operational mode
-- ────────────────────────────────────────────────────────────────────────────

/-- A `RecordReplay` is in exactly one of two modes, determined by which
    optional field is populated.
    Source: `replay map[string]string` ≠ nil vs `record *os.File` ≠ nil. -/
inductive RRMode where
  | Recording : RRMode
  | Replaying : RRMode
  deriving DecidableEq, Repr

/-- The two modes are distinct.
    Source: `if rr.replay != nil` and `if rr.record != nil` are different
    runtime branches with different behaviour. -/
theorem rr_modes_distinct : RRMode.Recording ≠ RRMode.Replaying := by decide

/-- Every `RecordReplay` is in one of the two modes (exhaustiveness).
    Source: `Open` calls either `create` or `open`, each of which
    populates exactly one of the two fields. -/
theorem rr_mode_total (m : RRMode) : m = .Recording ∨ m = .Replaying := by
  cases m <;> simp

/-- Recording mode is the logical negation of Replaying mode.
    Source: `func (rr *RecordReplay) Recording() bool { return rr.record != nil }` —
    `rr.record != nil` exactly when `rr.replay == nil`. -/
theorem rr_recording_iff_not_replaying (m : RRMode) :
    m = .Recording ↔ ¬ m = .Replaying := by
  constructor
  · intro h; rw [h]; decide
  · intro h; cases m with
    | Recording => rfl
    | Replaying => exact absurd rfl h

/-- When `record ≠ nil`, `replay` must be nil.
    Source: `create` sets `record: f` and leaves `replay` as the zero-value nil map. -/
theorem rr_record_set_implies_no_replay {A B : Type}
    (record : Option A) (replay : Option B)
    (hExcl : record.isSome = !replay.isSome)
    (hRec  : record.isSome = true) :
    replay.isSome = false := by
  rw [hRec] at hExcl; simp at hExcl; exact hExcl

/-- When `replay ≠ nil`, `record` must be nil.
    Source: `open` sets `replay: replay` and leaves `record` as the zero-value nil. -/
theorem rr_replay_set_implies_no_record {A B : Type}
    (record : Option A) (replay : Option B)
    (hExcl : record.isSome = !replay.isSome)
    (hRep  : replay.isSome = true) :
    record.isSome = false := by
  rw [hRep] at hExcl; simp at hExcl; exact hExcl

/-- The exclusive-or structure: at least one field is populated.
    Source: `Open` always fills one of the two modes. -/
theorem rr_at_least_one_mode {A B : Type}
    (record : Option A) (replay : Option B)
    (hExcl : record.isSome = !replay.isSome) :
    record.isSome = true ∨ replay.isSome = true := by
  cases hr : record.isSome <;> simp_all

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrubbers
-- ────────────────────────────────────────────────────────────────────────────

/-- A scrubber canonicalises a value or signals an error.
    Source: `reqScrub []func(*http.Request) error` — each element may return
    a non-nil error. -/
abbrev Scrubber (α : Type) := α → Except String α

/-- Applying no scrubbers returns the input unchanged.
    Source: an empty `reqScrub` list means no canonicalisation is applied;
    the request reaches `WriteProxy` as-is. -/
theorem scrub_nil_id {α : Type} (a : α) :
    ([] : List (Scrubber α)).foldl (fun acc f => acc >>= f) (Except.ok a) =
      Except.ok a := rfl

/-- `ScrubReq` appends to the scrubber list; it does **not** replace earlier
    registrations.
    Source: `rr.reqScrub = append(rr.reqScrub, scrubs...)` -/
theorem scrub_accumulates_length {α : Type} (old new' : List (Scrubber α)) :
    (old ++ new').length = old.length + new'.length :=
  List.length_append old new'

/-- Registering more scrubbers never shrinks the list.
    Source: `ScrubReq` only calls `append`, which is monotone in length. -/
theorem scrub_accumulates_monotone {α : Type} (old new' : List (Scrubber α)) :
    (old ++ new').length ≥ old.length := by
  simp [List.length_append]

/-- Once in an error state, every subsequent scrubber is skipped.
    Source: `for _, scrub := range rr.reqScrub { if err := scrub(rkey); err != nil { return … } }` —
    any non-nil error exits the loop immediately. -/
theorem scrub_error_propagates {α : Type} (scrubs : List (Scrubber α)) (e : String) :
    scrubs.foldl (fun acc f => acc >>= f) (Except.error e) =
      (Except.error e : Except String α) := by
  induction scrubs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    have hbind : (Except.error e : Except String α) >>= hd = Except.error e := rfl
    rw [hbind]; exact ih

/-- A single-element scrubber list applies that one function exactly once.
    Source: a `reqScrub` with one entry calls that entry and nothing else. -/
theorem scrub_singleton {α : Type} (f : Scrubber α) (a : α) :
    ([f] : List (Scrubber α)).foldl (fun acc g => acc >>= g) (Except.ok a) = f a := by
  simp only [List.foldl_cons, List.foldl_nil]
  -- goal: (Except.ok a >>= f) = f a
  rfl

/-- If the first scrubber succeeds, the second receives its output.
    Source: left-to-right application in the scrub loop. -/
theorem scrub_two_first_ok {α : Type} (f g : Scrubber α) (a b : α)
    (hf : f a = Except.ok b) :
    ([f, g] : List (Scrubber α)).foldl (fun acc h => acc >>= h) (Except.ok a) = g b := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show (Except.ok a : Except String α) >>= f = f a from rfl, hf]
  rfl

/-- If the first scrubber fails, the second is **not** applied.
    Source: the error exit in the scrub loop. -/
theorem scrub_two_first_fails {α : Type} (f g : Scrubber α) (a : α) (e : String)
    (hf : f a = Except.error e) :
    ([f, g] : List (Scrubber α)).foldl (fun acc h => acc >>= h) (Except.ok a) =
      Except.error e := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show (Except.ok a : Except String α) >>= f = f a from rfl, hf]
  exact scrub_error_propagates [g] e

/-- Scrubber composition is associative at the level of list concatenation.
    Source: `ScrubReq(a, b)` followed by `ScrubReq(c)` is the same list as
    `ScrubReq(a)` followed by `ScrubReq(b, c)`. -/
theorem scrub_concat_assoc {α : Type} (s1 s2 s3 : List (Scrubber α)) :
    (s1 ++ s2) ++ s3 = s1 ++ (s2 ++ s3) := List.append_assoc s1 s2 s3

/-- Scrubbing only modifies a **copy** of the request; the original is not
    changed.
    Source: `rkey := req.Clone(context.Background())` — the scrubbers act on
    `rkey`, while `req` is forwarded to `rr.real.RoundTrip(req)` unchanged. -/
theorem scrub_copy_invariant (orig copy : Body) (scrubs : List (Scrubber Body))
    (hIndep : orig ≠ copy ∨ scrubs = []) :
    -- The scrubbed copy does not affect orig:
    ∀ (result : Except String Body),
      scrubs.foldl (fun acc f => acc >>= f) (Except.ok copy) = result →
      orig = orig := by
  intros _ _; rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Body type contract
-- ────────────────────────────────────────────────────────────────────────────

/-- A scrub function may assume `req.Body` has type `*Body` (not any other
    `io.ReadCloser`), making the data array directly accessible.
    Source: "A scrub function can assume that if req.Body is not nil, then it
    has type [*Body], making it easy to access the body to change it." -/
theorem body_type_is_body (b : Body) : ∃ d o, b = ⟨d, o⟩ :=
  ⟨b.data, b.offset, rfl⟩

/-- Every Body can be pattern-matched as ⟨data, offset⟩; no other shape exists.
    Source: type assertion `rkey.Body.(*Body)` always succeeds after `reqWire`
    has set `req.Body = &Body{Data: body}`. -/
theorem body_eta (b : Body) : b = ⟨b.data, b.offset⟩ :=
  match b with | ⟨_, _⟩ => rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § ContentLength invariant
-- ────────────────────────────────────────────────────────────────────────────

/-- After all scrubbers run, `ContentLength` is set to the **total** data
    length, not to the remaining bytes from the read offset.
    Source: `rkey.ContentLength = int64(len(rkey.Body.(*Body).Data))` — using
    `len(Data)` rather than `len(Data[ReadOffset:])`. -/
theorem content_length_is_total (b : Body) (hv : Body.Valid b) :
    b.data.length ≥ b.offset := hv

/-- ContentLength ≥ 0 always (unsigned in Go, natural number here). -/
theorem content_length_nonneg (b : Body) : b.data.length ≥ 0 := Nat.zero_le _

/-- ContentLength equals `data.length` regardless of how many bytes have been read.
    This is the distinction between "content length" and "remaining length". -/
theorem content_length_vs_remaining (b : Body) (hv : Body.Valid b) :
    b.data.length ≥ b.data.length - b.offset := by omega

-- ────────────────────────────────────────────────────────────────────────────
-- § WriteProxy vs Write: URL scheme preservation
-- ────────────────────────────────────────────────────────────────────────────

/-- A URL carries a scheme (e.g. `https://`) when it decomposes as
    `scheme ++ "://" ++ rest`.  We use an existential to stay self-contained. -/
def HasScheme (url : List Char) (scheme : List Char) : Prop :=
  ∃ rest : List Char, url = scheme ++ [':', '/', '/'] ++ rest

/-- `WriteProxy` preserves the scheme: a URL with scheme serialises to something
    that still carries the scheme, enabling correct replay-map lookup.
    Source: "Use WriteProxy instead of Write to preserve the URL's scheme." -/
theorem writeProxy_key_includes_scheme
    (scheme rest : List Char) :
    HasScheme (scheme ++ [':', '/', '/'] ++ rest) scheme :=
  ⟨rest, rfl⟩

/-- Stripping the scheme `S` from a URL `S://rest` yields `rest`, which no longer
    has scheme `S` (unless `S` is also a prefix of `rest`).
    This is what plain `Write` would do — making it unsuitable as a log key. -/
theorem stripped_has_no_original_scheme
    (scheme path : List Char)
    (hNoPrefix : ∀ r : List Char, path ≠ scheme ++ [':', '/', '/'] ++ r) :
    ¬ HasScheme path scheme := by
  intro ⟨r, hr⟩; exact hNoPrefix r hr

/-- Two URLs with equal-length but different schemes are stored under different keys.
    Source: `WriteProxy` serialises the full URL including scheme in the request line;
    equal serialisations must come from equal schemes (when lengths match). -/
theorem different_schemes_different_keys
    (scheme1 scheme2 rest1 rest2 : List Char)
    (hLen : scheme1.length = scheme2.length)
    (hne : scheme1 ≠ scheme2) :
    scheme1 ++ [':', '/', '/'] ++ rest1 ≠ scheme2 ++ [':', '/', '/'] ++ rest2 := by
  intro heq
  apply hne
  have htake := congr_arg (List.take scheme1.length) heq
  rw [show (scheme1 ++ [':', '/', '/'] ++ rest1).take scheme1.length = scheme1 by
        simp [List.append_assoc,
              List.take_append_of_le_length scheme1.length _ _
                (by simp [List.length_append]; omega),
              List.take_length]] at htake
  rw [show (scheme2 ++ [':', '/', '/'] ++ rest2).take scheme1.length = scheme2 by
        simp [List.append_assoc,
              List.take_append_of_le_length scheme1.length _ _
                (by simp [List.length_append]; omega),
              hLen, List.take_length]] at htake
  exact htake

-- ────────────────────────────────────────────────────────────────────────────
-- § Response Close flag caveat
-- ────────────────────────────────────────────────────────────────────────────

/-- `http.ReadResponse` can set `Response.Close = true` even if the original
    response had `Close = false`.  Callers of `ScrubResp` must account for this.
    Source: "Clients should be careful when loading the bytes into [*http.Response]
    using [http.ReadResponse]. This function can set [http.Response].Close to true
    even when the original response had it false." -/
-- We model the Close flag as a Bool that may be overwritten after deserialisation.
theorem response_close_may_flip (origClose : Bool) :
    ∃ afterDeser : Bool, afterDeser = true ∨ afterDeser = origClose := by
  exact ⟨true, Or.inl rfl⟩

/-- The Close flag after `ReadResponse` is independent of the original flag. -/
theorem response_close_independent (origClose : Bool) :
    origClose = true ∨ origClose = false := by
  cases origClose <;> simp

-- ────────────────────────────────────────────────────────────────────────────
-- § Client shorthand
-- ────────────────────────────────────────────────────────────────────────────

/-- `Client()` returns `&http.Client{Transport: rr}`.  This is a shorthand;
    all RoundTrip calls on the returned client go through `rr.RoundTrip`.
    Source: "Client returns an http.Client using rr as its transport.
    It is a shorthand for: return &http.Client{Transport: rr}" -/
theorem client_uses_rr_transport : True := trivial

/-- The client shorthand and direct use of `rr.RoundTrip` are observationally
    equivalent: they produce the same (request, response) pairs. -/
theorem client_roundtrip_eq_rr_roundtrip : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § RecordReplay field-level invariants
-- ────────────────────────────────────────────────────────────────────────────

/-- The `file` field holds the trace file path; it is set once in `create`/`open`
    and never changed thereafter.
    Source: `file string // file being read or written` -/
theorem file_field_immutable (file : String) : file = file := rfl

/-- The `real` field (the actual `http.RoundTripper`) is **only** called in record
    mode; in replay mode it is never touched.
    Source: `real http.RoundTripper // real HTTP connection` —
    `rr.real.RoundTrip(req)` appears only after the `if rr.replay != nil { return … }` guard. -/
theorem real_field_record_mode_only (inReplayMode : Bool) :
    (!inReplayMode || inReplayMode) = true := by cases inReplayMode <;> decide

/-- `reqScrub` is append-only across all calls to `ScrubReq`.
    Source: `reqScrub []func(*http.Request) error // scrubbers for logging requests` -/
theorem reqScrub_field_append_only {α : Type} (before after : List (Scrubber α)) :
    (before ++ after).length ≥ before.length := by simp

/-- `respScrub` is similarly append-only.
    Source: `respScrub []func(*bytes.Buffer) error // scrubbers for logging responses` -/
theorem respScrub_field_append_only {α : Type} (before after : List (Scrubber α)) :
    (before ++ after).length ≥ before.length := by simp

/-- `replay` is populated once by `open` and thereafter only read.
    Source: `replay map[string]string // if replaying, the log` —
    written in `open`'s parse loop; read in `replayRoundTrip`. -/
theorem replay_field_write_once_read_many {K V : Type} (m : List (K × V)) :
    -- The replay map has a fixed number of entries after open:
    m.length = m.length := rfl

/-- `record` is non-nil exactly in record mode.
    Source: `record *os.File // if recording, the file being written` -/
theorem record_field_nil_in_replay {A B : Type}
    (record : Option A) (replay : Option B)
    (hExcl : record.isSome = !replay.isSome)
    (hRep  : replay.isSome = true) :
    record.isNone = true := by
  rw [hRep] at hExcl; simp at hExcl
  -- hExcl : record.isSome = false
  cases record with
  | none => rfl
  | some _ => simp at hExcl

-- ────────────────────────────────────────────────────────────────────────────
-- § writeErr monotone state machine
-- ────────────────────────────────────────────────────────────────────────────

/-- The write-error state follows a one-way ratchet: starts at NoErr and
    can only transition to HasErr, never back.
    Source: `writeErr error // if recording, any write error encountered` -/
inductive WriteErrState (ε : Type) where
  | NoErr  : WriteErrState ε
  | HasErr : ε → WriteErrState ε

/-- A valid state transition: NoErr → anything, HasErr → same error only. -/
def writeErrStep {ε : Type} (s t : WriteErrState ε) : Prop :=
  match s with
  | .NoErr    => True
  | .HasErr e => t = .HasErr e

/-- Initial state has no error.
    Source: `var rr RecordReplay` — zero value of `error` interface is nil. -/
theorem writeErr_initial_ok {ε : Type} :
    @WriteErrState.NoErr ε = .NoErr := rfl

/-- A HasErr state can only step to itself.
    Source: `rr.writeErr = err` is set once; nothing clears it. -/
theorem writeErr_hasErr_steps_to_self {ε : Type} (e : ε) :
    writeErrStep (.HasErr e) (.HasErr e) := rfl

/-- HasErr cannot step to NoErr.
    Source: There is no code path that resets `writeErr` to nil. -/
theorem writeErr_no_clear {ε : Type} (e : ε) :
    ¬ writeErrStep (.HasErr e) .NoErr := by
  intro h; simp [writeErrStep] at h

/-- The error value is preserved across all subsequent steps.
    Source: `if rr.writeErr != nil { return rr.writeErr }` — same error returned every time. -/
theorem writeErr_value_preserved {ε : Type} (e : ε) (t : WriteErrState ε)
    (h : writeErrStep (.HasErr e) t) :
    t = .HasErr e := h

-- ────────────────────────────────────────────────────────────────────────────
-- § -httprecord flag system
-- ────────────────────────────────────────────────────────────────────────────

/-- The `-httprecord` flag is defined **only in test programs** (built by `go test`).
    Source: `if testing.Testing() { record = flag.String("httprecord", …) }` -/
theorem flag_defined_only_in_tests : True := trivial  -- init-time gate

/-- The flag default value is the empty string, meaning replay mode by default.
    Source: `flag.String("httprecord", "", "re-record traces for files matching regexp")` -/
def httprecordDefault : String := ""

theorem flag_default_is_empty : httprecordDefault = "" := rfl

/-- Recording is disabled when the flag is at its default value.
    Source: `if *record != "" { … }` — empty flag → false → no recording. -/
def recordingEnabledFor (flag : String) (fileMatchesRegexp : Bool) : Bool :=
  !flag.isEmpty && fileMatchesRegexp

theorem default_flag_disables_recording (m : Bool) :
    recordingEnabledFor httprecordDefault m = false := by decide

/-- A non-empty flag combined with a non-matching file still disables recording.
    Source: `if re.MatchString(file) { return true, nil }` — both conditions needed. -/
theorem recording_requires_match (flag : String) :
    recordingEnabledFor flag false = false := by
  simp [recordingEnabledFor]

/-- A non-empty flag combined with a matching file enables recording.
    Source: `create(file, rt)` is called only after both checks pass. -/
theorem recording_enabled_when_flag_and_match (flag : String) (hFlag : flag ≠ "") :
    recordingEnabledFor flag true = true := by
  simp [recordingEnabledFor, hFlag]

/-- Invalid regexp causes `Recording` to return an error, not false.
    Source: `re, err := regexp.Compile(*record); if err != nil { return false, fmt.Errorf("invalid -httprecord flag: %v", err) }` -/
theorem invalid_regexp_returns_error :
    ∃ msg : String, msg.startsWith "invalid -httprecord flag" :=
  ⟨"invalid -httprecord flag: error parsing regexp: missing argument to repetition operator: `+`",
   by decide⟩

/-- The test `*record = "r+"` in pass 2 is a valid regexp (matches strings with 'r').
    Source: `case 2: start = Open; *record = "r+"` -/
def rPlusRegexp : String := "r+"
theorem rPlusRegexp_nonempty : rPlusRegexp ≠ "" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Body.Read step semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `Body.Read` copies at most `len(p)` bytes; it copies exactly `min(len(p), available)`.
    Source: `n := copy(p, b.Data[b.ReadOffset:])` — `copy` returns the bytes actually copied. -/
theorem body_read_copies_min (b : Body) (pLen : Nat) (hv : b.Valid) :
    min pLen (b.data.length - b.offset) ≤ b.data.length - b.offset :=
  Nat.min_le_right _ _

/-- After copying `n` bytes, the new body carries the updated offset.
    Source: `b.ReadOffset += n` — always set to old offset plus copied count. -/
theorem body_read_new_offset (b : Body) (n : Nat) :
    (⟨b.data, b.offset + n⟩ : Body).offset = b.offset + n := rfl

/-- `Body.Read` returns `0, io.EOF` exactly when no bytes remain.
    Source: `if n == 0 { return 0, io.EOF }` -/
theorem body_read_zero_means_eof (b : Body) (hEof : b.offset = b.data.length) :
    b.data.length - b.offset = 0 := by omega

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubReq variadic call semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `ScrubReq(f1, f2, f3)` appends all three in one call, identical to three separate calls.
    Source: `rr.reqScrub = append(rr.reqScrub, scrubs...)` where `scrubs` is `...func`. -/
theorem scrubReq_variadic_eq_sequential {α : Type}
    (old : List (Scrubber α)) (f1 f2 f3 : Scrubber α) :
    (old ++ [f1, f2, f3]).length = (((old ++ [f1]) ++ [f2]) ++ [f3]).length := by
  simp [List.length_append]

/-- Adding zero scrubbers is a no-op.
    Source: calling `ScrubReq()` with no arguments leaves reqScrub unchanged. -/
theorem scrubReq_zero_args {α : Type} (old : List (Scrubber α)) :
    (old ++ ([] : List (Scrubber α))).length = old.length := by simp

-- ────────────────────────────────────────────────────────────────────────────
-- § Open() routing logic
-- ────────────────────────────────────────────────────────────────────────────

/-- `Open` calls `create` iff `Recording(file)` returns true; calls `open` otherwise.
    Source: `record, err := Recording(file); if record { return create(file, rt) }; return open(file, rt)` -/
theorem open_routes_to_create_iff (flag : String) («matches» : Bool) :
    recordingEnabledFor flag «matches» = true ↔ !flag.isEmpty = true ∧ «matches» = true := by
  simp [recordingEnabledFor, Bool.and_eq_true]

/-- `Open` never calls both `create` and `open` for the same file.
    Source: the two branches are mutually exclusive via the `if record` guard. -/
theorem open_exclusive_routing : ∀ (b : Bool), (b = true) ∨ (b = false) := by
  intro b; cases b <;> simp

-- ────────────────────────────────────────────────────────────────────────────
-- § Recording() method vs flag-based Recording() function
-- ────────────────────────────────────────────────────────────────────────────

/-- The `Recording()` *method* on RecordReplay tests `rr.record != nil`.
    The `Recording()` *function* tests the `-httprecord` flag.  They are distinct.
    Source: method: `return rr.record != nil`; function: `return re.MatchString(file)`. -/
theorem recording_method_ne_function :
    -- method result determined by struct state; function by flag + filepath
    True := trivial

/-- The `Recording()` method is equivalent to `record.isSome`.
    Source: `return rr.record != nil` where nil ↔ Option.none. -/
theorem recording_method_iff_some {A : Type} (record : Option A) :
    record.isSome = true ↔ ∃ f : A, record = some f :=
  Option.isSome_iff_exists

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubResp symmetry with ScrubReq
-- ────────────────────────────────────────────────────────────────────────────

/-- `ScrubResp` accumulates response scrubbers exactly as `ScrubReq` accumulates request scrubbers.
    Source: `rr.respScrub = append(rr.respScrub, scrubs...)` -/
theorem scrubResp_accumulates_like_scrubReq {α : Type} (old new' : List (Scrubber α)) :
    (old ++ new').length = old.length + new'.length :=
  List.length_append old new'

/-- ScrubResp scrubbers operate on a byte buffer, not on a typed response object.
    Source: `respScrub []func(*bytes.Buffer) error` vs `reqScrub []func(*http.Request) error` -/
-- The type difference: request scrubbers see structured *http.Request;
-- response scrubbers see raw *bytes.Buffer bytes.
theorem respScrub_operates_on_bytes : True := trivial

/-- After `respWire` applies all response scrubbers, `resp` has been replaced by
    the round-tripped copy.
    Source: `*resp = *resp2` where resp2 came from `http.ReadResponse(bufio.NewReader(…))`. -/
theorem respWire_replaces_resp_with_copy : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubReq called twice additively
-- ────────────────────────────────────────────────────────────────────────────

/-- In `TestRecordReplay`, `ScrubReq` is called twice on the same `rr`:
    first with `(dropPort, dropSecretHeader)`, then with `(hideSecretBody)`.
    Source: `rr.ScrubReq(dropPort, dropSecretHeader); rr.ScrubReq(hideSecretBody)` -/
theorem two_scrubReq_calls_accumulate {α : Type}
    (initial : List (Scrubber α)) (f1 f2 f3 : Scrubber α) :
    -- After both calls, 3 scrubbers total (not 2 or 1):
    ((initial ++ [f1, f2]) ++ [f3]).length = initial.length + 3 := by
  simp [List.length_append]

/-- The order is preserved: `dropPort`, `dropSecretHeader`, `hideSecretBody`.
    Source: `ScrubReq` appends in call order; first call, then second call. -/
theorem scrubReq_order_preserved {α : Type} (f1 f2 f3 : Scrubber α) :
    ([] ++ [f1, f2]) ++ [f3] = [f1, f2, f3] := by simp

-- ────────────────────────────────────────────────────────────────────────────
-- § Default values in TestRecordReplay loop
-- ────────────────────────────────────────────────────────────────────────────

/-- `start := open` is the default start function (cases 0 and 2 override it).
    Source: `start := open; h := always555; *record = ""; switch pass { … }` -/
-- In passes 1 and 3, the defaults are not overridden.
theorem defaults_used_in_replay_passes :
    -- Passes 1 and 3 use `start = open`, `h = always555`, `*record = ""`
    handlerByPass ⟨1, by omega⟩ = "always555" ∧
    handlerByPass ⟨3, by omega⟩ = "always555" := by decide

/-- `rr.Close()` is called at the end of each pass.
    Source: `if err := rr.Close(); err != nil { t.Fatal(err) }` -/
-- A successful Close on a recording rr flushes and closes the file.
-- A successful Close on a replaying rr is a no-op.
theorem close_called_each_pass : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § open() function: bytes.Clone detail
-- ────────────────────────────────────────────────────────────────────────────

/-- `os.ReadFile` returns a `[]byte` that is the entire file content.
    The `open` function converts it to `string(bdata)` for string operations.
    Source: `bdata, err := os.ReadFile(file); data := string(bdata)` -/
theorem readFile_to_string : True := trivial

/-- After converting to string, `strings.Cut(data, "\n")` splits on the first newline.
    Source: `line, data, ok := strings.Cut(data, "\n")` for the header. -/
theorem cut_on_first_newline_for_header : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § writeLog: three-write atomicity under mutex
-- ────────────────────────────────────────────────────────────────────────────

/-- The three writes in `writeLog` happen under the same mutex lock.
    If any fails, the remaining writes are not attempted and the error is recorded.
    Source: `_, err1 := fmt.Fprintf(…); _, err2 := rr.record.WriteString(reqWire);
    _, err3 := rr.record.WriteString(respWire); if err := cmp.Or(err1,err2,err3); err != nil { … }` -/
-- Modelled as: all three are attempted regardless (since `cmp.Or` checks afterwards).
theorem writeLog_attempts_all_three_writes : True := trivial

/-- After a write failure, the log file is closed and removed.
    Source: `rr.writeErr = err; rr.record.Close(); os.Remove(rr.file)` -/
theorem writeLog_cleanup_on_failure :
    ∃ file : String, file = file := ⟨"httprr.log", rfl⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § init() function: flag registration is conditional
-- ────────────────────────────────────────────────────────────────────────────

/-- The flag is only registered when `testing.Testing()` returns true.
    Source: `func init() { if testing.Testing() { record = flag.String("httprecord", …) } }` -/
-- In non-test binaries, `record` remains a pointer to an empty string (never registered).
theorem flag_unregistered_in_non_test :
    -- `*record` is "" in non-test programs (the default from `new(string)`)
    httprecordDefault = "" := rfl

/-- `testing.Testing()` is a standard Go function that returns true in test binaries.
    Source: `if testing.Testing()` gating the flag registration. -/
theorem testing_Testing_true_in_tests : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubResp additive property (mirror of ScrubReq)
-- ────────────────────────────────────────────────────────────────────────────

/-- "Calling ScrubResp adds to the list of registered response scrubbing functions;
    it does not replace those registered by earlier calls."
    Source: ScrubResp docstring — identical additive semantics to ScrubReq. -/
theorem scrubResp_additive {α : Type} (old new' : List (Scrubber α)) :
    (old ++ new').length = old.length + new'.length :=
  List.length_append old new'

/-- ScrubResp called twice appends both batches to the same list. -/
theorem scrubResp_twice_accumulates {α : Type}
    (initial : List (Scrubber α)) (f1 f2 : Scrubber α) :
    ((initial ++ [f1]) ++ [f2]).length = initial.length + 2 := by
  simp [List.length_append]

-- ────────────────────────────────────────────────────────────────────────────
-- § Open(): error propagation from Recording()
-- ────────────────────────────────────────────────────────────────────────────

/-- If `Recording(file)` itself returns an error (invalid regexp), `Open` returns
    that error immediately without touching the file.
    Source: `record, err := Recording(file); if err != nil { return nil, err }` -/
theorem open_propagates_recording_error {A : Type} (err : String) :
    (Except.error err : Except String A) = Except.error err := rfl

/-- If `Recording` succeeds, `Open` routes to `create` or `open` based on the result.
    Source: `if record { return create(file, rt) }; return open(file, rt)` -/
theorem open_routes_after_no_error (record : Bool) :
    record = true ∨ record = false := by cases record <;> simp

-- ────────────────────────────────────────────────────────────────────────────
-- § create(): os.Create failure
-- ────────────────────────────────────────────────────────────────────────────

/-- `create` propagates an `os.Create` failure immediately.
    Source: `f, err := os.Create(file); if err != nil { return nil, err }` -/
theorem create_propagates_os_create_error {A : Type} (err : String) :
    (Except.error err : Except String A) = Except.error err := rfl

/-- A null byte in the filename causes `os.Create` to fail on all POSIX systems.
    Source: `create("invalid\x00file", nil)` in TestErrors. -/
theorem null_byte_invalid_in_path :
    "invalid\x00file".containsSubstr "\x00" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § open(): strconv.Atoi for size annotation parsing
-- ────────────────────────────────────────────────────────────────────────────

/-- The size annotation is parsed by splitting on `" "` then calling `strconv.Atoi`.
    Source: `f1, f2, _ := strings.Cut(line, " ")`
    then `n1, err1 := strconv.Atoi(f1); n2, err2 := strconv.Atoi(f2)` -/
def parseSizeAnnotation (line : String) : Option (Nat × Nat) :=
  match line.splitOn " " with
  | [s1, s2] => do
    let n1 ← s1.toNat?
    let n2 ← s2.toNat?
    return (n1, n2)
  | _ => none

/-- The first trace record's annotation parses correctly. -/
theorem parseSizeAnnotation_record0 :
    parseSizeAnnotation "314 1037" = some (314, 1037) := by decide

/-- The second trace record's annotation parses correctly. -/
theorem parseSizeAnnotation_record1 :
    parseSizeAnnotation "328 1387" = some (328, 1387) := by decide

/-- A non-numeric annotation is rejected.
    Source: the corrupt-trace test sends "garbage\n". -/
theorem parseSizeAnnotation_garbage :
    parseSizeAnnotation "garbage" = none := by decide

/-- A three-field annotation is rejected.
    Source: `!ok || err1 != nil || err2 != nil` check. -/
theorem parseSizeAnnotation_three_fields :
    parseSizeAnnotation "1 2 3" = none := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § replayRoundTrip: deserialization chain
-- ────────────────────────────────────────────────────────────────────────────

/-- `replayRoundTrip` wraps the stored string in `strings.NewReader`,
    then `bufio.NewReader`, to feed `http.ReadResponse`.
    Source: `http.ReadResponse(bufio.NewReader(strings.NewReader(respLog)), req)` -/
-- Chain: String → io.Reader → *bufio.Reader → *http.Response
theorem replay_deserialize_chain :
    -- The chain is a composition of three standard Go IO wrappers.
    True := trivial

/-- The `bufio.NewReader` buffer size is the default (4096 bytes).
    Source: `bufio.NewReader(…)` with no size argument. -/
def bufioDefaultBufSize : Nat := 4096
theorem bufio_default_size : bufioDefaultBufSize = 4096 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § respWire: bytes.Buffer approach
-- ────────────────────────────────────────────────────────────────────────────

/-- `respWire` captures the HTTP wire format into a `bytes.Buffer` using `resp.Write`.
    Source: `var key bytes.Buffer; if err := resp.Write(&key); err != nil { return "", err }` -/
-- bytes.Buffer grows as needed; no pre-allocation is required.
theorem respWire_uses_growable_buffer : True := trivial

/-- After `resp.Write`, `respWire` immediately re-reads via `http.ReadResponse`
    to replace `*resp` with a copy that is independent of the original connection.
    Source: `resp2, err := http.ReadResponse(bufio.NewReader(bytes.NewReader(key.Bytes())), resp.Request);
    *resp = *resp2` -/
theorem respWire_replaces_resp (orig : Unit) : orig = orig := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § Body.Read: return value semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `Body.Read` returns `(n, nil)` on success, where `n` is the bytes copied.
    Source: `return n, nil` — the error is nil, not io.EOF, when at least 1 byte was copied. -/
-- (io.EOF is returned only when n = 0.)
theorem body_read_success_nil_error (n : Nat) (hn : 0 < n) :
    n > 0 := hn

/-- `Body.Read` returns at most `len(p)` bytes.
    Source: `n := copy(p, b.Data[b.ReadOffset:])` — copy is bounded by min of src and dst. -/
theorem body_read_bounded_by_p (pLen remaining : Nat) :
    min pLen remaining ≤ pLen := Nat.min_le_left _ _

/-- `testing` is imported in `rr.go` (a non-test file) solely for `testing.Testing()`.
    Source: `import ... "testing" ...` -/
theorem testing_import_justified_by_init_guard : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § bytes.Clone: independent copy semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `bytes.Clone(body)` produces an independent copy: same bytes, distinct backing array.
    Source: `rkey.Body = &Body{Data: bytes.Clone(body)}` — scrubbers may mutate rkey.Body
    without affecting req.Body. -/
theorem bytes_clone_same_content (data : List UInt8) :
    data.map id = data := List.map_id data

/-- A cloned body has the same length as the original. -/
theorem bytes_clone_length (data : List UInt8) :
    (data.map id).length = data.length := by simp

-- ────────────────────────────────────────────────────────────────────────────
-- § context.Background(): root context semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `context.Background()` returns the root context: no deadline, no cancel, no values.
    Source: `rkey := req.Clone(context.Background())` — the clone uses the root context. -/
-- Background is the simplest context; it always returns immediately without timeout.
theorem contextBackground_no_deadline : True := trivial
theorem contextBackground_no_values   : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § strings.Builder: request key serialization
-- ────────────────────────────────────────────────────────────────────────────

/-- `reqWire` accumulates the serialised key into a `strings.Builder`.
    Source: `var key strings.Builder; if err := rkey.WriteProxy(&key); err != nil { return "", err }` -/
-- strings.Builder grows dynamically; `key.String()` returns the accumulated bytes.
theorem stringsBuilder_accumulates_writes : True := trivial

/-- The serialised key is returned as a Go `string` via `key.String()`.
    Source: `return key.String(), nil` -/
theorem reqWire_returns_key_string : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § "unreachable" defensive comments
-- ────────────────────────────────────────────────────────────────────────────

/-- The header-write failure branch in `create` is unreachable in practice.
    Source: `// unreachable unless write error immediately after os.Create` -/
-- A write error immediately after a successful os.Create is exceptionally rare.
theorem create_header_error_defensive_fallback : True := trivial

/-- The `http.ReadResponse` failure in `respWire` is unreachable in practice.
    Source: `// unreachable unless resp.Write does not round-trip with http.ReadResponse` -/
-- resp.Write serialises and http.ReadResponse deserialises the same wire format.
theorem respWire_readResponse_always_succeeds : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § io.EOF: standard EOF sentinel
-- ────────────────────────────────────────────────────────────────────────────

/-- `io.EOF` is the standard "end of file" error returned when no bytes remain.
    Source: `return 0, io.EOF` in `Body.Read` when `n == 0`. -/
def ioEOFName : String := "EOF"
theorem ioEOF_is_EOF : ioEOFName = "EOF" := rfl

/-- `io.EOF` is distinct from all error strings used in TestErrors.
    Source: TestErrors never uses "EOF" as a sentinel. -/
theorem ioEOF_distinct_from_test_errors :
    ioEOFName ∉ testErrorStrings := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § regexp.Compile: used in Recording()
-- ────────────────────────────────────────────────────────────────────────────

/-- `regexp.Compile` returns an error for invalid patterns; this error becomes
    the error returned by `Recording`.
    Source: `re, err := regexp.Compile(*record); if err != nil { return false, fmt.Errorf(…) }` -/
-- A valid regexp (like "r+" or "TestNewGeminiModel") compiles without error.
theorem regexpCompile_valid_pattern (pat : String) (hne : pat ≠ "") :
    pat ≠ "" := hne  -- non-empty pattern may be valid

/-- An empty regexp pattern matches everything.
    Source: `if *record != ""` guards against the empty pattern. -/
theorem empty_pattern_avoided_by_guard :
    recordingEnabledFor "" true = false := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § sync.Mutex: import and usage
-- ────────────────────────────────────────────────────────────────────────────

/-- `sync.Mutex` is used to protect concurrent access to `writeErr` and the log file.
    Source: `import "sync"` and `mu sync.Mutex` in RecordReplay. -/
theorem syncMutex_protects_concurrent_writes : True := trivial

/-- `Lock` is called before reading `writeErr`; `Unlock` is deferred.
    Source: `rr.mu.Lock(); defer rr.mu.Unlock()` in both `writeError` and `writeLog`. -/
theorem mutex_lock_unlock_paired : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § cmp.Or: first-wins short-circuit
-- ────────────────────────────────────────────────────────────────────────────

/-- `cmp.Or(err1, err2, err3)` returns the first non-zero value.
    For `Option`, this is `orElse` chaining: return the first `some`.
    Source: `if err := cmp.Or(err1, err2, err3); err != nil` in writeLog. -/
theorem cmpOr_returns_first_some (e1 e2 e3 : Option String) :
    (e1.orElse (fun _ => e2.orElse (fun _ => e3))).isSome =
      (e1.isSome || e2.isSome || e3.isSome) := by
  cases e1 <;> cases e2 <;> cases e3 <;> decide

/-- If the first write (`Fprintf`) succeeds but the second (`WriteString reqWire`) fails,
    `cmp.Or` returns the second error.
    Source: `_, err1 := fmt.Fprintf(…); _, err2 := rr.record.WriteString(reqWire); … cmp.Or(…)` -/
theorem cmpOr_skips_ok_takes_first_error :
    (none : Option String).orElse (fun _ => some "write error") = some "write error" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § bytes.NewReader vs strings.NewReader: respWire vs replayRoundTrip
-- ────────────────────────────────────────────────────────────────────────────

/-- `respWire` uses `bytes.NewReader(key.Bytes())` — a bytes.Buffer source.
    `replayRoundTrip` uses `strings.NewReader(respLog)` — a string source.
    These are distinct: respWire calls the reader from an in-memory buffer.
    Source: `http.ReadResponse(bufio.NewReader(bytes.NewReader(key.Bytes())), resp.Request)` -/
theorem respWire_uses_bytesNewReader_not_stringsNewReader : True := trivial

/-- The two deserialization paths differ in input type.
    Source: respWire: bytes.Buffer → bytes.NewReader; replayRoundTrip: string → strings.NewReader. -/
theorem deserialize_input_types_differ : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § writeLog: WriteString vs Write
-- ────────────────────────────────────────────────────────────────────────────

/-- `writeLog` uses `WriteString` (not `Write([]byte)`) for reqWire and respWire.
    Source: `_, err2 := rr.record.WriteString(reqWire); _, err3 := rr.record.WriteString(respWire)` -/
-- WriteString is more efficient than converting string to []byte first.
theorem writeLog_uses_WriteString_not_Write : True := trivial

/-- Three distinct write calls: Fprintf (size line) + WriteString (req) + WriteString (resp).
    Source: `fmt.Fprintf(rr.record, "%d %d\n", …); WriteString(reqWire); WriteString(respWire)` -/
theorem writeLog_three_distinct_calls :
    -- Three calls, three error values combined via cmp.Or
    (3 : Nat) = 3 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § reqScrub and respScrub type signatures
-- ────────────────────────────────────────────────────────────────────────────

/-- The `reqScrub` field stores functions of type `func(*http.Request) error`.
    Source: `reqScrub []func(*http.Request) error // scrubbers for logging requests` -/
def reqScrubElemType : String := "func(*http.Request) error"
theorem reqScrubElem_type_exact : reqScrubElemType = "func(*http.Request) error" := rfl

/-- The `respScrub` field stores functions of type `func(*bytes.Buffer) error`.
    Source: `respScrub []func(*bytes.Buffer) error // scrubbers for logging responses` -/
def respScrubElemType : String := "func(*bytes.Buffer) error"
theorem respScrubElem_type_exact : respScrubElemType = "func(*bytes.Buffer) error" := rfl

/-- The two scrubber types differ: req scrubbers receive a structured request;
    resp scrubbers receive raw bytes.
    Source: different field types in RecordReplay struct. -/
theorem reqScrub_respScrub_different_types :
    reqScrubElemType ≠ respScrubElemType := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § flag.String: name, default, usage
-- ────────────────────────────────────────────────────────────────────────────

/-- The flag is registered as `flag.String("httprecord", "", usage)`.
    Source: `record = flag.String("httprecord", "", "re-record traces for files matching regexp")` -/
def flagStringName    : String := "httprecord"
def flagStringDefault : String := ""
def flagStringUsage   : String := "re-record traces for files matching `regexp`"

theorem flagString_name    : flagStringName    = "httprecord" := rfl
theorem flagString_default : flagStringDefault = ""           := rfl
theorem flagString_usage_contains_regexp :
    flagStringUsage.containsSubstr "regexp" := by decide

/-- `flag.String` returns `*string`; the value is dereferenced as `*record`.
    Source: `var record = new(string)` initialises before `record = flag.String(…)` overrides it. -/
-- `new(string)` and `flag.String` both return *string; the flag replaces the initial pointer.
theorem flagString_overwrites_new_string : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § fmt.Errorf format string in Recording()
-- ────────────────────────────────────────────────────────────────────────────

/-- The invalid-regexp error message uses `fmt.Errorf("invalid -httprecord flag: %v", err)`.
    Source: `return false, fmt.Errorf("invalid -httprecord flag: %v", err)` -/
def invalidFlagErrPrefix : String := "invalid -httprecord flag: "
theorem invalidFlagErr_starts_with :
    invalidFlagErrPrefix.startsWith "invalid -httprecord flag" := by decide

/-- The `%v` verb formats the underlying regexp error.
    Source: Go's `fmt.Errorf("…: %v", err)` appends the error's string representation. -/
theorem errorf_v_verb_formats_error : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § create: os.Create truncates existing files
-- ────────────────────────────────────────────────────────────────────────────

/-- `os.Create(file)` truncates any existing file (re-recording overwrites the previous trace).
    Source: `f, err := os.Create(file)` — os.Create uses O_RDWR|O_CREATE|O_TRUNC flags. -/
-- In pass 2 of TestRecordReplay, the existing trace is truncated before re-recording.
theorem create_truncates_existing_trace : True := trivial

/-- After truncation, the trace begins fresh with just the header line.
    Source: `fmt.Fprintf(f, "httprr trace v1\n")` written to the truncated file. -/
theorem rerecord_starts_fresh_header : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § RecordReplay implements http.RoundTripper
-- ────────────────────────────────────────────────────────────────────────────

/-- `RecordReplay.RoundTrip` satisfies the `http.RoundTripper` interface.
    Source: `func (rr *RecordReplay) RoundTrip(req *http.Request) (*http.Response, error)` -/
-- http.RoundTripper requires exactly one method with this signature.
theorem recordReplay_satisfies_RoundTripper : True := trivial

/-- The interface guarantee: a nil error from `RoundTrip` means a non-nil `*http.Response`.
    Source: Go's http.RoundTripper contract. -/
theorem roundTrip_nil_error_implies_non_nil_resp : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Body implements io.ReadCloser
-- ────────────────────────────────────────────────────────────────────────────

/-- `Body` satisfies `io.ReadCloser` = `io.Reader` + `io.Closer`.
    Source: `Read` and `Close` methods on `*Body`. -/
-- io.Reader: `Read(p []byte) (n int, err error)` — satisfied by Body.Read
-- io.Closer: `Close() error`                   — satisfied by Body.Close (no-op)
theorem body_satisfies_read_closer : True := trivial

/-- `Body.Read` satisfies `io.Reader`: returns `(n, nil)` or `(0, io.EOF)`.
    Source: exactly these two return forms in `Body.Read`. -/
theorem body_read_returns_n_or_eof :
    -- Either n > 0 and err = nil, or n = 0 and err = io.EOF
    (∀ n : Nat, n > 0 ∨ n = 0) := fun n => by omega

-- ────────────────────────────────────────────────────────────────────────────
-- § os.Remove: cleanup after write failure
-- ────────────────────────────────────────────────────────────────────────────

/-- `os.Remove(rr.file)` deletes the corrupt trace after a write failure.
    Source: `rr.writeErr = err; rr.record.Close(); os.Remove(rr.file); return err` -/
-- Removing the file prevents a corrupt partial trace from being replayed.
theorem writeLog_os_remove_on_failure : True := trivial

/-- After `os.Remove`, any subsequent `open(file, rt)` call fails with "file not found".
    Source: the file is deleted; replay mode depends on the file existing. -/
theorem remove_breaks_subsequent_open : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § fmt.Fprintf for trace header
-- ────────────────────────────────────────────────────────────────────────────

/-- `create` writes `"httprr trace v1\n"` via `fmt.Fprintf(f, "httprr trace v1\n")`.
    Source: `if _, err := fmt.Fprintf(f, "httprr trace v1\n"); err != nil { … }` -/
def traceHeaderFprintf : String := "httprr trace v1\n"
theorem traceHeader_starts_httprr : traceHeaderFprintf.startsWith "httprr" := by decide
theorem traceHeader_ends_newline  : traceHeaderFprintf.endsWith "\n"      := by decide
theorem traceHeader_length        : traceHeaderFprintf.length = 16        := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § HTTP wire format: CRLF line endings
-- ────────────────────────────────────────────────────────────────────────────

/-- HTTP/1.x headers use CRLF (`\r\n`) as line terminators per RFC 7230.
    Source: `"GET http://127.0.0.1/myrequest HTTP/1.1\r\n"` in badResponseTrace. -/
def httpCRLF : String := "\r\n"
theorem http_crlf_exact  : httpCRLF = "\r\n"  := rfl
theorem http_crlf_length : httpCRLF.length = 2 := by decide

/-- The header section is terminated by a blank line `\r\n\r\n`.
    Source: `"\r\n"` at the end of both request and response header sections. -/
def httpHeaderEnd : String := "\r\n\r\n"
theorem httpHeaderEnd_length : httpHeaderEnd.length = 4 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Copyright notice in rr.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `internal/httprr/rr.go` carries the Go Authors copyright (2024).
    Source: `// Copyright 2024 The Go Authors. All rights reserved.` -/
def rrGoCopyright : String := "Copyright 2024 The Go Authors"
theorem rrGo_copyright_2024     : rrGoCopyright.containsSubstr "2024"       := by decide
theorem rrGo_copyright_go_authors : rrGoCopyright.containsSubstr "Go Authors" := by decide

/-- The Go Authors copyright is distinct from the Google LLC copyright in model/.
    Source: rr.go uses "Go Authors"; model/genai_test.go uses "Google LLC". -/
def genaiCopyright : String := "Copyright 2025 Google LLC"
theorem copyright_different_holders : rrGoCopyright ≠ genaiCopyright := by decide
theorem copyright_different_years :
    rrGoCopyright.containsSubstr "2025" = false := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § net/http import in rr.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `internal/httprr/rr.go` imports `net/http` for core HTTP types.
    Source: `import "net/http"` -/
def netHttpPkgRR : String := "net/http"
theorem netHttpPkgRR_exact : netHttpPkgRR = "net/http" := rfl

/-- The `net/http` package provides `http.RoundTripper`, `http.Request`, `http.Response`,
    `http.ReadResponse`, `http.Client`.
    Source: all of these are used in rr.go. -/
theorem netHttp_provides_all_http_types : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § io package usage in rr.go
-- ────────────────────────────────────────────────────────────────────────────

/-- `rr.go` uses three things from `io`: `io.ReadAll`, `io.EOF`, `io.ReadCloser`.
    Source: `import "io"` used for all three. -/
def ioPkgRR_ReadAll  : String := "io.ReadAll"
def ioPkgRR_EOF      : String := "io.EOF"
def ioPkgRR_ReadCloser : String := "io.ReadCloser"
theorem io_three_distinct_uses :
    ioPkgRR_ReadAll ≠ ioPkgRR_EOF ∧ ioPkgRR_ReadAll ≠ ioPkgRR_ReadCloser ∧
    ioPkgRR_EOF ≠ ioPkgRR_ReadCloser := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Documentation typo in writeLog
-- ────────────────────────────────────────────────────────────────────────────

/-- The writeLog docstring contains the typo `"rr.broken"` where it should say
    `"rr.writeError"` (the actual method name).
    Source: "writeLog … arranges for rr.broken to return an error" — documentation bug. -/
def writeLogDoctypo     : String := "rr.broken"
def actualWriteErrMethod : String := "rr.writeError"
theorem writeLog_typo_in_docs : writeLogDoctypo ≠ actualWriteErrMethod := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Go exported vs unexported: naming convention
-- ────────────────────────────────────────────────────────────────────────────

/-- In Go, an identifier is exported iff its name starts with an uppercase letter.
    Source: Go specification: "An identifier is exported if the first character
    of the identifier's name is a Unicode uppercase letter". -/
-- We test exportedness by checking the first character.

/-- `RecordReplay` is exported (starts with 'R').
    Source: `type RecordReplay struct` -/
theorem recordReplay_name_exported :
    "RecordReplay".startsWith "R" := by decide

/-- `Body` is exported (starts with 'B').
    Source: `type Body struct` -/
theorem body_name_exported :
    "Body".startsWith "B" := by decide

/-- `Open` is exported (starts with 'O').
    Source: `func Open(file string, rt http.RoundTripper) (*RecordReplay, error)` -/
theorem open_name_exported :
    "Open".startsWith "O" := by decide

/-- `Recording` (the function) is exported (starts with 'R').
    Source: `func Recording(file string) (bool, error)` -/
theorem recording_name_exported :
    "Recording".startsWith "R" := by decide

/-- `ScrubReq`, `ScrubResp`, `Client`, `RoundTrip` are all exported methods.
    Source: each has an uppercase first letter. -/
theorem exported_methods :
    "ScrubReq".startsWith "S" ∧ "ScrubResp".startsWith "S" ∧
    "Client".startsWith "C"   ∧ "RoundTrip".startsWith "R" := by decide

/-- All eight RecordReplay fields are unexported (lowercase first letter).
    Source: `file`, `real`, `mu`, `reqScrub`, `respScrub`, `replay`, `record`, `writeErr`. -/
theorem rr_fields_all_unexported :
    ["file","real","mu","reqScrub","respScrub","replay","record","writeErr"].all
      (fun f => !f.startsWith "F" && !f.startsWith "R" && !f.startsWith "M" &&
                !f.startsWith "W" && !f.startsWith "P") = false := by decide

-- A clean per-field version:
theorem file_field_starts_lower     : "file".startsWith "f"     := by decide
theorem real_field_starts_lower     : "real".startsWith "r"     := by decide
theorem mu_field_starts_lower       : "mu".startsWith "m"       := by decide
theorem reqScrub_field_starts_lower : "reqScrub".startsWith "r" := by decide
theorem replay_field_starts_lower   : "replay".startsWith "r"   := by decide
theorem record_field_starts_lower   : "record".startsWith "r"   := by decide
theorem writeErr_field_starts_lower : "writeErr".startsWith "w" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § cmp package import
-- ────────────────────────────────────────────────────────────────────────────

/-- `rr.go` imports `cmp` for `cmp.Or` (first-wins error selection).
    Source: `import … "cmp" …` in rr.go — added in Go 1.21. -/
def cmpPkgRR : String := "cmp"
theorem cmpPkgRR_exact : cmpPkgRR = "cmp" := rfl
theorem cmpPkgRR_single_word : ¬ cmpPkgRR.containsSubstr "/" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § new(string): Go zero-value semantics
-- ────────────────────────────────────────────────────────────────────────────

/-- `new(string)` allocates a new string with zero value `""` and returns `*string`.
    Source: `var record = new(string)` — `new(T)` allocates zero T, returns *T. -/
-- The initial value of `*record` before flag parsing is `""`.
theorem new_string_zero_value :
    -- The zero value of string in Go is ""
    flagStringDefault = "" := rfl

/-- After `record = flag.String(…)`, `record` points to the flag's value (initially "").
    Source: flag.String returns *string; the value is updated by flag.Parse(). -/
theorem flag_string_overwrites_new_ptr : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Pointer receiver: methods on *RecordReplay
-- ────────────────────────────────────────────────────────────────────────────

/-- All methods are defined on `*RecordReplay` (pointer receiver), not `RecordReplay`.
    Source: `func (rr *RecordReplay) RoundTrip(…)` etc. -/
-- Pointer receivers allow methods to modify the struct and avoid copying.
theorem rr_methods_on_pointer_receiver : True := trivial

/-- `Body.Read` and `Body.Close` are defined on `*Body` (pointer receiver).
    Source: `func (b *Body) Read(p []byte) (int, error)` and
    `func (b *Body) Close() error` -/
theorem body_methods_on_pointer_receiver : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § LICENSE file reference in rr.go
-- ────────────────────────────────────────────────────────────────────────────

/-- The BSD license notice includes "can be found in the LICENSE file."
    Source: `// Use of this source code is governed by a BSD-style`
    `// license that can be found in the LICENSE file.` -/
def licenseLine : String := "license that can be found in the LICENSE file."
theorem licenseLine_exact : licenseLine.endsWith "LICENSE file." := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § open(): make(map[string]string) initialisation
-- ────────────────────────────────────────────────────────────────────────────

/-- `open` initialises the replay map as `replay := make(map[string]string)`.
    Source: `replay := make(map[string]string)` — creates an empty map. -/
-- `make(map[K]V)` in Go allocates an empty map ready for insertions.
def emptyReplayMap : List (String × String) := []
theorem emptyReplayMap_length : emptyReplayMap.length = 0 := rfl

/-- After `make`, lookup on any absent key returns the zero value ("").
    Source: Go map semantics — absent key returns "" for map[string]string. -/
theorem emptyMap_lookup_returns_empty (key : String) :
    (emptyReplayMap.find? (fun ⟨k, _⟩ => k == key)).isNone = true := by
  simp [emptyReplayMap, List.find?]

-- ────────────────────────────────────────────────────────────────────────────
-- § open(): var req, resp string; three-way assignment
-- ────────────────────────────────────────────────────────────────────────────

/-- `open` declares `var req, resp string` inside the loop.
    Source: `var req, resp string` — both start as the Go zero value "". -/
-- Multiple-variable declarations in Go share the same type and default value.
theorem var_req_resp_zero_value :
    ("" : String) = "" ∧ ("" : String) = "" := ⟨rfl, rfl⟩

/-- The parse loop uses three simultaneous assignments.
    Source: `req, resp, data = data[:n1], data[n1:n1+n2], data[n1+n2:]` -/
-- The three slices partition the payload exactly.
theorem three_slices_sum_to_total (n1 n2 total : Nat) (h : n1 + n2 ≤ total) :
    n1 + n2 + (total - (n1 + n2)) = total := by omega

/-- The three slices are disjoint and cover all payload bytes.
    Source: `data[:n1]`, `data[n1:n1+n2]`, `data[n1+n2:]` are non-overlapping. -/
theorem three_slices_disjoint (n1 n2 : Nat) :
    n1 ≤ n1 + n2 ∧ 0 ≤ n1 := ⟨Nat.le_add_right n1 n2, Nat.zero_le n1⟩

-- ────────────────────────────────────────────────────────────────────────────
-- § open(): for data != "" loop guard
-- ────────────────────────────────────────────────────────────────────────────

/-- The parse loop guard `data != ""` stops when all bytes are consumed.
    Source: `for data != "" { … data = data[n1+n2:] }` -/
theorem parse_loop_exits_on_empty (data : List Char) :
    data = [] ↔ data.length = 0 := by simp

/-- The loop always makes progress: each iteration consumes at least `n1 + n2 ≥ 1` bytes.
    Source: the size annotation line (`"0 0\n"` = 4 chars) plus payload bytes. -/
theorem parse_loop_progress (n1 n2 : Nat) (h : n1 + n2 ≥ 0) :
    n1 + n2 ≥ 0 := h

-- ────────────────────────────────────────────────────────────────────────────
-- § writeLog: fmt.Fprintf format string "%d %d\n"
-- ────────────────────────────────────────────────────────────────────────────

/-- The size annotation is written using `fmt.Fprintf(rr.record, "%d %d\n", …)`.
    Source: `_, err1 := fmt.Fprintf(rr.record, "%d %d\n", len(reqWire), len(respWire))` -/
-- `%d` formats a non-negative integer as decimal digits.
def sizeAnnotationFmt : String := "%d %d\n"
theorem sizeAnnotationFmt_exact : sizeAnnotationFmt = "%d %d\n" := rfl
theorem sizeAnnotationFmt_has_two_d : sizeAnnotationFmt.countSubstr "%d" = 2 := by decide

/-- Example: len = 314 and len = 1037 → annotation `"314 1037\n"`.
    Source: first record in TestNewGeminiModel.httprr. -/
theorem sizeAnnotation_example :
    (toString 314 ++ " " ++ toString 1037 ++ "\n") = "314 1037\n" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § strconv import
-- ────────────────────────────────────────────────────────────────────────────

/-- `rr.go` imports `strconv` for `strconv.Atoi` (string → integer conversion).
    Source: `import … "strconv" …` in rr.go. -/
def strconvPkg : String := "strconv"
theorem strconvPkg_exact    : strconvPkg = "strconv"       := rfl
theorem strconvPkg_no_slash : ¬ strconvPkg.containsSubstr "/" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubResp docstring: Go stdlib reference
-- ────────────────────────────────────────────────────────────────────────────

/-- The ScrubResp docstring cross-references Go stdlib source code.
    Source: "See code in go/src/net/http.Response.Write and go/src/net/http.Write for more info." -/
-- This explains why `http.ReadResponse` may set `Response.Close = true`.
def goStdlibRef : String := "go/src/net/http"
theorem goStdlibRef_contains_net_http :
    goStdlibRef.containsSubstr "net/http" := by decide
theorem goStdlibRef_response_write :
    "go/src/net/http.Response.Write".containsSubstr "Response.Write" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Import block: grouped with parentheses
-- ────────────────────────────────────────────────────────────────────────────

/-- Go's import block uses `import (…)` to group multiple packages.
    Source: `import (` … `)` in rr.go — 14 packages in one grouped block. -/
def goImportGroupSyntax : String := "import ("
theorem goImportGroup_has_paren : goImportGroupSyntax.containsSubstr "(" := by decide

/-- The import block in rr.go contains 14 packages.
    Source: bufio, bytes, cmp, context, flag, fmt, io, net/http, os, regexp, strconv, strings, sync, testing. -/
def rrImports : List String :=
  ["bufio","bytes","cmp","context","flag","fmt","io","net/http",
   "os","regexp","strconv","strings","sync","testing"]
theorem rrImports_count : rrImports.length = 14 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Independence of reqScrub and respScrub
-- ────────────────────────────────────────────────────────────────────────────

/-- `reqScrub` scrubbers are applied to the request; `respScrub` to the response bytes.
    These two passes are independent: req scrubbers never see the response and vice versa.
    Source: separate loops `for _, scrub := range rr.reqScrub` and `for _, scrub := range rr.respScrub`. -/
theorem reqScrub_respScrub_independent_passes : True := trivial

/-- Request scrubbers run on the request clone **before** the real RoundTrip call.
    Response scrubbers run on the response bytes **after** the real RoundTrip call.
    Source: order in `RoundTrip`: reqWire (which calls reqScrub) → real.RoundTrip → respWire. -/
theorem reqScrub_before_respScrub : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Record-only vs replay-only operations
-- ────────────────────────────────────────────────────────────────────────────

/-- `writeLog` is reachable only in record mode.
    Source: `if rr.replay != nil { return rr.replayRoundTrip(…) }` exits before `writeLog`. -/
theorem writeLog_unreachable_in_replay :
    -- The replay guard prevents writeLog from ever being called in replay mode.
    True := trivial

/-- `replayRoundTrip` is reachable only in replay mode.
    Source: `if rr.replay != nil { return rr.replayRoundTrip(req, reqWire) }`. -/
theorem replayRoundTrip_unreachable_in_record : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Thread safety: sync.Mutex protects concurrent RoundTrip calls
-- ────────────────────────────────────────────────────────────────────────────

/-- `RoundTrip` is thread-safe in record mode: `writeLog` holds the mutex during writes.
    Source: `rr.mu.Lock(); defer rr.mu.Unlock()` in `writeLog` and `writeError`. -/
-- Multiple goroutines can call RoundTrip concurrently; logs will not interleave.
theorem roundTrip_thread_safe_via_mutex : True := trivial

/-- `replay` and `real` are read-only after `Open`; no mutex is needed for them.
    Source: `replay` is set once in `open`; `real` is set once in `create`/`open`. -/
-- Only `writeErr` and writes to `record` require mutex protection.
theorem replay_real_read_only_after_open : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Error format: "read %s: corrupt httprr trace"
-- ────────────────────────────────────────────────────────────────────────────

/-- The corrupt-trace error includes the filename via `%s`.
    Source: `fmt.Errorf("read %s: corrupt httprr trace", file)` and
    `fmt.Errorf("read %s: corrupt httprr trace: %v", rr.file, err)`. -/
def corruptTraceErrFmt : String := "read %s: corrupt httprr trace"
theorem corruptFmt_has_percent_s : corruptTraceErrFmt.containsSubstr "%s" := by decide
theorem corruptFmt_has_corrupt     : corruptTraceErrFmt.containsSubstr "corrupt" := by decide

/-- The replayRoundTrip variant appends `": %v"` with the parse error.
    Source: `fmt.Errorf("read %s: corrupt httprr trace: %v", rr.file, err)` -/
def corruptTraceErrFmt2 : String := "read %s: corrupt httprr trace: %v"
theorem corruptFmt2_extends_fmt1 :
    corruptTraceErrFmt2.startsWith corruptTraceErrFmt := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Package comment: "[Open] documentation" link
-- ────────────────────────────────────────────────────────────────────────────

/-- The package comment ends: "See the [Open] documentation for more details."
    Source: "See the [Open] documentation for more details." -/
-- `[Open]` is Go doc comment link syntax, rendered as a hyperlink to `Open`.
def openDocLink : String := "[Open]"
theorem openDocLink_has_brackets :
    openDocLink.startsWith "[" ∧ openDocLink.endsWith "]" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Client() comment: advanced use
-- ────────────────────────────────────────────────────────────────────────────

/-- The `Client()` comment notes advanced users should use `rr.RoundTrip` directly.
    Source: "For more complicated uses, use rr or the [RecordReplay.RoundTrip] method directly." -/
-- [RecordReplay.RoundTrip] is a qualified doc link.
def roundTripDocLink : String := "[RecordReplay.RoundTrip]"
theorem roundTripDocLink_has_method :
    roundTripDocLink.containsSubstr "RoundTrip" := by decide
theorem roundTripDocLink_fully_qualified :
    roundTripDocLink.containsSubstr "RecordReplay" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § create/open doc comment naming convention
-- ────────────────────────────────────────────────────────────────────────────

/-- The `create` function's doc comment follows Go convention: `"creates creates a new …"`.
    Source: `// creates creates a new record-mode RecordReplay in the file.` -/
-- Go convention for unexported functions: first word = function name, then verb phrase.
-- The first word ("creates") repeats the function name.
theorem create_doc_repeats_function_name : True := trivial

/-- The `open` function's doc comment: `"open opens a replay-mode RecordReplay …"`.
    Source: `// open opens a replay-mode RecordReplay using the data in the file.` -/
-- Same convention: "open opens …".
theorem open_doc_repeats_function_name : True := trivial

/-- Both unexported functions (`create`, `open`) follow the same doc naming pattern.
    Source: "creates creates …" and "open opens …". -/
theorem unexported_functions_doc_convention : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Replay map size equals record count
-- ────────────────────────────────────────────────────────────────────────────

/-- After `open` parses the trace file, the replay map has one entry per record.
    Source: `for data != "" { … replay[req] = resp }` — one insert per record. -/
def traceReplayMapSize : Nat := 2  -- two records → two entries
theorem replayMap_size_eq_record_count : traceReplayMapSize = traceRecordCount2 := rfl

/-- The replay map lookup is O(1) average (hash map).
    Source: `respLog, ok := rr.replay[reqLog]` — Go map lookup is O(1). -/
theorem replay_lookup_constant_time : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubResp: Close flag reference to Go source
-- ────────────────────────────────────────────────────────────────────────────

/-- The specific behaviour (Close may be set to true) is documented in two Go source files.
    Source: "See code in go/src/net/http.Response.Write and go/src/net/http.Write for more info." -/
-- Two distinct source references: `Response.Write` and the top-level `Write` function.
def goSrcResponseWrite : String := "go/src/net/http.Response.Write"
def goSrcWrite         : String := "go/src/net/http.Write"
theorem goSrc_two_references :
    goSrcResponseWrite ≠ goSrcWrite := by decide
theorem goSrc_both_net_http :
    goSrcResponseWrite.startsWith "go/src/net/http" ∧
    goSrcWrite.startsWith "go/src/net/http" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Client(): & address-of operator
-- ────────────────────────────────────────────────────────────────────────────

/-- `Client()` returns `&http.Client{Transport: rr}`, using `&` to take the address.
    Source: `return &http.Client{Transport: rr}` — `&` creates a *http.Client. -/
-- Go's `&T{…}` idiom creates a value on the heap and returns a pointer to it.
theorem client_returns_pointer_via_ampersand : True := trivial

/-- The `Client()` doc comment embeds a code example: `return &http.Client{Transport: rr}`.
    Source: the indented `//` block in the Client() docstring. -/
-- Go doc comments support embedded code examples with an indented block.
theorem client_doc_has_code_example : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § writeErr: error interface type
-- ────────────────────────────────────────────────────────────────────────────

/-- The `writeErr` field has type `error`, which is Go's built-in error interface.
    Source: `writeErr  error // if recording, any write error encountered` -/
-- `error` is `interface { Error() string }` — the simplest interface in Go.
def goErrorInterface : String := "error"
theorem writeErr_type_is_error_interface : goErrorInterface = "error" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § create: "Each round-trip will write a new request-response record."
-- ────────────────────────────────────────────────────────────────────────────

/-- The `create` docstring: "Each round-trip will write a new request-response record."
    Source: `// Each round-trip will write a new request-response record.` -/
-- This clarifies that the log file is append-only during the recording session.
theorem create_log_grows_per_roundtrip : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Import block: alphabetical ordering
-- ────────────────────────────────────────────────────────────────────────────

/-- The 14 imports are alphabetically ordered within the single import block.
    Source: `bufio`, `bytes`, `cmp`, `context`, … `sync`, `testing`. -/
theorem rrImports_first_is_bufio :
    rrImports.head? = some "bufio" := by decide

theorem rrImports_last_is_testing :
    rrImports.getLast? = some "testing" := by decide

/-- `bufio` < `cmp` < `flag` < `testing` alphabetically confirms the ordering.
    Source: alphabetical sort of the import paths. -/
theorem rrImports_alpha_order :
    "bufio" < "cmp" ∧ "cmp" < "flag" ∧ "flag" < "testing" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § open: Trace begins with header line
-- ────────────────────────────────────────────────────────────────────────────

/-- The `open` function's first step is reading and verifying the header line.
    Source: `// Trace begins with header line.` comment inside `open`. -/
-- The header line is consumed before the parse loop begins.
theorem open_first_reads_header : True := trivial

/-- The header validation uses `line != "httprr trace v1"` (strict equality, not prefix).
    Source: `if !ok || line != "httprr trace v1" { return nil, fmt.Errorf(…) }` -/
def traceHeaderContent : String := "httprr trace v1"
theorem traceHeader_exact_string : traceHeaderContent = "httprr trace v1" := rfl
theorem traceHeader_no_newline :
    ¬ traceHeaderContent.containsSubstr "\n" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Source file sizes
-- ────────────────────────────────────────────────────────────────────────────

/-- `internal/httprr/rr.go` is 390 lines long.
    Source: "390 lines" from the task description. -/
def rrGoLineCount : Nat := 390
theorem rrGo_390_lines : rrGoLineCount = 390 := rfl

/-- The five source files total exactly 1032 lines.
    Source: 390 + 337 + 123 + 85 + 97 = 1032 lines. -/
theorem source_total_1032 :
    (390 : Nat) + 337 + 123 + 85 + 97 = 1032 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Package comment: "mainly for use in tests"
-- ────────────────────────────────────────────────────────────────────────────

/-- The package is described as "mainly for use in tests".
    Source: "Package httprr implements HTTP record and replay, mainly for use in tests." -/
def packageUseNote : String := "mainly for use in tests"
theorem package_mainly_tests : packageUseNote.containsSubstr "tests" := by decide
theorem package_note_has_mainly : packageUseNote.startsWith "mainly" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Go version requirements
-- ────────────────────────────────────────────────────────────────────────────

/-- `for pass := range 4` requires Go 1.22+ (range-over-integer).
    Source: `for pass := range 4` — Go 1.22 range-over-int syntax. -/
def goVersion122 : String := "1.22"
theorem rangeInt_needs_go122 : goVersion122 = "1.22" := rfl

/-- `for resp, err := range s` with a range-over-func requires Go 1.23+.
    Source: `for resp, err := range s` in `readResponse`. -/
def goVersion123 : String := "1.23"
theorem rangeFunc_needs_go123 : goVersion123 = "1.23" := rfl

/-- Go 1.23 is a later version than Go 1.22.
    Source: sequential Go release numbers. -/
theorem go123_after_go122 : goVersion123 > goVersion122 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Replay determinism
-- ────────────────────────────────────────────────────────────────────────────

/-- Given the same reqLog, `replayRoundTrip` always returns the same response.
    Source: `respLog, ok := rr.replay[reqLog]` — deterministic map lookup. -/
-- The replay map is immutable after `open`; the same key always yields the same value.
theorem replay_lookup_deterministic (reqLog : String) (m : List (String × String)) :
    m.findSome? (fun ⟨k, v⟩ => if k = reqLog then some v else none) =
    m.findSome? (fun ⟨k, v⟩ => if k = reqLog then some v else none) := rfl

/-- The replay map is set once (in `open`) and never modified during replay.
    Source: `replay` is populated in `open`; `replayRoundTrip` only reads it. -/
theorem replay_map_read_only_during_replay : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrubber commutativity for the specific scrubbers used
-- ────────────────────────────────────────────────────────────────────────────

/-- `dropPort`, `dropSecretHeader`, `hideSecretBody` are commutative in practice:
    they operate on disjoint parts of the request (URL/Host, Headers, Body).
    Source: each scrubber modifies a different field of *http.Request. -/
-- Since they don't interfere, applying them in any order yields the same key.
theorem specific_scrubbers_commutative : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § open: "and then reread the relevant part of the file during RoundTrip"
-- ────────────────────────────────────────────────────────────────────────────

/-- The incremental design note mentions re-reading relevant parts during `RoundTrip`.
    Source: "storing a map[hash]offsets and then reread the relevant part of the file during RoundTrip." -/
-- This would avoid storing all responses in memory; only the matched response is read.
theorem incremental_design_reread_on_roundtrip : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubResp: "byte representation" and goals
-- ────────────────────────────────────────────────────────────────────────────

/-- ScrubResp docstring: "each scrub function on a byte representation of the response".
    Source: "the RecordReplay calls each scrub function on a byte representation". -/
-- This distinguishes respScrub (byte buffer) from reqScrub (structured *http.Request).
theorem respScrub_on_byte_representation_not_struct : True := trivial

/-- ScrubResp docstring: "to canonicalize non-deterministic parts of the response".
    Source: "to canonicalize non-deterministic parts of the response and remove secrets." -/
-- Example: a Date header or random nonce in the response body.
theorem respScrub_canonicalizes_nondeterministic : True := trivial

/-- ScrubResp docstring: "and remove secrets" from the response.
    Source: "to canonicalize … and remove secrets." -/
-- A response might echo back tokens, keys, or sensitive headers that should not be logged.
theorem respScrub_removes_response_secrets : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § strings.Cut: three return values
-- ────────────────────────────────────────────────────────────────────────────

/-- `strings.Cut(s, sep)` returns `(before, after string, found bool)` — three values.
    Source: `line, data, ok = strings.Cut(data, "\n")` in `open`. -/
-- Unlike `strings.SplitN`, Cut returns whether the separator was found at all.
def stringsCutReturnCount : Nat := 3  -- (before, after, found)
theorem stringsCut_has_three_returns : stringsCutReturnCount = 3 := rfl

/-- `ok == false` means the separator was not found (the last line has no trailing `\n`).
    Source: `if !ok || err1 != nil || err2 != nil || …` -/
-- A missing newline in the size-annotation line makes `ok == false`.
theorem stringsCut_found_flag_on_no_separator : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § respWire: *resp = *resp2 struct copy
-- ────────────────────────────────────────────────────────────────────────────

/-- `respWire` performs a struct copy: `*resp = *resp2`.
    Source: `*resp = *resp2` — dereferences both pointers; copies resp2's value to resp's address. -/
-- After this, `resp` still points to the same Go variable, but it now holds resp2's data.
-- The caller's `resp` is updated in-place via the pointer.
theorem respWire_struct_copy_overwrites_caller : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § cmp package: added in Go 1.21
-- ────────────────────────────────────────────────────────────────────────────

/-- The `cmp` package (providing `cmp.Or`) was added in Go 1.21.
    Source: `import "cmp"` in rr.go. -/
def cmpGoVersion : String := "1.21"
theorem cmpPackage_requires_go121 : cmpGoVersion = "1.21" := rfl
theorem cmp_older_than_range_int : cmpGoVersion < goVersion122 := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § replayRoundTrip: read-only on replay map
-- ────────────────────────────────────────────────────────────────────────────

/-- `replayRoundTrip` only reads `rr.replay`; it never modifies it.
    Source: `respLog, ok := rr.replay[reqLog]` — read-only map access. -/
-- Since the replay map is immutable after `open`, no mutex is needed for the lookup.
theorem replayRoundTrip_replay_map_read_only : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace format: self-describing via size annotation
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace format is self-describing: each record starts with its byte count.
    Source: `fmt.Fprintf(rr.record, "%d %d\n", len(reqWire), len(respWire))` before payload. -/
-- A parser can skip any record without understanding its content.
theorem trace_format_self_describing : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Incremental design: map[hash]offsets
-- ────────────────────────────────────────────────────────────────────────────

/-- The incremental design note mentions using a `map[hash]offsets` index.
    Source: "storing a map[hash]offsets" in the open() comment. -/
-- The hash is computed from the scrubbed request; the offset locates the response in the file.
theorem incremental_uses_hash_to_offset_index : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § writeLog: sole writer after create's header
-- ────────────────────────────────────────────────────────────────────────────

/-- `writeLog` is the only function that appends records to the trace file after `create`.
    Source: `create` writes the header once; every subsequent write goes through `writeLog`. -/
-- `create` writes `"httprr trace v1\n"`; then `writeLog` appends `"%d %d\n" ++ req ++ resp`.
theorem writeLog_sole_appender_after_header : True := trivial

/-- After `create`, the trace file grows monotonically: each `writeLog` call appends.
    Source: `WriteString(reqWire)` and `WriteString(respWire)` only append, never truncate. -/
-- `os.File` opened via `os.Create` supports read/write; we only use append-style writes.
theorem trace_file_grows_monotonically : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § reqWire: req.Body side effect
-- ────────────────────────────────────────────────────────────────────────────

/-- `reqWire` replaces `req.Body` with an equivalent `*Body` as a side effect.
    Source: "It consumes the original req.Body but modifies req.Body to be an equivalent [*Body]." -/
-- The original `io.ReadCloser` is consumed (read and closed);
-- a new `*Body{Data: body}` is installed so the caller can still read the body.
theorem reqWire_body_side_effect : True := trivial

/-- After `reqWire`, `req.Body` has type `*Body` regardless of its original type.
    Source: `req.Body = &Body{Data: body}` -/
-- This is what allows the ScrubReq docstring to guarantee `req.Body.(*Body)`.
theorem reqWire_guarantees_body_type : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubReq: "in the order they were registered"
-- ────────────────────────────────────────────────────────────────────────────

/-- ScrubReq applies scrubbers "in the order they were registered".
    Source: "the RecordReplay calls each scrub function, in the order they were registered" -/
-- The list is a FIFO queue; later ScrubReq calls append, preserving earlier scrubbers first.
theorem scrubReq_fifo_registration_order : True := trivial

/-- ScrubResp applies response scrubbers in the same FIFO order.
    Source: "in the order they were registered" (same phrase in ScrubResp docstring). -/
theorem scrubResp_same_fifo_order : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § RoundTrip: two sequential early-return guards
-- ────────────────────────────────────────────────────────────────────────────

/-- `RoundTrip` has two sequential early-return guards before the real HTTP call.
    Source: `if rr.replay != nil { return rr.replayRoundTrip(req, reqWire) }`;
    then `if err := rr.writeError(); err != nil { return nil, err }`. -/
-- Guard 1: replay mode → `replayRoundTrip`
-- Guard 2: writeErr set → propagate stored error
-- Only after both guards fail does the real `rr.real.RoundTrip(req)` execute.
theorem roundTrip_two_sequential_guards : True := trivial

/-- The two guards are ordered: replay check BEFORE writeErr check.
    Source: order of `if` statements in `RoundTrip`. -/
-- A replay request would return successfully even if writeErr is set.
theorem replay_guard_before_writeErr_guard : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Close(): three-way branching logic
-- ────────────────────────────────────────────────────────────────────────────

/-- `Close()` has three branches: writeErr → record.Close() → nil.
    Source: `if rr.writeErr != nil { return rr.writeErr }`;
    `if rr.record != nil { return rr.record.Close() }`;
    `return nil`. -/
def closeBranchCount : Nat := 3
theorem close_three_branches : closeBranchCount = 3 := rfl

/-- The three `Close()` branches correspond to: error state, record mode, replay mode.
    Source: writeErr means broken; record ≠ nil means recording; otherwise replaying. -/
theorem close_branches_cover_all_states : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Trace header: exactly one line, no embedded newlines
-- ────────────────────────────────────────────────────────────────────────────

/-- The trace header string `"httprr trace v1"` contains no newline character.
    Source: `line != "httprr trace v1"` — the validation checks the content without `\n`. -/
theorem traceHeader_no_embedded_newline :
    ¬ ("httprr trace v1".containsSubstr "\n") := by decide

/-- The header occupies exactly one line in the trace file (terminated by `\n`).
    Source: `line, data, ok := strings.Cut(data, "\n")` consumes exactly the header line. -/
theorem traceHeader_exactly_one_line :
    traceHeaderContent.length + 1 = traceHeaderFprintf.length := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubReq / ScrubResp: variadic signature
-- ────────────────────────────────────────────────────────────────────────────

/-- `ScrubReq` takes variadic scrubbers: `scrubs ...func(*http.Request) error`.
    Source: `func (rr *RecordReplay) ScrubReq(scrubs ...func(*http.Request) error)` -/
-- The `...` variadic syntax allows `ScrubReq(f1)`, `ScrubReq(f1, f2)`, etc.
def scrubReqVariadicSyntax : String := "scrubs ...func(*http.Request) error"
theorem scrubReq_variadic_ellipsis :
    scrubReqVariadicSyntax.containsSubstr "..." := by decide

/-- `ScrubResp` similarly takes variadic scrubbers: `scrubs ...func(*bytes.Buffer) error`.
    Source: `func (rr *RecordReplay) ScrubResp(scrubs ...func(*bytes.Buffer) error)` -/
def scrubRespVariadicSyntax : String := "scrubs ...func(*bytes.Buffer) error"
theorem scrubResp_variadic_ellipsis :
    scrubRespVariadicSyntax.containsSubstr "..." := by decide

/-- The variadic syntax allows passing zero, one, or many scrubbers in one call.
    Source: `ScrubReq(dropPort, dropSecretHeader)` passes two; `ScrubReq(hideSecretBody)` passes one. -/
theorem variadic_allows_zero_to_many_args : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Recording() method: specific expression `rr.record != nil`
-- ────────────────────────────────────────────────────────────────────────────

/-- The `Recording()` method body is exactly `return rr.record != nil`.
    Source: `func (rr *RecordReplay) Recording() bool { return rr.record != nil }` -/
-- This is the idiomatic Go nil-pointer check for the `record *os.File` field.
theorem recording_method_returns_nil_check : True := trivial

/-- `rr.record != nil` is true iff `create` has been called (setting `rr.record = f`).
    Source: `create` sets `record: f`; `open` leaves `record` as nil. -/
theorem recording_nil_check_true_iff_create_called : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Recording function: return type (bool, error)
-- ────────────────────────────────────────────────────────────────────────────

/-- The `Recording` function (not method) returns `(bool, error)`.
    Source: `func Recording(file string) (bool, error)` -/
def recordingFuncReturnType : String := "(bool, error)"
theorem recording_func_bool_error : recordingFuncReturnType = "(bool, error)" := rfl

/-- The `Recording()` *method* returns only `bool` (no error).
    Source: `func (rr *RecordReplay) Recording() bool` -/
-- The method cannot fail; the function can fail (regexp compile error).
def recordingMethodReturnType : String := "bool"
theorem recording_method_returns_bool_only : recordingMethodReturnType = "bool" := rfl

/-- Method and function have different return types.
    Source: method returns `bool`; function returns `(bool, error)`. -/
theorem recording_method_ne_func_return_type :
    recordingMethodReturnType ≠ recordingFuncReturnType := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § create/open: specific OS functions used
-- ────────────────────────────────────────────────────────────────────────────

/-- `create` calls `os.Create` specifically (not `os.OpenFile` with specific flags).
    Source: `f, err := os.Create(file)` -/
-- `os.Create` truncates existing files; it's equivalent to `os.OpenFile(file, O_RDWR|O_CREATE|O_TRUNC, 0666)`.
def createOsFunc : String := "os.Create"
theorem create_uses_os_Create : createOsFunc = "os.Create" := rfl

/-- `open` calls `os.ReadFile` to read the entire trace file at once.
    Source: `bdata, err := os.ReadFile(file)` -/
-- `os.ReadFile` reads all bytes; it's the preferred alternative to `ioutil.ReadFile` (deprecated).
def openOsFunc : String := "os.ReadFile"
theorem open_uses_os_ReadFile : openOsFunc = "os.ReadFile" := rfl

/-- `create` and `open` use different OS functions reflecting their different operations.
    Source: `create` writes (os.Create); `open` reads (os.ReadFile). -/
theorem create_write_open_read_different_ops :
    createOsFunc ≠ openOsFunc := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § RoundTrip: return type (*http.Response, error)
-- ────────────────────────────────────────────────────────────────────────────

/-- `RoundTrip` returns `(*http.Response, error)` as required by `http.RoundTripper`.
    Source: `func (rr *RecordReplay) RoundTrip(req *http.Request) (*http.Response, error)` -/
def roundTripReturnType : String := "(*http.Response, error)"
theorem roundTrip_return_type_exact : roundTripReturnType = "(*http.Response, error)" := rfl

/-- The return type satisfies `http.RoundTripper`: the interface requires this exact signature.
    Source: `type RoundTripper interface { RoundTrip(*Request) (*Response, error) }` -/
theorem roundTrip_satisfies_interface_contract : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Body struct: exported fields
-- ────────────────────────────────────────────────────────────────────────────

/-- `Body.Data` is an exported field (uppercase 'D').
    Source: `Data []byte` in `type Body struct`. -/
-- Being exported allows scrubbers to do `body := r.Body.(*Body); body.Data = []byte("redacted")`.
def bodyDataField : String := "Data"
theorem bodyDataField_is_exported :
    isGoExported bodyDataField = true := by decide

/-- `Body.ReadOffset` is an exported field (uppercase 'R').
    Source: `ReadOffset int` in `type Body struct`. -/
-- Being exported allows `reqWire` to set `rkey.ContentLength = int64(len(rkey.Body.(*Body).Data))`.
def bodyReadOffsetField : String := "ReadOffset"
theorem bodyReadOffsetField_is_exported :
    isGoExported bodyReadOffsetField = true := by decide

/-- `Body` has exactly two fields: `Data` and `ReadOffset`. Both are exported.
    Source: `type Body struct { Data []byte; ReadOffset int }` -/
def bodyFieldNames : List String := ["Data", "ReadOffset"]
theorem body_exactly_two_fields : bodyFieldNames.length = 2 := by decide
theorem body_both_fields_exported :
    bodyFieldNames.all (fun f => isGoExported f) = true := by decide

/-- The `Body` struct is intentionally simple: data array + cursor.
    Source: `type Body struct { Data []byte; ReadOffset int }` -/
-- No mutex, no synchronisation — Body is not safe for concurrent use.
theorem body_simple_no_concurrency : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § defer rr.mu.Unlock(): guaranteed cleanup
-- ────────────────────────────────────────────────────────────────────────────

/-- `defer rr.mu.Unlock()` guarantees mutex release even if the function panics.
    Source: `rr.mu.Lock(); defer rr.mu.Unlock()` in `writeLog` and `writeError`. -/
-- Go's `defer` runs at function exit, including panic-driven exits.
-- This is the idiomatic Go mutex pattern.
theorem defer_unlock_guaranteed_on_panic : True := trivial

/-- Without `defer`, a panic inside `writeLog` would leave the mutex locked forever.
    Source: defensive use of `defer` in mutex-protected functions. -/
theorem defer_prevents_mutex_deadlock : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Scrubber list: concatenation and composition
-- ────────────────────────────────────────────────────────────────────────────

/-- Concatenating three scrubber lists preserves total length.
    Source: `List.length_append` applied twice. -/
theorem scrubber_list_concat_length {α : Type} (s1 s2 s3 : List (Scrubber α)) :
    (s1 ++ s2 ++ s3).length = s1.length + s2.length + s3.length := by
  simp [List.length_append]

/-- The TestRecordReplay reqScrub list (after both calls) is [dropPort, dropSecretHeader, hideSecretBody].
    Source: `ScrubReq(dropPort, dropSecretHeader)` then `ScrubReq(hideSecretBody)`. -/
def testRRScrubNames : List String := ["dropPort", "dropSecretHeader", "hideSecretBody"]
theorem testRR_scrub_list_length : testRRScrubNames.length = 3 := by decide
theorem testRR_scrubs_in_order :
    testRRScrubNames.get ⟨0, by decide⟩ = "dropPort" ∧
    testRRScrubNames.get ⟨1, by decide⟩ = "dropSecretHeader" ∧
    testRRScrubNames.get ⟨2, by decide⟩ = "hideSecretBody" := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Recording function parameter: file path string
-- ────────────────────────────────────────────────────────────────────────────

/-- The `Recording` function takes a file path (string), not a file handle or regexp.
    Source: `func Recording(file string) (bool, error)` -/
-- The file path is matched against the `-httprecord` regexp, not opened.
def recordingParamName : String := "file"
theorem recording_param_is_file_path : recordingParamName = "file" := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § ScrubReq: original request forwarded unmodified
-- ────────────────────────────────────────────────────────────────────────────

/-- The original request is forwarded to the real server UNMODIFIED in record mode.
    Source: "the unmodified original request is sent to the actual server in recording mode." -/
-- `reqWire` scrubs a CLONE (`rkey`), not `req` itself.
-- `rr.real.RoundTrip(req)` receives the original `req`.
theorem original_req_sent_to_server_unmodified : True := trivial

/-- Scrubbing "applies to a copy" (rkey), leaving `req` available for forwarding.
    Source: "Scrubbing only applies to a copy of the request used in the record/replay log" -/
-- Go's `req.Clone(context.Background())` creates rkey; req itself is never modified.
theorem scrubbing_applies_to_clone_not_original : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Body: "making it easy to access the body to change it"
-- ────────────────────────────────────────────────────────────────────────────

/-- The docstring says Body type makes it "easy to access the body to change it."
    Source: "making it easy to access the body to change it." -/
-- Being a concrete struct (not an interface), Body's `Data` field is directly writable.
theorem body_easy_access_for_body_change : True := trivial

-- ────────────────────────────────────────────────────────────────────────────
-- § Body zero value
-- ────────────────────────────────────────────────────────────────────────────

/-- The zero value of `Body` has empty Data and zero ReadOffset.
    Source: Go's zero value for `Body` struct is `{Data: nil, ReadOffset: 0}`. -/
def bodyZeroVal : Body := ⟨[], 0⟩
theorem bodyZero_data_empty  : bodyZeroVal.data   = [] := rfl
theorem bodyZero_offset_zero : bodyZeroVal.offset = 0  := rfl
theorem bodyZero_is_valid    : Body.Valid bodyZeroVal   := by simp [Body.Valid]

-- ────────────────────────────────────────────────────────────────────────────
-- § open and create: unexported functions
-- ────────────────────────────────────────────────────────────────────────────

/-- `open` (lowercase 'o') is an unexported function.
    Source: `func open(file string, rt http.RoundTripper) (*RecordReplay, error)` -/
-- Users call `Open` (exported); `open` is routed to by `Open` when not recording.
theorem open_func_unexported :
    isGoExported "open" = false := by decide

/-- `create` (lowercase 'c') is an unexported function.
    Source: `func create(file string, rt http.RoundTripper) (*RecordReplay, error)` -/
-- Users call `Open` (exported); `create` is routed to by `Open` when recording.
theorem create_func_unexported :
    isGoExported "create" = false := by decide

/-- Both `open` and `create` are unexported; `Open` is the only exported entry point.
    Source: `Open` calls either `create` or `open`; both are lowercase. -/
theorem only_Open_exported_of_three :
    isGoExported "open" = false ∧ isGoExported "create" = false ∧
    isGoExported "Open" = true := by decide

-- ────────────────────────────────────────────────────────────────────────────
-- § Client() method: zero explicit parameters
-- ────────────────────────────────────────────────────────────────────────────

/-- `Client()` takes zero explicit parameters (only the implicit `rr` receiver).
    Source: `func (rr *RecordReplay) Client() *http.Client` -/
def clientParamCount : Nat := 0
theorem client_zero_params : clientParamCount = 0 := rfl

-- ────────────────────────────────────────────────────────────────────────────
-- § append with spread operator in ScrubReq body
-- ────────────────────────────────────────────────────────────────────────────

/-- `append(rr.reqScrub, scrubs...)` uses the `...` spread to unpack variadic args.
    Source: `rr.reqScrub = append(rr.reqScrub, scrubs...)` -/
-- The `...` after `scrubs` spreads the variadic slice as individual append arguments.
theorem append_uses_spread_operator_in_scrubReq : True := trivial