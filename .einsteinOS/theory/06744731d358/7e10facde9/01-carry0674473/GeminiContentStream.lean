/-!
# MODULE: gemini_content_stream
SOURCES: model/genai.go
The Gemini-backed `Model`: construction from a client, its name, and the two
`GenerateContent` paths (streaming and unary) that turn upstream Gemini
responses into an `LLMResponseStream` consumed through a `yield` callback.

## Source semantics
* `NewGeminiModel` fails exactly when the client constructor fails; otherwise the
  model stores the client and the given model name. `Name()` returns that name.
* With no client, the stream yields one error `"model uninitialized"` and stops.
* Streaming: upstream items are forwarded in order. An upstream error is yielded
  and ends the stream; a response with no candidates yields `"empty response"` and
  ends the stream; otherwise the first candidate is yielded with
  `TurnComplete = (FinishReason ≠ "")`, `Partial = ¬TurnComplete`,
  `Interrupted = false`. When `yield` returns false the stream stops.
* Unary: exactly one item is yielded — the error, `"empty response"`, or the first
  candidate with `Partial = TurnComplete = Interrupted = false`.

## Form template identifiers
GeminiModel → `GeminiModel` (client : Option Client, name) ·
genai.Client → `Client` (stream / unary upstream functions) ·
GenerateContentResponse → `GenResponse` · Candidate → `Candidate` ·
adk.LLMResponse → `LLMResponse` (Partial → `isPartial`) ·
`(resp, err)` pair of iter.Seq2 → `Item` (`resp` / `err`) ·
yield → `yield : Item → Bool` · range-over-func loop → `streamLoop` ·
non-stream branch → `unary` · GenerateContent → `generateContent` ·
NewGeminiModel → `newGeminiModel` · Name → `modelName`.
-/

namespace GeminiContentStream

structure Content where
  parts : List String
deriving DecidableEq, Repr

structure Candidate where
  content : Option Content
  grounding : Option String
  finishReason : String

structure GenResponse where
  candidates : List Candidate

structure LLMResponse where
  content : Option Content := none
  grounding : Option String := none
  isPartial : Bool := false
  turnComplete : Bool := false
  interrupted : Bool := false
  errorCode : Int := 0
  errorMessage : String := ""

inductive Item where
  | resp (r : LLMResponse)
  | err (msg : String)

def Item.isErr : Item → Bool
  | .err _ => true
  | .resp _ => false

structure Request where
  contents : List Content

structure Client where
  stream : String → Request → List (Except String GenResponse)
  unary : String → Request → Except String GenResponse

structure GeminiModel where
  client : Option Client
  name : String

def newGeminiModel (mkClient : Except String Client) (model : String) :
    Except String GeminiModel :=
  match mkClient with
  | .error e => .error e
  | .ok c => .ok { client := some c, name := model }

def modelName (m : GeminiModel) : String := m.name

def toStreamResp (c : Candidate) : LLMResponse :=
  let complete := c.finishReason != ""
  { content := c.content, grounding := c.grounding,
    isPartial := !complete, turnComplete := complete, interrupted := false }

def streamLoop (yield : Item → Bool) : List (Except String GenResponse) → List Item
  | [] => []
  | .error e :: _ => [.err e]
  | .ok r :: rest =>
    match r.candidates with
    | [] => [.err "empty response"]
    | c :: _ =>
      if yield (.resp (toStreamResp c)) then
        .resp (toStreamResp c) :: streamLoop yield rest
      else [.resp (toStreamResp c)]

def unary : Except String GenResponse → List Item
  | .error e => [.err e]
  | .ok r =>
    match r.candidates with
    | [] => [.err "empty response"]
    | c :: _ => [.resp { content := c.content, grounding := c.grounding }]

def generateContent (m : GeminiModel) (req : Request) (stream : Bool)
    (yield : Item → Bool) : List Item :=
  match m.client with
  | none => [.err "model uninitialized"]
  | some cl =>
    if stream then streamLoop yield (cl.stream m.name req)
    else unary (cl.unary m.name req)

/-- "all but the last element satisfy `p`" -/
def allButLast {α} (p : α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => p x && allButLast p (y :: r)

theorem allButLast_cons {α} {p : α → Bool} {x : α} {l : List α}
    (hx : p x = true) (hl : allButLast p l = true) : allButLast p (x :: l) = true := by
  cases l <;> simp_all [allButLast]

-- § construction

/-- `NewGeminiModel`: if `genai.NewClient` returns an error, that error is returned. -/
theorem new_model_error (e : String) (model : String) :
    newGeminiModel (.error e) model = .error e := rfl

/-- `NewGeminiModel`: on success the model holds the client and the requested name. -/
theorem new_model_ok (c : Client) (model : String) :
    ∃ m, newGeminiModel (.ok c) model = .ok m ∧ m.client.isSome ∧ m.name = model :=
  ⟨_, rfl, rfl, rfl⟩

/-- `Name()` returns the model name stored at construction. -/
theorem name_after_new (c : Client) (model : String) (m : GeminiModel)
    (h : newGeminiModel (.ok c) model = .ok m) : modelName m = model := by
  simp [newGeminiModel] at h; subst h; rfl

-- § uninitialized model

/-- With a nil client, either mode yields exactly the error "model uninitialized". -/
theorem uninitialized (m : GeminiModel) (h : m.client = none) (req : Request)
    (stream : Bool) (y : Item → Bool) :
    generateContent m req stream y = [.err "model uninitialized"] := by
  simp [generateContent, h]

-- § streaming path

/-- Streaming: an upstream error is yielded and the stream ends right there. -/
theorem stream_error_stops (y : Item → Bool) (e : String) (rest) :
    streamLoop y (.error e :: rest) = [.err e] := rfl

/-- Streaming: a response with no candidates yields "empty response" and ends. -/
theorem stream_empty_stops (y : Item → Bool) (r : GenResponse) (rest)
    (h : r.candidates = []) :
    streamLoop y (.ok r :: rest) = [.err "empty response"] := by
  simp [streamLoop, h]

/-- Streaming: only the first candidate is used; when the consumer accepts it
the loop continues with the next upstream item. -/
theorem stream_first_candidate (y : Item → Bool) (r : GenResponse) (c : Candidate)
    (cs) (rest) (h : r.candidates = c :: cs) (hy : y (.resp (toStreamResp c)) = true) :
    streamLoop y (.ok r :: rest) = .resp (toStreamResp c) :: streamLoop y rest := by
  simp [streamLoop, h, hy]

/-- Streaming: when `yield` returns false, nothing further is emitted. -/
theorem stream_consumer_stop (y : Item → Bool) (r : GenResponse) (c : Candidate)
    (cs) (rest) (h : r.candidates = c :: cs) (hy : y (.resp (toStreamResp c)) = false) :
    streamLoop y (.ok r :: rest) = [.resp (toStreamResp c)] := by
  simp [streamLoop, h, hy]

/-- `complete := FinishReason != ""` sets TurnComplete; Partial is its negation;
there are no interruptions. -/
theorem stream_flags (c : Candidate) :
    (toStreamResp c).turnComplete = (c.finishReason != "") ∧
    (toStreamResp c).isPartial = !(toStreamResp c).turnComplete ∧
    (toStreamResp c).interrupted = false := ⟨rfl, rfl, rfl⟩

/-- Streaming: content and grounding metadata come from the first candidate. -/
theorem stream_copies_candidate (c : Candidate) :
    (toStreamResp c).content = c.content ∧ (toStreamResp c).grounding = c.grounding :=
  ⟨rfl, rfl⟩

/-- Streaming never emits more items than upstream produced. -/
theorem stream_length_le (y : Item → Bool) (up : List (Except String GenResponse)) :
    (streamLoop y up).length ≤ up.length := by
  induction up with
  | nil => simp [streamLoop]
  | cons x rest ih =>
    cases x with
    | error e => simp [streamLoop]
    | ok r =>
      simp only [streamLoop]
      split
      · simp
      · split <;> simp <;> omega

/-- Streaming: every emitted response obeys `Partial = ¬TurnComplete`, `Interrupted = false`. -/
theorem stream_all_flags (y : Item → Bool) (up : List (Except String GenResponse)) :
    ∀ r, Item.resp r ∈ streamLoop y up →
      r.isPartial = !r.turnComplete ∧ r.interrupted = false := by
  induction up with
  | nil => simp [streamLoop]
  | cons x rest ih =>
    intro r hr
    cases x with
    | error e => simp [streamLoop] at hr
    | ok g =>
      simp only [streamLoop] at hr
      split at hr
      · simp at hr
      · split at hr
        · simp at hr
          rcases hr with hr | hr
          · subst hr; exact ⟨rfl, rfl⟩
          · exact ih r hr
        · simp at hr; subst hr; exact ⟨rfl, rfl⟩

/-- Streaming: an error item can only be the last emitted item. -/
theorem stream_error_last (y : Item → Bool) (up : List (Except String GenResponse)) :
    allButLast (fun i => !i.isErr) (streamLoop y up) = true := by
  induction up with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | error e => rfl
    | ok g =>
      simp only [streamLoop]
      split
      · rfl
      · split
        · exact allButLast_cons rfl ih
        · rfl

/-- Streaming: every emitted item except the last was accepted by `yield`. -/
theorem stream_yield_accepted (y : Item → Bool) (up : List (Except String GenResponse)) :
    allButLast y (streamLoop y up) = true := by
  induction up with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | error e => rfl
    | ok g =>
      simp only [streamLoop]
      split
      · rfl
      · split
        · rename_i h; exact allButLast_cons h ih
        · rfl

/-- Streaming: with an always-accepting consumer and well-formed upstream (no
errors, every response has a candidate) every upstream response is forwarded. -/
theorem stream_full (up : List (Except String GenResponse))
    (h : ∀ x ∈ up, ∃ g c cs, x = .ok g ∧ g.candidates = c :: cs) :
    (streamLoop (fun _ => true) up).length = up.length := by
  induction up with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨g, c, cs, rfl, hc⟩ := h x (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    simp [streamLoop, hc, this]

-- § unary path

/-- Unary: exactly one item is yielded, whatever happens. -/
theorem unary_single (up : Except String GenResponse) : (unary up).length = 1 := by
  cases up with
  | error e => rfl
  | ok g => simp only [unary]; split <;> rfl

/-- Unary: the client error is yielded as is. -/
theorem unary_error (e : String) : unary (.error e) = [.err e] := rfl

/-- Unary: no candidates yields "empty response". -/
theorem unary_empty (g : GenResponse) (h : g.candidates = []) :
    unary (.ok g) = [.err "empty response"] := by simp [unary, h]

/-- Unary: the response carries the first candidate and is neither partial,
turn-complete nor interrupted. -/
theorem unary_response (g : GenResponse) (c : Candidate) (cs) (h : g.candidates = c :: cs) :
    ∃ r, unary (.ok g) = [.resp r] ∧ r.content = c.content ∧ r.grounding = c.grounding ∧
      r.isPartial = false ∧ r.turnComplete = false ∧ r.interrupted = false := by
  simp [unary, h]

-- § dispatch

/-- `stream = true` with a client selects the streaming path. -/
theorem dispatch_stream (m : GeminiModel) (cl : Client) (h : m.client = some cl)
    (req : Request) (y : Item → Bool) :
    generateContent m req true y = streamLoop y (cl.stream m.name req) := by
  simp [generateContent, h]

/-- `stream = false` with a client selects the unary path, independent of `yield`. -/
theorem dispatch_unary (m : GeminiModel) (cl : Client) (h : m.client = some cl)
    (req : Request) (y : Item → Bool) :
    generateContent m req false y = unary (cl.unary m.name req) := by
  simp [generateContent, h]

end GeminiContentStream