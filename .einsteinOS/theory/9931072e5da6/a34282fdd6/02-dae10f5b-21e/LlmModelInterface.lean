/-!
# MODULE: llm_model_interface
SOURCES: llm.go
The LLM model interface (`Name`, `GenerateContent`), the request passed to it, the
(currently unimplemented) request builders, and the response with its streaming flags.

## Source semantics
* `GenerateContent(ctx, req, stream)` yields a stream of (response, error) items.
* `LLMRequest.AppendInstructions` and `AppendTools` panic with "unimplemented" for every
  input; a port must not silently succeed where the reference panics.
* `LLMResponse` carries the FIRST candidate of the model output, if any.
* `Partial` is only meaningful in streaming mode for plain-text content; `TurnComplete` is
  only meaningful in streaming mode and marks the end of the model's turn; `Interrupted`
  marks a generation cut short (typically by the user in bidi streaming).
* `ErrorCode`/`ErrorMessage` describe a failed generation (zero values = no error).

## Form template identifiers
Model → ModelIface; LLMRequest → LLMRequest; AppendInstructions → appendInstructions;
AppendTools → appendTools; LLMResponseStream → ResponseStream; LLMResponse → LLMResponse;
first candidate → fromCandidates.
-/

namespace EinsteinOS.Adk.Llm

abbrev Err := String
/-- `genai.Content`, abstracted by its parts; `isText` says whether all parts are plain text. -/
structure Content where
  parts : List String
  isText : Bool
  deriving DecidableEq

/-- A Go panic value. -/
abbrev Panic := String

-- § LLMResponse

/-- `LLMResponse`. -/
structure LLMResponse where
  content : Option Content := none
  groundingMetadata : Option String := none
  partial_ : Bool := false
  turnComplete : Bool := false
  interrupted : Bool := false
  errorCode : Int := 0
  errorMessage : String := ""
  deriving DecidableEq

/-- "LLMResponse provides the first candidate response from the model if available." -/
def fromCandidates (cs : List Content) : LLMResponse := { content := cs.head? }

theorem fromCandidates_first (c : Content) (cs : List Content) :
    (fromCandidates (c :: cs)).content = some c := rfl

/-- With no candidates there is no content. -/
theorem fromCandidates_none : (fromCandidates []).content = none := rfl

/-- Later candidates never influence the response. -/
theorem fromCandidates_ignores_rest (c : Content) (cs ds : List Content) :
    fromCandidates (c :: cs) = fromCandidates (c :: ds) := rfl

/-- "Partial … Only used for streaming mode and when the content is plain text";
"TurnComplete … Only used for streaming mode": validity of the flags. -/
def LLMResponse.flagsValid (streaming : Bool) (r : LLMResponse) : Prop :=
  (r.partial_ = true → streaming = true ∧ ∃ c, r.content = some c ∧ c.isText = true) ∧
  (r.turnComplete = true → streaming = true)

/-- A non-streaming response is valid iff it sets neither streaming flag. -/
theorem nonstreaming_valid_iff (r : LLMResponse) :
    r.flagsValid false ↔ r.partial_ = false ∧ r.turnComplete = false := by
  unfold LLMResponse.flagsValid
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · cases hp : r.partial_
      · rfl
      · exact absurd (h1 hp).1 (by simp)
    · cases ht : r.turnComplete
      · rfl
      · exact absurd (h2 ht) (by simp)
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => by simp_all, fun h => by simp_all⟩

/-- A partial response always carries plain-text content. -/
theorem partial_is_text (s : Bool) (r : LLMResponse) (hv : r.flagsValid s) (hp : r.partial_ = true) :
    ∃ c, r.content = some c ∧ c.isText = true := (hv.1 hp).2

/-- The default (zero-value) response is valid in every mode. -/
theorem zero_valid (s : Bool) : ({} : LLMResponse).flagsValid s :=
  ⟨fun h => by simp at h, fun h => by simp at h⟩

/-- A response describes an error iff its error code or message is set. -/
def LLMResponse.isError (r : LLMResponse) : Bool := r.errorCode != 0 || r.errorMessage != ""

theorem zero_not_error : ({} : LLMResponse).isError = false := by decide

theorem candidate_not_error (cs : List Content) : (fromCandidates cs).isError = false := by
  simp [fromCandidates, LLMResponse.isError]

/-- "Flag indicating that LLM was interrupted when generating the content." -/
def LLMResponse.wasInterrupted (r : LLMResponse) : Bool := r.interrupted

theorem zero_not_interrupted : ({} : LLMResponse).wasInterrupted = false := rfl

-- § Response stream

/-- `LLMResponseStream iter.Seq2[*LLMResponse, error]`. -/
abbrev ResponseStream := List (Option LLMResponse × Option Err)

/-- In streaming mode the turn's content is everything up to and including the first
response whose `TurnComplete` is set. -/
def turn : List LLMResponse → List LLMResponse
  | [] => []
  | r :: rs => if r.turnComplete then [r] else r :: turn rs

/-- The turn is a prefix of what the model streamed. -/
theorem turn_prefix (l : List LLMResponse) : turn l <+: l := by
  induction l with
  | nil => exact List.nil_prefix
  | cons r rs ih =>
    unfold turn; split
    · exact ⟨rs, rfl⟩
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩

/-- Nothing after a `TurnComplete` response belongs to the turn. -/
theorem turn_stops (pre post : List LLMResponse) (r : LLMResponse)
    (hpre : ∀ x ∈ pre, x.turnComplete = false) (hr : r.turnComplete = true) :
    turn (pre ++ r :: post) = pre ++ [r] := by
  induction pre with
  | nil => simp [turn, hr]
  | cons x xs ih => simp at hpre; simp [turn, hpre.1, ih hpre.2]

-- § Model interface and request

/-- A tool, as far as the request needs it. -/
structure ToolRef where
  name : String

/-- `LLMRequest` (generation config abstracted). -/
structure LLMRequest where
  model : Option String := none
  contents : List Content := []
  generateConfig : Option String := none

/-- `Model`: a name and `GenerateContent`. -/
structure ModelIface where
  name : String
  generateContent : LLMRequest → Bool → ResponseStream

/-- "This allows passing in tools, output schema, and system instructions to the model":
the request a model receives is exactly the one it is called with, so two calls with equal
requests and modes are indistinguishable to a pure model. -/
theorem generate_congr (m : ModelIface) (r r' : LLMRequest) (s : Bool) (h : r = r') :
    m.generateContent r s = m.generateContent r' s := by rw [h]

/-- `AppendInstructions`: `panic("unimplemented")`. -/
def LLMRequest.appendInstructions (_r : LLMRequest) (_ins : List String) : Except Panic LLMRequest :=
  .error "unimplemented"

/-- `AppendTools`: `panic("unimplemented")`. -/
def LLMRequest.appendTools (_r : LLMRequest) (_ts : List ToolRef) : Except Panic LLMRequest :=
  .error "unimplemented"

/-- `AppendInstructions` panics with "unimplemented" for every request and every argument,
including the empty argument list. -/
theorem appendInstructions_panics (r : LLMRequest) (ins : List String) :
    r.appendInstructions ins = .error "unimplemented" := rfl

/-- `AppendTools` panics with "unimplemented" for every request and every argument. -/
theorem appendTools_panics (r : LLMRequest) (ts : List ToolRef) :
    r.appendTools ts = .error "unimplemented" := rfl

/-- Neither builder ever returns a request. -/
theorem builders_never_ok (r : LLMRequest) (ins : List String) (ts : List ToolRef) (r' : LLMRequest) :
    r.appendInstructions ins ≠ .ok r' ∧ r.appendTools ts ≠ .ok r' := by
  simp [LLMRequest.appendInstructions, LLMRequest.appendTools]

end EinsteinOS.Adk.Llm
