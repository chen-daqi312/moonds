/-!
# MODULE: llm_request_response
SOURCES: llm.go
The `Model` interface (name + content generation), the `LLMRequest` passed to a
model, the stubbed `AppendInstructions` / `AppendTools`, the `LLMResponse` with its
streaming flags and error fields, and the `LLMResponseStream` sequence type.

## Source semantics
* A model exposes `Name()` and `GenerateContent(ctx, req, stream)` returning a stream.
* `LLMRequest` carries the model, the contents and the generation config.
* `AppendInstructions` and `AppendTools` panic "unimplemented" for any argument.
* `LLMResponse` is built from the first candidate if there is one.
* `Partial` is only meaningful in streaming mode for plain-text content;
  `TurnComplete` only in streaming mode; `Interrupted` marks a cut-off generation.
* `ErrorCode` / `ErrorMessage` are zero on success.
* The stream may be abandoned by the consumer at any point.

## Form template identifiers
Model → `Model` · LLMRequest → `LLMRequest` · AppendInstructions →
`appendInstructions` · AppendTools → `appendTools` · LLMResponse → `LLMResponse`
(Partial → `isPartial`) · first candidate → `firstCandidate` · flag rules →
`flagsValid` · error fields → `isError` · LLMResponseStream / yield → `deliver`.
-/

namespace LlmRequestResponse

structure Content where
  role : String
  isPlainText : Bool
  text : String

structure LLMRequest where
  modelName : String
  contents : List Content
  temperature : Option Nat

structure LLMResponse where
  content : Option Content := none
  isPartial : Bool := false
  turnComplete : Bool := false
  interrupted : Bool := false
  errorCode : Int := 0
  errorMessage : String := ""

structure Model where
  name : String
  generate : LLMRequest → Bool → List (Except String LLMResponse)

inductive Unimpl where
  | panic (msg : String)

def appendInstructions (_r : LLMRequest) (_ins : List String) : Unimpl := .panic "unimplemented"
def appendTools (_r : LLMRequest) (_tools : List String) : Unimpl := .panic "unimplemented"

def firstCandidate (cs : List Content) : Option LLMResponse :=
  cs.head?.map fun c => { content := some c }

def flagsValid (streaming : Bool) (r : LLMResponse) : Prop :=
  (r.isPartial = true → streaming = true ∧ ∃ c, r.content = some c ∧ c.isPlainText = true) ∧
  (r.turnComplete = true → streaming = true)

def isError (r : LLMResponse) : Bool := r.errorCode != 0 || r.errorMessage != ""

def deliver {α} (yield : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if yield x then x :: deliver yield xs else [x]

-- § model and request

/-- `Name()` returns the model's name. -/
theorem model_name (n : String) (g : LLMRequest → Bool → List (Except String LLMResponse)) :
    (Model.mk n g).name = n := rfl

/-- `LLMRequest` carries exactly the model, contents and config it was given. -/
theorem request_fields (n : String) (cs : List Content) (t : Option Nat) :
    (LLMRequest.mk n cs t).modelName = n ∧ (LLMRequest.mk n cs t).contents = cs ∧
    (LLMRequest.mk n cs t).temperature = t := ⟨rfl, rfl, rfl⟩

/-- `AppendInstructions` panics "unimplemented" for any instructions. -/
theorem append_instructions_panics (r : LLMRequest) (ins : List String) :
    appendInstructions r ins = .panic "unimplemented" := rfl

/-- `AppendTools` panics "unimplemented" for any tools. -/
theorem append_tools_panics (r : LLMRequest) (ts : List String) :
    appendTools r ts = .panic "unimplemented" := rfl

-- § response

/-- The response carries the first candidate when there is one. -/
theorem first_candidate (c : Content) (cs : List Content) :
    (firstCandidate (c :: cs)).map (·.content) = some (some c) := rfl

/-- With no candidate there is no response. -/
theorem no_candidate : firstCandidate [] = none := rfl

/-- A response built from a candidate is neither partial, complete, interrupted nor an error. -/
theorem candidate_response_plain (c : Content) (cs : List Content) (r : LLMResponse)
    (h : firstCandidate (c :: cs) = some r) :
    r.isPartial = false ∧ r.turnComplete = false ∧ r.interrupted = false ∧ isError r = false := by
  simp [firstCandidate] at h; subst h; simp [isError]

/-- `Partial` is only used in streaming mode and only for plain-text content. -/
theorem partial_needs_stream (r : LLMResponse) (hv : flagsValid false r) : r.isPartial = false := by
  cases h : r.isPartial
  · rfl
  · exact absurd (hv.1 h).1 (by simp)

/-- `TurnComplete` is only used in streaming mode. -/
theorem turn_complete_needs_stream (r : LLMResponse) (hv : flagsValid false r) :
    r.turnComplete = false := by
  cases h : r.turnComplete
  · rfl
  · exact absurd (hv.2 h) (by simp)

/-- The zero response satisfies the flag rules in both modes. -/
theorem zero_valid (s : Bool) : flagsValid s {} := ⟨by simp, by simp⟩

/-- `Interrupted` is set only when the producer says the generation was cut off. -/
theorem interrupted_flag (b : Bool) : ({ interrupted := b } : LLMResponse).interrupted = b := rfl

/-- A response is an error exactly when an error code or message is set. -/
theorem error_iff (r : LLMResponse) : isError r = true ↔ r.errorCode ≠ 0 ∨ r.errorMessage ≠ "" := by
  simp [isError]

-- § stream

/-- The consumer of an `LLMResponseStream` sees a prefix of what the model produced. -/
theorem deliver_prefix {α} (y : α → Bool) (xs : List α) : deliver y xs <+: xs := by
  induction xs with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    simp only [deliver]; split
    · exact List.prefix_cons_inj x |>.mpr ih
    · exact ⟨xs, rfl⟩

end LlmRequestResponse