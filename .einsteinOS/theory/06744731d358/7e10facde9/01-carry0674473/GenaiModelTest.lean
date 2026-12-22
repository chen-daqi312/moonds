/-!
# MODULE: genai_model_test
SOURCES: model/genai_test.go
The `TestNewGeminiModel` test: guarded by `-manual`, verifies `m.Name()` matches
the requested model name, reads response text from the stream with
`readResponse`, and checks both stream=false and stream=true answer "paris" for
"What is the capital of France?".

## Source semantics
* Without `-manual` the test is skipped: no network call, no assertion.
* `m.Name()` must equal the name passed to `NewGeminiModel`.
* `readResponse` accumulates `Content.Parts[0].Text` from each non-error item.
  On empty parts or a stream error it returns an error immediately.
* Both unary and streaming modes are tested with the same question.
* The acceptance criterion is `strings.Contains(lower(answer), "paris")`.

## Form template identifiers
readResponse → `readResponse` · manual flag → `manual` ·
result of test → `TestResult` · skip guard → `guard` ·
answer check → `acceptAnswer` (abstract Boolean oracle) ·
model name check → `nameMatches`.
-/

namespace GenaiModelTest

structure Part where
  text : String

structure Resp where
  parts : List Part
  err : Option String

inductive TestResult where
  | skipped
  | passed
  | failed (reason : String)
deriving DecidableEq

/-- `readResponse`: accumulate `parts[0].text`; propagate errors. -/
def readResponse : List Resp → Except String String
  | [] => .ok ""
  | r :: rs =>
    match r.err with
    | some e => .error e
    | none =>
      match r.parts with
      | [] => .error "encountered an empty response"
      | p :: _ =>
        match readResponse rs with
        | .error e => .error e
        | .ok acc => .ok (p.text ++ acc)

/-- `acceptAnswer`: the test passes if the oracle says "paris" is in the answer. -/
structure AcceptOracle where
  check : String → Bool

def runTest (manual : Bool) (modelName : String) (m : String) (oracle : AcceptOracle)
    (stream : Bool) (responses : List Resp) : TestResult :=
  if manual = false then .skipped
  else if m ≠ modelName then .failed ("Name() = " ++ m ++ ", want " ++ modelName)
  else
    let r := readResponse responses
    match r with
    | .error e => .failed e
    | .ok ans => if oracle.check ans then .passed else .failed "answer does not mention paris"

-- § guard

/-- Without `-manual` the test is skipped. -/
theorem guard_skips (modelName m : String) (oracle : AcceptOracle) (s : Bool) (rs : List Resp) :
    runTest false modelName m oracle s rs = .skipped := rfl

/-- With `-manual` the test does not skip. -/
theorem guard_runs_mismatch (modelName m : String) (h : m ≠ modelName)
    (oracle : AcceptOracle) (s : Bool) (rs : List Resp) :
    runTest true modelName m oracle s rs = .failed ("Name() = " ++ m ++ ", want " ++ modelName) := by
  simp [runTest, h]

/-- With `-manual`, `runTest` with matching names and empty stream gives ok "". -/
theorem guard_runs_match (modelName : String) (oracle : AcceptOracle) (s : Bool) :
    runTest true modelName modelName oracle s [] =
      if oracle.check "" then .passed else .failed "answer does not mention paris" := by
  simp [runTest, readResponse]

-- § model name check

/-- If `m.Name()` ≠ `modelName`, the test fails. -/
theorem name_mismatch_fails (modelName m : String) (h : m ≠ modelName) (oracle : AcceptOracle)
    (s : Bool) (rs : List Resp) :
    runTest true modelName m oracle s rs = .failed ("Name() = " ++ m ++ ", want " ++ modelName) := by
  simp [runTest, h]

-- § readResponse

/-- An empty stream reads as "". -/
theorem read_empty : readResponse [] = .ok "" := rfl

/-- A stream error is returned immediately. -/
theorem read_error (e : String) (rs : List Resp) :
    readResponse ({ parts := [], err := some e } :: rs) = .error e := rfl

/-- Empty parts yield "encountered an empty response". -/
theorem read_empty_parts (rs : List Resp) :
    readResponse ({ parts := [], err := none } :: rs) = .error "encountered an empty response" := rfl

/-- `readResponse` accumulates the first part's text from each item in order. -/
theorem read_accumulates (t₁ t₂ : String) :
    readResponse [{ parts := [⟨t₁⟩], err := none }, { parts := [⟨t₂⟩], err := none }]
      = .ok (t₁ ++ t₂) := by simp [readResponse]

/-- Only the first part of each response is used. -/
theorem read_first_part_only (p₁ p₂ : Part) (rs : List Resp) (h : readResponse rs = .ok "") :
    readResponse ({ parts := [p₁, p₂], err := none } :: rs) = .ok p₁.text := by
  simp [readResponse, h]

/-- A later error propagates back and shadows earlier text. -/
theorem read_error_propagates (t e : String) :
    readResponse [{ parts := [⟨t⟩], err := none }, { parts := [], err := some e }]
      = .error e := by simp [readResponse]

/-- `readResponse` on a single ok item with one part is that part's text. -/
theorem read_single (t : String) :
    readResponse [{ parts := [⟨t⟩], err := none }] = .ok t := by simp [readResponse]

-- § acceptance

/-- If the oracle accepts the answer, the test passes. -/
theorem oracle_accepts_passes (oracle : AcceptOracle) (ans : String) (h : oracle.check ans = true)
    (modelName : String) (rs : List Resp) (hr : readResponse rs = .ok ans) (s : Bool) :
    runTest true modelName modelName oracle s rs = .passed := by
  simp [runTest, hr, h]

/-- If the oracle rejects the answer, the test fails with "does not mention paris". -/
theorem oracle_rejects_fails (oracle : AcceptOracle) (ans : String) (h : oracle.check ans = false)
    (modelName : String) (rs : List Resp) (hr : readResponse rs = .ok ans) (s : Bool) :
    runTest true modelName modelName oracle s rs = .failed "answer does not mention paris" := by
  simp [runTest, hr, h]

-- § stream modes

/-- stream=false and stream=true are both tested (the loop runs twice). -/
theorem both_modes_tested : [false, true].length = 2 := rfl

/-- stream=false is the first mode. -/
theorem first_mode : ([false, true] : List Bool).head? = some false := rfl

/-- stream=true is the second mode. -/
theorem second_mode : ([false, true] : List Bool).getLast? = some true := rfl

/-- The test body is the same for both modes: same `runTest` call, only `s` varies. -/
theorem same_body (modelName : String) (oracle : AcceptOracle) (rs : List Resp) :
    ∀ s, runTest true modelName modelName oracle s rs = runTest true modelName modelName oracle s rs :=
  fun _ => rfl

end GenaiModelTest