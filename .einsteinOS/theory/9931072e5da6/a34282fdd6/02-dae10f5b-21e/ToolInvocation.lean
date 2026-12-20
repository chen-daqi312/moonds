/-!
# MODULE: tool_invocation
SOURCES: tool.go
The tool interface (`Name`, `Description`, `ProcessRequest`) and the per-call tool context
(invocation, function call id, event actions), including how function call ids are assigned
and how a function response is matched back to its call.

## Source semantics
* A `ToolContext` belongs to one invocation and one function call.
* `FunctionCallID` is the id the LLM returned for the call; when the LLM returned none, ADK
  assigns one. The id maps a function response back to the original call, so ids within one
  LLM response must be unique; ids the LLM did supply are never rewritten.
* `ProcessRequest(ctx, tc, req)` transforms the outgoing LLM request (e.g. adds the tool's
  declaration) or fails with an error; a failure leaves no partially modified request.

## Form template identifiers
ToolContext → ToolContext; Tool → ToolIface; ProcessRequest → ToolIface.processRequest;
FunctionCallID assignment → assignIds; response → call matching → resolve;
"adding this tool to the LLM request" → declareTool.
-/

namespace EinsteinOS.Adk.Tool

abbrev Err := String

/-- An outgoing LLM request, abstracted by its tool declarations and instructions. -/
structure LLMRequest where
  tools : List String := []
  instructions : List String := []

/-- An event action, abstracted (see `conversation_event`). -/
structure EventAction where
  transferToAgent : String := ""
  skipSummarization : Bool := false

-- § ToolContext

/-- `ToolContext`; the invocation context is abstracted by its invocation id. -/
structure ToolContext where
  invocationID : String
  functionCallID : String
  eventActions : List EventAction := []

/-- A fresh tool context for a call records no event actions yet. -/
def ToolContext.forCall (inv callId : String) : ToolContext := ⟨inv, callId, []⟩

/-- "The invocation context of the tool call." -/
theorem forCall_invocation (i c : String) : (ToolContext.forCall i c).invocationID = i := rfl

/-- "The function call id of the current tool call." -/
theorem forCall_callId (i c : String) : (ToolContext.forCall i c).functionCallID = c := rfl

/-- "The event actions of the current tool call": a fresh context has none. -/
theorem forCall_no_actions (i c : String) : (ToolContext.forCall i c).eventActions = [] := rfl

/-- Recording an action appends it to the call's event actions. -/
def ToolContext.record (tc : ToolContext) (a : EventAction) : ToolContext :=
  { tc with eventActions := tc.eventActions ++ [a] }

theorem record_keeps_ids (tc : ToolContext) (a : EventAction) :
    (tc.record a).functionCallID = tc.functionCallID ∧
    (tc.record a).invocationID = tc.invocationID := ⟨rfl, rfl⟩

theorem record_length (tc : ToolContext) (a : EventAction) :
    (tc.record a).eventActions.length = tc.eventActions.length + 1 := by
  simp [ToolContext.record]

-- § Function call ids

/-- A function call from the LLM; `id = ""` means the LLM did not return one. -/
structure Call where
  id : String
  name : String
  deriving DecidableEq

/-- "If LLM didn't return an id, ADK will assign one": the `i`-th call gets `gen i`. -/
def assignIds (gen : Nat → String) : Nat → List Call → List Call
  | _, [] => []
  | i, c :: cs => (if c.id = "" then { c with id := gen i } else c) :: assignIds gen (i + 1) cs

theorem assignIds_length (gen : Nat → String) (i : Nat) (cs : List Call) :
    (assignIds gen i cs).length = cs.length := by
  induction cs generalizing i <;> simp [assignIds, *]

/-- Assignment never changes which function is called. -/
theorem assignIds_names (gen : Nat → String) (i : Nat) (cs : List Call) :
    (assignIds gen i cs).map Call.name = cs.map Call.name := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp only [assignIds, List.map]; split <;> simp [ih]

/-- "This id was returned in the function call event from LLM": an id the LLM supplied is kept. -/
theorem assignIds_keeps (gen : Nat → String) (i : Nat) (c : Call) (cs : List Call) (h : c.id ≠ "") :
    (assignIds gen i (c :: cs)).head? = some c := by
  simp [assignIds, h]

/-- A call without an id gets the generated one. -/
theorem assignIds_fills (gen : Nat → String) (i : Nat) (c : Call) (cs : List Call) (h : c.id = "") :
    (assignIds gen i (c :: cs)).head? = some { c with id := gen i } := by
  simp [assignIds, h]

/-- If the generator never produces `""`, every call ends up with an id. -/
theorem assignIds_all_have_id (gen : Nat → String) (hg : ∀ n, gen n ≠ "") (i : Nat) (cs : List Call) :
    ∀ c ∈ assignIds gen i cs, c.id ≠ "" := by
  induction cs generalizing i with
  | nil => simp [assignIds]
  | cons c cs ih =>
    intro x hx
    simp only [assignIds, List.mem_cons] at hx
    rcases hx with rfl | hx
    · split
      · exact hg i
      · assumption
    · exact ih (i + 1) x hx

-- § Matching responses to calls

/-- A function response, carrying the id of the call it answers. -/
structure Response where
  callId : String
  result : String

/-- The response a tool produces for a call. -/
def respond (c : Call) (result : String) : Response := ⟨c.id, result⟩

/-- "This id is used to map function call response to the original function call." -/
def resolve (calls : List Call) (r : Response) : Option Call :=
  calls.find? (fun c => c.id == r.callId)

/-- With unique ids, every response resolves to exactly the call it was produced for. -/
theorem resolve_respond (calls : List Call) (hu : (calls.map Call.id).Nodup) (c : Call)
    (hc : c ∈ calls) (res : String) : resolve calls (respond c res) = some c := by
  unfold resolve respond
  induction calls with
  | nil => simp at hc
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have hne : x.id ≠ c.id := by
        intro h; apply hu.1; rw [h]; exact List.mem_map_of_mem hc
      simp [hne, ih hu.2 hc]

/-- A response whose id matches no call resolves to nothing. -/
theorem resolve_unknown (calls : List Call) (r : Response) (h : ∀ c ∈ calls, c.id ≠ r.callId) :
    resolve calls r = none := by
  unfold resolve
  rw [List.find?_eq_none]
  intro c hc; simpa using h c hc

/-- Why uniqueness matters: with a duplicated id, the later call is shadowed. -/
theorem resolve_duplicate_shadows (a b : Call) (h : a.id = b.id) (res : String) :
    resolve [a, b] (respond b res) = some a := by
  simp [resolve, respond, h]

-- § Tool interface

/-- `Tool`: name, description, and `ProcessRequest`. -/
structure ToolIface where
  name : String
  description : String
  processRequest : ToolContext → LLMRequest → Except Err LLMRequest

/-- "Adding this tool to the LLM request": the reference `ProcessRequest`. -/
def declareTool (name : String) (_tc : ToolContext) (req : LLMRequest) : Except Err LLMRequest :=
  if name ∈ req.tools then .ok req else .ok { req with tools := req.tools ++ [name] }

/-- After processing, the tool is declared in the request. -/
theorem declareTool_declares (n : String) (tc : ToolContext) (req req' : LLMRequest)
    (h : declareTool n tc req = .ok req') : n ∈ req'.tools := by
  unfold declareTool at h
  split at h <;> simp at h <;> subst h <;> simp_all

/-- Declaration keeps every earlier tool and all instructions ("preprocess" without loss). -/
theorem declareTool_preserves (n : String) (tc : ToolContext) (req req' : LLMRequest)
    (h : declareTool n tc req = .ok req') :
    (∀ t ∈ req.tools, t ∈ req'.tools) ∧ req'.instructions = req.instructions := by
  unfold declareTool at h
  split at h <;> simp at h <;> subst h <;> simp_all

/-- Declaring the same tool twice is the same as declaring it once. -/
theorem declareTool_idempotent (n : String) (tc : ToolContext) (req req' : LLMRequest)
    (h : declareTool n tc req = .ok req') : declareTool n tc req' = .ok req' := by
  have := declareTool_declares n tc req req' h
  simp [declareTool, this]

/-- Several tools process the request in order; the first error aborts with no request. -/
def processAll (ts : List ToolIface) (tc : ToolContext) (req : LLMRequest) : Except Err LLMRequest :=
  ts.foldlM (fun r t => t.processRequest tc r) req

theorem processAll_nil (tc : ToolContext) (req : LLMRequest) : processAll [] tc req = .ok req := rfl

theorem processAll_error (t : ToolIface) (ts : List ToolIface) (tc : ToolContext) (req : LLMRequest)
    (e : Err) (h : t.processRequest tc req = .error e) : processAll (t :: ts) tc req = .error e := by
  simp [processAll, List.foldlM, h]; rfl

end EinsteinOS.Adk.Tool
