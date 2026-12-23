/-!
# MODULE: tool_context
SOURCES: tool.go
The `ToolContext` handed to a tool call (invocation context, function call id,
event actions) and the `Tool` interface whose `ProcessRequest` prepares the
outgoing LLM request (declaring the tool, preprocessing).

## Source semantics
* `FunctionCallID` is the id the LLM returned for the call, or one ADK assigns if
  the LLM returned none; it maps the function response back to its call.
* `EventActions` collects the actions taken during this tool call.
* A tool exposes `Name()`, `Description()` and `ProcessRequest(ctx, tc, req)`; a
  declaring tool adds itself to the request; an error aborts request preparation.

## Form template identifiers
ToolContext → `ToolContext` · FunctionCallID assignment → `assignCallID` ·
response→call mapping → `List.lookup` on (id, call) · EventActions →
`ToolContext.actions` / `addAction` · Tool → `Tool` · ProcessRequest → `Tool.process` ·
applying all tools to a request → `processAll` · LLMRequest → `Req` ·
"add this tool" use case → `declaringTool`.
-/

namespace ToolContext

structure Req where
  tools : List String
  instructions : List String

structure Action where
  skipSummarization : Bool
  transferToAgent : String

structure ToolContext where
  invocationID : String
  functionCallID : String
  actions : List Action

def assignCallID (fromLLM : Option String) (fresh : String) : String :=
  match fromLLM with
  | some id => if id = "" then fresh else id
  | none => fresh

def ToolContext.addAction (tc : ToolContext) (a : Action) : ToolContext :=
  { tc with actions := tc.actions ++ [a] }

structure Tool where
  name : String
  description : String
  process : ToolContext → Req → Except String Req

def processAll (tc : ToolContext) : List Tool → Req → Except String Req
  | [], r => .ok r
  | t :: ts, r => match t.process tc r with
    | .error e => .error e
    | .ok r' => processAll tc ts r'

def declaringTool (n d : String) : Tool :=
  { name := n, description := d, process := fun _ r => .ok { r with tools := r.tools ++ [n] } }

-- § function call id

/-- If the LLM returned an id, the tool call keeps that id. -/
theorem llm_id_kept (id fresh : String) (h : id ≠ "") : assignCallID (some id) fresh = id := by
  simp [assignCallID, h]

/-- If the LLM did not return an id, ADK assigns one. -/
theorem adk_assigns_id (fresh : String) : assignCallID none fresh = fresh := rfl

/-- An empty id from the LLM counts as missing and is replaced. -/
theorem empty_id_replaced (fresh : String) : assignCallID (some "") fresh = fresh := by
  simp [assignCallID]

/-- The call id maps the function response back to its original call when ids are distinct. -/
theorem response_maps_to_call {β} (calls : List (String × β)) (id : String) (c : β)
    (hn : (calls.map Prod.fst).Nodup) (hm : (id, c) ∈ calls) : calls.lookup id = some c := by
  induction calls with
  | nil => cases hm
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with h | h
    · cases h; simp [List.lookup]
    · have hk : id ≠ k := by
        intro e; subst e; exact hn.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
      have : (id == k) = false := by simpa using hk
      simp [List.lookup, this, ih hn.2 h]

-- § event actions

/-- Actions taken by the tool call are recorded in order. -/
theorem actions_recorded (tc : ToolContext) (a : Action) :
    (tc.addAction a).actions = tc.actions ++ [a] := rfl

/-- Recording an action keeps the call id and invocation. -/
theorem actions_keep_ids (tc : ToolContext) (a : Action) :
    (tc.addAction a).functionCallID = tc.functionCallID ∧
    (tc.addAction a).invocationID = tc.invocationID := ⟨rfl, rfl⟩

-- § ProcessRequest

/-- `Name()` and `Description()` return the declared values. -/
theorem tool_accessors (n d : String) :
    (declaringTool n d).name = n ∧ (declaringTool n d).description = d := ⟨rfl, rfl⟩

/-- Use case "adding this tool to the LLM request": the tool appears in the request. -/
theorem declaring_adds (n d : String) (tc : ToolContext) (r r' : Req)
    (h : (declaringTool n d).process tc r = .ok r') : n ∈ r'.tools := by
  simp [declaringTool] at h; subst h; simp

/-- Use case "preprocess the request": a tool's output request is what later tools receive. -/
theorem process_chain (tc : ToolContext) (t : Tool) (ts : List Tool) (r r' : Req)
    (h : t.process tc r = .ok r') : processAll tc (t :: ts) r = processAll tc ts r' := by
  simp [processAll, h]

/-- An error returned by `ProcessRequest` aborts the preparation of the request. -/
theorem process_error_aborts (tc : ToolContext) (t : Tool) (ts : List Tool) (r : Req) (e : String)
    (h : t.process tc r = .error e) : processAll tc (t :: ts) r = .error e := by
  simp [processAll, h]

/-- With no tools the request is sent unchanged. -/
theorem process_none (tc : ToolContext) (r : Req) : processAll tc [] r = .ok r := rfl

/-- Declaring tools never remove tools already in the request. -/
theorem declaring_monotone (n d : String) (tc : ToolContext) (r : Req) (x : String)
    (hx : x ∈ r.tools) : ∃ r', (declaringTool n d).process tc r = .ok r' ∧ x ∈ r'.tools :=
  ⟨_, rfl, by simp [hx]⟩

end ToolContext