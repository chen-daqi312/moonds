/-!
# MODULE: conversation_event
SOURCES: event.go
Events recorded in a conversation between agents and users, the actions an agent attaches
to an event (transfer, escalate, skip summarization, state delta), and the event stream type.

## Source semantics
* `NewEvent(invocationID)` sets exactly `ID` (fresh uuid), `InvocationID` and `Time` (now);
  every other field is at its zero value.
* `LongRunningToolIDs` is only meaningful on a function-call event.
* `Branch` has the dotted parent/child format; an event is visible to an agent iff the event's
  branch is a prefix of the agent's branch, so peer sub-agents do not see each other's events.
* `EventAction.TransferToAgent == ""` means no transfer; `SkipSummarization` suppresses the
  summarizing LLM call after a function response; `StateDelta` is a key/value update whose
  entries override the session state.
* `EventStream = iter.Seq2[*Event, error]`: a sequence of (event, error) pairs.

## Form template identifiers
Event → Event; NewEvent → newEvent; EventAction → EventAction; EventState → EventState;
EventAction.StateDelta → applyDelta; EventStream → EventStream; Branch → Branch.
-/

namespace EinsteinOS.Adk.Event

/-- Go `error`, abstracted. -/
abbrev Err := String
/-- `time.Time`, abstracted as a monotone tick. -/
abbrev Time := Nat
/-- Dynamic `any` values of state maps, abstracted. -/
abbrev Val := String
/-- Branch path `agent_1.agent_2.agent_3`. -/
abbrev Branch := List String

-- § EventAction

/-- `EventAction`. -/
structure EventAction where
  skipSummarization : Bool := false
  transferToAgent : String := ""
  escalate : Bool := false
  stateDelta : List (String × Val) := []

/-- "If set, the event transfers to the specified agent": the empty string means unset. -/
def EventAction.transferTarget (a : EventAction) : Option String :=
  if a.transferToAgent = "" then none else some a.transferToAgent

theorem transferTarget_none_iff (a : EventAction) :
    a.transferTarget = none ↔ a.transferToAgent = "" := by
  unfold EventAction.transferTarget; split <;> simp_all

theorem transferTarget_some (a : EventAction) (h : a.transferToAgent ≠ "") :
    a.transferTarget = some a.transferToAgent := by
  simp [EventAction.transferTarget, h]

/-- "If true, it won't call model to summarize function response. Only valid for function
response event." -/
def needsSummarization (isFunctionResponse : Bool) (a : EventAction) : Bool :=
  isFunctionResponse && !a.skipSummarization

theorem skip_no_summary (a : EventAction) (h : a.skipSummarization = true) (r : Bool) :
    needsSummarization r a = false := by simp [needsSummarization, h]

/-- The flag has no effect on events that are not function responses. -/
theorem skip_only_function_response (a : EventAction) : needsSummarization false a = false := rfl

/-- A function response without the flag is summarized. -/
theorem function_response_summarized (a : EventAction) (h : a.skipSummarization = false) :
    needsSummarization true a = true := by simp [needsSummarization, h]

/-- "The agent is escalating to a higher level agent." -/
def EventAction.escalates (a : EventAction) : Bool := a.escalate

theorem default_action_inert :
    ({} : EventAction).transferTarget = none ∧ ({} : EventAction).escalates = false ∧
    ({} : EventAction).skipSummarization = false ∧ ({} : EventAction).stateDelta = [] := by
  decide

-- § EventState and StateDelta

/-- `EventState map[string]any` as an association function. -/
abbrev EventState := String → Option Val

/-- Applying `StateDelta`: each delta entry overrides the previous value of its key. -/
def applyDelta (s : EventState) : List (String × Val) → EventState
  | [] => s
  | (k, v) :: d => applyDelta (fun x => if x = k then some v else s x) d

/-- Keys outside the delta are untouched. -/
theorem applyDelta_other (s : EventState) (d : List (String × Val)) (k : String)
    (h : ∀ p ∈ d, p.1 ≠ k) : applyDelta s d k = s k := by
  induction d generalizing s with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨k', v⟩ := p
    simp at h
    simp only [applyDelta]
    rw [ih _ (fun p hp => h.2 p.1 p.2 hp)]
    simp [Ne.symm h.1]

/-- The last write in the delta for a key wins. -/
theorem applyDelta_last (s : EventState) (d : List (String × Val)) (k : String) (v : Val)
    (h : ∀ p ∈ d, p.1 ≠ k) : applyDelta s ((k, v) :: d) k = some v := by
  simp only [applyDelta]
  rw [applyDelta_other _ _ _ h]
  simp

/-- An empty delta leaves the state unchanged. -/
theorem applyDelta_nil (s : EventState) : applyDelta s [] = s := rfl

-- § Event

/-- An LLM response, abstracted by its content and whether it is a function call. -/
structure LLMResp where
  content : String
  isFunctionCall : Bool

/-- `Event`. -/
structure Event where
  id : String
  time : Time
  invocationID : String
  longRunningToolIDs : List String := []
  author : String := ""
  branch : Branch := []
  actions : List EventAction := []
  llmResponse : Option LLMResp := none

/-- `NewEvent(invocationID)` given the fresh uuid and the current time. -/
def newEvent (uuid : String) (now : Time) (invocationID : String) : Event :=
  { id := uuid, invocationID := invocationID, time := now }

/-- "NewEvent creates a new event" carrying a fresh id, the invocation id and the time. -/
theorem newEvent_sets (u : String) (t : Time) (i : String) :
    (newEvent u t i).id = u ∧ (newEvent u t i).invocationID = i ∧ (newEvent u t i).time = t :=
  ⟨rfl, rfl, rfl⟩

/-- Every other field of a new event is at its zero value. -/
theorem newEvent_zero (u : String) (t : Time) (i : String) :
    (newEvent u t i).longRunningToolIDs = [] ∧ (newEvent u t i).author = "" ∧
    (newEvent u t i).branch = [] ∧ (newEvent u t i).actions = [] ∧
    (newEvent u t i).llmResponse = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Distinct uuids yield distinct event ids. -/
theorem newEvent_id_injective (u v : String) (t t' : Time) (i i' : String)
    (h : (newEvent u t i).id = (newEvent v t' i').id) : u = v := h

/-- "Only valid for function call event": an event is well-formed iff it lists long-running
tool ids only when it carries a function call. -/
def Event.wellFormed (e : Event) : Prop :=
  e.longRunningToolIDs ≠ [] → ∃ r, e.llmResponse = some r ∧ r.isFunctionCall = true

/-- A freshly created event is well-formed. -/
theorem newEvent_wellFormed (u : String) (t : Time) (i : String) : (newEvent u t i).wellFormed := by
  intro h; exact absurd rfl h

/-- "Agent client will know from this field about which function call is long running." -/
def Event.isLongRunning (e : Event) (callId : String) : Bool := e.longRunningToolIDs.contains callId

theorem isLongRunning_iff (e : Event) (c : String) :
    e.isLongRunning c = true ↔ c ∈ e.longRunningToolIDs := by
  simp [Event.isLongRunning]

/-- "User or the name of the agent, indicating who appended the event to the session." -/
inductive Author
  | user
  | agent (name : String)
  deriving DecidableEq

def Author.ofString (s : String) : Author := if s = "user" then .user else .agent s

def Author.toString : Author → String
  | .user => "user"
  | .agent n => n

/-- The author string round-trips (including the literal `user`). -/
theorem author_roundtrip (s : String) : (Author.ofString s).toString = s := by
  unfold Author.ofString; split <;> simp_all [Author.toString]

/-- An event is visible to an agent iff the event's branch is a prefix of the agent's. -/
def Event.visibleTo (e : Event) (viewer : Branch) : Prop := e.branch <+: viewer

/-- "Branch is used when multiple sub-agent shouldn't see their peer agents' conversation
history." -/
theorem peer_events_hidden (e : Event) (p : Branch) (a b : String) (hab : a ≠ b)
    (he : e.branch = p ++ [a]) : ¬ e.visibleTo (p ++ [b]) := by
  intro h
  unfold Event.visibleTo at h
  rw [he] at h
  have := List.IsPrefix.eq_of_length h (by simp)
  simp at this
  exact hab this

/-- "agent_1 is the parent of agent_2": a parent's events are visible to its children. -/
theorem parent_events_visible (e : Event) (p : Branch) (a : String) (he : e.branch = p) :
    e.visibleTo (p ++ [a]) := by
  unfold Event.visibleTo; rw [he]; exact List.prefix_append _ _

/-- Root-branch events (empty branch) are visible to everyone. -/
theorem root_events_visible (e : Event) (h : e.branch = []) (v : Branch) : e.visibleTo v := by
  unfold Event.visibleTo; rw [h]; exact List.nil_prefix

/-- "The actions taken by the agent": the transfer requested by an event is the first set
`TransferToAgent` among its actions. -/
def Event.transfer (e : Event) : Option String := e.actions.findSome? EventAction.transferTarget

theorem new_event_no_transfer (u : String) (t : Time) (i : String) :
    (newEvent u t i).transfer = none := rfl

-- § EventStream

/-- `EventStream = iter.Seq2[*Event, error]`: what a consumer observes. -/
abbrev EventStream := List (Option Event × Option Err)

/-- The events a consumer collects from a stream, skipping error-only items. -/
def EventStream.events (s : EventStream) : List Event := s.filterMap (·.1)

theorem events_append (a b : EventStream) :
    EventStream.events (a ++ b) = a.events ++ b.events := by
  simp [EventStream.events]

theorem events_length_le (s : EventStream) : s.events.length ≤ s.length := by
  simpa [EventStream.events] using List.length_filterMap_le _ s

end EinsteinOS.Adk.Event
