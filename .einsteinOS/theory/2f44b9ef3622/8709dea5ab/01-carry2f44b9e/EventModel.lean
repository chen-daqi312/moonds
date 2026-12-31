/-!
# MODULE: event_model
SOURCES: event.go
Events recorded in a conversation between agents and users: their creation by
`NewEvent`, their identity, authorship, branch, long-running tool ids, attached
actions (summarization skip, transfer, escalation, state delta) and the
`EventStream` sequence type.

## Source semantics
* `NewEvent(invocationID)` sets a fresh UUID id, the given invocation id and the
  current time; every other field starts empty.
* `LongRunningToolIDs` is only meaningful on a function-call event.
* `Author` is "user" or the agent's name; `Branch` uses `a1.a2.a3` ancestry.
* `EventAction.TransferToAgent` set (non-empty) means a transfer; `Escalate`
  means handing control upward; `SkipSummarization` means no summarizing LLM call
  (only on function-response events); `StateDelta` overwrites exactly its keys.
* `EventStream` is `iter.Seq2[*Event, error]`: the consumer may stop early, so the
  delivered events are always a prefix of the produced ones.

## Form template identifiers
Event → `Event` · NewEvent → `newEvent` (uuid, now supplied) ·
EventAction → `EventAction` · TransferToAgent → `transferTarget` ·
StateDelta / EventState → `State := String → Option Val`, `applyDelta` ·
EventStream / yield → `deliver` · LongRunningToolIDs validity → `longRunningValid` ·
event kind → `EventKind`.
-/

namespace EventModel

inductive Val where
  | str (s : String)
  | num (n : Int)
  | bool (b : Bool)
deriving DecidableEq

abbrev State := String → Option Val

structure EventAction where
  skipSummarization : Bool := false
  transferToAgent : String := ""
  escalate : Bool := false
  stateDelta : List (String × Val) := []

inductive EventKind where
  | functionCall | functionResponse | text
deriving DecidableEq

structure Event where
  id : String
  time : Nat
  invocationID : String
  longRunningToolIDs : List String
  author : String
  branch : List String
  actions : List EventAction
  kind : EventKind
  hasLLMResponse : Bool

def newEvent (invocationID uuid : String) (now : Nat) : Event :=
  { id := uuid, time := now, invocationID := invocationID, longRunningToolIDs := [],
    author := "", branch := [], actions := [], kind := .text, hasLLMResponse := false }

-- § creation

/-- `NewEvent` records the given invocation id. -/
theorem new_invocation_id (inv u : String) (t : Nat) : (newEvent inv u t).invocationID = inv := rfl

/-- `NewEvent` assigns the fresh UUID as the event id. -/
theorem new_id (inv u : String) (t : Nat) : (newEvent inv u t).id = u := rfl

/-- `NewEvent` stamps the event with the current time. -/
theorem new_time (inv u : String) (t : Nat) : (newEvent inv u t).time = t := rfl

/-- Two events made from distinct UUIDs have distinct ids. -/
theorem new_ids_distinct (inv₁ inv₂ u₁ u₂ : String) (t₁ t₂ : Nat) (h : u₁ ≠ u₂) :
    (newEvent inv₁ u₁ t₁).id ≠ (newEvent inv₂ u₂ t₂).id := h

/-- A new event carries no actions, no author, no branch, no long-running ids and no response yet. -/
theorem new_empty (inv u : String) (t : Nat) :
    (newEvent inv u t).actions = [] ∧ (newEvent inv u t).author = "" ∧
    (newEvent inv u t).branch = [] ∧ (newEvent inv u t).longRunningToolIDs = [] ∧
    (newEvent inv u t).hasLLMResponse = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- § event fields

/-- `LongRunningToolIDs` is only valid for a function call event. -/
def longRunningValid (e : Event) : Prop :=
  e.longRunningToolIDs ≠ [] → e.kind = .functionCall

/-- A new event trivially satisfies the long-running-id validity rule. -/
theorem new_longRunning_valid (inv u : String) (t : Nat) : longRunningValid (newEvent inv u t) :=
  fun h => absurd rfl h

/-- A non-function-call event with long-running ids violates the rule. -/
theorem longRunning_requires_call (e : Event) (h1 : e.longRunningToolIDs ≠ [])
    (h2 : e.kind ≠ .functionCall) : ¬ longRunningValid e := fun hv => h2 (hv h1)

/-- The author is either "user" or the name of the appending agent. -/
def authorValid (agents : List String) (e : Event) : Prop :=
  e.author = "user" ∨ e.author ∈ agents

/-- An event authored by a known agent is valid. -/
theorem author_agent (agents : List String) (e : Event) (h : e.author ∈ agents) :
    authorValid agents e := Or.inr h

/-- The event branch `agent_1.agent_2.agent_3` contains its parent's branch as a prefix. -/
theorem branch_parent (b : List String) (a : String) : b <+: b ++ [a] := ⟨[a], rfl⟩

-- § event actions

def EventAction.transferTarget (a : EventAction) : Option String :=
  if a.transferToAgent = "" then none else some a.transferToAgent

/-- If `TransferToAgent` is set, the event transfers to that agent. -/
theorem transfer_set (a : EventAction) (h : a.transferToAgent ≠ "") :
    a.transferTarget = some a.transferToAgent := by simp [EventAction.transferTarget, h]

/-- An unset `TransferToAgent` means no transfer. -/
theorem transfer_unset (a : EventAction) (h : a.transferToAgent = "") :
    a.transferTarget = none := by simp [EventAction.transferTarget, h]

/-- The zero `EventAction` neither skips summarization, transfers, escalates nor changes state. -/
theorem default_action :
    ({} : EventAction).skipSummarization = false ∧ ({} : EventAction).transferTarget = none ∧
    ({} : EventAction).escalate = false ∧ ({} : EventAction).stateDelta = [] := by
  simp [EventAction.transferTarget]

/-- Whether the model is called to summarize a function response. -/
def summarize (e : Event) (a : EventAction) : Bool :=
  e.kind == .functionResponse && !a.skipSummarization

/-- `SkipSummarization` prevents the summarizing model call. -/
theorem skip_summarization (e : Event) (a : EventAction) (h : a.skipSummarization = true) :
    summarize e a = false := by simp [summarize, h]

/-- `SkipSummarization` only matters for function response events. -/
theorem summarize_only_response (e : Event) (a : EventAction) (h : e.kind ≠ .functionResponse) :
    summarize e a = false := by simp [summarize, h]

/-- The escalation flag of an action is exactly what the agent set. -/
theorem escalate_flag (b : Bool) : ({ escalate := b } : EventAction).escalate = b := rfl

def applyDelta (st : State) : List (String × Val) → State
  | [] => st
  | (k, v) :: d => fun x => if x = k then some v else applyDelta st d x

/-- A state delta overwrites the keys it lists (the first listing wins). -/
theorem delta_sets (st : State) (k : String) (v : Val) (d) :
    applyDelta st ((k, v) :: d) k = some v := by simp [applyDelta]

/-- A state delta leaves keys it does not mention unchanged. -/
theorem delta_preserves (st : State) (d : List (String × Val)) (x : String)
    (h : ∀ p ∈ d, p.1 ≠ x) : applyDelta st d x = st x := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨k, v⟩ := p
    have hk : x ≠ k := fun e => h (k, v) (by simp) e.symm
    simp [applyDelta, hk, ih (fun q hq => h q (by simp [hq]))]

/-- An empty state delta is the identity. -/
theorem delta_empty (st : State) : applyDelta st [] = st := rfl

-- § event stream

/-- Deliver produced items to a `yield` that may stop early. -/
def deliver {α} (yield : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if yield x then x :: deliver yield xs else [x]

/-- The consumer of an `EventStream` sees a prefix of the produced events. -/
theorem deliver_prefix {α} (y : α → Bool) (xs : List α) : deliver y xs <+: xs := by
  induction xs with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    simp only [deliver]; split
    · exact List.prefix_cons_inj x |>.mpr ih
    · exact ⟨xs, rfl⟩

/-- A consumer that never stops receives every event. -/
theorem deliver_all {α} (xs : List α) : deliver (fun _ => true) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [deliver, ih]

end EventModel