/-!
# MODULE: stateless_writer
SOURCES: src/cpp/StatelessWriter.cpp
The RTPS stateless writer: construction from parameters, adding / removing reader locators,
resetting and extending the per-locator unsent lists, and the locked send loop that emits one
Data message per unsent change.

## Source semantics
* The parameter constructor copies pushMode, heartbeatPeriod, nackResponseDelay,
  nackSupressionDuration and resendDataPeriod, reserves HistorySize slots, sets
  `lastChangeSequenceNumber = 0` and `stateType = STATELESS`.
* `reader_locator_add` returns false (no change) if a locator with equal address exists; otherwise
  every change of the cache is appended to the new locator's unsent list and the locator is stored.
* `reader_locator_remove` erases the first locator equal to the argument and returns true, else false.
* `unsent_changes_reset` replaces every locator's unsent list by the whole cache, in order.
* `unsent_change_add(sn)` appends the change to every locator's unsent list.
* `unsent_changes_not_empty` holds `sendMutex` for the whole loop and releases it at the end; for
  every locator it loops `while next_unsent_change(...)`, sending a Data message with dataFlag and
  endiannessFlag set, inlineQos and key clear, reader id ENTITYID_UNKNOWN, the writer's entity id,
  the change's sequence number and payload. The loop body never removes the change from the list,
  so a non-empty unsent list is never drained.

## Form template identifiers
StatelessWriter -> stateless_writer; reader_locator -> reader_proxy_list;
unsent_changes_not_empty -> flush_unsent; sendMutex -> send_lock; MC.createMessageData -> build_data_message.
-/

namespace EinsteinOS.StatelessWriter

-- § constructor
structure Params where
  pushMode : Bool
  heartbeatPeriod : Nat
  nackResponseDelay : Nat
  nackSupressionDuration : Nat
  resendDataPeriod : Nat
  historySize : Nat

inductive StateType where
  | stateless | stateful
  deriving DecidableEq

structure Writer where
  pushMode : Bool
  heartbeatPeriod : Nat
  nackResponseDelay : Nat
  nackSupressionDuration : Nat
  resendDataPeriod : Nat
  reservedHistory : Nat
  lastChangeSequenceNumber : Nat
  stateType : StateType

/-- `StatelessWriter(WriterParams)`. -/
def Writer.create (p : Params) : Writer :=
  { pushMode := p.pushMode, heartbeatPeriod := p.heartbeatPeriod,
    nackResponseDelay := p.nackResponseDelay, nackSupressionDuration := p.nackSupressionDuration,
    resendDataPeriod := p.resendDataPeriod, reservedHistory := p.historySize,
    lastChangeSequenceNumber := 0, stateType := .stateless }

/-- The push mode is copied. -/
theorem create_pushMode (p : Params) : (Writer.create p).pushMode = p.pushMode := rfl
/-- The heartbeat period is copied. -/
theorem create_heartbeat (p : Params) :
    (Writer.create p).heartbeatPeriod = p.heartbeatPeriod := rfl
/-- The NACK response delay is copied. -/
theorem create_nackResponse (p : Params) :
    (Writer.create p).nackResponseDelay = p.nackResponseDelay := rfl
/-- The NACK suppression duration is copied. -/
theorem create_nackSupression (p : Params) :
    (Writer.create p).nackSupressionDuration = p.nackSupressionDuration := rfl
/-- The resend period is copied. -/
theorem create_resend (p : Params) : (Writer.create p).resendDataPeriod = p.resendDataPeriod := rfl
/-- The history cache reserves `HistorySize` slots. -/
theorem create_reserves_history (p : Params) :
    (Writer.create p).reservedHistory = p.historySize := rfl
/-- The last change sequence number starts at zero. -/
theorem create_last_sn_zero (p : Params) : (Writer.create p).lastChangeSequenceNumber = 0 := rfl
/-- The writer is STATELESS. -/
theorem create_is_stateless (p : Params) : (Writer.create p).stateType = .stateless := rfl

-- § reader locators
structure RL where
  loc : Nat
  unsent : List Nat

/-- `reader_locator_add`. -/
def addLocator (rls : List RL) (cache : List Nat) (a : RL) : Bool × List RL :=
  if rls.any (fun r => r.loc == a.loc) then (false, rls)
  else (true, rls ++ [{ a with unsent := a.unsent ++ cache }])

/-- A duplicate locator is rejected and nothing changes. -/
theorem add_duplicate (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = true) : addLocator rls cache a = (false, rls) := by
  simp [addLocator, h]

/-- A new locator is accepted. -/
theorem add_new_accepted (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = false) : (addLocator rls cache a).1 = true := by
  simp [addLocator, h]

/-- A new locator is appended at the end and receives the whole cache in its unsent list. -/
theorem add_new_gets_cache (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = false) :
    (addLocator rls cache a).2 = rls ++ [{ a with unsent := a.unsent ++ cache }] := by
  simp [addLocator, h]

/-- A new locator whose own list was empty gets exactly the cache contents. -/
theorem add_new_empty_gets_exactly_cache (rls : List RL) (cache : List Nat) (l : Nat)
    (h : rls.any (fun r => r.loc == l) = false) :
    (addLocator rls cache ⟨l, []⟩).2 = rls ++ [⟨l, cache⟩] := by
  simp [addLocator, h]

/-- Adding a new locator grows the list by one. -/
theorem add_new_length (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = false) :
    (addLocator rls cache a).2.length = rls.length + 1 := by
  simp [addLocator, h]

/-- `reader_locator_remove`. -/
def removeLoc : Nat → List RL → Bool × List RL
  | _, [] => (false, [])
  | s, r :: rs =>
    if r.loc = s then (true, rs)
    else ((removeLoc s rs).1, r :: (removeLoc s rs).2)

/-- Removing from no locators fails. -/
theorem remove_none (s : Nat) : removeLoc s [] = (false, []) := rfl

/-- Removing the first matching locator returns true and drops it. -/
theorem remove_head (r : RL) (rs : List RL) : removeLoc r.loc (r :: rs) = (true, rs) := by
  simp [removeLoc]

/-- A successful removal shrinks the list by one. -/
theorem remove_shrinks :
    ∀ (rls : List RL) (s : Nat),
      (removeLoc s rls).1 = true → rls.length = (removeLoc s rls).2.length + 1
  | [], s, h => by simp [removeLoc] at h
  | r :: rs, s, h => by
    by_cases hr : r.loc = s
    · simp [removeLoc, hr]
    · simp only [removeLoc, if_neg hr] at h ⊢
      have := remove_shrinks rs s h
      simp only [List.length_cons]
      omega

-- § unsent lists
/-- `unsent_changes_reset`: every locator's unsent list becomes the whole cache. -/
def resetAll (cache : List Nat) (rls : List RL) : List RL :=
  rls.map (fun r => { r with unsent := cache })

/-- Reset keeps the number of locators. -/
theorem reset_length (cache : List Nat) (rls : List RL) :
    (resetAll cache rls).length = rls.length := by
  simp [resetAll]

/-- After a reset each locator's unsent list is the cache, in order. -/
theorem reset_unsent (cache : List Nat) (rls : List RL) :
    ∀ r ∈ resetAll cache rls, r.unsent = cache := by
  intro r hr
  simp only [resetAll, List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  rfl

/-- Reset discards previous unsent content. -/
theorem reset_forgets_old (cache old : List Nat) (l : Nat) :
    resetAll cache [⟨l, old⟩] = [⟨l, cache⟩] := rfl

/-- `unsent_change_add(sn)`: append the change to every locator. -/
def addUnsent (sn : Nat) (rls : List RL) : List RL :=
  rls.map (fun r => { r with unsent := r.unsent ++ [sn] })

/-- Adding keeps the number of locators. -/
theorem addUnsent_length (sn : Nat) (rls : List RL) : (addUnsent sn rls).length = rls.length := by
  simp [addUnsent]

/-- After adding, every locator's unsent list contains the new change. -/
theorem addUnsent_contains (sn : Nat) (rls : List RL) :
    ∀ r ∈ addUnsent sn rls, sn ∈ r.unsent := by
  intro r hr
  simp only [addUnsent, List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  simp

/-- The new change is last in each unsent list. -/
theorem addUnsent_last (sn : Nat) (l : Nat) (u : List Nat) :
    addUnsent sn [⟨l, u⟩] = [⟨l, u ++ [sn]⟩] := rfl

/-- Locator addresses are preserved by adding. -/
theorem addUnsent_keeps_locators (sn : Nat) (rls : List RL) :
    (addUnsent sn rls).map RL.loc = rls.map RL.loc := by
  simp [addUnsent, Function.comp_def]

-- § send loop
/-- The Data submessage template filled by `unsent_changes_not_empty`. -/
structure DataTemplate where
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Nat

/-- `ENTITYID_UNKNOWN` modelled as 0. -/
def entityIdUnknown : Nat := 0

def template (writerEntity sn : Nat) : DataTemplate :=
  { dataFlag := true, endiannessFlag := true, inlineQosFlag := false, keyFlag := false,
    readerId := entityIdUnknown, writerId := writerEntity, writerSN := sn }

/-- The payload flag and endianness flag are set. -/
theorem template_flags_set (w sn : Nat) :
    (template w sn).dataFlag = true ∧ (template w sn).endiannessFlag = true := ⟨rfl, rfl⟩
/-- Inline QoS and key flags are clear. -/
theorem template_flags_clear (w sn : Nat) :
    (template w sn).inlineQosFlag = false ∧ (template w sn).keyFlag = false := ⟨rfl, rfl⟩
/-- The reader id is ENTITYID_UNKNOWN. -/
theorem template_reader_unknown (w sn : Nat) : (template w sn).readerId = entityIdUnknown := rfl
/-- The writer id is the writer's own entity id. -/
theorem template_writer (w sn : Nat) : (template w sn).writerId = w := rfl
/-- The sequence number is the change's. -/
theorem template_sn (w sn : Nat) : (template w sn).writerSN = sn := rfl

/-- The flag octet of the template (bit0 endianness + bit2 data) is 5. -/
theorem template_flag_octet (w sn : Nat) :
    (template w sn).endiannessFlag.toNat + 4 * (template w sn).dataFlag.toNat = 5 := rfl

/-- Loop with `fuel` iterations: the body never removes the change, so the unsent list never shrinks. -/
def drainCount : Nat → List Nat → Nat
  | 0, _ => 0
  | f + 1, u => if u.isEmpty then 0 else 1 + drainCount f u

/-- An empty unsent list sends nothing. -/
theorem drain_empty (f : Nat) : drainCount f [] = 0 := by
  cases f <;> simp [drainCount]

/-- A non-empty unsent list is never drained: every iteration sends again. -/
theorem drain_nonempty_never_finishes (u : List Nat) (hu : u.isEmpty = false) :
    ∀ f : Nat, drainCount f u = f := by
  intro f
  induction f with
  | zero => rfl
  | succ n ih =>
    have h1 : drainCount (n + 1) u = 1 + drainCount n u := by
      simp [drainCount, hu]
    rw [h1, ih]
    omega

/-- Lock events around the loop. -/
inductive Ev where
  | lock | send | unlock
  deriving DecidableEq

/-- The mutex is taken before the loop and released after it. -/
def trace (sends : Nat) : List Ev := [Ev.lock] ++ List.replicate sends Ev.send ++ [Ev.unlock]

/-- The trace starts with lock and ends with unlock, with only sends in between. -/
theorem trace_shape (n : Nat) :
    ∃ mid, trace n = [Ev.lock] ++ mid ++ [Ev.unlock] ∧ ∀ e ∈ mid, e = Ev.send :=
  ⟨List.replicate n Ev.send, rfl, fun _ he => (List.mem_replicate.mp he).2⟩

/-- With nothing to send the trace is lock, unlock. -/
theorem trace_zero : trace 0 = [Ev.lock, Ev.unlock] := rfl

/-- The trace has exactly two lock events plus one per send. -/
theorem trace_length (n : Nat) : (trace n).length = n + 2 := by
  unfold trace
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

end EinsteinOS.StatelessWriter