/-!
# MODULE: stateless_writer_reader_locators
SOURCES: src/cpp/StatelessWriter.cpp
A best-effort RTPS writer that keeps a list of reader locators, each with a queue of
unsent cache changes, and flushes every queue as DATA submessages under the send mutex.

## Source semantics
[S1] `init` copies the push mode, the four timing parameters, and both locator lists from the parameters, sets the last sequence number to 0, marks the writer STATELESS, and starts with an empty cache.
[S2] `reader_locator_add` refuses (returns false, no change) a locator already present.
[S3] Otherwise it appends every cache change to the new locator's unsent queue (after what it already held), appends the locator, and returns true.
[S4] Locators stay unique: no two reader locators share a locator address.
[S5] `reader_locator_remove` erases the matching locator and returns true; if none matches it returns false and changes nothing.
[S6] Flushing (`unsent_changes_not_empty`) sends, for each reader locator in order, each of its unsent changes in queue order, to that locator.
[S7] After a flush every unsent queue is empty, the set of locators is unchanged, and a second flush sends nothing.
[S8] `unsent_changes_reset` refills every queue with the whole cache and flushes, so every locator receives every cached change.
[S9] `unsent_change_add(sn)` looks the change up in the cache, queues it on every locator and flushes, so every locator receives it; if the change is absent nothing is queued (the C++ source reads an uninitialized pointer there; the port must check).
[S10] Each DATA submessage has data flag and endianness flag set, inline-QoS and key flags clear, reader id ENTITYID_UNKNOWN, writer id equal to the writer's entity id, and sequence number equal to the change's.

## Form template identifiers
StatelessWriter → W; ReaderLocator → RL; ReaderLocator::locator → RL.loc;
unsent_changes → RL.unsent; writer_cache.changes → W.cache; sendSync(msg, loc) → entry of W.sent;
reader_locator_add → rlAdd; reader_locator_remove → rlRemove; unsent_changes_not_empty → flush;
unsent_changes_reset → reset; unsent_change_add → changeAdd; SubmsgData_t → DataSubmsg;
WriterParams_t → Params; init → initW.
-/

namespace StatelessWriterReaderLocators

abbrev Loc := Nat
abbrev SN := Nat

structure RL where
  loc : Loc
  unsent : List SN
  deriving DecidableEq, Repr

structure W where
  cache : List SN
  rls : List RL
  sent : List (Loc × SN)
  deriving Repr

structure Params where
  pushMode : Bool
  heartbeat : Nat
  nackResponse : Nat
  nackSuppression : Nat
  resend : Nat
  historySize : Nat
  ucast : List Loc
  mcast : List Loc

inductive StateType | stateless | stateful
  deriving DecidableEq

structure Cfg where
  pushMode : Bool
  heartbeat : Nat
  nackResponse : Nat
  nackSuppression : Nat
  resend : Nat
  lastSN : Nat
  stateType : StateType
  ucast : List Loc
  mcast : List Loc

def initW (p : Params) : Cfg × W :=
  (⟨p.pushMode, p.heartbeat, p.nackResponse, p.nackSuppression, p.resend, 0,
    .stateless, p.ucast, p.mcast⟩, ⟨[], [], []⟩)

def rlAdd (w : W) (a : RL) : Bool × W :=
  if w.rls.any (fun r => r.loc == a.loc) then (false, w)
  else (true, { w with rls := w.rls ++ [{ a with unsent := a.unsent ++ w.cache }] })

def eraseLoc : List RL → Loc → List RL
  | [], _ => []
  | r :: rs, l => if r.loc = l then rs else r :: eraseLoc rs l

def rlRemove (w : W) (l : Loc) : Bool × W :=
  if w.rls.any (fun r => r.loc == l) then (true, { w with rls := eraseLoc w.rls l })
  else (false, w)

/-- Messages produced by draining every queue, locator by locator, in queue order. -/
def drain (rls : List RL) : List (Loc × SN) :=
  rls.flatMap (fun r => r.unsent.map (fun sn => (r.loc, sn)))

def flush (w : W) : W :=
  { w with rls := w.rls.map (fun r => { r with unsent := [] }), sent := w.sent ++ drain w.rls }

def reset (w : W) : W :=
  flush { w with rls := w.rls.map (fun r => { r with unsent := w.cache }) }

def changeAdd (w : W) (sn : SN) : W :=
  if sn ∈ w.cache then flush { w with rls := w.rls.map (fun r => { r with unsent := r.unsent ++ [sn] }) }
  else flush w

def locs (w : W) : List Loc := w.rls.map (·.loc)

-- § init

/-- [S1] `init` copies the parameters, zeroes the sequence number, is STATELESS and empty. -/
theorem init_spec (p : Params) :
    let (c, w) := initW p
    c.pushMode = p.pushMode ∧ c.heartbeat = p.heartbeat ∧ c.nackResponse = p.nackResponse ∧
    c.nackSuppression = p.nackSuppression ∧ c.resend = p.resend ∧ c.ucast = p.ucast ∧
    c.mcast = p.mcast ∧ c.lastSN = 0 ∧ c.stateType = .stateless ∧ w.cache = [] ∧ w.rls = [] :=
  by simp [initW]

-- § reader_locator_add

/-- [S2] Adding a locator already present returns false and changes nothing. -/
theorem rlAdd_dup (w : W) (a : RL) (h : a.loc ∈ locs w) : rlAdd w a = (false, w) := by
  simp only [locs, List.mem_map] at h
  obtain ⟨r, hr, he⟩ := h
  have : w.rls.any (fun r => r.loc == a.loc) = true := List.any_eq_true.2 ⟨r, hr, by simp [he]⟩
  simp [rlAdd, this]

/-- [S3] Adding a fresh locator returns true and appends it with queue `a.unsent ++ cache`. -/
theorem rlAdd_fresh (w : W) (a : RL) (h : a.loc ∉ locs w) :
    rlAdd w a = (true, { w with rls := w.rls ++ [⟨a.loc, a.unsent ++ w.cache⟩] }) := by
  have : w.rls.any (fun r => r.loc == a.loc) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.1 hc
    exact h (List.mem_map.2 ⟨r, hr, by simpa using he⟩)
  simp [rlAdd, this]

/-- [S4] `rlAdd` preserves uniqueness of locator addresses. -/
theorem rlAdd_nodup (w : W) (a : RL) (h : (locs w).Nodup) : (locs (rlAdd w a).2).Nodup := by
  by_cases hm : a.loc ∈ locs w
  · rw [rlAdd_dup w a hm]; exact h
  · rw [rlAdd_fresh w a hm]
    simp only [locs, List.map_append, List.map_cons, List.map_nil] at *
    rw [List.nodup_append]
    exact ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, by
      intro x hx y hy; simp at hy; subst hy; intro he; subst he; exact hm hx⟩

-- § reader_locator_remove

theorem eraseLoc_not_mem (rs : List RL) (l : Loc) (h : (rs.map (·.loc)).Nodup) :
    l ∉ (eraseLoc rs l).map (·.loc) := by
  induction rs with
  | nil => simp [eraseLoc]
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hr : r.loc = l
    · simp only [eraseLoc, hr, ite_true]; rw [← hr]; exact h.1
    · simp only [eraseLoc, hr, ite_false, List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hr, ih h.2⟩

/-- [S5] Removing a present locator returns true and (with unique locators) it is gone. -/
theorem rlRemove_present (w : W) (l : Loc) (hm : l ∈ locs w) (hn : (locs w).Nodup) :
    (rlRemove w l).1 = true ∧ l ∉ locs (rlRemove w l).2 := by
  simp only [locs, List.mem_map] at hm
  obtain ⟨r, hr, he⟩ := hm
  have : w.rls.any (fun r => r.loc == l) = true := List.any_eq_true.2 ⟨r, hr, by simp [he]⟩
  simp only [rlRemove, this, ite_true, locs]
  exact ⟨trivial, eraseLoc_not_mem _ _ hn⟩

/-- [S5] Removing an absent locator returns false and changes nothing. -/
theorem rlRemove_absent (w : W) (l : Loc) (h : l ∉ locs w) : rlRemove w l = (false, w) := by
  have : w.rls.any (fun r => r.loc == l) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.1 hc
    exact h (List.mem_map.2 ⟨r, hr, by simpa using he⟩)
  simp [rlRemove, this]

-- § flush

/-- [S6] A flush appends exactly the drained messages, locator by locator, in queue order. -/
theorem flush_sent (w : W) : (flush w).sent = w.sent ++ drain w.rls := rfl

/-- [S6] Each queued change is sent to its own locator. -/
theorem flush_delivers (w : W) (r : RL) (hr : r ∈ w.rls) (sn : SN) (hs : sn ∈ r.unsent) :
    (r.loc, sn) ∈ (flush w).sent := by
  simp only [flush, drain, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨r, hr, sn, hs, rfl⟩

/-- [S7] After a flush every queue is empty. -/
theorem flush_empties (w : W) : ∀ r ∈ (flush w).rls, r.unsent = [] := by
  simp [flush]

/-- [S7] A flush does not change the locators. -/
theorem flush_locs (w : W) : locs (flush w) = locs w := by
  simp [flush, locs, Function.comp_def]

/-- [S7] A second flush sends nothing. -/
theorem flush_idem_sent (w : W) : (flush (flush w)).sent = (flush w).sent := by
  simp [flush, drain]

-- § unsent_changes_reset

/-- [S8] After `reset`, every locator has received every cached change. -/
theorem reset_delivers_all (w : W) (r : RL) (hr : r ∈ w.rls) (sn : SN) (hs : sn ∈ w.cache) :
    (r.loc, sn) ∈ (reset w).sent := by
  unfold reset
  exact flush_delivers _ ⟨r.loc, w.cache⟩ (List.mem_map.2 ⟨r, hr, rfl⟩) sn hs

/-- [S8] After `reset`, every queue is empty. -/
theorem reset_empties (w : W) : ∀ r ∈ (reset w).rls, r.unsent = [] := flush_empties _

-- § unsent_change_add

/-- [S9] A cached change added with `changeAdd` reaches every locator. -/
theorem changeAdd_delivers (w : W) (sn : SN) (hc : sn ∈ w.cache) (r : RL) (hr : r ∈ w.rls) :
    (r.loc, sn) ∈ (changeAdd w sn).sent := by
  simp only [changeAdd, hc, ite_true]
  exact flush_delivers _ ⟨r.loc, r.unsent ++ [sn]⟩ (List.mem_map.2 ⟨r, hr, rfl⟩) sn (by simp)

/-- [S9] An absent change is not queued: `changeAdd` is then just a flush. -/
theorem changeAdd_absent (w : W) (sn : SN) (hc : sn ∉ w.cache) : changeAdd w sn = flush w := by
  simp [changeAdd, hc]

/-- [S9] `changeAdd` leaves every queue empty. -/
theorem changeAdd_empties (w : W) (sn : SN) : ∀ r ∈ (changeAdd w sn).rls, r.unsent = [] := by
  unfold changeAdd; split <;> exact flush_empties _

-- § DATA submessage

structure EntityId where
  value : List Nat
  deriving DecidableEq

def ENTITYID_UNKNOWN : EntityId := ⟨[0, 0, 0, 0]⟩

structure DataSubmsg where
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : SN

def mkData (writerEntity : EntityId) (sn : SN) : DataSubmsg :=
  ⟨true, true, false, false, ENTITYID_UNKNOWN, writerEntity, sn⟩

/-- [S10] The DATA submessage's flags, ids and sequence number are as the source sets them. -/
theorem mkData_spec (e : EntityId) (sn : SN) :
    let d := mkData e sn
    d.dataFlag = true ∧ d.endiannessFlag = true ∧ d.inlineQosFlag = false ∧ d.keyFlag = false ∧
    d.readerId = ENTITYID_UNKNOWN ∧ d.writerId = e ∧ d.writerSN = sn :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end StatelessWriterReaderLocators