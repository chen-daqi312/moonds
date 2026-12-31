/-!
# MODULE: stateless_writer_reader_locators
SOURCES: src/cpp/StatelessWriter.cpp
A best-effort (stateless) RTPS writer: it keeps a list of reader locators, each with the
cache changes not yet sent to it, and pushes every unsent change to every locator as a
DATA message.

## Source semantics
* `init` copies push mode, heartbeat period, NACK response delay, NACK suppression duration and
  resend period from the parameters, reserves room for the history size, sets the last change
  sequence number to 0, marks the writer stateless and makes the writer the owner of its cache.
* `reader_locator_add` refuses a locator equal to one already registered (returns false, nothing
  changes); otherwise it registers the locator with every change in the cache queued as unsent,
  after whatever it already had queued, and returns true. Locators therefore stay unique.
* `reader_locator_remove` removes the locator equal to the given one and returns true, or returns
  false if there is none.
* `unsent_changes_reset` re-queues every cache change for every locator, then sends.
* `unsent_change_add(sn)` queues the cache change with that sequence number for every locator,
  then sends. (The source passes an uninitialised pointer to the lookup; moonds queues only a
  change that is actually in the cache and otherwise queues nothing.)
* Sending (`unsent_changes_not_empty`), done under the send mutex, drains each locator's queue in
  order: for every queued change it builds a DATA submessage with the data flag and endianness
  flag set, no inline QoS, no key, reader id ENTITYID_UNKNOWN, writer id the writer's entity id,
  the change's sequence number and payload, and sends it to that locator. Afterwards no locator
  has unsent changes, and exactly one message per (locator, queued change) was sent.

## Form template identifiers
StatelessWriter → SWriter (cache, locators, entityId); ReaderLocator (locator, unsent_changes) →
RL (loc, unsent); init → SWriter.init; reader_locator_add → addLocator; reader_locator_remove →
removeLocator; unsent_changes_reset → resetUnsent; unsent_change_add → addUnsent;
unsent_changes_not_empty → drain; SubmsgData_t built per change → DataMsg; threadSend.sendSync →
the sent list.
-/

namespace MoonDDS.StatelessWriter

-- § Model

/-- A reader locator: the address and the sequence numbers still to send to it. -/
structure RL where
  loc : Nat
  unsent : List Nat
  deriving DecidableEq, Repr

/-- A stateless writer: cache (sequence numbers), reader locators and its entity id. -/
structure SWriter where
  cache : List Nat
  locators : List RL
  entityId : Nat

/-- The DATA submessage built for one change. -/
structure DataMsg where
  dest : Nat
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  seq : Nat
  deriving DecidableEq, Repr

/-- ENTITYID_UNKNOWN. -/
def entityIdUnknown : Nat := 0

/-- The DATA message for change `sn` to locator `loc`. -/
def mkData (w : SWriter) (loc sn : Nat) : DataMsg :=
  ⟨loc, true, true, false, false, entityIdUnknown, w.entityId, sn⟩

/-- `reader_locator_add`. -/
def addLocator (w : SWriter) (a : RL) : Bool × SWriter :=
  if w.locators.any (·.loc == a.loc) then (false, w)
  else (true, { w with locators := w.locators ++ [{ a with unsent := a.unsent ++ w.cache }] })

/-- `reader_locator_remove`. -/
def removeLocator (w : SWriter) (l : Nat) : Bool × SWriter :=
  if w.locators.any (·.loc == l) then (true, { w with locators := w.locators.filter (·.loc != l) })
  else (false, w)

/-- Sending: drain every queue in order, producing one DATA per queued change. -/
def drain (w : SWriter) : List DataMsg × SWriter :=
  (w.locators.flatMap (fun r => r.unsent.map (mkData w r.loc)),
   { w with locators := w.locators.map (fun r => { r with unsent := [] }) })

/-- `unsent_changes_reset`: requeue the whole cache everywhere, then send. -/
def resetUnsent (w : SWriter) : List DataMsg × SWriter :=
  drain { w with locators := w.locators.map (fun r => { r with unsent := w.cache }) }

/-- `unsent_change_add(sn)`: queue `sn` everywhere if it is in the cache, then send. -/
def addUnsent (w : SWriter) (sn : Nat) : List DataMsg × SWriter :=
  if sn ∈ w.cache then drain { w with locators := w.locators.map (fun r => { r with unsent := r.unsent ++ [sn] }) }
  else drain w

/-- Locators are unique by address. -/
def Unique (w : SWriter) : Prop := (w.locators.map (·.loc)).Nodup

-- § Initialisation

/-- Writer parameters. -/
structure WriterParams where
  pushMode : Bool
  heartbeatPeriod : Nat
  nackResponseDelay : Nat
  nackSupressionDuration : Nat
  resendDataPeriod : Nat
  historySize : Nat

/-- State kind of a writer. -/
inductive StateKind | stateless | stateful
  deriving DecidableEq

/-- Configuration fixed by `init`. -/
structure WriterConfig where
  params : WriterParams
  lastChangeSequenceNumber : Nat
  stateType : StateKind
  cacheCapacity : Nat
  cacheOwnedBySelf : Bool

/-- `init`. -/
def SWriter.init (p : WriterParams) : WriterConfig := ⟨p, 0, .stateless, p.historySize, true⟩

/-- `init` copies the parameters, starts at sequence number 0, is stateless and owns its cache. -/
theorem init_spec (p : WriterParams) :
    (SWriter.init p).params = p ∧ (SWriter.init p).lastChangeSequenceNumber = 0 ∧
    (SWriter.init p).stateType = .stateless ∧ (SWriter.init p).cacheCapacity = p.historySize ∧
    (SWriter.init p).cacheOwnedBySelf = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- § Adding and removing reader locators

/-- Adding a locator already registered is refused and changes nothing. -/
theorem addLocator_dup (w : SWriter) (a : RL) (h : ∃ r ∈ w.locators, r.loc = a.loc) :
    addLocator w a = (false, w) := by
  unfold addLocator
  have : w.locators.any (·.loc == a.loc) = true := by
    obtain ⟨r, hr, he⟩ := h; exact List.any_eq_true.mpr ⟨r, hr, by simp [he]⟩
  simp [this]

/-- Adding a new locator succeeds and registers exactly one more locator. -/
theorem addLocator_new (w : SWriter) (a : RL) (h : ∀ r ∈ w.locators, r.loc ≠ a.loc) :
    (addLocator w a).1 = true ∧ (addLocator w a).2.locators.length = w.locators.length + 1 := by
  unfold addLocator
  have : w.locators.any (·.loc == a.loc) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hc
    exact h r hr (by simpa using he)
  simp [this]

/-- A newly added locator has every cache change queued after what it already had. -/
theorem addLocator_queues_cache (w : SWriter) (a : RL) (h : ∀ r ∈ w.locators, r.loc ≠ a.loc) :
    ⟨a.loc, a.unsent ++ w.cache⟩ ∈ (addLocator w a).2.locators := by
  unfold addLocator
  have : w.locators.any (·.loc == a.loc) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hc
    exact h r hr (by simpa using he)
  simp [this]

/-- Adding keeps locator addresses unique. -/
theorem addLocator_unique (w : SWriter) (a : RL) (hu : Unique w) : Unique (addLocator w a).2 := by
  unfold addLocator; split
  · exact hu
  · rename_i hn
    unfold Unique at *
    simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
    refine ⟨hu, by simp, ?_⟩
    intro x hx y hy
    simp at hy; subst hy
    simp only [List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    intro he
    exact hn (List.any_eq_true.mpr ⟨r, hr, by simp [he]⟩)

/-- Adding keeps the locators already registered. -/
theorem addLocator_keeps (w : SWriter) (a r : RL) (hr : r ∈ w.locators) : r ∈ (addLocator w a).2.locators := by
  unfold addLocator; split <;> simp [hr]

/-- Removal succeeds exactly when a locator with that address is registered. -/
theorem removeLocator_ok_iff (w : SWriter) (l : Nat) :
    (removeLocator w l).1 = true ↔ ∃ r ∈ w.locators, r.loc = l := by
  unfold removeLocator; split
  · rename_i h; simp only [true_iff]
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h; exact ⟨r, hr, by simpa using he⟩
  · rename_i h; simp only [Bool.false_eq_true, false_iff]
    intro ⟨r, hr, he⟩; exact h (List.any_eq_true.mpr ⟨r, hr, by simp [he]⟩)

/-- After removal no locator with that address remains. -/
theorem removeLocator_gone (w : SWriter) (l : Nat) : ∀ r ∈ (removeLocator w l).2.locators, r.loc ≠ l := by
  unfold removeLocator; split
  · intro r hr; simp at hr; exact hr.2
  · rename_i h; intro r hr he; exact h (List.any_eq_true.mpr ⟨r, hr, by simp [he]⟩)

/-- Removal keeps every other locator. -/
theorem removeLocator_keeps (w : SWriter) (l : Nat) (r : RL) (hr : r ∈ w.locators) (hl : r.loc ≠ l) :
    r ∈ (removeLocator w l).2.locators := by
  unfold removeLocator; split <;> simp [hr, hl]

/-- A failed removal changes nothing. -/
theorem removeLocator_absent (w : SWriter) (l : Nat) (h : ∀ r ∈ w.locators, r.loc ≠ l) :
    removeLocator w l = (false, w) := by
  unfold removeLocator
  have : w.locators.any (·.loc == l) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hc
    exact h r hr (by simpa using he)
  simp [this]

-- § Sending

/-- After sending, no locator has unsent changes. -/
theorem drain_empties (w : SWriter) : ∀ r ∈ (drain w).2.locators, r.unsent = [] := by
  intro r hr; simp [drain] at hr; obtain ⟨_, _, rfl⟩ := hr; rfl

/-- Sending keeps the locator addresses, the cache and the entity id. -/
theorem drain_keeps (w : SWriter) :
    (drain w).2.locators.map (·.loc) = w.locators.map (·.loc) ∧ (drain w).2.cache = w.cache ∧
    (drain w).2.entityId = w.entityId := by
  simp [drain, List.map_map, Function.comp_def]

/-- Exactly one message is sent per queued change, summed over locators. -/
theorem drain_count (w : SWriter) :
    (drain w).1.length = (w.locators.map (fun r => r.unsent.length)).sum := by
  simp [drain, List.length_flatMap]

/-- Every queued change is sent to its locator. -/
theorem drain_sends (w : SWriter) (r : RL) (hr : r ∈ w.locators) (sn : Nat) (hs : sn ∈ r.unsent) :
    mkData w r.loc sn ∈ (drain w).1 := by
  simp only [drain, List.mem_flatMap, List.mem_map]
  exact ⟨r, hr, sn, hs, rfl⟩

/-- Every sent message is a correctly formed DATA from this writer to a registered locator. -/
theorem drain_wellformed (w : SWriter) (m : DataMsg) (hm : m ∈ (drain w).1) :
    m.dataFlag = true ∧ m.endiannessFlag = true ∧ m.inlineQosFlag = false ∧ m.keyFlag = false ∧
    m.readerId = entityIdUnknown ∧ m.writerId = w.entityId ∧ m.dest ∈ w.locators.map (·.loc) := by
  simp only [drain, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨r, hr, sn, _, rfl⟩ := hm
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩

/-- Changes go out to a locator in the order they were queued. -/
theorem drain_order (w : SWriter) (r : RL) :
    (r.unsent.map (mkData w r.loc)) = ((drain { w with locators := [r] }).1) := by
  simp [drain, mkData]

/-- Sending twice sends nothing the second time. -/
theorem drain_idempotent (w : SWriter) : ((drain (drain w).2).1) = [] := by
  simp [drain]

-- § Reset and add

/-- After `unsent_changes_reset` every cache change has been sent to every locator. -/
theorem resetUnsent_sends_all (w : SWriter) (r : RL) (hr : r ∈ w.locators) (sn : Nat) (hs : sn ∈ w.cache) :
    mkData w r.loc sn ∈ (resetUnsent w).1 := by
  unfold resetUnsent
  have := drain_sends { w with locators := w.locators.map (fun r => { r with unsent := w.cache }) }
    { r with unsent := w.cache } (List.mem_map.mpr ⟨r, hr, rfl⟩) sn hs
  simpa [mkData] using this

/-- `unsent_changes_reset` sends (locators × cache size) messages. -/
theorem resetUnsent_count (w : SWriter) :
    (resetUnsent w).1.length = w.locators.length * w.cache.length := by
  simp only [resetUnsent, drain, List.length_flatMap, List.map_map, Function.comp_def, List.length_map]
  generalize w.locators = ls
  induction ls with
  | nil => simp
  | cons a t ih => simp [ih, Nat.succ_mul]; omega

/-- After `unsent_change_add(sn)` with `sn` cached, every locator has been sent `sn`. -/
theorem addUnsent_sends (w : SWriter) (sn : Nat) (hc : sn ∈ w.cache) (r : RL) (hr : r ∈ w.locators) :
    mkData w r.loc sn ∈ (addUnsent w sn).1 := by
  unfold addUnsent; rw [if_pos hc]
  have := drain_sends { w with locators := w.locators.map (fun r => { r with unsent := r.unsent ++ [sn] }) }
    { r with unsent := r.unsent ++ [sn] } (List.mem_map.mpr ⟨r, hr, rfl⟩) sn (by simp)
  simpa [mkData] using this

/-- `unsent_change_add` of a sequence number not in the cache sends only what was already queued. -/
theorem addUnsent_absent (w : SWriter) (sn : Nat) (hc : sn ∉ w.cache) : addUnsent w sn = drain w := by
  unfold addUnsent; rw [if_neg hc]

/-- Both reset and add leave all queues empty. -/
theorem reset_add_empty (w : SWriter) (sn : Nat) :
    (∀ r ∈ (resetUnsent w).2.locators, r.unsent = []) ∧ (∀ r ∈ (addUnsent w sn).2.locators, r.unsent = []) := by
  constructor
  · exact drain_empties _
  · unfold addUnsent; split <;> exact drain_empties _

-- § Send mutex

/-- Events of one send pass: lock, one send per message, unlock. -/
inductive Ev | lock | send (m : DataMsg) | unlock
  deriving DecidableEq

/-- The event trace of `unsent_changes_not_empty`. -/
def sendTrace (w : SWriter) : List Ev := (Ev.lock :: (drain w).1.map Ev.send) ++ [Ev.unlock]

/-- Every send happens with the mutex held: the trace begins with lock and ends with unlock. -/
theorem sendTrace_bracketed (w : SWriter) :
    (sendTrace w).head? = some Ev.lock ∧ (sendTrace w).getLast? = some Ev.unlock := by
  constructor
  · simp [sendTrace]
  · rw [sendTrace, List.getLast?_append]; simp

/-- The trace holds exactly one lock and one unlock, around all the sends. -/
theorem sendTrace_one_lock (w : SWriter) :
    (sendTrace w).count Ev.lock = 1 ∧ (sendTrace w).count Ev.unlock = 1 := by
  have h1 : ∀ l : List DataMsg, (l.map Ev.send).count Ev.lock = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp [List.count_cons, ih]
  have h2 : ∀ l : List DataMsg, (l.map Ev.send).count Ev.unlock = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp [List.count_cons, ih]
  simp [sendTrace, List.count_cons, List.count_append, h1, h2]

end MoonDDS.StatelessWriter