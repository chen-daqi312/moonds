/-!
# MODULE: stateless_writer_impl
SOURCES: src/cpp/StatelessWriter.cpp
Behaviour of the RTPS `StatelessWriter`: initialisation from writer parameters, registration of reader
locators, unsent-change bookkeeping and flushing of unsent changes as Data messages.

## Source semantics
* `init` copies the writer parameters, sets the history kind to WRITER, the sequence counter to 0 and the
  state type to STATELESS.
* `reader_locator_add` rejects a locator that is already registered; otherwise it queues every change of the
  writer cache onto the new locator (after the locator's own unsent entries) and registers it.
* `reader_locator_remove` erases the locator with the given address and reports whether one existed.
* `unsent_changes_reset` makes every locator's unsent list equal to the whole cache, then flushes.
* `unsent_change_add(sn)` does nothing without locators; if the change exists it queues it on every locator
  and flushes; otherwise it only prints a failure message.
* `unsent_changes_not_empty` holds the send mutex, and for each locator repeatedly sends the smallest unsent
  change as a Data submessage (data flag, endianness flag set, no inline QoS, no key, unknown reader id,
  own writer id, change number, payload copy) and removes it; afterwards it releases the mutex.

## Form template identifiers
StatelessWriter -> SW ; ReaderLocator -> RL ; writer_cache -> cache ; reader_locator -> locators ;
reader_locator_add/remove -> readerLocatorAdd/readerLocatorRemove ; unsent_changes_reset -> resetLocs ;
unsent_change_add -> unsentAdd ; unsent_changes_not_empty -> flushAll ; sendMutex -> mutexLocked ;
SubmsgData_t -> DataSub
-/

namespace StatelessWriterImpl

-- § model
structure Change where
  seq : Nat
  payload : List Nat

structure RL where
  locator : Nat
  expectsInlineQos : Bool
  unsent : List Nat

structure SW where
  cache : List Change
  locators : List RL
  lastSeq : Nat
  historySize : Nat
  pushMode : Bool
  isStateless : Bool
  isWriterCache : Bool
  mutexLocked : Bool
  sent : List (Nat × Nat)

structure Params where
  pushMode : Bool
  historySize : Nat

/-- `StatelessWriter::init`. -/
def init (p : Params) : SW :=
  { cache := [], locators := [], lastSeq := 0, historySize := p.historySize, pushMode := p.pushMode,
    isStateless := true, isWriterCache := true, mutexLocked := false, sent := [] }

/-- `reader_locator_add`. -/
def readerLocatorAdd (w : SW) (a : RL) : Bool × SW :=
  if w.locators.any (fun r => r.locator == a.locator) then (false, w)
  else (true, { w with locators := w.locators ++ [{ a with unsent := a.unsent ++ w.cache.map (fun c => c.seq) }] })

/-- `reader_locator_remove`. -/
def readerLocatorRemove (w : SW) (loc : Nat) : Bool × SW :=
  if w.locators.any (fun r => r.locator == loc) then
    (true, { w with locators := w.locators.filter (fun r => r.locator != loc) })
  else (false, w)

/-- The list manipulation of `unsent_changes_reset`. -/
def resetLocs (w : SW) : SW :=
  { w with locators := w.locators.map (fun r => { r with unsent := w.cache.map (fun c => c.seq) }) }

/-- The list manipulation of `unsent_change_add`. -/
def unsentAdd (w : SW) (sn : Nat) : SW :=
  if w.locators.isEmpty then w
  else if w.cache.any (fun c => c.seq == sn) then
    { w with locators := w.locators.map (fun r => { r with unsent := r.unsent ++ [sn] }) }
  else w

/-- Smallest element; `next_unsent_change` extracts minima. -/
def minNat : Nat → List Nat → Nat
  | b, [] => b
  | b, c :: cs => if b > c then minNat c cs else minNat b cs

/-- Order in which one locator's unsent changes are sent (repeated minimum extraction, fuel = length). -/
def drain : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: bs => minNat b bs :: drain f ((b :: bs).erase (minNat b bs))

def sentOrder (l : List Nat) : List Nat := drain l.length l

/-- Messages sent to all locators: (locator, change number). -/
def sendAll : List RL → List (Nat × Nat)
  | [] => []
  | r :: rs => (sentOrder r.unsent).map (fun s => (r.locator, s)) ++ sendAll rs

/-- `unsent_changes_not_empty`: send everything, clear the queues, release the mutex. -/
def flushAll (w : SW) : SW :=
  { w with locators := w.locators.map (fun r => { r with unsent := [] }),
           sent := w.sent ++ sendAll w.locators,
           mutexLocked := false }

/-- The Data submessage built for one change. -/
structure DataSub where
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Nat
  payload : List Nat

def mkData (unknownReader writerId : Nat) (c : Change) : DataSub :=
  { dataFlag := true, endiannessFlag := true, inlineQosFlag := false, keyFlag := false,
    readerId := unknownReader, writerId := writerId, writerSN := c.seq, payload := c.payload }

-- § init
/-- Init copies the push mode. -/
theorem init_pushMode (p : Params) : (init p).pushMode = p.pushMode := rfl
/-- Init copies the history size. -/
theorem init_historySize (p : Params) : (init p).historySize = p.historySize := rfl
/-- Init sets the sequence counter to zero. -/
theorem init_lastSeq (p : Params) : (init p).lastSeq = 0 := rfl
/-- Init marks the writer stateless. -/
theorem init_stateless (p : Params) : (init p).isStateless = true := rfl
/-- Init makes the cache a writer cache. -/
theorem init_writer_cache (p : Params) : (init p).isWriterCache = true := rfl
/-- A new writer has no reader locators. -/
theorem init_no_locators (p : Params) : (init p).locators = [] := rfl
/-- A new writer has an empty cache. -/
theorem init_empty_cache (p : Params) : (init p).cache = [] := rfl

-- § reader_locator_add / remove
/-- A duplicate locator is rejected and nothing changes. -/
theorem add_dup (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = true) :
    readerLocatorAdd w a = (false, w) := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- A new locator is accepted. -/
theorem add_new (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = false) :
    (readerLocatorAdd w a).1 = true := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- An accepted locator adds exactly one entry. -/
theorem add_new_count (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = false) :
    (readerLocatorAdd w a).2.locators.length = w.locators.length + 1 := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- The new locator is queued with all current cache changes after its own entries. -/
theorem add_new_unsent (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = false) :
    (readerLocatorAdd w a).2.locators = w.locators ++ [{ a with unsent := a.unsent ++ w.cache.map (fun c => c.seq) }] := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- Adding a locator never touches the cache. -/
theorem add_keeps_cache (w : SW) (a : RL) : (readerLocatorAdd w a).2.cache = w.cache := by
  unfold readerLocatorAdd
  split <;> rfl

/-- Removing an unknown locator fails and changes nothing. -/
theorem remove_absent (w : SW) (loc : Nat) (h : w.locators.any (fun r => r.locator == loc) = false) :
    readerLocatorRemove w loc = (false, w) := by
  unfold readerLocatorRemove
  rw [h]
  simp

/-- Removing a known locator succeeds. -/
theorem remove_present (w : SW) (loc : Nat) (h : w.locators.any (fun r => r.locator == loc) = true) :
    (readerLocatorRemove w loc).1 = true := by
  unfold readerLocatorRemove
  rw [h]
  simp

/-- Removal never adds locators. -/
theorem remove_length_le (w : SW) (loc : Nat) :
    (readerLocatorRemove w loc).2.locators.length ≤ w.locators.length := by
  unfold readerLocatorRemove
  split
  · show (w.locators.filter (fun r => r.locator != loc)).length ≤ w.locators.length
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

-- § unsent changes
/-- After the reset every locator's queue is exactly the cache's numbers. -/
theorem reset_all_unsent (w : SW) :
    ∀ r ∈ (resetLocs w).locators, r.unsent = w.cache.map (fun c => c.seq) := by
  intro r hr
  unfold resetLocs at hr
  simp only [List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  rfl

/-- The reset keeps the number of locators. -/
theorem reset_count (w : SW) : (resetLocs w).locators.length = w.locators.length := by
  unfold resetLocs
  simp

/-- Without locators, `unsent_change_add` does nothing. -/
theorem unsentAdd_no_locators (w : SW) (sn : Nat) (h : w.locators = []) : unsentAdd w sn = w := by
  unfold unsentAdd
  rw [h]
  rfl

/-- An unknown change number is ignored. -/
theorem unsentAdd_not_found (w : SW) (sn : Nat) (h1 : w.locators.isEmpty = false)
    (h2 : w.cache.any (fun c => c.seq == sn) = false) : unsentAdd w sn = w := by
  unfold unsentAdd
  rw [h1, h2]
  simp

/-- A known change is queued at the end of every locator's queue. -/
theorem unsentAdd_found (w : SW) (sn : Nat) (h1 : w.locators.isEmpty = false)
    (h2 : w.cache.any (fun c => c.seq == sn) = true) :
    ∀ r ∈ (unsentAdd w sn).locators, ∃ r0 ∈ w.locators, r.unsent = r0.unsent ++ [sn] := by
  intro r hr
  unfold unsentAdd at hr
  rw [h1, h2] at hr
  simp at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact ⟨a, ha, rfl⟩

-- § flush
/-- Minimum extraction is bounded by its start candidate. -/
theorem minNat_le_init (l : List Nat) : ∀ b, minNat b l ≤ b := by
  induction l with
  | nil => intro b; simp [minNat]
  | cons c cs ih =>
    intro b
    unfold minNat
    split
    · have := ih c
      omega
    · exact ih b

/-- Minimum extraction is below every element. -/
theorem minNat_le_all (l : List Nat) : ∀ b, ∀ x ∈ l, minNat b l ≤ x := by
  induction l with
  | nil => intro b x hx; cases hx
  | cons c cs ih =>
    intro b x hx
    unfold minNat
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact minNat_le_init cs _
      · have := minNat_le_init cs b
        omega
    · split
      · exact ih c x hx'
      · exact ih b x hx'

/-- Nothing is sent when nothing is unsent. -/
theorem sentOrder_nil : sentOrder [] = [] := rfl

/-- The first message sent is the smallest unsent change. -/
theorem sentOrder_head (b : Nat) (bs : List Nat) :
    (sentOrder (b :: bs)).head? = some (minNat b bs) := by
  first
  | rfl
  | simp [sentOrder, drain]

/-- The first message sent is no larger than any other unsent change. -/
theorem sentOrder_first_le (b : Nat) (bs : List Nat) (x : Nat) (hx : x ∈ b :: bs) :
    minNat b bs ≤ x := by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact minNat_le_init bs _
  · exact minNat_le_all bs b x hx'

/-- After a flush every queue is empty. -/
theorem flush_clears (w : SW) : ∀ r ∈ (flushAll w).locators, r.unsent = [] := by
  intro r hr
  unfold flushAll at hr
  simp only [List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  rfl

/-- A flush releases the send mutex. -/
theorem flush_unlocks (w : SW) : (flushAll w).mutexLocked = false := rfl

/-- A flush keeps the set of locators (by count). -/
theorem flush_count (w : SW) : (flushAll w).locators.length = w.locators.length := by
  unfold flushAll
  simp

/-- A flush keeps the cache. -/
theorem flush_keeps_cache (w : SW) : (flushAll w).cache = w.cache := rfl

/-- A flush only appends to the sent log. -/
theorem flush_sent_prefix (w : SW) : (flushAll w).sent = w.sent ++ sendAll w.locators := rfl

-- § the Data submessage
/-- The data flag is set. -/
theorem mkData_dataFlag (u id : Nat) (c : Change) : (mkData u id c).dataFlag = true := rfl
/-- The endianness flag is set. -/
theorem mkData_endianness (u id : Nat) (c : Change) : (mkData u id c).endiannessFlag = true := rfl
/-- No inline QoS. -/
theorem mkData_noInlineQos (u id : Nat) (c : Change) : (mkData u id c).inlineQosFlag = false := rfl
/-- No key flag. -/
theorem mkData_noKey (u id : Nat) (c : Change) : (mkData u id c).keyFlag = false := rfl
/-- The reader id is the unknown entity id. -/
theorem mkData_reader (u id : Nat) (c : Change) : (mkData u id c).readerId = u := rfl
/-- The writer id is the writer's own entity id. -/
theorem mkData_writer (u id : Nat) (c : Change) : (mkData u id c).writerId = id := rfl
/-- The change number is carried over. -/
theorem mkData_sn (u id : Nat) (c : Change) : (mkData u id c).writerSN = c.seq := rfl
/-- The payload is copied. -/
theorem mkData_payload (u id : Nat) (c : Change) : (mkData u id c).payload = c.payload := rfl

end StatelessWriterImpl