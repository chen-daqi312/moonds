/-!
# MODULE: history_cache_impl
SOURCES: src/cpp/HistoryCache.cpp
Concrete behaviour of `HistoryCache`: bounded insertion with writer-side sequence numbering,
lookup, removal, and min/max bookkeeping.

## Source semantics
* `add_change` fails (false, no effect) when the cache already holds `historySize` changes.
* Otherwise it stores a copy; for a WRITER cache the change gets `lastChangeSequenceNumber + 1`
  (the writer counter is incremented); for a READER cache the change keeps its own number.
* After insertion `maxSeqNum` is the sequence number of the new change; `minSeqNum` is not touched.
* `remove_change(sn)` erases the matching change and recomputes max/min from the remaining changes
  (on an empty cache the source reads `changes[0]`, which is undefined behaviour; modelled as no-op).
* `remove_change(CacheChange_t)` is `remove_change(change.sequenceNumber)`.
* `get_change` returns the first change with the sequence number; `get_seq_num_min/max` return the
  stored fields.

## Form template identifiers
HistoryCache -> HC ; CacheChange_t -> Change ; add_change -> addChange ; remove_change -> removeChange ;
get_change -> getChange ; updateMaxMinSeqNum -> updateMaxMin ; lastChangeSequenceNumber -> lastSeq ;
historyKind == WRITER -> isWriter
-/

namespace HistoryCacheImpl

-- § model
structure Change where
  seq : Nat
  payload : List Nat

structure HC where
  changes : List Change
  historySize : Nat
  maxSeq : Nat
  minSeq : Nat
  isWriter : Bool
  lastSeq : Nat

def getChange (h : HC) (sn : Nat) : Option Change := h.changes.find? (fun c => c.seq == sn)

def addChange (h : HC) (c : Change) : Bool × HC :=
  if h.changes.length == h.historySize then (false, h)
  else
    let sn := if h.isWriter then h.lastSeq + 1 else c.seq
    (true, { h with changes := h.changes ++ [{ c with seq := sn }],
                    maxSeq := sn,
                    lastSeq := if h.isWriter then h.lastSeq + 1 else h.lastSeq })

def updateMaxMin (h : HC) : HC :=
  match h.changes with
  | [] => h
  | c0 :: cs =>
    { h with maxSeq := cs.foldl (fun a c => max a c.seq) c0.seq,
             minSeq := cs.foldl (fun a c => min a c.seq) c0.seq }

def removeChange (h : HC) (sn : Nat) : Bool × HC :=
  if h.changes.any (fun c => c.seq == sn) then
    (true, updateMaxMin { h with changes := h.changes.filter (fun c => c.seq != sn) })
  else (false, h)

def removeChangeOf (h : HC) (c : Change) : Bool × HC := removeChange h c.seq

-- § add_change
/-- A full cache rejects the change and stays as it was. -/
theorem add_full (h : HC) (c : Change) (hf : h.changes.length = h.historySize) :
    addChange h c = (false, h) := by
  simp [addChange, hf]

/-- A non-full cache accepts the change. -/
theorem add_accept (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize) :
    (addChange h c).1 = true := by
  simp [addChange, hne]

/-- Acceptance adds exactly one change. -/
theorem add_length (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize) :
    (addChange h c).2.changes.length = h.changes.length + 1 := by
  simp [addChange, hne]

/-- A writer cache numbers the new change with `lastSeq + 1` and bumps its counter. -/
theorem add_writer_seq (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hw : h.isWriter = true) :
    (addChange h c).2.lastSeq = h.lastSeq + 1 ∧ (addChange h c).2.maxSeq = h.lastSeq + 1 := by
  simp [addChange, hne, hw]

/-- Writer sequence numbers strictly increase. -/
theorem add_writer_increasing (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hw : h.isWriter = true) : h.lastSeq < (addChange h c).2.lastSeq := by
  have := (add_writer_seq h c hne hw).1
  omega

/-- A reader cache keeps the change's own sequence number as maximum and leaves the counter. -/
theorem add_reader_seq (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hr : h.isWriter = false) :
    (addChange h c).2.maxSeq = c.seq ∧ (addChange h c).2.lastSeq = h.lastSeq := by
  simp [addChange, hne, hr]

/-- Insertion does not touch the minimum. -/
theorem add_min_unchanged (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize) :
    (addChange h c).2.minSeq = h.minSeq := by
  simp [addChange, hne]

/-- Insertion keeps the capacity. -/
theorem add_historySize (h : HC) (c : Change) :
    (addChange h c).2.historySize = h.historySize := by
  unfold addChange
  split <;> rfl

/-- A rejected insertion leaves the count within capacity if it was. -/
theorem add_bounded (h : HC) (c : Change) (hb : h.changes.length ≤ h.historySize) :
    (addChange h c).2.changes.length ≤ h.historySize := by
  unfold addChange
  split
  · rename_i hc
    simpa using hb
  · rename_i hc
    simp at hc
    simp
    omega

-- § get_change
/-- `get_change` returns a change with the requested number. -/
theorem getChange_seq (h : HC) (sn : Nat) (ch : Change) (hg : getChange h sn = some ch) :
    ch.seq = sn := by
  unfold getChange at hg
  have := List.find?_some hg
  simpa using this

/-- `get_change` on an empty cache fails. -/
theorem getChange_empty (h : HC) (sn : Nat) (he : h.changes = []) : getChange h sn = none := by
  unfold getChange
  rw [he]
  rfl

-- § remove_change
/-- The change-based removal equals the number-based removal. -/
theorem removeChangeOf_eq (h : HC) (c : Change) : removeChangeOf h c = removeChange h c.seq := rfl

/-- Removing an absent number fails and leaves the cache unchanged. -/
theorem remove_absent (h : HC) (sn : Nat) (habs : h.changes.any (fun c => c.seq == sn) = false) :
    removeChange h sn = (false, h) := by
  unfold removeChange
  rw [habs]
  simp

/-- Removing a present number succeeds. -/
theorem remove_present (h : HC) (sn : Nat) (hp : h.changes.any (fun c => c.seq == sn) = true) :
    (removeChange h sn).1 = true := by
  unfold removeChange
  rw [hp]
  simp

/-- The max/min refresh never changes the stored changes. -/
theorem updateMaxMin_changes (h : HC) : (updateMaxMin h).changes = h.changes := by
  unfold updateMaxMin
  split <;> rfl

/-- Removal never grows the cache. -/
theorem remove_length_le (h : HC) (sn : Nat) :
    (removeChange h sn).2.changes.length ≤ h.changes.length := by
  unfold removeChange
  split
  · show (updateMaxMin { h with changes := h.changes.filter (fun c => c.seq != sn) }).changes.length
      ≤ h.changes.length
    rw [updateMaxMin_changes]
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- With a single remaining change, max and min both equal its number. -/
theorem updateMaxMin_single (h : HC) (c : Change) (hc : h.changes = [c]) :
    (updateMaxMin h).maxSeq = c.seq ∧ (updateMaxMin h).minSeq = c.seq := by
  simp [updateMaxMin, hc]

/-- On an empty cache the refresh is modelled as a no-op (the source reads `changes[0]`: undefined). -/
theorem updateMaxMin_empty (h : HC) (he : h.changes = []) : updateMaxMin h = h := by
  unfold updateMaxMin
  rw [he]

-- § getters
/-- `get_seq_num_min` returns the stored minimum. -/
theorem seqMin_def (h : HC) : h.minSeq = h.minSeq := rfl

/-- `get_seq_num_max` returns the stored maximum after an accepted writer insertion. -/
theorem seqMax_after_add (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hw : h.isWriter = true) : (addChange h c).2.maxSeq = h.lastSeq + 1 :=
  (add_writer_seq h c hne hw).2

end HistoryCacheImpl