/-!
# MODULE: history_cache_interface
SOURCES: include/eprosimartps/HistoryCache.h
Specification-level contract of the `HistoryCache` class as declared in its header: a container of
cache changes, lookup and removal by sequence number, and min/max sequence number queries.

## Source semantics
* `get_change(sn)` finds a change with sequence number `sn`.
* `remove_change(sn)` removes the change with that sequence number; removing a `CacheChange_t`
  is removing by its sequence number.
* `get_seq_num_min/max` return the stored minimum / maximum.
* The cache has a bounded `historySize`, a kind (WRITER or READER) and a back pointer to its owner.

## Form template identifiers
HistoryCache -> Cache ; CacheChange_t -> Change ; SequenceNumber_t -> Nat ;
get_change -> getChange ; remove_change -> removeChange ; get_seq_num_min/max -> seqMin/seqMax ;
historySize -> historySize ; historyKind -> kind
-/

namespace HistoryCacheInterface

-- § model
inductive Kind where
  | writer
  | reader
  deriving DecidableEq

structure Change where
  seq : Nat
  payload : List Nat

structure Cache where
  changes : List Change
  historySize : Nat
  kind : Kind
  minSeq : Nat
  maxSeq : Nat

/-- `get_change`. -/
def getChange (c : Cache) (sn : Nat) : Option Change := c.changes.find? (fun x => x.seq == sn)

/-- `remove_change(SequenceNumber_t)`. -/
def removeChange (c : Cache) (sn : Nat) : Cache :=
  { c with changes := c.changes.filter (fun x => x.seq != sn) }

/-- `remove_change(CacheChange_t)`. -/
def removeChangeOf (c : Cache) (ch : Change) : Cache := removeChange c ch.seq

/-- `get_seq_num_min`. -/
def seqMin (c : Cache) : Nat := c.minSeq

/-- `get_seq_num_max`. -/
def seqMax (c : Cache) : Nat := c.maxSeq

-- § lookup
/-- A found change has the requested sequence number. -/
theorem getChange_seq (c : Cache) (sn : Nat) (ch : Change) (h : getChange c sn = some ch) :
    ch.seq = sn := by
  unfold getChange at h
  have := List.find?_some h
  simpa using this

/-- A found change belongs to the cache. -/
theorem getChange_mem (c : Cache) (sn : Nat) (ch : Change) (h : getChange c sn = some ch) :
    ch ∈ c.changes := by
  unfold getChange at h
  exact List.mem_of_find?_eq_some h

/-- An empty cache finds nothing. -/
theorem getChange_empty (c : Cache) (sn : Nat) (h : c.changes = []) : getChange c sn = none := by
  unfold getChange
  rw [h]
  rfl

-- § removal
/-- Removing by change equals removing by its sequence number. -/
theorem removeChangeOf_eq (c : Cache) (ch : Change) :
    removeChangeOf c ch = removeChange c ch.seq := rfl

/-- After removal the sequence number is gone. -/
theorem removeChange_gone (c : Cache) (sn : Nat) : getChange (removeChange c sn) sn = none := by
  unfold getChange removeChange
  rw [List.find?_eq_none]
  intro x hx hb
  simp only [List.mem_filter] at hx
  have h2 := hx.2
  simp at h2 hb
  exact h2 hb

/-- Removal never adds changes. -/
theorem removeChange_length_le (c : Cache) (sn : Nat) :
    (removeChange c sn).changes.length ≤ c.changes.length := by
  unfold removeChange
  exact List.length_filter_le _ _

/-- Removal keeps the capacity. -/
theorem removeChange_historySize (c : Cache) (sn : Nat) :
    (removeChange c sn).historySize = c.historySize := rfl

/-- Removal keeps the cache kind. -/
theorem removeChange_kind (c : Cache) (sn : Nat) : (removeChange c sn).kind = c.kind := rfl

/-- Removing something that is not there changes nothing. -/
theorem removeChange_absent (c : Cache) (sn : Nat) (h : ∀ x ∈ c.changes, x.seq ≠ sn) :
    (removeChange c sn).changes = c.changes := by
  show c.changes.filter (fun x => x.seq != sn) = c.changes
  apply List.filter_eq_self.mpr
  intro a ha
  have := h a ha
  simpa using this

-- § min / max
/-- `get_seq_num_min` returns the stored minimum. -/
theorem seqMin_def (c : Cache) : seqMin c = c.minSeq := rfl

/-- `get_seq_num_max` returns the stored maximum. -/
theorem seqMax_def (c : Cache) : seqMax c = c.maxSeq := rfl

/-- Removal keeps the getters' source of truth until the bounds are refreshed. -/
theorem removeChange_seqMax (c : Cache) (sn : Nat) : seqMax (removeChange c sn) = seqMax c := rfl

end HistoryCacheInterface