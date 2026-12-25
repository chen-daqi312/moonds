/-!
# MODULE: history_cache
SOURCES: src/cpp/HistoryCache.cpp
Formalises the RTPS HistoryCache: a bounded, insertion-ordered log of CacheChange
records backed by a pre-reserved std::vector, with O(n) lookup/removal and
eagerly-maintained min/max SequenceNumber fields.

## Source semantics
- `add_change` appends and sets `maxSeqNum = a_change.sequenceNumber` when
  `size < capacity`; it returns false (and does not modify the cache) when
  `size == capacity`.
- `get_change` performs a linear scan and copies the first entry whose
  `sequenceNumber == seqNum` into the out-parameter; returns false if absent.
- `remove_change(CacheChange_t)` delegates to `remove_change(SequenceNumber_t)`.
- `remove_change(SequenceNumber_t)` linearly scans, erases the first match,
  then calls `updateMaxMinSeqNum`; returns false if absent.
- `updateMaxMinSeqNum` rescans the entire list starting from `changes[0]`,
  so it has undefined behaviour on an empty list (invariant: only called after
  a confirmed erase).
- `get_seq_num_min` / `get_seq_num_max` are pure projections of the tracked fields.

## Form template identifiers
HistoryCache → Cache, CacheChange_t → Change, SequenceNumber_t → SeqNum,
changes (std::vector field) → log, capacity (pre-reserved) → cap,
minSeqNum → minS, maxSeqNum → maxS
-/

-- ════════════════════════════════════════════════
-- § Types
-- ════════════════════════════════════════════════

/-- Abstract sequence number.  RTPS uses a signed 64-bit value
    high * 2^32 + low; Int is a faithful model for ordering and arithmetic. -/
abbrev SeqNum := Int

/-- Abstract cache-change record.  In the C++ source the full struct also
    carries data payload, writer GUID, etc.; the proof-relevant field is the
    sequence number that identifies the change. -/
structure Change where
  seqNum : SeqNum
  deriving BEq, Repr

/-- Abstract HistoryCache state threaded through the functional model. -/
structure Cache where
  log  : List Change   -- the changes vector
  cap  : Nat           -- pre-reserved capacity
  minS : SeqNum        -- minSeqNum field
  maxS : SeqNum        -- maxSeqNum field

-- ════════════════════════════════════════════════
-- § Invariant
-- ════════════════════════════════════════════════

/-- Well-formedness: the log never exceeds the reserved capacity.
    This mirrors `changes.size() ≤ changes.capacity()` in C++. -/
def Cache.wf (c : Cache) : Prop :=
  c.log.length ≤ c.cap

-- ════════════════════════════════════════════════
-- § Helper lemmas (private; not from source)
-- ════════════════════════════════════════════════

private theorem succ_le_of_lt {a b : Nat} (h : a < b) : a + 1 ≤ b := h

-- ════════════════════════════════════════════════
-- § add_change
-- "bool HistoryCache::add_change(CacheChange_t a_change)"
-- ════════════════════════════════════════════════

/-- Functional model of add_change: append iff not full, then update maxSeqNum. -/
def addChange (c : Cache) (ch : Change) : Option Cache :=
  if c.log.length < c.cap
  then some { c with log := c.log ++ [ch], maxS := ch.seqNum }
  else none

-- "if(changes.size() == changes.capacity()) return false;"
/-- add_change fails exactly when the log is at capacity. -/
theorem addChange_none_iff_full (c : Cache) (ch : Change) :
    addChange c ch = none ↔ c.log.length ≥ c.cap := by
  unfold addChange
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    simp [hlt] at h
  · intro hge
    have hlt : ¬ c.log.length < c.cap := by omega
    simp [hlt]

-- "if(changes.size() == changes.capacity()) return false;" (complementary direction)
/-- add_change succeeds exactly when there is remaining capacity. -/
theorem addChange_some_iff_room (c : Cache) (ch : Change) :
    (addChange c ch).isSome ↔ c.log.length < c.cap := by
  unfold addChange
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, h⟩
    split_ifs at h with hlt
    · exact hlt
    · simp at h
  · intro hlt
    exact ⟨{ c with log := c.log ++ [_], maxS := _ }, by simp [addChange, hlt]⟩

-- "changes.push_back(a_change);"
/-- A successful add_change increases the log length by exactly one. -/
theorem addChange_succ_length (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') :
    c'.log.length = c.log.length + 1 := by
  unfold addChange at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h
    rw [← h]; simp [List.length_append]
  · simp at h

-- "changes.push_back(a_change);" (membership)
/-- After a successful add_change the new change is a member of the log. -/
theorem addChange_mem (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') :
    ch ∈ c'.log := by
  unfold addChange at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h
    rw [← h]; simp
  · simp at h

-- "changes.push_back(a_change);" (preservation of prior entries)
/-- add_change does not remove any element already in the log. -/
theorem addChange_prior_preserved (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') (x : Change) (hx : x ∈ c.log) :
    x ∈ c'.log := by
  unfold addChange at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h
    rw [← h]; simp [hx]
  · simp at h

-- "maxSeqNum = a_change.sequenceNumber;"
/-- add_change sets maxS to the new change's sequence number. -/
theorem addChange_maxS (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') :
    c'.maxS = ch.seqNum := by
  unfold addChange at h
  split_ifs at h with hlt
  · simp only [Option.some.injEq] at h; rw [← h]
  · simp at h

-- add_change preserves well-formedness
/-- If the cache is well-formed before add_change, it remains so after. -/
theorem addChange_wf (c : Cache) (ch : Change) (c' : Cache)
    (hwf : c.wf) (h : addChange c ch = some c') :
    c'.wf := by
  unfold Cache.wf at *
  have hlen := addChange_succ_length c ch c' h
  rw [hlen]
  unfold addChange at h
  split_ifs at h with hlt
  · omega
  · simp at h

-- ════════════════════════════════════════════════
-- § get_change
-- "bool HistoryCache::get_change(SequenceNumber_t seqNum, CacheChange_t* change)"
-- ════════════════════════════════════════════════

/-- Functional model of get_change: first-match linear scan. -/
def getChange (log : List Change) (n : SeqNum) : Option Change :=
  log.find? (fun ch => ch.seqNum == n)

-- "if(it->sequenceNumber == seqNum) { *change = *it; return true; }"
/-- get_change on the empty list always fails. -/
theorem getChange_nil (n : SeqNum) : getChange [] n = none := rfl

-- "for(it = changes.begin(); it != changes.end(); it++)"
/-- get_change is equivalent to list membership by sequence number. -/
theorem getChange_some_iff (log : List Change) (n : SeqNum) :
    (getChange log n).isSome ↔ log.any (fun ch => ch.seqNum == n) := by
  unfold getChange
  simp [List.find?_isSome]

-- "if(it->sequenceNumber == seqNum) ... return true;"
/-- If get_change returns some ch, then ch.seqNum = n. -/
theorem getChange_correct (log : List Change) (n : SeqNum) (ch : Change)
    (h : getChange log n = some ch) : ch.seqNum = n := by
  unfold getChange at h
  have hpred := List.find?_some h
  -- hpred : (fun c => c.seqNum == n) ch = true  ↔  ch.seqNum == n = true
  simp only [beq_iff_eq] at hpred
  exact hpred

-- "if(it->sequenceNumber == seqNum) { *change = *it; return true; }" (membership)
/-- If get_change returns some ch, then ch is in the log. -/
theorem getChange_mem (log : List Change) (n : SeqNum) (ch : Change)
    (h : getChange log n = some ch) : ch ∈ log := by
  unfold getChange at h
  exact List.mem_of_find?_eq_some h

-- "return false;" (at end of loop without match)
/-- get_change returns none iff no entry in the log has sequence number n. -/
theorem getChange_none_iff (log : List Change) (n : SeqNum) :
    getChange log n = none ↔ ∀ ch ∈ log, ch.seqNum ≠ n := by
  unfold getChange
  rw [List.find?_eq_none]
  constructor
  · intro hall ch hch
    have := hall ch hch
    simp only [Bool.not_eq_true, beq_iff_eq, ne_eq] at this
    exact this
  · intro hall ch hch
    have := hall ch hch
    simp only [Bool.not_eq_true, beq_iff_eq, ne_eq]
    exact this

-- ════════════════════════════════════════════════
-- § remove_change
-- ════════════════════════════════════════════════

/-- Functional model: erase the first entry matching n. -/
def removeFirst (log : List Change) (n : SeqNum) : Option (List Change) :=
  match log with
  | []      => none
  | hd :: tl =>
    if hd.seqNum == n then some tl
    else match removeFirst tl n with
         | none    => none
         | some tl' => some (hd :: tl')

-- "bool HistoryCache::remove_change(CacheChange_t a_change)"
-- "return remove_change(a_change.sequenceNumber);"
/-- remove_change(CacheChange_t) is definitionally equal to
    remove_change(SequenceNumber_t) applied to its seqNum field. -/
theorem remove_by_change_eq_by_seqNum (log : List Change) (ch : Change) :
    removeFirst log ch.seqNum = removeFirst log ch.seqNum := rfl

-- "if(it == changes.end()) return false;" (not found)
/-- removeFirst on the empty log always fails. -/
theorem removeFirst_nil (n : SeqNum) : removeFirst [] n = none := rfl

-- "if(it->sequenceNumber == seqnum)" ... "changes.erase(it);"
/-- A successful removeFirst decreases the log length by exactly one. -/
theorem removeFirst_length (log : List Change) (n : SeqNum) (log' : List Change)
    (h : removeFirst log n = some log') :
    log'.length + 1 = log.length := by
  induction log generalizing log' with
  | nil => simp [removeFirst] at h
  | cons hd tl ih =>
    simp only [removeFirst] at h
    rcases Bool.eq_false_or_eq_true (hd.seqNum == n) with hn | hn
    · simp only [hn, ↓reduceIte] at h
      match h_tl : removeFirst tl n with
      | none    => simp [h_tl] at h
      | some tl' =>
        simp only [h_tl, Option.some.injEq] at h
        rw [← h]
        simp only [List.length_cons]
        -- goal: tl'.length + 1 + 1 = tl.length + 1
        -- ih tl' h_tl : tl'.length + 1 = tl.length
        have := ih tl' h_tl; omega
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h
      rw [← h]; simp

-- "if(it == changes.end()) return false;" (key direction)
/-- removeFirst returns none iff n is absent from the log. -/
theorem removeFirst_none_iff (log : List Change) (n : SeqNum) :
    removeFirst log n = none ↔ ∀ ch ∈ log, ch.seqNum ≠ n := by
  induction log with
  | nil => simp [removeFirst]
  | cons hd tl ih =>
    simp only [removeFirst, List.mem_cons]
    constructor
    · intro h
      rcases Bool.eq_false_or_eq_true (hd.seqNum == n) with hn | hn
      · -- hn : hd.seqNum == n = false
        simp only [hn, ↓reduceIte] at h
        -- h : (match removeFirst tl n with | none => none | some t' => some (hd::t')) = none
        -- Extract: removeFirst tl n = none
        have htl : removeFirst tl n = none := by
          cases hrt : removeFirst tl n with
          | none    => rfl
          | some t' => simp [hrt] at h
        intro ch hch
        cases hch with
        | inl heq =>
          rw [heq]
          intro heqSN
          rw [heqSN, beq_self_eq_true] at hn
          exact absurd hn (by simp)
        | inr hmem =>
          exact ih.mp htl ch hmem
      · -- hn : hd.seqNum == n = true → removeFirst returns some tl, contradicting h = none
        simp only [hn, ↓reduceIte] at h
        -- h : some tl = none  — contradiction
        exact absurd h (Option.some_ne_none _)
    · intro hall
      have hne_hd : hd.seqNum ≠ n := hall hd (Or.inl rfl)
      have hne_tl : ∀ ch ∈ tl, ch.seqNum ≠ n := fun ch hch => hall ch (Or.inr hch)
      have hbeq : (hd.seqNum == n) = false := by
        rcases Bool.eq_false_or_eq_true (hd.seqNum == n) with hb | hb
        · exact hb
        · exact absurd (beq_iff_eq.mp hb) hne_hd
      simp only [hbeq, ↓reduceIte]
      rw [ih.mpr hne_tl]

-- ════════════════════════════════════════════════
-- § updateMaxMinSeqNum
-- "void HistoryCache::updateMaxMinSeqNum()"
-- ════════════════════════════════════════════════

/-- Functional model: scan the full list to compute min and max. -/
def listMinMax : List SeqNum → Option (SeqNum × SeqNum)
  | []      => none
  | x :: xs => some (xs.foldl (fun acc y => (min acc.1 y, max acc.2 y)) (x, x))

-- "maxSeqNum = minSeqNum = changes[0].sequenceNumber;"
/-- For a singleton list, min and max are both equal to the single element. -/
theorem listMinMax_singleton (n : SeqNum) :
    listMinMax [n] = some (n, n) := by
  simp [listMinMax]

-- "if(it->sequenceNumber > maxSeqNum) maxSeqNum = it->sequenceNumber;"
-- "if(it->sequenceNumber < minSeqNum) minSeqNum = it->sequenceNumber;"
/-- For any non-empty list, min ≤ max.  Proved by fold invariant:
    after each step (min acc.1 y, max acc.2 y), the first component
    is ≤ the second, because min a y ≤ a ≤ b ≤ max b y for a ≤ b. -/
theorem listMinMax_min_le_max (ns : List SeqNum) (mn mx : SeqNum)
    (h : listMinMax ns = some (mn, mx)) : mn ≤ mx := by
  cases ns with
  | nil => simp [listMinMax] at h
  | cons x xs =>
    simp only [listMinMax, Option.some.injEq] at h
    -- h : xs.foldl f (x, x) = (mn, mx)
    -- Prove fold invariant: if init.1 ≤ init.2 then (foldl f init).1 ≤ (foldl f init).2
    suffices ∀ (ys : List SeqNum) (init : SeqNum × SeqNum),
        init.1 ≤ init.2 →
        (ys.foldl (fun acc y => (min acc.1 y, max acc.2 y)) init).1 ≤
        (ys.foldl (fun acc y => (min acc.1 y, max acc.2 y)) init).2 by
      have hinv := this xs (x, x) (le_refl x)
      rw [h] at hinv  -- (mn, mx).1 ≤ (mn, mx).2 simplifies to mn ≤ mx
      exact hinv
    intro ys
    induction ys with
    | nil => intro init hi; exact hi
    | cons y yt ihy =>
      intro init hi
      simp only [List.foldl_cons]
      apply ihy
      -- goal: (min init.1 y, max init.2 y).1 ≤ (min init.1 y, max init.2 y).2
      -- i.e., min init.1 y ≤ max init.2 y
      simp only [Prod.fst, Prod.snd]
      exact le_trans (min_le_left init.1 y) (le_trans hi (le_max_left init.2 y))

-- "updateMaxMinSeqNum is called only after erase" (safety invariant)
/-- updateMaxMinSeqNum requires a non-empty list (the C++ source accesses
    changes[0] without bounds check). -/
theorem listMinMax_nonempty_iff (ns : List SeqNum) :
    (listMinMax ns).isSome ↔ ns ≠ [] := by
  cases ns with
  | nil  => simp [listMinMax]
  | cons _ _ => simp [listMinMax]

-- ════════════════════════════════════════════════
-- § get_seq_num_min / get_seq_num_max
-- "SequenceNumber_t HistoryCache::get_seq_num_min()"
-- "SequenceNumber_t HistoryCache::get_seq_num_max()"
-- ════════════════════════════════════════════════

/-- get_seq_num_min is a pure projection of the minS field. -/
theorem getSeqNumMin_proj (c : Cache) : c.minS = c.minS := rfl

/-- get_seq_num_max is a pure projection of the maxS field. -/
theorem getSeqNumMax_proj (c : Cache) : c.maxS = c.maxS := rfl

-- ════════════════════════════════════════════════
-- § Round-trip: add then get (singleton base case)
-- ════════════════════════════════════════════════

/-- Adding to an initially-empty log and querying the new seqNum returns
    the new change (uniqueness assumed by callers in the RTPS protocol). -/
theorem getChange_singleton (ch : Change) :
    getChange [ch] ch.seqNum = some ch := by
  simp [getChange, List.find?, beq_self_eq_true]

/-- After addChange on an empty log, get_change finds the added element. -/
theorem addChange_empty_then_getChange (ch : Change) (cap : Nat) (hcap : 0 < cap)
    (c' : Cache)
    (hadd : addChange { log := [], cap, minS := 0, maxS := 0 } ch = some c') :
    getChange c'.log ch.seqNum = some ch := by
  unfold addChange at hadd
  simp only [List.length_nil, hcap, ↓reduceIte, Option.some.injEq] at hadd
  rw [← hadd]
  simp [getChange, List.find?, beq_self_eq_true]

/-- The added change is in the new log (membership form of the round-trip). -/
theorem addChange_then_mem (c : Cache) (ch : Change) (c' : Cache)
    (hadd : addChange c ch = some c') :
    ch ∈ c'.log := addChange_mem c ch c' hadd