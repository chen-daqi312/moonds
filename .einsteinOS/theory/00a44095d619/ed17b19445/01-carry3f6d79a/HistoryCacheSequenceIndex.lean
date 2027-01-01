/-!
# MODULE: history_cache_sequence_index
SOURCES: include/eprosimartps/HistoryCache.h
The writer-side history: an ordered collection of cache changes indexed by sequence number,
with lookup, insertion, removal (by change or by sequence number) and the minimum / maximum
sequence number held.

## Source semantics
* `get_change(seq)` succeeds exactly when a change with that sequence number is stored, and then
  yields that change.
* `add_change` stores a change; a stored change is afterwards found by its sequence number.
  moonds refuses a change whose sequence number is already present, so sequence numbers stay
  unique.
* `remove_change(seq)` (and `remove_change(change)`, which removes by the change's sequence
  number) deletes the change with that number and keeps every other change.
* `get_seq_num_min` / `get_seq_num_max` are the least / greatest stored sequence numbers, kept up
  to date after every change (`updateMaxMinSeqNum`); every stored number lies between them, and
  both bounds are themselves stored. An empty history has neither.
* The history belongs to exactly one writer (`rtpswriter` back-reference).

## Form template identifiers
CacheChange_t → Change (seq, payload); HistoryCache → History (changes : List Change);
get_change → History.get; add_change → History.add; remove_change(SequenceNumber_t) →
History.removeSeq; remove_change(CacheChange_t) → History.removeChange; get_seq_num_min →
History.minSeq; get_seq_num_max → History.maxSeq; updateMaxMinSeqNum → recomputed by
minSeq / maxSeq on every call.
-/

namespace MoonDDS.History

-- § Model

/-- A cache change: sequence number and serialized payload. -/
structure Change where
  seq : Nat
  payload : List Nat
  deriving DecidableEq, Repr

/-- The history cache: the stored changes in insertion order. -/
structure History where
  changes : List Change

/-- Sequence numbers held by the history. -/
def History.seqs (h : History) : List Nat := h.changes.map (·.seq)

/-- `get_change`: the change with this sequence number, if any. -/
def History.get (h : History) (s : Nat) : Option Change := h.changes.find? (·.seq == s)

/-- `add_change`: store a change unless its sequence number is already used. -/
def History.add (h : History) (c : Change) : Bool × History :=
  if c.seq ∈ h.seqs then (false, h) else (true, ⟨h.changes ++ [c]⟩)

/-- `remove_change(seq)`: delete changes with this sequence number. -/
def History.removeSeq (h : History) (s : Nat) : Bool × History :=
  if s ∈ h.seqs then (true, ⟨h.changes.filter (·.seq != s)⟩) else (false, h)

/-- `remove_change(change)`: removal by the change's sequence number. -/
def History.removeChange (h : History) (c : Change) : Bool × History := h.removeSeq c.seq

/-- Least of a list of numbers. -/
def minOpt : List Nat → Option Nat
  | [] => none
  | a :: l => match minOpt l with
    | none => some a
    | some m => some (min a m)

/-- Greatest of a list of numbers. -/
def maxOpt : List Nat → Option Nat
  | [] => none
  | a :: l => match maxOpt l with
    | none => some a
    | some m => some (max a m)

/-- `get_seq_num_min`. -/
def History.minSeq (h : History) : Option Nat := minOpt h.seqs

/-- `get_seq_num_max`. -/
def History.maxSeq (h : History) : Option Nat := maxOpt h.seqs

-- § Lookup

/-- `get_change` returns a change carrying the requested sequence number. -/
theorem get_seq {h : History} {s : Nat} {c : Change} (hg : h.get s = some c) : c.seq = s := by
  have := List.find?_some hg; simpa using this

/-- `get_change` returns a stored change. -/
theorem get_mem {h : History} {s : Nat} {c : Change} (hg : h.get s = some c) : c ∈ h.changes :=
  List.mem_of_find?_eq_some hg

/-- `get_change` fails exactly when no stored change has that sequence number. -/
theorem get_none_iff (h : History) (s : Nat) : h.get s = none ↔ s ∉ h.seqs := by
  unfold History.get History.seqs
  rw [List.find?_eq_none]
  simp

-- § Insertion

/-- Adding succeeds exactly when the sequence number is new. -/
theorem add_ok_iff (h : History) (c : Change) : (h.add c).1 = true ↔ c.seq ∉ h.seqs := by
  unfold History.add; split <;> simp_all

/-- A refused add leaves the history unchanged. -/
theorem add_refused (h : History) (c : Change) (hr : (h.add c).1 = false) : (h.add c).2 = h := by
  unfold History.add at *; split at hr <;> simp_all

/-- After a successful add the change is found by its sequence number. -/
theorem add_then_get (h : History) (c : Change) (hn : c.seq ∉ h.seqs) :
    (h.add c).2.get c.seq = some c := by
  unfold History.add; rw [if_neg hn]
  unfold History.get
  rw [List.find?_append]
  have : h.changes.find? (·.seq == c.seq) = none := (get_none_iff h c.seq).mpr hn
  simp [this]

/-- Adding keeps every previously stored change. -/
theorem add_keeps (h : History) (c x : Change) (hx : x ∈ h.changes) : x ∈ (h.add c).2.changes := by
  unfold History.add; split <;> simp [hx]

/-- Adding keeps sequence numbers unique. -/
theorem add_nodup (h : History) (c : Change) (hu : h.seqs.Nodup) : (h.add c).2.seqs.Nodup := by
  unfold History.add; split
  · exact hu
  · rename_i hn
    simp [History.seqs, List.nodup_append] at *
    exact ⟨hu, fun a ha he => hn a ha he⟩

-- § Removal

/-- Removal succeeds exactly when the sequence number is stored. -/
theorem removeSeq_ok_iff (h : History) (s : Nat) : (h.removeSeq s).1 = true ↔ s ∈ h.seqs := by
  unfold History.removeSeq; split <;> simp_all

/-- After removal no change with that sequence number is found. -/
theorem removeSeq_then_get (h : History) (s : Nat) : (h.removeSeq s).2.get s = none := by
  unfold History.removeSeq; split
  · unfold History.get; rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; exact hx.2
  · rename_i hn; exact (get_none_iff h s).mpr hn

/-- Removal keeps every change with a different sequence number. -/
theorem removeSeq_keeps (h : History) (s : Nat) (x : Change) (hx : x ∈ h.changes) (hs : x.seq ≠ s) :
    x ∈ (h.removeSeq s).2.changes := by
  unfold History.removeSeq; split <;> simp [hx, hs]

/-- Removal never adds a change. -/
theorem removeSeq_sub (h : History) (s : Nat) (x : Change) (hx : x ∈ (h.removeSeq s).2.changes) :
    x ∈ h.changes := by
  unfold History.removeSeq at hx; split at hx <;> simp_all

/-- Removing a change is removing its sequence number. -/
theorem removeChange_eq (h : History) (c : Change) : h.removeChange c = h.removeSeq c.seq := rfl

/-- Add then remove of a fresh change restores the history. -/
theorem add_remove (h : History) (c : Change) (hn : c.seq ∉ h.seqs) :
    ((h.add c).2.removeSeq c.seq).2 = h := by
  unfold History.add; rw [if_neg hn]
  unfold History.removeSeq
  have hin : c.seq ∈ History.seqs ⟨h.changes ++ [c]⟩ := by simp [History.seqs]
  rw [if_pos hin]
  have hf : h.changes.filter (·.seq != c.seq) = h.changes := by
    rw [List.filter_eq_self]; intro x hx
    have : x.seq ≠ c.seq := fun he => hn (by simp [History.seqs]; exact ⟨x, hx, he⟩)
    simp [this]
  simp [List.filter_append, hf]

-- § Minimum and maximum sequence numbers

/-- The minimum is at most every stored number. -/
theorem minOpt_le : ∀ (l : List Nat) (m x : Nat), minOpt l = some m → x ∈ l → m ≤ x := by
  intro l; induction l with
  | nil => intro m x h; simp [minOpt] at h
  | cons a t ih =>
    intro m x h hx
    simp only [minOpt] at h
    cases ht : minOpt t with
    | none =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hm => cases t with
        | nil => cases hm
        | cons b t' => simp [minOpt] at ht; split at ht <;> simp at ht
    | some k =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.min_le_left _ _
      | tail _ hm => exact Nat.le_trans (Nat.min_le_right _ _) (ih k x ht hm)

/-- The maximum is at least every stored number. -/
theorem le_maxOpt : ∀ (l : List Nat) (m x : Nat), maxOpt l = some m → x ∈ l → x ≤ m := by
  intro l; induction l with
  | nil => intro m x h; simp [maxOpt] at h
  | cons a t ih =>
    intro m x h hx
    simp only [maxOpt] at h
    cases ht : maxOpt t with
    | none =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hm => cases t with
        | nil => cases hm
        | cons b t' => simp [maxOpt] at ht; split at ht <;> simp at ht
    | some k =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.le_max_left _ _
      | tail _ hm => exact Nat.le_trans (ih k x ht hm) (Nat.le_max_right _ _)

/-- The minimum is itself stored. -/
theorem minOpt_mem : ∀ (l : List Nat) (m : Nat), minOpt l = some m → m ∈ l := by
  intro l; induction l with
  | nil => intro m h; simp [minOpt] at h
  | cons a t ih =>
    intro m h; simp only [minOpt] at h
    cases ht : minOpt t with
    | none => rw [ht] at h; simp at h; simp [h]
    | some k =>
      rw [ht] at h; simp at h; subst h
      rcases Nat.le_total a k with hle | hle
      · simp [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hle]; exact List.mem_cons_of_mem _ (ih k ht)

/-- The maximum is itself stored. -/
theorem maxOpt_mem : ∀ (l : List Nat) (m : Nat), maxOpt l = some m → m ∈ l := by
  intro l; induction l with
  | nil => intro m h; simp [maxOpt] at h
  | cons a t ih =>
    intro m h; simp only [maxOpt] at h
    cases ht : maxOpt t with
    | none => rw [ht] at h; simp at h; simp [h]
    | some k =>
      rw [ht] at h; simp at h; subst h
      rcases Nat.le_total a k with hle | hle
      · rw [Nat.max_eq_right hle]; exact List.mem_cons_of_mem _ (ih k ht)
      · simp [Nat.max_eq_left hle]

/-- The extremes exist exactly when the list is nonempty. -/
theorem minOpt_none_iff (l : List Nat) : minOpt l = none ↔ l = [] := by
  cases l with
  | nil => simp [minOpt]
  | cons a t => simp only [minOpt]; split <;> simp

/-- The maximum exists exactly when the list is nonempty. -/
theorem maxOpt_none_iff (l : List Nat) : maxOpt l = none ↔ l = [] := by
  cases l with
  | nil => simp [maxOpt]
  | cons a t => simp only [maxOpt]; split <;> simp

/-- Every stored sequence number lies between `get_seq_num_min` and `get_seq_num_max`. -/
theorem seq_between (h : History) (lo hi s : Nat) (hl : h.minSeq = some lo) (hh : h.maxSeq = some hi)
    (hs : s ∈ h.seqs) : lo ≤ s ∧ s ≤ hi :=
  ⟨minOpt_le _ _ _ hl hs, le_maxOpt _ _ _ hh hs⟩

/-- Both bounds are sequence numbers of stored changes, hence retrievable by `get_change`. -/
theorem bounds_retrievable (h : History) (lo hi : Nat) (hl : h.minSeq = some lo)
    (hh : h.maxSeq = some hi) : (h.get lo).isSome ∧ (h.get hi).isSome := by
  have h1 := minOpt_mem _ _ hl
  have h2 := maxOpt_mem _ _ hh
  constructor
  · cases hg : h.get lo with
    | none => exact absurd h1 ((get_none_iff h lo).mp hg)
    | some _ => rfl
  · cases hg : h.get hi with
    | none => exact absurd h2 ((get_none_iff h hi).mp hg)
    | some _ => rfl

/-- An empty history has no minimum and no maximum. -/
theorem empty_bounds : (History.mk []).minSeq = none ∧ (History.mk []).maxSeq = none := ⟨rfl, rfl⟩

/-- The minimum never exceeds the maximum. -/
theorem min_le_max (h : History) (lo hi : Nat) (hl : h.minSeq = some lo) (hh : h.maxSeq = some hi) :
    lo ≤ hi :=
  le_maxOpt _ _ _ hh (minOpt_mem _ _ hl)

/-- After adding a change its number is within the updated bounds (bounds are kept current). -/
theorem add_within_bounds (h : History) (c : Change) (hn : c.seq ∉ h.seqs) (lo hi : Nat)
    (hl : (h.add c).2.minSeq = some lo) (hh : (h.add c).2.maxSeq = some hi) :
    lo ≤ c.seq ∧ c.seq ≤ hi := by
  apply seq_between _ lo hi c.seq hl hh
  unfold History.add; rw [if_neg hn]; simp [History.seqs]

-- § Ownership

/-- A history paired with the writer that owns it (`rtpswriter`). -/
structure OwnedHistory (W : Type) where
  owner : W
  hist : History

/-- Changing the stored changes never changes the owning writer. -/
theorem owner_stable {W : Type} (o : OwnedHistory W) (c : Change) :
    ({ o with hist := (o.hist.add c).2 } : OwnedHistory W).owner = o.owner := rfl

end MoonDDS.History