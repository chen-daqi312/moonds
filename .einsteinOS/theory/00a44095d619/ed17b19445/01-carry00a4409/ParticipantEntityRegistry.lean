/-!
# MODULE: participant_entity_registry
SOURCES: include/eprosimartps/Participant.h
The RTPS participant owns its writers, readers and listen threads, assigns endpoint ids
from a counter, and shares one listen thread per locator. Only the header is in scope, so
this module models the contract its declarations fix (the .cpp is not among the sources).

## Source semantics
[S1] A new participant has no writers, no readers, no listen threads and id counter 0.
[S2] Creating a stateless writer assigns it the next counter value, appends it to the writer list, and returns true.
[S3] Endpoint ids handed out by one participant are pairwise distinct.
[S4] Assigning an endpoint to listen threads gives every one of its locators a listen thread, creating one (`addNewListenThread`) only for a locator that has none yet.
[S5] Listen threads stay one per locator, and existing threads are never dropped by endpoint creation.
[S6] `removeEndpoint` removes a registered writer or reader and returns true; for an unknown endpoint it returns false and changes nothing.
[S7] Writers sharing a locator list share its listen threads: creating several with the same locators leaves exactly one thread per distinct locator.

## Form template identifiers
Participant → P; writerList → P.writers; readerList → P.readers;
threadListenList (keyed by Locator_t) → P.threads; IdCounter → P.idCounter;
createStatelessWriter → createWriter; assignEnpointToListenThreads → assignThreads;
addNewListenThread → addThread; removeEndpoint → removeEndpoint.
-/

namespace ParticipantEntityRegistry

abbrev Loc := Nat

structure P where
  writers : List Nat
  readers : List Nat
  threads : List Loc
  idCounter : Nat
  deriving DecidableEq, Repr

def newP : P := ⟨[], [], [], 0⟩

def addThread (ts : List Loc) (l : Loc) : List Loc := if l ∈ ts then ts else ts ++ [l]

def assignThreads (ts : List Loc) (ls : List Loc) : List Loc := ls.foldl addThread ts

def createWriter (p : P) (ls : List Loc) : Bool × Nat × P :=
  let id := p.idCounter + 1
  (true, id, { p with writers := p.writers ++ [id], threads := assignThreads p.threads ls,
                      idCounter := id })

def removeEndpoint (p : P) (e : Nat) : Bool × P :=
  if e ∈ p.writers then (true, { p with writers := p.writers.erase e })
  else if e ∈ p.readers then (true, { p with readers := p.readers.erase e })
  else (false, p)

-- § construction

/-- [S1] A new participant is empty with counter 0. -/
theorem newP_empty : newP.writers = [] ∧ newP.readers = [] ∧ newP.threads = [] ∧ newP.idCounter = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- § createStatelessWriter

/-- [S2] Creating a writer returns true, assigns the next id and appends it. -/
theorem createWriter_spec (p : P) (ls : List Loc) :
    (createWriter p ls).1 = true ∧ (createWriter p ls).2.1 = p.idCounter + 1 ∧
    (createWriter p ls).2.2.writers = p.writers ++ [p.idCounter + 1] := ⟨rfl, rfl, rfl⟩

/-- Every registered writer id is at most the counter. -/
def IdsBounded (p : P) : Prop := ∀ x ∈ p.writers, x ≤ p.idCounter

theorem createWriter_bounded (p : P) (ls : List Loc) (h : IdsBounded p) :
    IdsBounded (createWriter p ls).2.2 := by
  intro x hx
  simp only [createWriter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · have := h x hx; simp only [createWriter]; omega
  · simp [createWriter, hx]

/-- [S3] The new id differs from every id already registered. -/
theorem createWriter_fresh (p : P) (ls : List Loc) (h : IdsBounded p) :
    (createWriter p ls).2.1 ∉ p.writers := by
  intro hm
  have hle := h _ hm
  change p.idCounter + 1 ≤ p.idCounter at hle
  omega

/-- [S3] Writer ids stay pairwise distinct. -/
theorem createWriter_nodup (p : P) (ls : List Loc) (h : IdsBounded p) (hn : p.writers.Nodup) :
    (createWriter p ls).2.2.writers.Nodup := by
  simp only [createWriter]
  rw [List.nodup_append]
  refine ⟨hn, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro x hx y hy he
  have := h x hx; simp at hy; omega

-- § listen threads

theorem addThread_mem (ts : List Loc) (l x : Loc) : x ∈ addThread ts l ↔ x ∈ ts ∨ x = l := by
  unfold addThread; split <;> simp_all

theorem assignThreads_mem (ts ls : List Loc) (x : Loc) :
    x ∈ assignThreads ts ls ↔ x ∈ ts ∨ x ∈ ls := by
  induction ls generalizing ts with
  | nil => simp [assignThreads]
  | cons l ls ih =>
    simp only [assignThreads, List.foldl_cons] at *
    rw [ih, addThread_mem]; simp [or_assoc, or_comm (a := x = l)]

/-- [S4] After assignment every locator of the endpoint has a listen thread. -/
theorem assign_covers (ts ls : List Loc) : ∀ l ∈ ls, l ∈ assignThreads ts ls :=
  fun l hl => (assignThreads_mem ts ls l).2 (Or.inr hl)

/-- [S4] A new thread is created only for a locator that has none. -/
theorem addThread_existing (ts : List Loc) (l : Loc) (h : l ∈ ts) : addThread ts l = ts := by
  simp [addThread, h]

/-- [S4] For a locator without a thread, exactly one thread is added. -/
theorem addThread_new (ts : List Loc) (l : Loc) (h : l ∉ ts) : addThread ts l = ts ++ [l] := by
  simp [addThread, h]

theorem addThread_nodup (ts : List Loc) (l : Loc) (h : ts.Nodup) : (addThread ts l).Nodup := by
  unfold addThread; split
  · exact h
  · rename_i hl
    rw [List.nodup_append]
    exact ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, by
      intro x hx y hy; simp at hy; subst hy; intro he; subst he; exact hl hx⟩

/-- [S5] Listen threads stay one per locator. -/
theorem assign_nodup (ts ls : List Loc) (h : ts.Nodup) : (assignThreads ts ls).Nodup := by
  induction ls generalizing ts with
  | nil => exact h
  | cons l ls ih => exact ih _ (addThread_nodup ts l h)

/-- [S5] Creating a writer never drops an existing listen thread. -/
theorem createWriter_keeps_threads (p : P) (ls : List Loc) :
    ∀ t ∈ p.threads, t ∈ (createWriter p ls).2.2.threads :=
  fun t ht => (assignThreads_mem _ _ t).2 (Or.inl ht)

-- § removeEndpoint

/-- [S6] Removing a registered writer returns true and erases it. -/
theorem remove_writer (p : P) (e : Nat) (h : e ∈ p.writers) :
    removeEndpoint p e = (true, { p with writers := p.writers.erase e }) := by
  simp [removeEndpoint, h]

/-- [S6] Removing a registered reader (not a writer) returns true and erases it. -/
theorem remove_reader (p : P) (e : Nat) (hw : e ∉ p.writers) (h : e ∈ p.readers) :
    removeEndpoint p e = (true, { p with readers := p.readers.erase e }) := by
  simp [removeEndpoint, hw, h]

/-- [S6] Removing an unknown endpoint returns false and changes nothing. -/
theorem remove_unknown (p : P) (e : Nat) (hw : e ∉ p.writers) (hr : e ∉ p.readers) :
    removeEndpoint p e = (false, p) := by
  simp [removeEndpoint, hw, hr]

-- § shared locators

/-- [S7] Three writers (no locators, then twice the same one) leave exactly one thread. -/
theorem three_writers_one_thread :
    let p1 := (createWriter newP []).2.2
    let p2 := (createWriter p1 [2222]).2.2
    let p3 := (createWriter p2 [2222]).2.2
    p3.threads = [2222] ∧ p3.writers = [1, 2, 3] := by decide

/-- [S7] Re-assigning the same locators adds no thread. -/
theorem assign_again (ts ls : List Loc) :
    assignThreads (assignThreads ts ls) ls = assignThreads ts ls := by
  suffices ∀ us, (∀ l ∈ ls, l ∈ us) → assignThreads us ls = us from
    this _ (assign_covers ts ls)
  intro us hus
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [assignThreads, List.foldl_cons] at *
    rw [addThread_existing _ _ (hus l (by simp))]
    exact ih (fun x hx => hus x (by simp [hx]))

end ParticipantEntityRegistry