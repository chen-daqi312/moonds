/-!
# MODULE: participant_listen_registry
SOURCES: include/eprosimartps/Participant.h, src/cpp/Participant.cpp
The participant owns its writers, its readers and one listen thread per receive locator.
Creating an endpoint attaches it to every listen thread already bound to one of its
locators and opens a new listen thread for each locator nobody listens on yet; removing an
endpoint detaches it everywhere and closes listen threads left with no endpoint.

## Source semantics
* An endpoint has a type, writer ('W') or reader ('R'); any other type is rejected with
  ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE.
* For every unicast and every multicast locator of the endpoint: if some listen threads already
  listen on that locator, the endpoint is attached to each of them; otherwise a new listen thread
  is created for that locator and the endpoint is attached to it.
* Hence after creation every locator of the endpoint is served by a listen thread the endpoint is
  attached to, existing threads keep their locators and endpoints, and no thread is created for
  a locator that already had one.
* In the source, the new thread is handed back through a pointer parameter passed by value, so
  the caller's pointer stays NULL and the endpoint is not attached; moonds returns the new thread
  and attaches the endpoint (the specified behaviour above).
* `removeEndpoint` looks the endpoint up among writers, then readers, by GUID; if absent it
  returns false and changes nothing; otherwise it erases it from its list and from every listen
  thread, and closes a listen thread whose writer and reader sets become empty. (The source erases
  from vectors while iterating them; moonds filters instead, with the same intended result.)
* A writer created stateless is initialised from its parameters before being attached.

## Form template identifiers
Participant → Part; writerList / readerList → Part.writers / Part.readers; threadListenList →
Part.threads; ThreadListen (locList, assoc_writers, assoc_readers) → LThread (locs, writers,
readers); assignEnpointToListenThreads → assignAll; per-locator step → assignLoc;
addNewListenThread → newThread; addEndpoint → attach; removeEndpoint → removeEp;
ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE → EpType.parse returning none.
-/

namespace MoonDDS.Participant

-- § Model

/-- Endpoint type: writer or reader. -/
inductive EpType | writer | reader
  deriving DecidableEq, Repr

/-- Parsing the source's type character; anything else is the incorrect-endpoint-type error. -/
def EpType.parse : Char → Option EpType
  | 'W' => some .writer
  | 'R' => some .reader
  | _ => none

/-- A listen thread: the locators it listens on and the endpoints attached to it. -/
structure LThread where
  locs : List Nat
  writers : List Nat
  readers : List Nat
  deriving DecidableEq, Repr

/-- `addEndpoint`: attach an endpoint GUID to a thread according to its type. -/
def attach (t : LThread) (ty : EpType) (g : Nat) : LThread :=
  match ty with
  | .writer => { t with writers := g :: t.writers }
  | .reader => { t with readers := g :: t.readers }

/-- Endpoints attached to a thread of a given type. -/
def eps (t : LThread) : EpType → List Nat
  | .writer => t.writers
  | .reader => t.readers

/-- `addNewListenThread` (as moonds does it): a thread on one locator with the endpoint attached. -/
def newThread (loc : Nat) (ty : EpType) (g : Nat) : LThread := attach ⟨[loc], [], []⟩ ty g

/-- One locator: attach to every thread on it, or open a new thread if there is none. -/
def assignLoc (ts : List LThread) (ty : EpType) (g loc : Nat) : List LThread :=
  if ts.any (fun t => loc ∈ t.locs) then ts.map (fun t => if loc ∈ t.locs then attach t ty g else t)
  else ts ++ [newThread loc ty g]

/-- `assignEnpointToListenThreads` over all unicast then multicast locators. -/
def assignAll (ts : List LThread) (ty : EpType) (g : Nat) (locs : List Nat) : List LThread :=
  locs.foldl (fun acc l => assignLoc acc ty g l) ts

/-- A locator is served for an endpoint when some thread listens on it with the endpoint attached. -/
def Served (ts : List LThread) (ty : EpType) (g loc : Nat) : Prop :=
  ∃ t ∈ ts, loc ∈ t.locs ∧ g ∈ eps t ty

-- § Endpoint type

/-- 'W' and 'R' are the only accepted endpoint types. -/
theorem parse_spec : EpType.parse 'W' = some .writer ∧ EpType.parse 'R' = some .reader ∧
    EpType.parse 'X' = none := ⟨rfl, rfl, rfl⟩

/-- Any character other than 'W' and 'R' is rejected. -/
theorem parse_reject (c : Char) (hw : c ≠ 'W') (hr : c ≠ 'R') : EpType.parse c = none := by
  unfold EpType.parse; split <;> simp_all

-- § Attaching

/-- Attaching keeps the thread's locators. -/
theorem attach_locs (t : LThread) (ty : EpType) (g : Nat) : (attach t ty g).locs = t.locs := by
  cases ty <;> rfl

/-- Attaching adds the endpoint to the set of its own type. -/
theorem attach_mem (t : LThread) (ty : EpType) (g : Nat) : g ∈ eps (attach t ty g) ty := by
  cases ty <;> simp [attach, eps]

/-- Attaching keeps every endpoint already attached, of either type. -/
theorem attach_keeps (t : LThread) (ty ty' : EpType) (g g' : Nat) (h : g' ∈ eps t ty') :
    g' ∈ eps (attach t ty g) ty' := by
  cases ty <;> cases ty' <;> simp_all [attach, eps]

/-- A new thread listens on exactly its locator and has the endpoint attached. -/
theorem newThread_spec (loc : Nat) (ty : EpType) (g : Nat) :
    (newThread loc ty g).locs = [loc] ∧ g ∈ eps (newThread loc ty g) ty :=
  ⟨attach_locs _ _ _, attach_mem _ _ _⟩

-- § The pointer-by-value defect

/-- A function that only receives a copy of the caller's pointer cannot change the caller's. -/
def byValueUpdate {α : Type} (_callerPtr : Option α) (_newObj : α) : Unit := ()

/-- The caller's pointer after `addNewListenThread(loc, ptr)`: still what it was (NULL). -/
def callerAfter {α : Type} (callerPtr : Option α) (newObj : α) : Option α :=
  let _ := byValueUpdate callerPtr newObj
  callerPtr

/-- In the source the caller still holds NULL after creating the thread. -/
theorem source_ptr_stays_null {α : Type} (o : α) : callerAfter (none : Option α) o = none := rfl

/-- moonds returns the new thread, so the endpoint is attached to it. -/
theorem port_new_thread_attached (loc : Nat) (ty : EpType) (g : Nat) :
    Served [newThread loc ty g] ty g loc := by
  refine ⟨newThread loc ty g, by simp, ?_, attach_mem _ _ _⟩
  simp [newThread, attach_locs]

-- § Assignment

/-- After handling one locator, that locator is served for the endpoint. -/
theorem assignLoc_serves (ts : List LThread) (ty : EpType) (g loc : Nat) :
    Served (assignLoc ts ty g loc) ty g loc := by
  unfold assignLoc
  split
  · rename_i h
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨t, ht, hl⟩ := h
    refine ⟨attach t ty g, ?_, by rw [attach_locs]; exact hl, attach_mem _ _ _⟩
    exact List.mem_map.mpr ⟨t, ht, by simp [hl]⟩
  · exact ⟨newThread loc ty g, by simp, by simp [newThread, attach_locs], attach_mem _ _ _⟩

/-- Handling a locator never un-serves anything served before. -/
theorem assignLoc_mono (ts : List LThread) (ty ty' : EpType) (g g' loc loc' : Nat)
    (h : Served ts ty' g' loc') : Served (assignLoc ts ty g loc) ty' g' loc' := by
  obtain ⟨t, ht, hl, hg⟩ := h
  unfold assignLoc
  split
  · by_cases hc : loc ∈ t.locs
    · refine ⟨attach t ty g, List.mem_map.mpr ⟨t, ht, by simp [hc]⟩, ?_, attach_keeps _ _ _ _ _ hg⟩
      rw [attach_locs]; exact hl
    · exact ⟨t, List.mem_map.mpr ⟨t, ht, by simp [hc]⟩, hl, hg⟩
  · exact ⟨t, by simp [ht], hl, hg⟩

/-- After assignment every locator of the endpoint is served for it. -/
theorem assignAll_serves : ∀ (locs : List Nat) (ts : List LThread) (ty : EpType) (g : Nat),
    ∀ l ∈ locs, Served (assignAll ts ty g locs) ty g l := by
  intro locs; induction locs with
  | nil => intro ts ty g l hl; cases hl
  | cons a rest ih =>
    intro ts ty g l hl
    simp only [assignAll, List.foldl_cons]
    have key : ∀ (r : List Nat) (us : List LThread), Served us ty g l →
        Served (r.foldl (fun acc x => assignLoc acc ty g x) us) ty g l := by
      intro r; induction r with
      | nil => intro us h; exact h
      | cons b r' ihr => intro us h; exact ihr _ (assignLoc_mono _ _ _ _ _ _ _ h)
    cases hl with
    | head => exact key rest _ (assignLoc_serves _ _ _ _)
    | tail _ hm => exact ih _ ty g l hm

/-- Assignment preserves what other endpoints were already served on. -/
theorem assignAll_mono : ∀ (locs : List Nat) (ts : List LThread) (ty ty' : EpType) (g g' l : Nat),
    Served ts ty' g' l → Served (assignAll ts ty g locs) ty' g' l := by
  intro locs; induction locs with
  | nil => intro ts ty ty' g g' l h; exact h
  | cons a rest ih =>
    intro ts ty ty' g g' l h
    exact ih _ ty ty' g g' l (assignLoc_mono _ _ _ _ _ _ _ h)

/-- No thread is opened for a locator that already had one: the thread count is unchanged. -/
theorem assignLoc_existing_no_new (ts : List LThread) (ty : EpType) (g loc : Nat)
    (h : ∃ t ∈ ts, loc ∈ t.locs) : (assignLoc ts ty g loc).length = ts.length := by
  unfold assignLoc
  have : ts.any (fun t => loc ∈ t.locs) = true := by
    obtain ⟨t, ht, hl⟩ := h; exact List.any_eq_true.mpr ⟨t, ht, by simp [hl]⟩
  simp [this]

/-- A locator nobody listened on opens exactly one new thread. -/
theorem assignLoc_fresh_one_new (ts : List LThread) (ty : EpType) (g loc : Nat)
    (h : ∀ t ∈ ts, loc ∉ t.locs) : (assignLoc ts ty g loc).length = ts.length + 1 := by
  unfold assignLoc
  have : ts.any (fun t => loc ∈ t.locs) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨t, ht, hl⟩ := List.any_eq_true.mp hc
    exact h t ht (by simpa using hl)
  simp [this]

/-- Existing threads keep their locators (the locator lists are never edited). -/
theorem assignLoc_locs_preserved (ts : List LThread) (ty : EpType) (g loc : Nat) :
    (ts.map (·.locs)).isPrefixOf ((assignLoc ts ty g loc).map (·.locs)) = true := by
  unfold assignLoc
  split
  · have : (ts.map fun t => if loc ∈ t.locs then attach t ty g else t).map (·.locs) = ts.map (·.locs) := by
      rw [List.map_map]; apply List.map_congr_left; intro t _
      by_cases hc : loc ∈ t.locs <;> simp [hc, attach_locs]
    rw [this]; exact List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)
  · simp only [List.map_append]
    exact List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)

-- § Participant and removal

/-- The participant's registries. -/
structure Part where
  writers : List Nat
  readers : List Nat
  threads : List LThread

/-- Detach a GUID from a thread, from both sets. -/
def detach (t : LThread) (g : Nat) : LThread :=
  { t with writers := t.writers.filter (· != g), readers := t.readers.filter (· != g) }

/-- Whether a thread still serves any endpoint. -/
def LThread.live (t : LThread) : Bool := !t.writers.isEmpty || !t.readers.isEmpty

/-- `removeEndpoint` as moonds does it. -/
def removeEp (p : Part) (g : Nat) : Bool × Part :=
  if g ∈ p.writers ∨ g ∈ p.readers then
    (true, ⟨p.writers.filter (· != g), p.readers.filter (· != g),
            (p.threads.map (detach · g)).filter LThread.live⟩)
  else (false, p)

/-- Removing an unknown endpoint fails and changes nothing. -/
theorem removeEp_absent (p : Part) (g : Nat) (hw : g ∉ p.writers) (hr : g ∉ p.readers) :
    removeEp p g = (false, p) := by
  unfold removeEp; simp [hw, hr]

/-- Removing a known endpoint succeeds. -/
theorem removeEp_present (p : Part) (g : Nat) (h : g ∈ p.writers ∨ g ∈ p.readers) :
    (removeEp p g).1 = true := by
  unfold removeEp; simp [h]

/-- After removal the endpoint is in neither the writer nor the reader list. -/
theorem removeEp_gone (p : Part) (g : Nat) :
    g ∉ (removeEp p g).2.writers ∧ g ∉ (removeEp p g).2.readers := by
  unfold removeEp; split
  · simp
  · rename_i h; simp at h; exact ⟨h.1, h.2⟩

/-- After removal no listen thread has the endpoint attached. -/
theorem removeEp_detached (p : Part) (g : Nat) (h : g ∈ p.writers ∨ g ∈ p.readers) :
    ∀ t ∈ (removeEp p g).2.threads, g ∉ t.writers ∧ g ∉ t.readers := by
  unfold removeEp; simp only [h, if_true]
  intro t ht
  simp only [List.mem_filter, List.mem_map] at ht
  obtain ⟨⟨u, _, rfl⟩, _⟩ := ht
  simp [detach]

/-- After removal every remaining listen thread still serves some endpoint. -/
theorem removeEp_threads_live (p : Part) (g : Nat) (h : g ∈ p.writers ∨ g ∈ p.readers) :
    ∀ t ∈ (removeEp p g).2.threads, t.live = true := by
  unfold removeEp; simp only [h, if_true]
  intro t ht; exact (List.mem_filter.mp ht).2

/-- Other endpoints stay registered after a removal. -/
theorem removeEp_keeps_others (p : Part) (g g' : Nat) (hne : g' ≠ g) :
    (g' ∈ p.writers → g' ∈ (removeEp p g).2.writers) ∧
    (g' ∈ p.readers → g' ∈ (removeEp p g).2.readers) := by
  unfold removeEp; split <;> simp_all

/-- A thread that also served another endpoint survives, still listening on its locators. -/
theorem removeEp_keeps_shared_thread (p : Part) (g g' : Nat) (hne : g' ≠ g)
    (h : g ∈ p.writers ∨ g ∈ p.readers) (t : LThread) (ht : t ∈ p.threads) (hg : g' ∈ t.writers) :
    ∃ t' ∈ (removeEp p g).2.threads, t'.locs = t.locs ∧ g' ∈ t'.writers := by
  unfold removeEp; simp only [h, if_true]
  refine ⟨detach t g, ?_, rfl, by simp [detach, hg, hne]⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
  have : g' ∈ (detach t g).writers := by simp [detach, hg, hne]
  have hne' : (detach t g).writers ≠ [] := List.ne_nil_of_mem this
  simp [LThread.live, List.isEmpty_iff, hne']

-- § Stateless writer creation

/-- Writer parameters copied into a stateless writer on creation. -/
structure WriterParams where
  pushMode : Bool
  heartbeatPeriod : Nat
  nackResponseDelay : Nat
  nackSupressionDuration : Nat
  resendDataPeriod : Nat
  historySize : Nat

/-- `createStatelessWriter`: initialise from the parameters, then assign to listen threads. -/
def createStatelessWriter (ts : List LThread) (g : Nat) (locs : List Nat) (wp : WriterParams) :
    WriterParams × List LThread := (wp, assignAll ts .writer g locs)

/-- Creation keeps the parameters and serves every locator of the new writer. -/
theorem createStatelessWriter_spec (ts : List LThread) (g : Nat) (locs : List Nat) (wp : WriterParams) :
    (createStatelessWriter ts g locs wp).1 = wp ∧
    ∀ l ∈ locs, Served (createStatelessWriter ts g locs wp).2 .writer g l :=
  ⟨rfl, assignAll_serves locs ts .writer g⟩

end MoonDDS.Participant