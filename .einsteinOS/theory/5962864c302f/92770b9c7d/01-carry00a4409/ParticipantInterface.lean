/-!
# MODULE: participant_interface
SOURCES: include/eprosimartps/Participant.h
Contract of the RTPS `Participant`: it owns writers, readers and listen threads, creates stateless
writers/readers from parameter structures and removes endpoints.

## Source semantics
* A participant holds a protocol version, vendor id, default locator lists and a GUID.
* `createStatelessWriter` / `createStatelessReader` add one endpoint of the right kind.
* `removeEndpoint` removes an endpoint from the participant.
* Entity ids come from a private counter (`IdCounter`), which only grows.
* The header fixes the interface only; this module abstracts the creation bookkeeping as
  "append the endpoint, return true".

## Form template identifiers
Participant -> Participant ; StatelessWriter -> Writer ; StatelessReader -> Reader ;
writerList/readerList -> writers/readers ; IdCounter -> idCounter ;
createStatelessWriter/Reader -> createWriter/createReader ; removeEndpoint -> removeEndpoint
-/

namespace ParticipantInterface

-- § model
structure Participant where
  writers : List Nat
  readers : List Nat
  idCounter : Nat
  listenThreads : List Nat

/-- `createStatelessWriter`: register the writer. -/
def createWriter (p : Participant) (w : Nat) : Bool × Participant :=
  (true, { p with writers := p.writers ++ [w], idCounter := p.idCounter + 1 })

/-- `createStatelessReader`: register the reader. -/
def createReader (p : Participant) (r : Nat) : Bool × Participant :=
  (true, { p with readers := p.readers ++ [r], idCounter := p.idCounter + 1 })

/-- `removeEndpoint`: remove from whichever list holds it; true iff it was present. -/
def removeEndpoint (p : Participant) (e : Nat) : Bool × Participant :=
  if p.writers.contains e || p.readers.contains e then
    (true, { p with writers := p.writers.filter (fun x => x != e),
                    readers := p.readers.filter (fun x => x != e) })
  else (false, p)

-- § creation
/-- Creating a writer succeeds. -/
theorem createWriter_ok (p : Participant) (w : Nat) : (createWriter p w).1 = true := rfl

/-- Creating a reader succeeds. -/
theorem createReader_ok (p : Participant) (r : Nat) : (createReader p r).1 = true := rfl

/-- Creating a writer adds exactly one writer. -/
theorem createWriter_count (p : Participant) (w : Nat) :
    (createWriter p w).2.writers.length = p.writers.length + 1 := by
  simp [createWriter]

/-- Creating a writer leaves the readers alone. -/
theorem createWriter_readers (p : Participant) (w : Nat) :
    (createWriter p w).2.readers = p.readers := rfl

/-- Creating a reader adds exactly one reader. -/
theorem createReader_count (p : Participant) (r : Nat) :
    (createReader p r).2.readers.length = p.readers.length + 1 := by
  simp [createReader]

/-- Creating a reader leaves the writers alone. -/
theorem createReader_writers (p : Participant) (r : Nat) :
    (createReader p r).2.writers = p.writers := rfl

/-- The new writer is the last one. -/
theorem createWriter_last (p : Participant) (w : Nat) :
    (createWriter p w).2.writers = p.writers ++ [w] := rfl

-- § entity id counter
/-- Every creation makes the id counter strictly bigger. -/
theorem createWriter_counter_grows (p : Participant) (w : Nat) :
    p.idCounter < (createWriter p w).2.idCounter := by
  show p.idCounter < p.idCounter + 1
  omega

/-- Creation never reuses an id: the counter before differs from the counter after. -/
theorem createReader_counter_fresh (p : Participant) (r : Nat) :
    (createReader p r).2.idCounter ≠ p.idCounter := by
  show p.idCounter + 1 ≠ p.idCounter
  omega

/-- Two creations in a row use two different counter values. -/
theorem two_creations_distinct_ids (p : Participant) (w r : Nat) :
    p.idCounter < (createReader (createWriter p w).2 r).2.idCounter := by
  show p.idCounter < p.idCounter + 1 + 1
  omega

-- § removal
/-- Removing an unknown endpoint fails and changes nothing. -/
theorem removeEndpoint_absent (p : Participant) (e : Nat)
    (hw : p.writers.contains e = false) (hr : p.readers.contains e = false) :
    removeEndpoint p e = (false, p) := by
  unfold removeEndpoint
  rw [hw, hr]
  simp

/-- Removing a known writer succeeds. -/
theorem removeEndpoint_present_writer (p : Participant) (e : Nat)
    (hw : p.writers.contains e = true) : (removeEndpoint p e).1 = true := by
  unfold removeEndpoint
  rw [hw]
  simp

/-- Removal never grows the writer list. -/
theorem removeEndpoint_writers_le (p : Participant) (e : Nat) :
    (removeEndpoint p e).2.writers.length ≤ p.writers.length := by
  unfold removeEndpoint
  split
  · show (p.writers.filter (fun x => x != e)).length ≤ p.writers.length
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- Removal never grows the reader list. -/
theorem removeEndpoint_readers_le (p : Participant) (e : Nat) :
    (removeEndpoint p e).2.readers.length ≤ p.readers.length := by
  unfold removeEndpoint
  split
  · show (p.readers.filter (fun x => x != e)).length ≤ p.readers.length
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- Removal does not touch the id counter. -/
theorem removeEndpoint_counter (p : Participant) (e : Nat) :
    (removeEndpoint p e).2.idCounter = p.idCounter := by
  unfold removeEndpoint
  split <;> rfl

end ParticipantInterface