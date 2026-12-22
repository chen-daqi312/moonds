/-!
# MODULE: session_store
SOURCES: session.go
The session storage abstraction (`SessionService`: Create/Get/List/Delete/AppendEvent), the
`Session` handle that delegates appends to its backing store, and the request types.

## Source semantics
* `Session.AppendEvent(ctx, ev)` is exactly `store.AppendEvent(ctx, {Session: s, Event: ev})`
  on the session's own backing store (the Go port of python `SessionService.append_event`).
* A session is identified by (AppName, UserID, SessionID). `Create` requires AppName and
  UserID, assigns a fresh id when SessionID is empty, and may set an initial state.
* `Get` returns the identified session; `NumRecentEvents > 0` keeps only the newest N events
  and a set `After` keeps events at or after that time. `List` returns the sessions of one
  (AppName, UserID). `Delete` removes exactly one session.
* The interface fixes only signatures; the laws above are stated against `InMem`, a
  reference store (mirroring adk-python's in-memory service) that implementations must match.

## Form template identifiers
SessionService → Service / InMem; Session → Session; Session.AppendEvent → Session.appendEvent;
SessionCreateRequest → CreateReq; SessionGetRequest → GetReq; SessionListRequest → ListReq;
SessionDeleteRequest → DeleteReq; SessionAppendEventRequest → AppendReq.
-/

namespace EinsteinOS.Adk.Session

abbrev Err := String
abbrev Time := Nat
abbrev Val := String

/-- An event, abstracted by id and timestamp. -/
structure Ev where
  id : String
  time : Time
  deriving DecidableEq

-- § Session handle and delegation

/-- `Session`: identity plus a handle of its backing storage. -/
structure Session where
  id : String
  appName : String
  userID : String
  store : Nat
  deriving DecidableEq

/-- `SessionAppendEventRequest`. -/
structure AppendReq where
  session : Session
  event : Ev

/-- `SessionCreateRequest`. -/
structure CreateReq where
  appName : String
  userID : String
  sessionID : String := ""
  state : List (String × Val) := []

/-- `SessionGetRequest` (`After` zero value = `none`). -/
structure GetReq where
  appName : String
  userID : String
  sessionID : String
  numRecentEvents : Nat := 0
  after : Option Time := none

/-- `SessionListRequest`. -/
structure ListReq where
  appName : String
  userID : String

/-- `SessionDeleteRequest`. -/
structure DeleteReq where
  appName : String
  userID : String
  sessionID : String

/-- The `SessionService` interface over an abstract storage state `σ`. -/
structure Service (σ : Type) where
  create : σ → CreateReq → σ × Except Err Session
  get : σ → GetReq → Except Err (Session × List Ev)
  list : σ → ListReq → List Session
  delete : σ → DeleteReq → σ × Except Err Unit
  appendEvent : σ → AppendReq → σ × Except Err Unit

/-- `Session.AppendEvent`: dispatch to the session's own backing store. -/
def Session.appendEvent {σ} (stores : Nat → Service σ) (st : σ) (s : Session) (e : Ev) :
    σ × Except Err Unit :=
  (stores s.store).appendEvent st { session := s, event := e }

/-- "AppendEvent appends the event to the session": it is exactly the store's AppendEvent on
the request `{Session: s, Event: event}`. -/
theorem appendEvent_delegates {σ} (stores : Nat → Service σ) (st : σ) (s : Session) (e : Ev) :
    s.appendEvent stores st e = (stores s.store).appendEvent st ⟨s, e⟩ := rfl

/-- The request handed to the store names this very session and event. -/
theorem appendEvent_request_fields (s : Session) (e : Ev) :
    (AppendReq.mk s e).session = s ∧ (AppendReq.mk s e).event = e := ⟨rfl, rfl⟩

/-- Two sessions with the same backing store use the same AppendEvent implementation. -/
theorem same_store_same_impl {σ} (stores : Nat → Service σ) (s t : Session)
    (h : s.store = t.store) : (stores s.store).appendEvent = (stores t.store).appendEvent := by
  rw [h]

-- § Reference in-memory store

/-- A session's identifying key: (AppName, UserID, SessionID). -/
abbrev Key := String × String × String

/-- Stored data of a session. -/
structure Data where
  state : List (String × Val)
  events : List Ev

/-- The reference store: a finite map plus its key set. -/
structure Store where
  data : Key → Option Data
  keys : List Key

def Store.empty : Store := ⟨fun _ => none, []⟩

def Store.set (st : Store) (k : Key) (d : Option Data) : Store :=
  { data := fun x => if x = k then d else st.data x,
    keys := if k ∈ st.keys then st.keys else k :: st.keys }

def mkSession (k : Key) : Session := ⟨k.2.2, k.1, k.2.1, 0⟩

/-- The session id `Create` uses: the requested one, or `fresh` when unset. -/
def sidOf (fresh : String) (r : CreateReq) : String := if r.sessionID = "" then fresh else r.sessionID

/-- The key `Create` uses. -/
def keyOf (fresh : String) (r : CreateReq) : Key := (r.appName, r.userID, sidOf fresh r)

/-- `Create`; `fresh` is the id the service would assign. -/
def InMem.create (fresh : String) (st : Store) (r : CreateReq) : Store × Except Err Session :=
  if r.appName = "" ∨ r.userID = "" then (st, .error "app name and user id are required")
  else
    match st.data (keyOf fresh r) with
    | some _ => (st, .error "session already exists")
    | none => (st.set (keyOf fresh r) (some ⟨r.state, []⟩), .ok (mkSession (keyOf fresh r)))

/-- Any session `Create` returns is `mkSession` of its key, stored with the initial state. -/
theorem create_ok (f : String) (st : Store) (r : CreateReq) (s : Session)
    (h : (InMem.create f st r).2 = .ok s) :
    s = mkSession (keyOf f r) ∧
      (InMem.create f st r).1.data (keyOf f r) = some ⟨r.state, []⟩ := by
  unfold InMem.create at h ⊢
  by_cases hr : r.appName = "" ∨ r.userID = ""
  · simp [hr] at h
  · cases hd : st.data (keyOf f r) with
    | some _ => simp [hr, hd] at h
    | none =>
      simp [hr, hd] at h
      subst h
      simp [hr, Store.set]

/-- The `NumRecentEvents` window: `0` means all events. -/
def recent (n : Nat) (evs : List Ev) : List Ev := if n = 0 then evs else evs.drop (evs.length - n)

/-- The `After` filter (inclusive, as adk-python's `after_timestamp`). -/
def afterFilter (a : Option Time) (evs : List Ev) : List Ev :=
  match a with
  | none => evs
  | some t => evs.filter (fun e => decide (t ≤ e.time))

/-- `Get`. -/
def InMem.get (st : Store) (r : GetReq) : Except Err (Session × List Ev) :=
  let k : Key := (r.appName, r.userID, r.sessionID)
  match st.data k with
  | none => .error "session not found"
  | some d => .ok (mkSession k, recent r.numRecentEvents (afterFilter r.after d.events))

/-- `List`. -/
def InMem.list (st : Store) (r : ListReq) : List Session :=
  (st.keys.filter fun k => k.1 = r.appName ∧ k.2.1 = r.userID ∧ (st.data k).isSome).map mkSession

/-- `Delete`. -/
def InMem.delete (st : Store) (r : DeleteReq) : Store × Except Err Unit :=
  (st.set (r.appName, r.userID, r.sessionID) none, .ok ())

/-- `AppendEvent`. -/
def InMem.appendEvent (st : Store) (r : AppendReq) : Store × Except Err Unit :=
  let k : Key := (r.session.appName, r.session.userID, r.session.id)
  match st.data k with
  | none => (st, .error "session not found")
  | some d => (st.set k (some { d with events := d.events ++ [r.event] }), .ok ())

-- § Create

/-- "Required. AppName, UserID": a request missing either is rejected without changing state. -/
theorem create_requires_app_user (f : String) (st : Store) (r : CreateReq)
    (h : r.appName = "" ∨ r.userID = "") :
    InMem.create f st r = (st, .error "app name and user id are required") := by
  simp [InMem.create, h]

/-- "If unset, the service will assign a new session ID." -/
theorem create_assigns_id (f : String) (st : Store) (r : CreateReq) (s : Session)
    (hs : r.sessionID = "") (h : (InMem.create f st r).2 = .ok s) : s.id = f := by
  rw [(create_ok f st r s h).1]; simp [mkSession, keyOf, sidOf, hs]

/-- A given session id is used as is. -/
theorem create_keeps_id (f : String) (st : Store) (r : CreateReq) (s : Session)
    (hs : r.sessionID ≠ "") (h : (InMem.create f st r).2 = .ok s) : s.id = r.sessionID := by
  rw [(create_ok f st r s h).1]; simp [mkSession, keyOf, sidOf, hs]

/-- The created session belongs to the requested app and user. -/
theorem create_owner (f : String) (st : Store) (r : CreateReq) (s : Session)
    (h : (InMem.create f st r).2 = .ok s) : s.appName = r.appName ∧ s.userID = r.userID := by
  rw [(create_ok f st r s h).1]; simp [mkSession, keyOf]

/-- "State is an optional field to configure the initial state of the session": the new
session starts with that state and no events. -/
theorem create_initial_state (f : String) (st : Store) (r : CreateReq) (s : Session)
    (h : (InMem.create f st r).2 = .ok s) :
    ((InMem.create f st r).1).data (r.appName, r.userID, s.id) = some ⟨r.state, []⟩ := by
  have ⟨hs, hd⟩ := create_ok f st r s h
  rw [hs]; simpa [mkSession, keyOf] using hd

/-- Creating an id that already exists is rejected and changes nothing. -/
theorem create_duplicate (f : String) (st : Store) (r : CreateReq) (d : Data)
    (hr : ¬(r.appName = "" ∨ r.userID = "")) (hd : st.data (keyOf f r) = some d) :
    InMem.create f st r = (st, .error "session already exists") := by
  simp [InMem.create, hr, hd]

/-- `Get` right after a successful `Create` finds the new session, with no events. -/
theorem get_after_create (f : String) (st : Store) (r : CreateReq) (s : Session)
    (h : (InMem.create f st r).2 = .ok s) :
    InMem.get (InMem.create f st r).1 ⟨s.appName, s.userID, s.id, 0, none⟩ = .ok (s, []) := by
  have ⟨hs, hd⟩ := create_ok f st r s h
  subst hs
  simp [InMem.get, mkSession, keyOf] at hd ⊢
  simp [hd, recent, afterFilter]

-- § Get

/-- A missing session is reported as an error. -/
theorem get_missing (st : Store) (r : GetReq) (h : st.data (r.appName, r.userID, r.sessionID) = none) :
    InMem.get st r = .error "session not found" := by simp [InMem.get, h]

/-- "NumRecentEvents": at most N events are returned when N > 0. -/
theorem recent_length (n : Nat) (evs : List Ev) (h : n ≠ 0) : (recent n evs).length ≤ n := by
  simp [recent, h]; omega

/-- … and they are the newest ones (a suffix of the history). -/
theorem recent_suffix (n : Nat) (evs : List Ev) : recent n evs <:+ evs := by
  unfold recent; split
  · exact List.suffix_refl _
  · exact List.drop_suffix _ _

/-- With `NumRecentEvents = 0` all events are returned. -/
theorem recent_zero (evs : List Ev) : recent 0 evs = evs := rfl

/-- "After": every returned event is at or after the bound. -/
theorem after_bound (t : Time) (evs : List Ev) : ∀ e ∈ afterFilter (some t) evs, t ≤ e.time := by
  intro e he; simp [afterFilter] at he; exact he.2

/-- Unset `After` filters nothing. -/
theorem after_none (evs : List Ev) : afterFilter none evs = evs := rfl

-- § List

/-- "App name and user id": `List` only returns sessions of that app and user. -/
theorem list_scoped (st : Store) (r : ListReq) :
    ∀ s ∈ InMem.list st r, s.appName = r.appName ∧ s.userID = r.userID := by
  intro s hs
  simp only [InMem.list, List.mem_map] at hs
  obtain ⟨k, hk, rfl⟩ := hs
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hk
  simp only [mkSession]
  exact ⟨hk.2.1, hk.2.2.1⟩

-- § Delete

/-- "Identifies a unique session object": after `Delete`, that session is gone. -/
theorem delete_removes (st : Store) (r : DeleteReq) :
    (InMem.delete st r).1.data (r.appName, r.userID, r.sessionID) = none := by
  simp [InMem.delete, Store.set]

/-- … and every other session is untouched. -/
theorem delete_others (st : Store) (r : DeleteReq) (k : Key) (hk : k ≠ (r.appName, r.userID, r.sessionID)) :
    (InMem.delete st r).1.data k = st.data k := by
  simp [InMem.delete, Store.set, hk]

-- § AppendEvent

/-- Appending to an existing session adds the event at the end of its history. -/
theorem append_adds (st : Store) (s : Session) (e : Ev) (d : Data)
    (h : st.data (s.appName, s.userID, s.id) = some d) :
    (InMem.appendEvent st ⟨s, e⟩).1.data (s.appName, s.userID, s.id) =
      some { d with events := d.events ++ [e] } := by
  simp [InMem.appendEvent, h, Store.set]

/-- After an append, an unfiltered `Get` returns history ending in that event. -/
theorem get_after_append (st : Store) (s : Session) (e : Ev) (d : Data)
    (h : st.data (s.appName, s.userID, s.id) = some d) :
    InMem.get (InMem.appendEvent st ⟨s, e⟩).1 ⟨s.appName, s.userID, s.id, 0, none⟩ =
      .ok (mkSession (s.appName, s.userID, s.id), d.events ++ [e]) := by
  simp [InMem.get, append_adds st s e d h, recent, afterFilter]

/-- Appending to an unknown session fails and changes nothing. -/
theorem append_missing (st : Store) (s : Session) (e : Ev)
    (h : st.data (s.appName, s.userID, s.id) = none) :
    InMem.appendEvent st ⟨s, e⟩ = (st, .error "session not found") := by
  simp [InMem.appendEvent, h]

/-- An append touches no other session. -/
theorem append_others (st : Store) (s : Session) (e : Ev) (k : Key)
    (hk : k ≠ (s.appName, s.userID, s.id)) :
    (InMem.appendEvent st ⟨s, e⟩).1.data k = st.data k := by
  simp only [InMem.appendEvent]
  split <;> simp [Store.set, hk]

end EinsteinOS.Adk.Session