/-!
# MODULE: message_receiver_interpreter_state
SOURCES: include/eprosimartps/MessageReceiver.h
The receive side of an RTPS participant: it validates the message header, keeps the
interpreter state (source version / vendor / GUID prefix, destination GUID prefix, reply
locator lists, timestamp) and walks the submessages one by one, letting the INFO_*
submessages update that state and routing every other kind to its reader.

## Source semantics
* `reset` returns the interpreter state to its initial values: unknown source prefix, the
  receiving participant as destination, empty reply locator lists, no timestamp.
* `processMsg` first resets, then reads the header; a message that does not start with the
  "RTPS" magic or is shorter than a header is dropped without touching any endpoint.
* A valid header sets source version, source vendor and source GUID prefix.
* Each submessage header gives the kind and the length of its body; the receiver dispatches on
  the kind, skips an unknown kind by its length, and stops at the end of the message or at a
  submessage marked last.
* INFO_SRC replaces source version, vendor and prefix; INFO_DST replaces the destination prefix,
  an unknown prefix meaning "the receiving participant"; INFO_TS sets the timestamp, or clears it
  when its invalidate flag is set; INFO_REPLY replaces the reply locator lists; PAD changes
  nothing.
* DATA, HEARTBEAT, GAP and ACKNACK are delivered with the current interpreter state; they are
  for this participant only when the destination prefix is this participant's prefix.

## Form template identifiers
MessageReceiver → RxState; reset → RxState.reset; processMsg → process; readHeader →
readHeader; readSubmessageHeader → Submsg (kind/flags/len); readSubmessageInfoSource /
InfoDestination / InfoTimestamp / InfoReply / Pad → step on .infoSrc / .infoDst / .infoTs /
.infoReply / .pad; readSubmessageData / Heartbeat / Gap / Acknak → Delivery records; `last`
out-parameter → Submsg.last.
-/

namespace MoonDDS.Receiver

-- § Model

/-- A 12-byte GUID prefix (abstracted to a list of octets). -/
abbrev Prefix := List Nat

/-- The unknown GUID prefix: twelve zero octets. -/
def prefixUnknown : Prefix := List.replicate 12 0

/-- Interpreter state of the receiver. -/
structure RxState where
  srcVersion : Nat × Nat
  srcVendor : Nat × Nat
  srcPrefix : Prefix
  dstPrefix : Prefix
  unicastReply : List Nat
  multicastReply : List Nat
  haveTimestamp : Bool
  timestamp : Nat
  deriving DecidableEq, Repr

/-- `reset` for a participant with the given prefix. -/
def RxState.reset (me : Prefix) : RxState :=
  ⟨(2, 1), (0, 0), prefixUnknown, me, [], [], false, 0⟩

/-- A decoded submessage. -/
inductive Body
  | infoSrc (ver vendor : Nat × Nat) (pfx : Prefix)
  | infoDst (pfx : Prefix)
  | infoTs (invalidate : Bool) (t : Nat)
  | infoReply (uni multi : List Nat)
  | pad
  | user (kind : Nat)          -- DATA / HEARTBEAT / GAP / ACKNACK
  | unknown (kind : Nat)

/-- A submessage: its body and whether it was marked last. -/
structure Submsg where
  body : Body
  last : Bool

/-- What is delivered to an endpoint: the user submessage kind and the state it saw. -/
structure Delivery where
  kind : Nat
  state : RxState

/-- Effect of one submessage on the interpreter state. -/
def step (me : Prefix) (s : RxState) : Body → RxState
  | .infoSrc v vd p => { s with srcVersion := v, srcVendor := vd, srcPrefix := p }
  | .infoDst p => { s with dstPrefix := if p = prefixUnknown then me else p }
  | .infoTs inv t => if inv then { s with haveTimestamp := false }
                     else { s with haveTimestamp := true, timestamp := t }
  | .infoReply u m => { s with unicastReply := u, multicastReply := m }
  | .pad => s
  | .user _ => s
  | .unknown _ => s

/-- Walk the submessages, collecting deliveries, stopping after one marked last. -/
def walk (me : Prefix) : RxState → List Submsg → RxState × List Delivery
  | s, [] => (s, [])
  | s, sm :: rest =>
    let s' := step me s sm.body
    let d : List Delivery := match sm.body with
      | .user k => [⟨k, s⟩]
      | _ => []
    if sm.last then (s', d)
    else let r := walk me s' rest; (r.1, d ++ r.2)

/-- The "RTPS" magic. -/
def magic : List Nat := [82, 84, 80, 83]

/-- Header fields read from the first 20 bytes, if the magic is present. -/
def readHeader (bytes : List Nat) : Option ((Nat × Nat) × (Nat × Nat) × Prefix) :=
  match bytes with
  | 82 :: 84 :: 80 :: 83 :: vM :: vm :: d1 :: d2 :: rest =>
    if 12 ≤ rest.length then some ((vM, vm), (d1, d2), rest.take 12) else none
  | _ => none

/-- `processMsg`: reset, read the header, set the source, walk the submessages. -/
def process (me : Prefix) (bytes : List Nat) (subs : List Submsg) : Option (RxState × List Delivery) :=
  match readHeader bytes with
  | none => none
  | some (v, vd, p) =>
    some (walk me { RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p } subs)

/-- Whether a delivery is addressed to this participant. -/
def forMe (me : Prefix) (d : Delivery) : Bool := d.state.dstPrefix == me

-- § Reset

/-- After `reset` the source prefix is unknown and the destination is this participant. -/
theorem reset_spec (me : Prefix) :
    (RxState.reset me).srcPrefix = prefixUnknown ∧ (RxState.reset me).dstPrefix = me ∧
    (RxState.reset me).unicastReply = [] ∧ (RxState.reset me).multicastReply = [] ∧
    (RxState.reset me).haveTimestamp = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `reset` does not depend on any earlier state: two receivers reset alike are equal. -/
theorem reset_deterministic (me : Prefix) (s : RxState) :
    (fun (_ : RxState) => RxState.reset me) s = RxState.reset me := rfl

/-- The unknown prefix is twelve zero octets. -/
theorem prefixUnknown_spec : prefixUnknown.length = 12 ∧ ∀ x ∈ prefixUnknown, x = 0 := by
  constructor
  · rfl
  · intro x hx; simp [prefixUnknown] at hx; exact hx

-- § Header

/-- A message that does not start with "RTPS" is dropped. -/
theorem process_bad_magic (me : Prefix) (b : List Nat) (subs : List Submsg)
    (h : readHeader b = none) : process me b subs = none := by
  simp [process, h]

/-- A message shorter than the 20-byte header is dropped. -/
theorem readHeader_short (b : List Nat) (h : b.length < 20) : readHeader b = none := by
  unfold readHeader
  split
  · rename_i vM vm d1 d2 rest
    simp at h
    rw [if_neg (by omega)]
  · rfl

/-- A byte string whose first octet is not 'R' is dropped. -/
theorem readHeader_first_byte (x : Nat) (rest : List Nat) (hx : x ≠ 82) :
    readHeader (x :: rest) = none := by
  unfold readHeader; split
  · rename_i h; simp at h; exact absurd h.1 hx
  · rfl

/-- A valid header sets the source version, vendor and prefix before the submessages run. -/
theorem process_header_sets_source (me : Prefix) (vM vm d1 d2 : Nat) (p : Prefix) (hp : p.length = 12) :
    readHeader ([82, 84, 80, 83, vM, vm, d1, d2] ++ p) = some ((vM, vm), (d1, d2), p) := by
  simp [readHeader, hp, List.take_of_length_le]

/-- With no submessages, processing a valid message yields the reset state with the header's source. -/
theorem process_empty (me : Prefix) (b : List Nat) (v vd : Nat × Nat) (p : Prefix)
    (h : readHeader b = some (v, vd, p)) :
    process me b [] = some ({ RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p }, []) := by
  simp [process, h, walk]

-- § INFO submessages

/-- INFO_SRC replaces exactly the source version, vendor and prefix. -/
theorem step_infoSrc (me : Prefix) (s : RxState) (v vd : Nat × Nat) (p : Prefix) :
    let s' := step me s (.infoSrc v vd p)
    s'.srcVersion = v ∧ s'.srcVendor = vd ∧ s'.srcPrefix = p ∧ s'.dstPrefix = s.dstPrefix ∧
    s'.haveTimestamp = s.haveTimestamp ∧ s'.unicastReply = s.unicastReply := by
  simp [step]

/-- INFO_DST with a known prefix sets the destination to it. -/
theorem step_infoDst_known (me : Prefix) (s : RxState) (p : Prefix) (hp : p ≠ prefixUnknown) :
    (step me s (.infoDst p)).dstPrefix = p := by
  simp [step, hp]

/-- INFO_DST with the unknown prefix sets the destination back to this participant. -/
theorem step_infoDst_unknown (me : Prefix) (s : RxState) :
    (step me s (.infoDst prefixUnknown)).dstPrefix = me := by
  simp [step]

/-- INFO_DST changes only the destination. -/
theorem step_infoDst_only (me : Prefix) (s : RxState) (p : Prefix) :
    (step me s (.infoDst p)).srcPrefix = s.srcPrefix ∧
    (step me s (.infoDst p)).timestamp = s.timestamp := by
  simp [step]

/-- INFO_TS with the invalidate flag clears the timestamp. -/
theorem step_infoTs_invalidate (me : Prefix) (s : RxState) (t : Nat) :
    (step me s (.infoTs true t)).haveTimestamp = false := by
  simp [step]

/-- INFO_TS without the invalidate flag sets the timestamp. -/
theorem step_infoTs_set (me : Prefix) (s : RxState) (t : Nat) :
    (step me s (.infoTs false t)).haveTimestamp = true ∧ (step me s (.infoTs false t)).timestamp = t := by
  simp [step]

/-- INFO_REPLY replaces both reply locator lists. -/
theorem step_infoReply (me : Prefix) (s : RxState) (u m : List Nat) :
    (step me s (.infoReply u m)).unicastReply = u ∧ (step me s (.infoReply u m)).multicastReply = m := by
  simp [step]

/-- PAD, user submessages and unknown kinds leave the state unchanged. -/
theorem step_inert (me : Prefix) (s : RxState) (k : Nat) :
    step me s .pad = s ∧ step me s (.user k) = s ∧ step me s (.unknown k) = s := ⟨rfl, rfl, rfl⟩

-- § Walking the submessages

/-- Each user submessage before the last-marked one is delivered once; nothing else is delivered. -/
def userCount : List Submsg → Nat
  | [] => 0
  | sm :: rest =>
    let c := match sm.body with | .user _ => 1 | _ => 0
    if sm.last then c else c + userCount rest

/-- The walk delivers exactly the user submessages it reaches. -/
theorem walk_delivery_count (me : Prefix) : ∀ (s : RxState) (l : List Submsg),
    (walk me s l).2.length = userCount l := by
  intro s l; induction l generalizing s with
  | nil => rfl
  | cons sm rest ih =>
    simp only [walk, userCount]
    cases hb : sm.body <;> cases hl : sm.last <;> simp [ih] <;> omega

/-- Submessages after one marked last are never interpreted. -/
theorem walk_stops_at_last (me : Prefix) (s : RxState) (sm : Submsg) (rest rest' : List Submsg)
    (h : sm.last = true) : walk me s (sm :: rest) = walk me s (sm :: rest') := by
  simp [walk, h]

/-- Unknown submessages are skipped: removing one changes neither state nor deliveries. -/
theorem walk_skip_unknown (me : Prefix) (s : RxState) (k : Nat) (rest : List Submsg) :
    walk me s (⟨.unknown k, false⟩ :: rest) = walk me s rest := by
  simp [walk, step]

/-- PAD submessages are skipped the same way. -/
theorem walk_skip_pad (me : Prefix) (s : RxState) (rest : List Submsg) :
    walk me s (⟨.pad, false⟩ :: rest) = walk me s rest := by
  simp [walk, step]

/-- A user submessage is delivered with the state produced by the INFO submessages before it. -/
theorem walk_delivers_current_state (me : Prefix) (s : RxState) (k : Nat) (rest : List Submsg) :
    (walk me s (⟨.user k, false⟩ :: rest)).2.head? = some ⟨k, s⟩ := by
  simp [walk]

/-- An INFO_DST before a DATA addresses that DATA. -/
theorem infoDst_then_user (me : Prefix) (s : RxState) (p : Prefix) (k : Nat) (hp : p ≠ prefixUnknown)
    (rest : List Submsg) :
    ((walk me s (⟨.infoDst p, false⟩ :: ⟨.user k, false⟩ :: rest)).2.head?.map (·.state.dstPrefix))
      = some p := by
  simp [walk, step, hp]

/-- Right after a header, user submessages are addressed to this participant. -/
theorem fresh_user_forMe (me : Prefix) (v vd : Nat × Nat) (p : Prefix) (k : Nat) (rest : List Submsg) :
    ((walk me { RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p }
        (⟨.user k, false⟩ :: rest)).2.head?.map (forMe me)) = some true := by
  simp [walk, forMe, RxState.reset]

/-- A delivery addressed to another prefix is not for this participant. -/
theorem forMe_other (me p : Prefix) (k : Nat) (s : RxState) (hs : s.dstPrefix = p) (hp : p ≠ me) :
    forMe me ⟨k, s⟩ = false := by
  simp [forMe, hs, hp]

-- § Sentence coverage

/-- The walk stops at the end of the message: no submessages, no change, no delivery. -/
theorem walk_end (me : Prefix) (s : RxState) : walk me s [] = (s, []) := rfl

/-- `processMsg` resets first: the walk starts from the reset state, whatever came before. -/
theorem process_starts_from_reset (me : Prefix) (b : List Nat) (subs : List Submsg)
    (v vd : Nat × Nat) (p : Prefix) (h : readHeader b = some (v, vd, p)) :
    process me b subs = some (walk me { RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p } subs) := by
  simp [process, h]

end MoonDDS.Receiver