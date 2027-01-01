/-!
# MODULE: heartbeat_submessage
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp
Construction of the RTPS Heartbeat submessage and of a full Heartbeat message:
fixed body layout, the three flags, declared endianness, the submessage header, and the
effect of the buffer capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ firstSN (8) ++ lastSN (8) ++ count (int32, 4):
  always 28 octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag`, BIT(1) when `finalFlag`, BIT(2) when `livelinessFlag`.
  8 passes equal one pass, and no bit above bit 2 is set.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND (the receiver
  reads bit 0 = 1 as little-endian).
* The submessage header is the caller-supplied `submessageId`, the flags, and the body length 28.
* The reference 4-octet submessage buffer refuses the body and the reference 20-octet message
  buffer refuses the submessage, so the reference outputs are the bare headers.
* With a capacity of at least 52 octets, the message is header ++ submessage header ++ body,
  exactly 52 octets.

## Form template identifiers
SubmsgHeartbeat_t → Heartbeat; readerId/writerId → EntityId; firstSN/lastSN → SeqNum; count → count;
endiannessFlag → E; finalFlag → F; livelinessFlag → L; flag loop → flagsLoopEFL / flagStepEFL;
SubmessageHeader.flags → flagsEFL; submsg->msg_endian → declaredEndian;
createSubmessageHeartbeat → createSubmessage, reference capacity 4 → createSubmessageRef;
createMessageHeartbeat → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.HeartbeatSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure Heartbeat where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SeqNum
  lastSN : SeqNum
  count : Nat

-- § Body

def body (h : Heartbeat) : List Octet :=
  h.readerId.bytes ++ h.writerId.bytes ++ encSN h.firstSN ++ encSN h.lastSN ++ be32 h.count

/-- The body is always 4 + 4 + 8 + 8 + 4 = 28 octets. -/
theorem body_length (h : Heartbeat) : (body h).length = 28 := by
  simp [body, EntityId.bytes, encSN, be32]

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (h : Heartbeat) : (body h).take 8 = h.readerId.bytes ++ h.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- After the ids come firstSN, lastSN and count, in that order. -/
theorem body_after_ids (h : Heartbeat) :
    (body h).drop 8 = encSN h.firstSN ++ encSN h.lastSN ++ be32 h.count := by
  simp [body, EntityId.bytes]

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (h : Heartbeat) (e : Bool) : body { h with endiannessFlag := e } = body h := rfl

-- § Flags and declared endianness

def flagStepEFL (E F L : Bool) (st : Nat × Endian) : Nat × Endian :=
  let f1 := if E then st.1 ||| 1 else st.1
  let f2 := if F then f1 ||| 2 else f1
  ((if L then f2 ||| 4 else f2), if E then Endian.big else Endian.little)

def flagsLoopEFL (E F L : Bool) : Nat × Endian := Nat.repeat (flagStepEFL E F L) 8 (0, .big)

def flagsEFL (E F L : Bool) : Nat := (flagsLoopEFL E F L).1

def flags (h : Heartbeat) : Nat := flagsEFL h.endiannessFlag h.finalFlag h.livelinessFlag

def declaredEndian (h : Heartbeat) : Endian := (flagsLoopEFL h.endiannessFlag h.finalFlag h.livelinessFlag).2

/-- The flags are BIT(0) iff E, BIT(1) iff F, BIT(2) iff L. -/
theorem flags_value (E F L : Bool) :
    flagsEFL E F L = (if E then 1 else 0) + (if F then 2 else 0) + (if L then 4 else 0) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E F L : Bool) : flagsEFL E F L % 2 = 1 ↔ E = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- Bit 1 is set exactly when `finalFlag` holds. -/
theorem flags_bit1 (E F L : Bool) : flagsEFL E F L / 2 % 2 = 1 ↔ F = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- Bit 2 is set exactly when `livelinessFlag` holds. -/
theorem flags_bit2 (E F L : Bool) : flagsEFL E F L / 4 % 2 = 1 ↔ L = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- No bit above bit 2 is ever set. -/
theorem flags_lt_8 (E F L : Bool) : flagsEFL E F L < 8 := by
  cases E <;> cases F <;> cases L <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (h : Heartbeat) (p : Nat) : flags { h with priorFlags := p } = flags h := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E F L : Bool) : flagsLoopEFL E F L = flagStepEFL E F L (0, .big) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E F L : Bool) :
    (flagsLoopEFL E F L).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big (F L : Bool) : flagsEFL true F L % 2 = 1 ∧ (flagsLoopEFL true F L).2 = .big := by
  cases F <;> cases L <;> decide

-- § Submessage header

def subHeader (h : Heartbeat) : List Octet := [h.submessageId, flags h] ++ be16 (body h).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (h : Heartbeat) : (subHeader h).head? = some h.submessageId := rfl

/-- The header length field encodes the constant body length 28. -/
theorem subHeader_length_field (h : Heartbeat) : (subHeader h).drop 2 = [0, 28] := by
  simp [subHeader, body_length, be16]

/-- The submessage header is 4 octets. -/
theorem subHeader_length (h : Heartbeat) : (subHeader h).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (h : Heartbeat) : List Octet := addData (subHeader h) cap (body h)

def createMessage (cap : Nat) (pfx : List Octet) (h : Heartbeat) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap h)

def createSubmessageRef (h : Heartbeat) : List Octet := createSubmessage 4 h

def createMessageRef (pfx : List Octet) (h : Heartbeat) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef h)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (h : Heartbeat) : createSubmessageRef h = subHeader h := by
  have hn : ¬ (subHeader h).length + (body h).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat) :
    createMessageRef pfx h = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef h).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With capacity ≥ 32 the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (h : Heartbeat) (hc : 32 ≤ cap) :
    createSubmessage cap h = subHeader h ++ body h := by
  have hc' : (subHeader h).length + (body h).length ≤ cap := by rw [subHeader_length, body_length]; omega
  unfold createSubmessage addData
  rw [if_pos hc']

/-- With capacity ≥ 52 the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat)
    (hc : 52 ≤ cap) :
    createMessage cap pfx h = rtpsHeader pfx ++ subHeader h ++ body h := by
  have hc' : (rtpsHeader pfx).length + (subHeader h ++ body h).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length, body_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap h (by omega)]
  unfold addData
  rw [if_pos hc']; simp

/-- A full Heartbeat message is exactly 52 octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat)
    (hc : 52 ≤ cap) : (createMessage cap pfx h).length = 52 := by
  rw [createMessage_full cap pfx hp h hc]
  simp [rtpsHeader, hp, subHeader_length, body_length]

end MoonDDS.HeartbeatSubmessage