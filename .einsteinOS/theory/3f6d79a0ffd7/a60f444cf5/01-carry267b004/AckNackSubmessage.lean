/-!
# MODULE: acknack_submessage
SOURCES: src/cpp/submessages/AckNackMsg.hpp
Construction of the RTPS AckNack submessage and of a full AckNack message:
body layout, flag computation, declared endianness, the submessage header, and the
effect of the buffer capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ readerSNState ++ count (int32, 4); the
  sequence-number set is its 8-octet base followed by the bitmap tail, so the body is
  20 + tail octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag` and BIT(1) when `finalFlag`. Iterating is idempotent: 8 passes
  equal one pass. No other bit is set.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND. This is the
  opposite of the receiver, which reads bit 0 = 1 as little-endian.
* The submessage header is the caller-supplied `submessageId` (not overwritten), the flags, and
  the body length (big-endian, 16 bits).
* `createSubmessageHeader` sizes the buffer to 4 octets, so appending the (non-empty) body is
  refused and the reference submessage is only its 4-octet header; likewise `createHeader` sizes
  the message to 20 octets, so the reference message is only the RTPS header.
* With a capacity holding everything, the message is header ++ submessage header ++ body,
  44 + tail octets.

## Form template identifiers
SubmsgAcknack_t → AckNack; SubM->readerId/writerId → readerId/writerId (EntityId);
readerSNState → readerSNState (SNSet); count → count; endiannessFlag → E; finalFlag → F;
flag loop → flagsLoopEF / flagStepEF; SubmessageHeader.flags → flagsEF; submsg->msg_endian → declaredEndian;
createSubmessageAcknack → createSubmessage (capacity parameter), reference capacity 4 → createSubmessageRef;
createMessageAcknack → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.AckNackSubmessage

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

structure SNSet where
  base : SeqNum
  bitmapTail : List Octet

def encSNSet (s : SNSet) : List Octet := encSN s.base ++ s.bitmapTail

structure AckNack where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SNSet
  count : Nat

-- § Body

def body (a : AckNack) : List Octet :=
  a.readerId.bytes ++ a.writerId.bytes ++ encSNSet a.readerSNState ++ be32 a.count

/-- The body is readerId(4) + writerId(4) + base(8) + tail + count(4) = 20 + tail octets. -/
theorem body_length (a : AckNack) : (body a).length = 20 + a.readerSNState.bitmapTail.length := by
  simp [body, EntityId.bytes, encSNSet, encSN, be32] <;> omega

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (a : AckNack) : (body a).take 8 = a.readerId.bytes ++ a.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- The count is the last 4 octets of the body. -/
theorem body_count_last (a : AckNack) : (body a).drop (16 + a.readerSNState.bitmapTail.length) = be32 a.count := by
  have hl : (a.readerId.bytes ++ a.writerId.bytes ++ encSNSet a.readerSNState).length
      = 16 + a.readerSNState.bitmapTail.length := by
    simp [EntityId.bytes, encSNSet, encSN, be32] <;> omega
  unfold body
  rw [← hl]; simp

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (a : AckNack) (e : Bool) : body { a with endiannessFlag := e } = body a := rfl

-- § Flags and declared endianness

def flagStepEF (E F : Bool) (st : Nat × Endian) : Nat × Endian :=
  let f1 := if E then st.1 ||| 1 else st.1
  ((if F then f1 ||| 2 else f1), if E then Endian.big else Endian.little)

def flagsLoopEF (E F : Bool) : Nat × Endian := Nat.repeat (flagStepEF E F) 8 (0, .big)

def flagsEF (E F : Bool) : Nat := (flagsLoopEF E F).1

def flags (a : AckNack) : Nat := flagsEF a.endiannessFlag a.finalFlag

def declaredEndian (a : AckNack) : Endian := (flagsLoopEF a.endiannessFlag a.finalFlag).2

/-- The flags are BIT(0) iff E plus BIT(1) iff F. -/
theorem flags_value (E F : Bool) : flagsEF E F = (if E then 1 else 0) + (if F then 2 else 0) := by
  cases E <;> cases F <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E F : Bool) : flagsEF E F % 2 = 1 ↔ E = true := by
  cases E <;> cases F <;> decide

/-- Bit 1 is set exactly when `finalFlag` holds. -/
theorem flags_bit1 (E F : Bool) : flagsEF E F / 2 % 2 = 1 ↔ F = true := by
  cases E <;> cases F <;> decide

/-- No bit above bit 1 is ever set. -/
theorem flags_lt_4 (E F : Bool) : flagsEF E F < 4 := by
  cases E <;> cases F <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (a : AckNack) (p : Nat) : flags { a with priorFlags := p } = flags a := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E F : Bool) : flagsLoopEF E F = flagStepEF E F (0, .big) := by
  cases E <;> cases F <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E F : Bool) :
    (flagsLoopEF E F).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> cases F <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big (F : Bool) : flagsEF true F % 2 = 1 ∧ (flagsLoopEF true F).2 = .big := by
  cases F <;> decide

-- § Submessage header

def subHeader (a : AckNack) : List Octet := [a.submessageId, flags a] ++ be16 (body a).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (a : AckNack) : (subHeader a).head? = some a.submessageId := rfl

/-- The header length field is the body length. -/
theorem subHeader_length_field (a : AckNack) : (subHeader a).drop 2 = be16 (body a).length := rfl

/-- The submessage header is 4 octets. -/
theorem subHeader_length (a : AckNack) : (subHeader a).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (a : AckNack) : List Octet := addData (subHeader a) cap (body a)

def createMessage (cap : Nat) (pfx : List Octet) (a : AckNack) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap a)

def createSubmessageRef (a : AckNack) : List Octet := createSubmessage 4 a

def createMessageRef (pfx : List Octet) (a : AckNack) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef a)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (a : AckNack) : createSubmessageRef a = subHeader a := by
  have hn : ¬ (subHeader a).length + (body a).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack) :
    createMessageRef pfx a = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef a).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With enough capacity the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (a : AckNack) (h : 4 + (body a).length ≤ cap) :
    createSubmessage cap a = subHeader a ++ body a := by
  have hc : (subHeader a).length + (body a).length ≤ cap := by rw [subHeader_length]; omega
  simp [createSubmessage, addData, hc]

/-- With enough capacity the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack)
    (h : 24 + (body a).length ≤ cap) :
    createMessage cap pfx a = rtpsHeader pfx ++ subHeader a ++ body a := by
  have hc : (rtpsHeader pfx).length + (subHeader a ++ body a).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap a (by omega)]
  unfold addData
  rw [if_pos hc]; simp

/-- A full AckNack message is 44 + tail octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack)
    (h : 24 + (body a).length ≤ cap) :
    (createMessage cap pfx a).length = 44 + a.readerSNState.bitmapTail.length := by
  rw [createMessage_full cap pfx hp a h]
  simp [rtpsHeader, hp, subHeader_length, body_length]; omega

end MoonDDS.AckNackSubmessage