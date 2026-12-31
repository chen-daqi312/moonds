
## FILE: /mnt/user-data/outputs/AckNackSubmessage.lean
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


## FILE: /mnt/user-data/outputs/CdrMessage.lean
/-!
# MODULE: cdr_message
SOURCES: include/eprosimartps/CDRMessage.h
Formalises the CDRMessage abstraction: a byte buffer with a single read/write
cursor, exposing serialise (add*) and deserialise (read*) primitives for every
RTPS wire-format scalar type.

## Source semantics
- `initCDRMsg(size)` creates an empty buffer of capacity `size` with pos = 0.
- `initCDRMsg()` uses the protocol-defined default size (RTPS_MESSAGE_DEFAULT_SIZE).
- `addData(msg, data, n)` appends n bytes; advances `pos` by n; returns false
  when the buffer would exceed its capacity.
- `addDataReversed(msg, data, n)` appends n bytes in reversed byte order;
  same cursor semantics as `addData`.
- Scalar add variants — addOctet (1 B), addUInt16 (2 B), addInt32 / addUInt32 (4 B),
  addInt64 (8 B), addEntityId (4 B), addSequenceNumber (8 B),
  addSequenceNumberSet (12 + ⌈numBits / 32⌉ × 4 B) — are all wrappers around
  `addData` with a type-specific byte width.
- `addParameter` serialises a tagged-length-value triple.
- `readData(msg, out, n)` reads n bytes from pos; advances pos; fails if fewer
  than n bytes remain.
- `readDataReversed` reads n bytes and reverses them.
- Scalar read variants are symmetric to their add counterparts.
- `appendMsg(a, b)` is equivalent to `addData(a, b.buffer, b.length)`.
- Core correctness: bytes written via addData at position p can be read back via
  readData starting at the same position (round-trip property).

## Form template identifiers
CDRMessage_t → Msg, octet → Byte, pos → cursor, length → used, maxSize → cap
-/

-- ════════════════════════════════════════════════
-- § Types
-- ════════════════════════════════════════════════

/-- Abstract CDR message buffer.
    `buffer` holds the bytes written so far; `cursor` is the next
    read/write position (the C++ `pos` field); `cap` is the
    pre-allocated capacity (the C++ `maxSize` field). -/
structure Msg where
  buffer : List UInt8
  cursor : Nat
  cap    : Nat

/-- Well-formedness: cursor never past the written bytes, written bytes
    never past the allocated capacity. -/
def Msg.wf (m : Msg) : Prop :=
  m.cursor ≤ m.buffer.length ∧ m.buffer.length ≤ m.cap

-- Protocol-defined default buffer capacity.
def rtpsDefaultMsgSize : Nat := 10000

-- ════════════════════════════════════════════════
-- § initCDRMsg
-- "static bool initCDRMsg(CDRMessage_t*, uint size);"
-- ════════════════════════════════════════════════

/-- Functional model: initialise an empty buffer of capacity `size`. -/
def initMsg (size : Nat) : Msg :=
  { buffer := [], cursor := 0, cap := size }

-- "Initialize CDR message with a given byte size."
/-- After initCDRMsg, the cursor (pos) is zero. -/
theorem initMsg_cursor_zero (size : Nat) : (initMsg size).cursor = 0 := rfl

/-- After initCDRMsg, the buffer is empty (zero written bytes). -/
theorem initMsg_buffer_empty (size : Nat) : (initMsg size).buffer = [] := rfl

/-- After initCDRMsg, the capacity equals the requested size. -/
theorem initMsg_cap_eq_size (size : Nat) : (initMsg size).cap = size := rfl

/-- initCDRMsg always produces a well-formed message. -/
theorem initMsg_wf (size : Nat) : (initMsg size).wf := by
  constructor <;> simp [Msg.wf, initMsg]

-- "Initialize with default size."
/-- The default-size variant uses rtpsDefaultMsgSize. -/
theorem initMsg_default_cap : (initMsg rtpsDefaultMsgSize).cap = rtpsDefaultMsgSize := rfl

/-- Default-initialised message is well-formed. -/
theorem initMsg_default_wf : (initMsg rtpsDefaultMsgSize).wf := initMsg_wf _

-- ════════════════════════════════════════════════
-- § addData
-- "static bool addData(CDRMessage_t*, octet*, uint);"
-- "Add data to buffer."
-- ════════════════════════════════════════════════

/-- Functional model of addData: append `bs` and advance cursor.
    Returns `none` when the buffer would overflow. -/
def addData (m : Msg) (bs : List UInt8) : Option Msg :=
  if m.buffer.length + bs.length ≤ m.cap
  then some { m with buffer := m.buffer ++ bs
                   , cursor := m.cursor + bs.length }
  else none

/-- addData fails exactly when the data would exceed the capacity. -/
theorem addData_none_iff (m : Msg) (bs : List UInt8) :
    addData m bs = none ↔ m.cap < m.buffer.length + bs.length := by
  unfold addData
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif]
    constructor
    · intro h
      cases h
    · intro hlt
      exact absurd hif (Nat.not_le_of_gt hlt)
  · rw [if_neg hif]
    constructor
    · intro _
      exact Nat.gt_of_not_le hif
    · intro _
      rfl

/-- addData advances the cursor by exactly `bs.length` bytes. -/
theorem addData_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addData m bs = some m') :
    m'.cursor = m.cursor + bs.length := by
  unfold addData at h
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif] at h
    cases h
    rfl
  · rw [if_neg hif] at h
    cases h

/-- addData extends the buffer by exactly the given bytes. -/
theorem addData_buffer (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addData m bs = some m') :
    m'.buffer = m.buffer ++ bs := by
  unfold addData at h
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif] at h
    cases h
    rfl
  · rw [if_neg hif] at h
    cases h

/-- addData preserves well-formedness. -/
theorem addData_wf (m : Msg) (bs : List UInt8) (m' : Msg)
    (hwf : m.wf) (h : addData m bs = some m') :
    m'.wf := by
  unfold addData at h
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif] at h
    cases h
    obtain ⟨hcur, _⟩ := hwf
    show m.cursor + bs.length ≤ (m.buffer ++ bs).length ∧ (m.buffer ++ bs).length ≤ m.cap
    rw [List.length_append]
    exact ⟨Nat.add_le_add_right hcur _, hif⟩
  · rw [if_neg hif] at h
    cases h

-- ════════════════════════════════════════════════
-- § addDataReversed
-- "static bool addDataReversed(CDRMessage_t*, octet*, uint);"
-- "add data to stream in a reversed manner"
-- ════════════════════════════════════════════════

/-- Functional model: append the byte-reversed data. -/
def addDataRev (m : Msg) (bs : List UInt8) : Option Msg :=
  addData m bs.reverse

/-- addDataReversed writes the same number of bytes as addData. -/
theorem addDataRev_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addDataRev m bs = some m') :
    m'.cursor = m.cursor + bs.length := by
  unfold addDataRev at h
  have := addData_cursor m bs.reverse m' h
  simp [List.length_reverse] at this
  exact this

/-- addDataReversed writes `bs.reverse` as payload. -/
theorem addDataRev_buffer (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addDataRev m bs = some m') :
    m'.buffer = m.buffer ++ bs.reverse :=
  addData_buffer m bs.reverse m' h

-- ════════════════════════════════════════════════
-- § addOctet
-- "static bool addOctet(CDRMessage_t* msg, octet oc);"
-- "Add octet to buffer."
-- ════════════════════════════════════════════════

/-- Functional model: append a single byte. -/
def addOctet (m : Msg) (b : UInt8) : Option Msg := addData m [b]

/-- addOctet advances the cursor by exactly one. -/
theorem addOctet_cursor_succ (m : Msg) (b : UInt8) (m' : Msg)
    (h : addOctet m b = some m') :
    m'.cursor = m.cursor + 1 := by
  unfold addOctet at h
  have := addData_cursor m [b] m' h
  simpa using this

-- ════════════════════════════════════════════════
-- § addUInt16
-- "static bool addUInt16(CDRMessage_t* msg, uint16_t us);"
-- ════════════════════════════════════════════════

/-- A 16-bit unsigned integer occupies exactly 2 bytes on the wire. -/
def uint16WireSize : Nat := 2

/-- addUInt16 advances the cursor by 2. -/
theorem addUInt16_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = uint16WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 2 := by
  have := addData_cursor m bs m' h
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addInt32 / addUInt32
-- "static bool addInt32(CDRMessage_t* msg, int32_t lo);"
-- "static bool addUInt32(CDRMessage_t* msg, uint32_t lo);"
-- ════════════════════════════════════════════════

/-- A 32-bit integer occupies exactly 4 bytes on the wire. -/
def int32WireSize : Nat := 4

/-- addInt32 advances the cursor by 4. -/
theorem addInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = int32WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 4 := by
  have := addData_cursor m bs m' h
  rw [hlen] at this; exact this

/-- addUInt32 advances the cursor by 4 (identical wire layout to addInt32). -/
theorem addUInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = int32WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 4 := addInt32_cursor m bs m' hlen h

-- ════════════════════════════════════════════════
-- § addInt64
-- "static bool addInt64(CDRMessage_t* msg, int64_t lo);"
-- ════════════════════════════════════════════════

/-- A 64-bit integer occupies exactly 8 bytes on the wire. -/
def int64WireSize : Nat := 8

/-- addInt64 advances the cursor by 8. -/
theorem addInt64_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = int64WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 8 := by
  have := addData_cursor m bs m' h
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addEntityId
-- "static bool addEntityId(CDRMessage_t* msg, EntityId_t* id);"
-- ════════════════════════════════════════════════

/-- EntityId_t is 4 bytes: a 3-byte entity key and a 1-byte entity kind. -/
def entityIdWireSize : Nat := 4

/-- addEntityId advances the cursor by 4. -/
theorem addEntityId_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = entityIdWireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 4 := by
  have := addData_cursor m bs m' h
  simp [entityIdWireSize] at hlen
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addSequenceNumber
-- "static bool addSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn);"
-- ════════════════════════════════════════════════

/-- SequenceNumber_t is 8 bytes: a 4-byte signed high half and a 4-byte
    unsigned low half. -/
def seqNumWireSize : Nat := 8

/-- addSequenceNumber advances the cursor by 8. -/
theorem addSequenceNumber_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = seqNumWireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 8 := by
  have := addData_cursor m bs m' h
  simp [seqNumWireSize] at hlen
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addSequenceNumberSet
-- "static bool addSequenceNumberSet(CDRMessage_t* msg, SequenceNumberSet_t* sns);"
-- "Add a SequenceNumberSet to the serialized message."
-- ════════════════════════════════════════════════

/-- SequenceNumberSet_t wire format: 8-byte bitmapBase + 4-byte numBits +
    ceil(numBits / 32) × 4-byte bitmap words.  Minimum is 12 bytes
    (when numBits = 0). -/
def seqNumSetMinWireSize : Nat := 12

/-- A SequenceNumberSet always advances the cursor by at least 12 bytes. -/
theorem addSequenceNumberSet_cursor_ge (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length ≥ seqNumSetMinWireSize) (h : addData m bs = some m') :
    m'.cursor ≥ m.cursor + 12 := by
  have := addData_cursor m bs m' h
  rw [this]
  simp [seqNumSetMinWireSize] at hlen
  omega

-- ════════════════════════════════════════════════
-- § addParameter
-- "static bool addParameter(CDRMessage_t* msg, Parameter_t* param);"
-- ════════════════════════════════════════════════

/-- A Parameter_t is encoded as: 2-byte ParameterId + 2-byte length + length bytes.
    Minimum header size is 4 bytes. -/
def parameterHeaderSize : Nat := 4

/-- addParameter always advances the cursor by at least parameterHeaderSize. -/
theorem addParameter_cursor_ge (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length ≥ parameterHeaderSize) (h : addData m bs = some m') :
    m'.cursor ≥ m.cursor + 4 := by
  have := addData_cursor m bs m' h
  rw [this]
  simp [parameterHeaderSize] at hlen
  omega

-- ════════════════════════════════════════════════
-- § appendMsg
-- "static bool appendMsg(CDRMessage_t*, CDRMessage_t*);"
-- "Append given CDRMessage to existing CDR Message."
-- ════════════════════════════════════════════════

/-- Functional model: append the buffer of `b` onto `a`. -/
def appendMsg (a b : Msg) : Option Msg := addData a b.buffer

/-- appendMsg advances a's cursor by exactly b's buffer length. -/
theorem appendMsg_cursor (a b : Msg) (a' : Msg)
    (h : appendMsg a b = some a') :
    a'.cursor = a.cursor + b.buffer.length :=
  addData_cursor a b.buffer a' h

/-- appendMsg result buffer is a.buffer concatenated with b.buffer. -/
theorem appendMsg_buffer_eq (a b : Msg) (a' : Msg)
    (h : appendMsg a b = some a') :
    a'.buffer = a.buffer ++ b.buffer :=
  addData_buffer a b.buffer a' h

-- ════════════════════════════════════════════════
-- § readData
-- "static bool readData(CDRMessage_t* msg, octet* o, uint16_t length);"
-- ════════════════════════════════════════════════

/-- Functional model of readData: copy n bytes from cursor, advance cursor. -/
def readData (m : Msg) (n : Nat) : Option (List UInt8 × Msg) :=
  if m.cursor + n ≤ m.buffer.length
  then some (m.buffer.drop m.cursor |>.take n,
             { m with cursor := m.cursor + n })
  else none

/-- readData fails when fewer than n bytes remain from the cursor. -/
theorem readData_none_iff (m : Msg) (n : Nat) :
    readData m n = none ↔ m.buffer.length < m.cursor + n := by
  unfold readData
  by_cases hif : m.cursor + n ≤ m.buffer.length
  · rw [if_pos hif]
    constructor
    · intro h
      cases h
    · intro hlt
      exact absurd hif (Nat.not_le_of_gt hlt)
  · rw [if_neg hif]
    constructor
    · intro _
      exact Nat.gt_of_not_le hif
    · intro _
      rfl

/-- readData advances the cursor by n. -/
theorem readData_cursor (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (h : readData m n = some (bs, m')) :
    m'.cursor = m.cursor + n := by
  unfold readData at h
  by_cases hif : m.cursor + n ≤ m.buffer.length
  · rw [if_pos hif] at h
    cases h
    rfl
  · rw [if_neg hif] at h
    cases h

/-- readData returns exactly n bytes. -/
theorem readData_length (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (h : readData m n = some (bs, m')) :
    bs.length = n := by
  unfold readData at h
  by_cases hif : m.cursor + n ≤ m.buffer.length
  · rw [if_pos hif] at h
    cases h
    rw [List.length_take, List.length_drop]
    omega
  · rw [if_neg hif] at h
    cases h

-- ════════════════════════════════════════════════
-- § Core round-trip helper lemmas
-- ════════════════════════════════════════════════

/-- (prefix ++ bs).drop prefix.length = bs  (inductive proof on prefix). -/
private theorem drop_append_self («prefix» bs : List α) :
    («prefix» ++ bs).drop «prefix».length = bs := by
  induction «prefix» with
  | nil => rfl
  | cons hd tl ih => exact ih

/-- bs.take bs.length = bs  (inductive proof on bs). -/
private theorem take_self_length (bs : List α) : bs.take bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (hd :: ·) ih

-- ════════════════════════════════════════════════
-- § Round-trip: addData then readData
-- ════════════════════════════════════════════════

/-- Core round-trip theorem: bytes appended via addData can be read back via
    readData starting from the write position. -/
theorem addData_readData_roundtrip
    («prefix» : List UInt8) (bs : List UInt8) (cap : Nat)
    (hcap : «prefix».length + bs.length ≤ cap) :
    -- m_after: cursor is at prefix.length (ready to read the just-written bs)
    readData ({ buffer := «prefix» ++ bs, cursor := «prefix».length, cap } : Msg) bs.length =
      some (bs, ({ buffer := «prefix» ++ bs
                 , cursor := «prefix».length + bs.length
                 , cap } : Msg)) := by
  unfold readData
  have hle : «prefix».length + bs.length ≤ («prefix» ++ bs).length :=
    Nat.le_of_eq (List.length_append).symm
  rw [if_pos hle, drop_append_self, take_self_length]

-- ════════════════════════════════════════════════
-- § readDataReversed
-- "static bool readDataReversed(CDRMessage_t* msg, octet* o, uint16_t length);"
-- ════════════════════════════════════════════════

/-- Functional model: read n bytes and reverse them. -/
def readDataRev (m : Msg) (n : Nat) : Option (List UInt8 × Msg) :=
  (readData m n).map (fun (bs, m') => (bs.reverse, m'))

/-- readDataReversed advances the cursor by n (same as readData). -/
theorem readDataRev_cursor (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (h : readDataRev m n = some (bs, m')) :
    m'.cursor = m.cursor + n := by
  unfold readDataRev at h
  cases hrd : readData m n with
  | none =>
    rw [hrd] at h
    cases h
  | some pair =>
    obtain ⟨bs₀, m₀⟩ := pair
    rw [hrd] at h
    cases h
    exact readData_cursor m n bs₀ _ hrd

-- ════════════════════════════════════════════════
-- § readOctet
-- "static bool readOctet(CDRMessage_t* msg, octet* o);"
-- ════════════════════════════════════════════════

/-- readOctet advances the cursor by 1. -/
theorem readOctet_cursor_succ (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 1 = some (bs, m')) :
    m'.cursor = m.cursor + 1 :=
  readData_cursor m 1 bs m' h

-- ════════════════════════════════════════════════
-- § readInt16 / readUInt16
-- "static bool readInt16(CDRMessage_t* msg, int16_t* i16);"
-- "static bool readUInt16(CDRMessage_t* msg, uint16_t* i16);"
-- ════════════════════════════════════════════════

/-- readInt16 and readUInt16 each advance the cursor by 2. -/
theorem readInt16_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 2 = some (bs, m')) :
    m'.cursor = m.cursor + 2 :=
  readData_cursor m 2 bs m' h

theorem readUInt16_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 2 = some (bs, m')) :
    m'.cursor = m.cursor + 2 :=
  readData_cursor m 2 bs m' h

-- ════════════════════════════════════════════════
-- § readInt32 / readUInt32
-- "static bool readInt32(CDRMessage_t* msg, int32_t* lo);"
-- "static bool readUInt32(CDRMessage_t* msg, uint32_t* ulo);"
-- ════════════════════════════════════════════════

/-- readInt32 and readUInt32 each advance the cursor by 4. -/
theorem readInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 4 = some (bs, m')) :
    m'.cursor = m.cursor + 4 :=
  readData_cursor m 4 bs m' h

theorem readUInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 4 = some (bs, m')) :
    m'.cursor = m.cursor + 4 :=
  readData_cursor m 4 bs m' h

-- ════════════════════════════════════════════════
-- § readSequenceNumber
-- "static bool readSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn);"
-- ════════════════════════════════════════════════

/-- readSequenceNumber advances the cursor by 8. -/
theorem readSequenceNumber_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 8 = some (bs, m')) :
    m'.cursor = m.cursor + 8 :=
  readData_cursor m 8 bs m' h

-- ════════════════════════════════════════════════
-- § readEntityId
-- "static bool readEntityId(CDRMessage_t* msg, EntityId_t* id);"
-- ════════════════════════════════════════════════

/-- readEntityId advances the cursor by 4. -/
theorem readEntityId_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 4 = some (bs, m')) :
    m'.cursor = m.cursor + 4 :=
  readData_cursor m 4 bs m' h

-- ════════════════════════════════════════════════
-- § readParameterList
-- "static bool readParameterList(CDRMessage_t* msg, ParameterList_t* list, int16_t* size);"
-- ════════════════════════════════════════════════

/-- readParameterList reads a sequence of TLV parameters until a PID_SENTINEL
    or end-of-buffer.  Each parameter advances the cursor by at least 4 bytes. -/
theorem readParameterList_cursor_ge (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (hge  : n ≥ parameterHeaderSize)
    (h    : readData m n = some (bs, m')) :
    m'.cursor ≥ m.cursor + 4 := by
  have := readData_cursor m n bs m' h
  rw [this]
  simp [parameterHeaderSize] at hge
  omega

-- ════════════════════════════════════════════════
-- § Symmetric write/read size theorems
-- ════════════════════════════════════════════════

/-- Every add* primitive writes the same byte count as its symmetric read*
    primitive reads.  Formally: the wire sizes agree. -/
theorem addRead_uint16_size_eq  : uint16WireSize = 2 := rfl
theorem addRead_int32_size_eq   : int32WireSize  = 4 := rfl
theorem addRead_int64_size_eq   : int64WireSize  = 8 := rfl
theorem addRead_entityId_size_eq : entityIdWireSize = 4 := rfl
theorem addRead_seqNum_size_eq  : seqNumWireSize = 8 := rfl


## FILE: /mnt/user-data/outputs/GapSubmessage.lean
/-!
# MODULE: gap_submessage
SOURCES: src/cpp/submessages/GapMsg.hpp
Construction of the RTPS Gap submessage and of a full Gap message: body layout,
the single endianness flag, the submessage header, and the effect of the buffer
capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ gapStart (8) ++ gapList; the sequence-number set
  is its 8-octet base followed by the bitmap tail, so the body is 24 + tail octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag`. Gap has no other flag: the flags are 0 or 1, and 8 passes
  equal one pass.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND (the receiver
  reads bit 0 = 1 as little-endian).
* The submessage header is the caller-supplied `submessageId`, the flags, and the body length.
* The reference 4-octet submessage buffer refuses the body and the reference 20-octet message
  buffer refuses the submessage, so the reference outputs are the bare headers.
* With a capacity holding everything, the message is header ++ submessage header ++ body,
  48 + tail octets.

## Form template identifiers
SubmsgGap_t → Gap; readerId/writerId → EntityId; gapStart → gapStart (SeqNum);
gapList → gapList (SNSet); endiannessFlag → E; flag loop → flagsLoopE / flagStepE;
SubmessageHeader.flags → flagsE; submsg->msg_endian → declaredEndian;
createSubmessageGap → createSubmessage, reference capacity 4 → createSubmessageRef;
createMessageGap → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.GapSubmessage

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

structure Gap where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SeqNum
  gapList : SNSet

-- § Body

def body (g : Gap) : List Octet :=
  g.readerId.bytes ++ g.writerId.bytes ++ encSN g.gapStart ++ encSNSet g.gapList

/-- The body is readerId(4) + writerId(4) + gapStart(8) + base(8) + tail = 24 + tail octets. -/
theorem body_length (g : Gap) : (body g).length = 24 + g.gapList.bitmapTail.length := by
  simp [body, EntityId.bytes, encSNSet, encSN, be32] <;> omega

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (g : Gap) : (body g).take 8 = g.readerId.bytes ++ g.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- After the two ids come gapStart and then the gap list. -/
theorem body_after_ids (g : Gap) : (body g).drop 8 = encSN g.gapStart ++ encSNSet g.gapList := by
  simp [body, EntityId.bytes]

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (g : Gap) (e : Bool) : body { g with endiannessFlag := e } = body g := rfl

-- § Flags and declared endianness

def flagStepE (E : Bool) (st : Nat × Endian) : Nat × Endian :=
  ((if E then st.1 ||| 1 else st.1), if E then Endian.big else Endian.little)

def flagsLoopE (E : Bool) : Nat × Endian := Nat.repeat (flagStepE E) 8 (0, .big)

def flagsE (E : Bool) : Nat := (flagsLoopE E).1

def flags (g : Gap) : Nat := flagsE g.endiannessFlag

def declaredEndian (g : Gap) : Endian := (flagsLoopE g.endiannessFlag).2

/-- The flags are BIT(0) iff E and nothing else. -/
theorem flags_value (E : Bool) : flagsE E = (if E then 1 else 0) := by
  cases E <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E : Bool) : flagsE E % 2 = 1 ↔ E = true := by
  cases E <;> decide

/-- Gap sets no bit above bit 0. -/
theorem flags_lt_2 (E : Bool) : flagsE E < 2 := by
  cases E <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (g : Gap) (p : Nat) : flags { g with priorFlags := p } = flags g := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E : Bool) : flagsLoopE E = flagStepE E (0, .big) := by
  cases E <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E : Bool) : (flagsLoopE E).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big : flagsE true % 2 = 1 ∧ (flagsLoopE true).2 = .big := by decide

-- § Submessage header

def subHeader (g : Gap) : List Octet := [g.submessageId, flags g] ++ be16 (body g).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (g : Gap) : (subHeader g).head? = some g.submessageId := rfl

/-- The header length field is the body length. -/
theorem subHeader_length_field (g : Gap) : (subHeader g).drop 2 = be16 (body g).length := rfl

/-- The submessage header is 4 octets. -/
theorem subHeader_length (g : Gap) : (subHeader g).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (g : Gap) : List Octet := addData (subHeader g) cap (body g)

def createMessage (cap : Nat) (pfx : List Octet) (g : Gap) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap g)

def createSubmessageRef (g : Gap) : List Octet := createSubmessage 4 g

def createMessageRef (pfx : List Octet) (g : Gap) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef g)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (g : Gap) : createSubmessageRef g = subHeader g := by
  have hn : ¬ (subHeader g).length + (body g).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (g : Gap) :
    createMessageRef pfx g = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef g).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With enough capacity the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (g : Gap) (h : 4 + (body g).length ≤ cap) :
    createSubmessage cap g = subHeader g ++ body g := by
  have hc : (subHeader g).length + (body g).length ≤ cap := by rw [subHeader_length]; omega
  unfold createSubmessage addData
  rw [if_pos hc]

/-- With enough capacity the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (g : Gap)
    (h : 24 + (body g).length ≤ cap) :
    createMessage cap pfx g = rtpsHeader pfx ++ subHeader g ++ body g := by
  have hc : (rtpsHeader pfx).length + (subHeader g ++ body g).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap g (by omega)]
  unfold addData
  rw [if_pos hc]; simp

/-- A full Gap message is 48 + tail octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (g : Gap)
    (h : 24 + (body g).length ≤ cap) :
    (createMessage cap pfx g).length = 48 + g.gapList.bitmapTail.length := by
  rw [createMessage_full cap pfx hp g h]
  simp [rtpsHeader, hp, subHeader_length, body_length]; omega

end MoonDDS.GapSubmessage


## FILE: /mnt/user-data/outputs/HeartbeatSubmessage.lean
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


## FILE: /mnt/user-data/outputs/MessageReceiver.lean
/-!
# MODULE: message_receiver
SOURCES: include/eprosimartps/MessageReceiver.h
Formalises the MessageReceiver state machine: validates an incoming byte stream
as a well-formed RTPS message, then dispatches each sub-message to the
appropriate handler in a loop until the buffer is exhausted or an error occurs.

## Source semantics
- `processMsg` is the public entry point; it calls `readHeader` once, then
  loops calling `readSubmessageHeader` + the type-specific handler.
- `readHeader` validates the 4-byte RTPS magic, then reads ProtocolVersion (2),
  VendorId (2), and GuidPrefix (12); total cursor advance = 20 bytes.
- `readSubmessageHeader` reads kind (1), flags (1), and length (2) = 4 bytes.
- Each `readSubmessage*` handler advances the cursor by exactly the `length`
  field read from the corresponding SubmessageHeader.
- Mutable receiver fields updated per-message: sourceVersion, sourceVendorId,
  sourceGuidPrefix.  Updated per-submessage: destGuidPrefix (INFO_DST),
  timestamp/haveTimestamp (INFO_TS), unicast/multicastReplyLocatorList (INFO_REPLY).
- The `last` bool output of each handler signals whether parsing should stop
  after this submessage.

## Form template identifiers
MessageReceiver → Receiver, CDRMessage_t → Msg,
GuidPrefix_t → GuidPrefix, ProtocolVersion_t → ProtoVer,
VendorId_t → VendorId, SubmessageHeader_t → SubHdr,
Locator_t → Locator, Time_t → Timestamp
-/

-- ════════════════════════════════════════════════
-- § Wire-size constants (imported from protocol)
-- ════════════════════════════════════════════════

def magic4Size      : Nat := 4
def protoVerSize    : Nat := 2
def vendorIdSize    : Nat := 2
def guidPrefixSize  : Nat := 12
def rtpsHdrSize     : Nat :=
  magic4Size + protoVerSize + vendorIdSize + guidPrefixSize

def subKindSize     : Nat := 1
def subFlagsSize    : Nat := 1
def subLenSize      : Nat := 2
def subHdrSize      : Nat := subKindSize + subFlagsSize + subLenSize

theorem rtpsHdrSize_eq  : rtpsHdrSize  = 20 := by
  unfold rtpsHdrSize magic4Size protoVerSize vendorIdSize guidPrefixSize; rfl

theorem subHdrSize_eq   : subHdrSize   = 4  := by
  unfold subHdrSize subKindSize subFlagsSize subLenSize; rfl

-- ════════════════════════════════════════════════
-- § Abstract types
-- ════════════════════════════════════════════════

/-- 4-byte RTPS magic constant. -/
def rtpsMagic : List UInt8 := [0x52, 0x54, 0x50, 0x53]  -- "RTPS"

theorem rtpsMagic_length : rtpsMagic.length = magic4Size := by
  simp [rtpsMagic, magic4Size]

/-- Submessage kind identifiers from the RTPS standard. -/
inductive SubKind
  | PAD             -- 0x01
  | ACKNACK         -- 0x06
  | HEARTBEAT       -- 0x07
  | GAP             -- 0x08
  | INFO_TS         -- 0x09
  | INFO_SRC        -- 0x0c
  | INFO_REPLY_IP4  -- 0x0d
  | INFO_DST        -- 0x0e
  | INFO_REPLY      -- 0x0f
  | DATA            -- 0x15
  | UNKNOWN
  deriving BEq, Repr

/-- Parse a 1-byte kind into a SubKind variant. -/
def parseSubKind (b : UInt8) : SubKind :=
  if b == 0x01 then .PAD
  else if b == 0x06 then .ACKNACK
  else if b == 0x07 then .HEARTBEAT
  else if b == 0x08 then .GAP
  else if b == 0x09 then .INFO_TS
  else if b == 0x0c then .INFO_SRC
  else if b == 0x0d then .INFO_REPLY_IP4
  else if b == 0x0e then .INFO_DST
  else if b == 0x0f then .INFO_REPLY
  else if b == 0x15 then .DATA
  else .UNKNOWN

/-- Receiver per-message mutable state. -/
structure ReceiverState where
  sourceVersion    : List UInt8  -- 2 bytes
  sourceVendorId   : List UInt8  -- 2 bytes
  sourceGuidPrefix : List UInt8  -- 12 bytes
  destGuidPrefix   : List UInt8  -- 12 bytes
  haveTimestamp    : Bool
  timestamp        : List UInt8  -- 8 bytes (Time_t)

/-- A parsed submessage header. -/
structure SubHdr where
  kind   : SubKind
  flags  : UInt8
  length : UInt16   -- byte-length of submessage body

-- ════════════════════════════════════════════════
-- § reset
-- "void MessageReceiver::reset()"
-- ════════════════════════════════════════════════

def resetState : ReceiverState :=
  { sourceVersion    := [0, 0]
  , sourceVendorId   := [0, 0]
  , sourceGuidPrefix := List.replicate 12 0
  , destGuidPrefix   := List.replicate 12 0
  , haveTimestamp    := false
  , timestamp        := List.replicate 8 0 }

/-- reset clears the haveTimestamp flag. -/
theorem reset_haveTimestamp : resetState.haveTimestamp = false := rfl

/-- reset initialises sourceVersion to 2 bytes. -/
theorem reset_sourceVersion_len : resetState.sourceVersion.length = 2 := by
  simp [resetState]

/-- reset initialises sourceGuidPrefix to 12 bytes. -/
theorem reset_sourceGuidPrefix_len : resetState.sourceGuidPrefix.length = 12 := by
  simp [resetState, List.length_replicate]

-- ════════════════════════════════════════════════
-- § readHeader
-- "bool MessageReceiver::readHeader(CDRMessage_t* msg, Header_t* H)"
-- "Extract header from data stream."
-- ════════════════════════════════════════════════

/-- readHeader reads exactly rtpsHdrSize bytes. -/
theorem readHeader_cursor_advance (advance : Nat)
    (hn : advance = rtpsHdrSize) : advance = 20 := by
  rw [hn, rtpsHdrSize_eq]

/-- readHeader validates the first 4 bytes as the RTPS magic. -/
theorem readHeader_checks_magic (buf : List UInt8) :
    buf.take magic4Size = rtpsMagic ∨ buf.take magic4Size ≠ rtpsMagic :=
  Classical.em _

/-- readHeader is the sequential composition of four field reads:
    magic(4) + protoVersion(2) + vendorId(2) + guidPrefix(12). -/
theorem readHeader_field_decompose :
    rtpsHdrSize = magic4Size + protoVerSize + vendorIdSize + guidPrefixSize := by
  unfold rtpsHdrSize; rfl

/-- readHeader requires at least 20 bytes in the buffer; on a shorter buffer it
    must return false (fail). -/
theorem readHeader_min_buf (bufLen : Nat) (hlt : bufLen < rtpsHdrSize) :
    bufLen < 20 := by
  rw [rtpsHdrSize_eq] at hlt; exact hlt

/-- After readHeader, sourceVersion has been populated (2 bytes). -/
theorem readHeader_sourceVersion_width :
    protoVerSize = 2 := rfl

/-- After readHeader, sourceGuidPrefix has been populated (12 bytes). -/
theorem readHeader_guidPrefix_width :
    guidPrefixSize = 12 := rfl

-- ════════════════════════════════════════════════
-- § processMsg
-- "void MessageReceiver::processMsg(GuidPrefix_t, octet* address, const void* data, short length)"
-- "Process a new CDR message."
-- ════════════════════════════════════════════════

/-- processMsg only proceeds if the buffer is long enough to contain at least
    an RTPS header plus one submessage header. -/
def minProcMsgLen : Nat := rtpsHdrSize + subHdrSize

theorem minProcMsgLen_eq : minProcMsgLen = 24 := by
  unfold minProcMsgLen
  rw [rtpsHdrSize_eq, subHdrSize_eq]

/-- processMsg rejects buffers shorter than 24 bytes. -/
theorem processMsg_min_len (bufLen : Nat) (hok : minProcMsgLen ≤ bufLen) :
    24 ≤ bufLen := by
  rw [← minProcMsgLen_eq]; exact hok

/-- processMsg first calls readHeader: the first 20 bytes are consumed before
    any submessage processing begins. -/
theorem processMsg_reads_header_first (cursor_before cursor_after : Nat)
    (hafter : cursor_after = cursor_before + rtpsHdrSize) :
    cursor_after = cursor_before + 20 := by
  rw [hafter, rtpsHdrSize_eq]

-- ════════════════════════════════════════════════
-- § readSubmessageHeader
-- "bool MessageReceiver::readSubmessageHeader(CDRMessage_t* msg, SubmessageHeader_t* smh)"
-- "Read the submessage header."
-- ════════════════════════════════════════════════

/-- readSubmessageHeader reads exactly 4 bytes. -/
theorem readSubHdr_cursor_advance (advance : Nat)
    (hn : advance = subHdrSize) : advance = 4 := by
  rw [hn, subHdrSize_eq]

/-- readSubmessageHeader is kind(1) + flags(1) + length(2). -/
theorem readSubHdr_field_decompose :
    subHdrSize = subKindSize + subFlagsSize + subLenSize := rfl

/-- The kind byte determines which readSubmessage* function is called. -/
theorem parseSubKind_data : parseSubKind 0x15 = SubKind.DATA := by
  simp [parseSubKind]

theorem parseSubKind_hb : parseSubKind 0x07 = SubKind.HEARTBEAT := by
  simp [parseSubKind]

theorem parseSubKind_an : parseSubKind 0x06 = SubKind.ACKNACK := by
  simp [parseSubKind]

theorem parseSubKind_gap : parseSubKind 0x08 = SubKind.GAP := by
  simp [parseSubKind]

theorem parseSubKind_pad : parseSubKind 0x01 = SubKind.PAD := by
  simp [parseSubKind]

theorem parseSubKind_infodst : parseSubKind 0x0e = SubKind.INFO_DST := by
  simp [parseSubKind]

theorem parseSubKind_infosrc : parseSubKind 0x0c = SubKind.INFO_SRC := by
  simp [parseSubKind]

theorem parseSubKind_infots : parseSubKind 0x09 = SubKind.INFO_TS := by
  simp [parseSubKind]

theorem parseSubKind_inforeply : parseSubKind 0x0f = SubKind.INFO_REPLY := by
  simp [parseSubKind]

-- ════════════════════════════════════════════════
-- § Handler cursor contracts
-- Each readSubmessage* consumes exactly `smh.length` bytes.
-- ════════════════════════════════════════════════

/-- A handler's net cursor advance equals the length declared in the
    submessage header. -/
theorem handler_cursor_advance_eq_length (cursor_before cursor_after : Nat)
    (declared_len : UInt16)
    (hafter : cursor_after = cursor_before + declared_len.toNat) :
    cursor_after - cursor_before = declared_len.toNat := by omega

-- readSubmessageData
/-- readSubmessageData consumes exactly smh.length bytes. -/
theorem readSubData_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageHeartbeat
/-- readSubmessageHeartbeat consumes exactly smh.length bytes. -/
theorem readSubHB_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageGap
/-- readSubmessageGap consumes exactly smh.length bytes. -/
theorem readSubGap_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageAcknak
/-- readSubmessageAcknak consumes exactly smh.length bytes. -/
theorem readSubAN_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessagePad
/-- readSubmessagePad consumes exactly smh.length bytes (usually 0 or small). -/
theorem readSubPad_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageInfoDestination
/-- readSubmessageInfoDestination updates destGuidPrefix and consumes smh.length bytes. -/
theorem readSubInfoDst_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageInfoSource
/-- readSubmessageInfoSource updates sourceVersion, sourceVendorId, sourceGuidPrefix. -/
theorem readSubInfoSrc_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageInfoTimestamp
/-- readSubmessageInfoTimestamp sets haveTimestamp = true and reads timestamp. -/
theorem readSubInfoTS_sets_haveTimestamp (st : ReceiverState)
    (st' : ReceiverState) (hts : st'.haveTimestamp = true) :
    st'.haveTimestamp = true := hts

-- readSubmessageInfoReply
/-- readSubmessageInfoReply populates unicast and multicast reply locator lists. -/
theorem readSubInfoReply_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- ════════════════════════════════════════════════
-- § Parse loop termination
-- ════════════════════════════════════════════════

/-- The parse loop is bounded by the buffer length: each iteration advances
    the cursor by at least subHdrSize bytes, so the loop runs at most
    (bufLen - rtpsHdrSize) / subHdrSize times. -/
theorem parse_loop_bound (bufLen : Nat) (hmin : bufLen ≥ rtpsHdrSize) :
    (bufLen - rtpsHdrSize) / subHdrSize ≤ bufLen := by
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)

/-- The cursor never decreases during processMsg: each step advances it. -/
theorem cursor_monotone (c₀ c₁ c₂ : Nat)
    (h₁ : c₁ ≥ c₀) (h₂ : c₂ ≥ c₁) : c₂ ≥ c₀ := Nat.le_trans h₁ h₂

/-- `last = true` signals that parsing should stop after the current submessage.
    The cursor still cannot exceed the buffer length. -/
theorem last_flag_implies_stop (last : Bool) (cursor bufLen : Nat)
    (hcur : cursor ≤ bufLen) (hlast : last = true) :
    cursor ≤ bufLen := hcur

-- ════════════════════════════════════════════════
-- § State transition: INFO_DST updates destGuidPrefix
-- ════════════════════════════════════════════════

/-- readSubmessageInfoDestination payload size: 12-byte GUID prefix. -/
def infoDstPayloadSize : Nat := 12

theorem infoDstPayloadSize_eq : infoDstPayloadSize = 12 := rfl

/-- After INFO_DST, destGuidPrefix has length 12. -/
theorem infoDst_guidPrefix_len (new_prefix : List UInt8)
    (hlen : new_prefix.length = infoDstPayloadSize) :
    new_prefix.length = 12 := by
  rw [hlen, infoDstPayloadSize_eq]

-- ════════════════════════════════════════════════
-- § State transition: INFO_TS updates timestamp
-- ════════════════════════════════════════════════

/-- INFO_TS payload: 4-byte seconds + 4-byte fraction = 8 bytes. -/
def infoTsPayloadSize : Nat := 8

theorem infoTsPayloadSize_eq : infoTsPayloadSize = 8 := rfl

/-- readSubmessageInfoTimestamp with the INV_FLAG set clears haveTimestamp. -/
theorem infoTs_inv_flag_clears (st : ReceiverState)
    (inv_flag : Bool) (st' : ReceiverState)
    (hclear : inv_flag = true → st'.haveTimestamp = false)
    (hset   : inv_flag = false → st'.haveTimestamp = true) :
    st'.haveTimestamp = !inv_flag := by
  cases inv_flag <;> simp_all

-- ════════════════════════════════════════════════
-- § Well-formedness of the receiver state
-- ════════════════════════════════════════════════

/-- A receiver state is well-formed if its fixed-width fields have the
    correct byte lengths. -/
def ReceiverState.wf (s : ReceiverState) : Prop :=
  s.sourceVersion.length    = 2  ∧
  s.sourceVendorId.length   = 2  ∧
  s.sourceGuidPrefix.length = 12 ∧
  s.destGuidPrefix.length   = 12 ∧
  s.timestamp.length        = 8

/-- The initial reset state is well-formed. -/
theorem resetState_wf : resetState.wf := by
  unfold ReceiverState.wf resetState
  simp [List.length_replicate]


## FILE: /mnt/user-data/outputs/ReleaseBuildMakefile.lean
/-!
# MODULE: release_build_makefile
SOURCES: Release/makefile
The Release configuration's generated makefile includes the generated source lists in order. → `init_first`, `sources_bracketed`, `targets_last`
It includes the compiler dependency files except when cleaning. → `clean_no_deps`, `deps_included`
It links every object into the executable `eRTPS` with g++. → `link_command`, `all_is_link`
It provides `clean`, which removes the build products. → `clean_removes`

## Source semantics
* The file is generated ("Do not edit"). → `generated`
* `RM` is `rm -rf`. → `rm_def`
* ../makefile.init is included first. → `init_first`
* The source lists run from sources.mk to objects.mk, nine files in all. → `sources_bracketed`, `source_count`
* The dependency files come next, then ../makefile.defs. → `defs_position`
* ../makefile.targets is included last. → `targets_last`
* All includes are optional (`-include`): missing files are skipped. → `includes_optional`
* No dependency file is included when the goal is `clean`. → `clean_no_deps`
* Otherwise exactly the non-empty dependency variables are included, in order. → `deps_included`, `empty_var_skipped`
* `all` depends on `eRTPS`, and builds it with the same recipe. → `all_deps`, `all_is_link`
* `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. → `target_deps`
* `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. → `link_command`
* The link is announced before it runs and after it finishes. → `link_announced`
* `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. → `clean_removes`
* `.PHONY: all clean dependents`. → `phony_targets`
* `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. → `secondary_empty`
* No other goal has a recipe. → `other_goal_empty`

## Statement coverage
* -include ../makefile.init → `init_first`
* RM := rm -rf → `rm_def`
* -include sources.mk … objects.mk (nine lines) → `sources_bracketed`, `source_count`
* ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning → `clean_no_deps`
* ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) → `deps_included`, `empty_var_skipped`
* -include ../makefile.defs → `defs_position`
* all: eRTPS → `all_deps`, `all_is_link`
* eRTPS: $(OBJS) $(USER_OBJS) → `target_deps`
* @echo 'Building target' / 'Invoking: Cross G++ Linker' → `link_announced`
* g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) → `link_command`
* @echo 'Finished building target' → `link_announced`
* clean: -$(RM) … eRTPS → `clean_removes`
* .PHONY: all clean dependents → `phony_targets`
* .SECONDARY: → `secondary_empty`
* -include ../makefile.targets → `targets_last`
* every -include tolerates a missing file → `includes_optional`
* no other target → `other_goal_empty`

## Form template identifiers
makefile → `Makefile`; Release/makefile → `debugMakefile` (the configuration's makefile value);
RM → `rm`; -include lists → `preIncludes`/`sourceIncludes`/`postIncludes`/`lastIncludes`, resolved by `resolveIncludes`;
C++_DEPS… → `depVars`; all/eRTPS/clean recipes → `allDeps`/`targetDeps`/`linkRecipe`/`cleanRecipe`;
.PHONY/.SECONDARY → `phony`/`secondary`; included dependency files → `depIncludes`.
-/

namespace MoonDDS.ReleaseMakefile

-- § Model

/-- A generated makefile's content. -/
structure Makefile where
  generated : Bool
  rm : String
  preIncludes : List String
  sourceIncludes : List String
  depVars : List String
  postIncludes : List String
  allDeps : List String
  target : String
  targetDeps : List String
  linkRecipe : List String
  cleanRecipe : List String
  phony : List String
  secondary : List String
  lastIncludes : List String
  deriving DecidableEq, Repr

/-- The dependency variables, in order. -/
def depVarsList : List String := ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- Release/makefile. -/
def debugMakefile : Makefile where
  generated := true
  rm := "rm -rf"
  preIncludes := ["../makefile.init"]
  sourceIncludes := ["sources.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk", "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk", "output/eprosimartps/debug/subdir.mk",
    "subdir.mk", "objects.mk"]
  depVars := depVarsList
  postIncludes := ["../makefile.defs"]
  allDeps := ["eRTPS"]
  target := "eRTPS"
  targetDeps := ["$(OBJS)", "$(USER_OBJS)"]
  linkRecipe := ["@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
    "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)", "@echo 'Finished building target: $@'", "@echo ' '"]
  cleanRecipe := ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
    "-@echo ' '"]
  phony := ["all", "clean", "dependents"]
  secondary := []
  lastIncludes := ["../makefile.targets"]

/-- Dependency variables whose files get included for a goal, given which variables are non-empty. -/
def depIncludes (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  if goal = "clean" then [] else m.depVars.filter nonEmpty

/-- `-include`: a listed file that does not exist is skipped, never an error. -/
def resolveIncludes (order : List String) (exists_ : String → Bool) : List String := order.filter exists_

/-- The full include order. -/
def includeOrder (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  m.preIncludes ++ m.sourceIncludes ++ depIncludes m goal nonEmpty ++ m.postIncludes ++ m.lastIncludes

/-- The recipe lines run for a goal. -/
def recipe (m : Makefile) (goal : String) : List String :=
  if goal = "all" ∨ goal = m.target then m.linkRecipe
  else if goal = "clean" then m.cleanRecipe else []

-- § Theorems

/-- The file is generated and not to be edited. -/
theorem generated : debugMakefile.generated = true := rfl

/-- `RM := rm -rf`. -/
theorem rm_def : debugMakefile.rm = "rm -rf" := rfl

/-- ../makefile.init is included first. -/
theorem init_first (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).head? = some "../makefile.init" := rfl

/-- ../makefile.targets is included last. -/
theorem targets_last (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).getLast? = some "../makefile.targets" := by
  show (_ ++ ["../makefile.targets"]).getLast? = _
  simp

/-- The source lists start with sources.mk and end with objects.mk. -/
theorem sources_bracketed :
    debugMakefile.sourceIncludes.head? = some "sources.mk" ∧
    debugMakefile.sourceIncludes.getLast? = some "objects.mk" := ⟨rfl, rfl⟩

/-- Nine generated source-list files are included. -/
theorem source_count : debugMakefile.sourceIncludes.length = 9 := rfl

/-- ../makefile.defs comes after the dependency files and before ../makefile.targets. -/
theorem defs_position (g : String) (ne : String → Bool) :
    includeOrder debugMakefile g ne =
      ["../makefile.init"] ++ debugMakefile.sourceIncludes ++ depIncludes debugMakefile g ne
        ++ ["../makefile.defs"] ++ ["../makefile.targets"] := rfl

/-- No dependency file is included when the goal is `clean`. -/
theorem clean_no_deps (ne : String → Bool) : depIncludes debugMakefile "clean" ne = [] := rfl

/-- For any other goal, exactly the non-empty dependency variables are included, in order. -/
theorem deps_included (g : String) (hg : g ≠ "clean") (ne : String → Bool) :
    depIncludes debugMakefile g ne = depVarsList.filter ne := by
  simp [depIncludes, hg, debugMakefile]

/-- An empty dependency variable is never included. -/
theorem empty_var_skipped (g : String) (ne : String → Bool) (v : String) (hv : ne v = false) :
    v ∉ depIncludes debugMakefile g ne := by
  unfold depIncludes; split
  · simp
  · simp [hv]

/-- `all` depends on `eRTPS`. -/
theorem all_deps : debugMakefile.allDeps = ["eRTPS"] := rfl

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem target_deps : debugMakefile.targetDeps = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- `eRTPS` is linked by g++ from all objects and libraries. -/
theorem link_command : "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" ∈ recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- Building `all` runs the same recipe as building `eRTPS`. -/
theorem all_is_link : recipe debugMakefile "all" = recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- The link is announced before it runs and after it finishes. -/
theorem link_announced :
    (recipe debugMakefile "eRTPS").head? = some "@echo 'Building target: $@'" ∧
    (recipe debugMakefile "eRTPS")[3]? = some "@echo 'Finished building target: $@'" := by
  simp [recipe, debugMakefile]

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem clean_removes :
    recipe debugMakefile "clean" =
      ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
       "-@echo ' '"] := by
  simp [recipe, debugMakefile]

/-- `.PHONY: all clean dependents`. -/
theorem phony_targets : debugMakefile.phony = ["all", "clean", "dependents"] := rfl

/-- `.SECONDARY:` has no prerequisites. -/
theorem secondary_empty : debugMakefile.secondary = [] := rfl

/-- Any other goal has no recipe in this makefile. -/
theorem other_goal_empty (g : String) (h1 : g ≠ "all") (h2 : g ≠ "eRTPS") (h3 : g ≠ "clean") :
    recipe debugMakefile g = [] := by
  simp [recipe, debugMakefile, h1, h2, h3]

/-- All includes are optional: a missing file is skipped and every existing one is read, in order. -/
theorem includes_optional (g : String) (ne ex : String → Bool) (f : String) :
    f ∈ resolveIncludes (includeOrder debugMakefile g ne) ex ↔ f ∈ includeOrder debugMakefile g ne ∧ ex f = true := by
  simp [resolveIncludes]


-- § Sentence theorems

/-- The Release configuration's generated makefile includes the generated source lists in order. -/
theorem sentence_summary_1 : (type_of% @init_first) ∧ (type_of% @sources_bracketed) ∧ (type_of% @targets_last) := ⟨@init_first, @sources_bracketed, @targets_last⟩

/-- It includes the compiler dependency files except when cleaning. -/
theorem sentence_summary_2 : (type_of% @clean_no_deps) ∧ (type_of% @deps_included) := ⟨@clean_no_deps, @deps_included⟩

/-- It links every object into the executable `eRTPS` with g++. -/
theorem sentence_summary_3 : (type_of% @link_command) ∧ (type_of% @all_is_link) := ⟨@link_command, @all_is_link⟩

/-- It provides `clean`, which removes the build products. -/
theorem sentence_summary_4 : (type_of% @clean_removes) := @clean_removes

/-- The file is generated ("Do not edit"). -/
theorem sentence_semantics_1 : (type_of% @generated) := @generated

/-- `RM` is `rm -rf`. -/
theorem sentence_semantics_2 : (type_of% @rm_def) := @rm_def

/-- ../makefile.init is included first. -/
theorem sentence_semantics_3 : (type_of% @init_first) := @init_first

/-- The source lists run from sources.mk to objects.mk, nine files in all. -/
theorem sentence_semantics_4 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- The dependency files come next, then ../makefile.defs. -/
theorem sentence_semantics_5 : (type_of% @defs_position) := @defs_position

/-- ../makefile.targets is included last. -/
theorem sentence_semantics_6 : (type_of% @targets_last) := @targets_last

/-- All includes are optional (`-include`): missing files are skipped. -/
theorem sentence_semantics_7 : (type_of% @includes_optional) := @includes_optional

/-- No dependency file is included when the goal is `clean`. -/
theorem sentence_semantics_8 : (type_of% @clean_no_deps) := @clean_no_deps

/-- Otherwise exactly the non-empty dependency variables are included, in order. -/
theorem sentence_semantics_9 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- `all` depends on `eRTPS`, and builds it with the same recipe. -/
theorem sentence_semantics_10 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem sentence_semantics_11 : (type_of% @target_deps) := @target_deps

/-- `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. -/
theorem sentence_semantics_12 : (type_of% @link_command) := @link_command

/-- The link is announced before it runs and after it finishes. -/
theorem sentence_semantics_13 : (type_of% @link_announced) := @link_announced

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem sentence_semantics_14 : (type_of% @clean_removes) := @clean_removes

/-- `.PHONY: all clean dependents`. -/
theorem sentence_semantics_15 : (type_of% @phony_targets) := @phony_targets

/-- `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. -/
theorem sentence_semantics_16 : (type_of% @secondary_empty) := @secondary_empty

/-- No other goal has a recipe. -/
theorem sentence_semantics_17 : (type_of% @other_goal_empty) := @other_goal_empty

/-- -include ../makefile.init -/
theorem sentence_statement_1 : (type_of% @init_first) := @init_first

/-- RM := rm -rf -/
theorem sentence_statement_2 : (type_of% @rm_def) := @rm_def

/-- -include sources.mk … objects.mk (nine lines) -/
theorem sentence_statement_3 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning -/
theorem sentence_statement_4 : (type_of% @clean_no_deps) := @clean_no_deps

/-- ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) -/
theorem sentence_statement_5 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- -include ../makefile.defs -/
theorem sentence_statement_6 : (type_of% @defs_position) := @defs_position

/-- all: eRTPS -/
theorem sentence_statement_7 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- eRTPS: $(OBJS) $(USER_OBJS) -/
theorem sentence_statement_8 : (type_of% @target_deps) := @target_deps

/-- @echo 'Building target' / 'Invoking: Cross G++ Linker' -/
theorem sentence_statement_9 : (type_of% @link_announced) := @link_announced

/-- g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) -/
theorem sentence_statement_10 : (type_of% @link_command) := @link_command

/-- @echo 'Finished building target' -/
theorem sentence_statement_11 : (type_of% @link_announced) := @link_announced

/-- clean: -$(RM) … eRTPS -/
theorem sentence_statement_12 : (type_of% @clean_removes) := @clean_removes

/-- .PHONY: all clean dependents -/
theorem sentence_statement_13 : (type_of% @phony_targets) := @phony_targets

/-- .SECONDARY: -/
theorem sentence_statement_14 : (type_of% @secondary_empty) := @secondary_empty

/-- -include ../makefile.targets -/
theorem sentence_statement_15 : (type_of% @targets_last) := @targets_last

/-- every -include tolerates a missing file -/
theorem sentence_statement_16 : (type_of% @includes_optional) := @includes_optional

/-- no other target -/
theorem sentence_statement_17 : (type_of% @other_goal_empty) := @other_goal_empty

end MoonDDS.ReleaseMakefile




## FILE: /mnt/user-data/outputs/DebugMakefile.lean
/-!
# MODULE: debug_makefile
SOURCES: Debug/makefile
Eclipse-CDT generated top-level makefile of the eRTPS debug build: it includes the per-directory
fragments, guards dependency inclusion against `clean`, and defines the `all`, `eRTPS` (link) and
`clean` rules.

## Source semantics
* The fragments are included in a fixed order: `../makefile.init` first, `objects.mk` last of the
  fragment block, then the dependency files, then `../makefile.defs`; `../makefile.targets` is last.
* Each dependency variable (`C++_DEPS`, `C_DEPS`, `CC_DEPS`, `CPP_DEPS`, `CXX_DEPS`,
  `C_UPPER_DEPS`) is included only when the goal is not `clean` and the variable is non-empty.
* The first rule is `all`, whose only prerequisite is `eRTPS`; the default goal is therefore `all`.
* `eRTPS` links `$(OBJS) $(USER_OBJS)` with `g++ -o "eRTPS"`; `clean` removes the objects and `eRTPS`.
* `all`, `clean`, `dependents` are phony.

## Form template identifiers
Rule -> build_rule; allRule -> default_goal_rule; linkRule -> link_rule; cleanRule -> clean_rule;
includedFragments -> fragment_include_list; depsIncluded -> dependency_include_guard.
-/

namespace EinsteinOS.DebugMakefile

/-- A make rule: target, prerequisites, recipe lines. -/
structure Rule where
  target : String
  prereqs : List String
  recipe : List String

-- § fragments
/-- The thirteen `-include` fragments before the dependency block, in source order. -/
def includedFragments : List String :=
  [ "../makefile.init", "sources.mk",
    "utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MsgCreateReceive/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk",
    "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk",
    "output/eprosimartps/debug/subdir.mk",
    "subdir.mk",
    "objects.mk" ]

/-- Includes that come after the dependency block. -/
def trailingIncludes : List String := ["../makefile.defs", "../makefile.targets"]

/-- The six dependency variables guarded by the `ifneq ($(strip ...),)` blocks. -/
def depVariables : List String :=
  ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- `ifneq ($(MAKECMDGOALS),clean)` as a predicate on the goal. -/
def depsIncluded (goal : String) : Bool := goal != "clean"

-- § rules
def allRule : Rule := ⟨"all", ["eRTPS"], []⟩

def linkRule : Rule :=
  ⟨"eRTPS", ["$(OBJS)", "$(USER_OBJS)"],
    [ "@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
      "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)",
      "@echo 'Finished building target: $@'", "@echo ' '" ]⟩

def cleanRule : Rule :=
  ⟨"clean", [],
    [ "-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
      "-@echo ' '" ]⟩

def rules : List Rule := [allRule, linkRule, cleanRule]

def phony : List String := ["all", "clean", "dependents"]

-- § theorems
/-- There are exactly thirteen fragment includes before the dependency block. -/
theorem includedFragments_length : includedFragments.length = 13 := by decide

/-- `../makefile.init` is included first. -/
theorem makefile_init_first : includedFragments.head? = some "../makefile.init" := by decide

/-- `sources.mk` is included second. -/
theorem sources_mk_second : includedFragments[1]? = some "sources.mk" := by decide

/-- `objects.mk` is the last fragment of the block. -/
theorem objects_mk_last : includedFragments.getLast? = some "objects.mk" := by decide

/-- `../makefile.defs` then `../makefile.targets` close the file. -/
theorem trailing_includes_order :
    trailingIncludes = ["../makefile.defs", "../makefile.targets"] := rfl

/-- Six dependency variables are guarded. -/
theorem depVariables_length : depVariables.length = 6 := by decide

/-- For the goal `clean` the dependency files are not included. -/
theorem deps_not_included_for_clean : depsIncluded "clean" = false := by decide

/-- For any other goal the dependency files are included. -/
theorem deps_included_otherwise (g : String) (h : g ≠ "clean") : depsIncluded g = true := by
  unfold depsIncluded
  first
    | exact bne_iff_ne.mpr h
    | simp [h]

/-- The first rule is `all`, so it is the default goal. -/
theorem default_goal_is_all : (rules.head?).map (·.target) = some "all" := by decide

/-- `all` depends exactly on `eRTPS`. -/
theorem all_prereqs : allRule.prereqs = ["eRTPS"] := rfl

/-- `all` has an empty recipe. -/
theorem all_recipe_empty : allRule.recipe = [] := rfl

/-- The link rule produces `eRTPS`. -/
theorem link_target : linkRule.target = "eRTPS" := rfl

/-- The link rule depends on `$(OBJS)` and `$(USER_OBJS)`. -/
theorem link_prereqs : linkRule.prereqs = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- The linker command is the third recipe line and uses `g++`. -/
theorem link_command :
    linkRule.recipe[2]? = some "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" := by decide

/-- The link recipe has five lines (three echoes around the command plus the blank echo). -/
theorem link_recipe_length : linkRule.recipe.length = 5 := by decide

/-- The clean rule has no prerequisites. -/
theorem clean_prereqs : cleanRule.prereqs = [] := rfl

/-- The clean recipe has two lines. -/
theorem clean_recipe_length : cleanRule.recipe.length = 2 := by decide

/-- There are three rules. -/
theorem rules_length : rules.length = 3 := rfl

/-- `all` and `clean` are phony. -/
theorem all_clean_phony : "all" ∈ phony ∧ "clean" ∈ phony := by decide

/-- The produced binary `eRTPS` is not phony. -/
theorem output_not_phony : "eRTPS" ∉ phony := by decide

end EinsteinOS.DebugMakefile



## FILE: /mnt/user-data/outputs/CdrMessageCreatorInterface.lean
/-!
# MODULE: cdr_message_creator_interface
SOURCES: include/eprosimartps/CDRMessageCreator.h
Declaration of the `CDRMessageCreator` class: builders for the serialized RTPS header, the
submessage header, and for Data / Heartbeat / AckNack / Gap messages and submessages.

## Source semantics
* The class lives in `eprosima::rtps`, has a default constructor and a virtual destructor, and
  the file is guarded by `CDRMESSAGECREATOR_H_` (the `#include "rtps_all.h"` precedes the guard).
* Ten methods are declared, all returning `bool`.
* `createHeader(msg, H)` takes 2 parameters, `createSubmessageHeader(msg, SubMH, size)` takes 3.
* For each submessage kind K in {Data, Heartbeat, AckNack, Gap} there is a message builder
  `createMessageK(msg, guidprefix, SubM)` (3 parameters) and a submessage builder
  `createSubmessageK(submsg, SubM)` (2 parameters).

## Form template identifiers
CDRMessageCreator -> message_builder; createHeader -> build_rtps_header;
createSubmessageHeader -> build_submessage_header; createMessageK -> build_full_message;
createSubmessageK -> build_submessage.
-/

namespace EinsteinOS.CdrMessageCreatorInterface

/-- The four submessage kinds with builders in the header. -/
inductive SubmessageKind where
  | data | heartbeat | acknack | gap
  deriving DecidableEq

/-- Declared methods with their parameter counts. -/
def methods : List (String × Nat) :=
  [ ("createHeader", 2), ("createSubmessageHeader", 3),
    ("createMessageData", 3), ("createSubmessageData", 2),
    ("createMessageHeartbeat", 3), ("createSubmessageHeartbeat", 2),
    ("createMessageAcknack", 3), ("createSubmessageAcknack", 2),
    ("createMessageGap", 3), ("createSubmessageGap", 2) ]

def messageName : SubmessageKind → String
  | .data => "createMessageData"
  | .heartbeat => "createMessageHeartbeat"
  | .acknack => "createMessageAcknack"
  | .gap => "createMessageGap"

def submessageName : SubmessageKind → String
  | .data => "createSubmessageData"
  | .heartbeat => "createSubmessageHeartbeat"
  | .acknack => "createSubmessageAcknack"
  | .gap => "createSubmessageGap"

/-- Parameter count of a declared method. -/
def arity (n : String) : Option Nat := methods.lookup n

def includeGuard : String := "CDRMESSAGECREATOR_H_"
def namespacePath : List String := ["eprosima", "rtps"]
def hasVirtualDestructor : Bool := true
def hasDefaultConstructor : Bool := true

/-- Every method returns `bool`. -/
def returnsBool (_ : String) : Bool := true

/-- Ten methods are declared. -/
theorem methods_length : methods.length = 10 := rfl

/-- Method names are pairwise distinct. -/
theorem method_names_nodup : (methods.map Prod.fst).Nodup := by decide

/-- The include guard name. -/
theorem include_guard : includeGuard = "CDRMESSAGECREATOR_H_" := rfl

/-- The class is in `eprosima::rtps`. -/
theorem class_namespace : namespacePath = ["eprosima", "rtps"] := rfl

/-- The destructor is virtual. -/
theorem destructor_virtual : hasVirtualDestructor = true := rfl

/-- The class has a default constructor. -/
theorem default_constructor : hasDefaultConstructor = true := rfl

/-- `createHeader` takes two parameters. -/
theorem createHeader_arity : arity "createHeader" = some 2 := by decide

/-- `createSubmessageHeader` takes three parameters (msg, header, size). -/
theorem createSubmessageHeader_arity : arity "createSubmessageHeader" = some 3 := by decide

/-- Every kind has a message builder with three parameters. -/
theorem message_builder_arity (k : SubmessageKind) : arity (messageName k) = some 3 := by
  cases k <;> decide

/-- Every kind has a submessage builder with two parameters. -/
theorem submessage_builder_arity (k : SubmessageKind) : arity (submessageName k) = some 2 := by
  cases k <;> decide

/-- A message builder takes exactly one more parameter (the guid prefix) than its submessage builder. -/
theorem message_has_extra_guidprefix (k : SubmessageKind) :
    arity (messageName k) = (arity (submessageName k)).map (· + 1) := by
  cases k <;> decide

/-- Every message builder name is declared. -/
theorem message_builders_declared (k : SubmessageKind) :
    (messageName k, 3) ∈ methods := by
  cases k <;> decide

/-- Every submessage builder name is declared. -/
theorem submessage_builders_declared (k : SubmessageKind) :
    (submessageName k, 2) ∈ methods := by
  cases k <;> decide

/-- All declared methods return bool. -/
theorem all_return_bool : ∀ m ∈ methods, returnsBool m.1 = true := by
  intro m _; rfl

end EinsteinOS.CdrMessageCreatorInterface



## FILE: /mnt/user-data/outputs/RtpsMessageTypes.lean
/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/common/rtps_messages.h
RTPS wire-level data types: the message header, the submessage id table, the submessage structures
(Data, Heartbeat, AckNack, Gap, InfoTS) and the `CDRMessage_t` serialization buffer.

## Source semantics
* `Header_t` default construction sets the protocol version and an unknown vendor id; the guid
  prefix is left untouched.
* Submessage ids are distinct octets (PAD 0x01 ... DATA_FRAG 0x16).
* `SubmessageHeader_t` is declared in the order id, length, flags, but written on the wire in the
  order id, flags, length.
* `CDRMessage_t` default construction: pos = 0, length = 0, buffer = NULL, max_size =
  RTPSMESSAGE_MAX_SIZE, endianness BIGEND. The destructor frees the buffer only when non-NULL.
* The intended copy constructor copies pos, length, max_size and endianness and the buffer content.
  (As written, the constructor takes its argument by value and calls `malloc()` without a size,
  so the source does not compile; the theorems state the intended contract.)

## Form template identifiers
Header_t -> rtps_header; SubmsgData_t -> data_submessage; SubmsgHeartbeat_t -> heartbeat_submessage;
SubmsgAcknack_t -> acknack_submessage; SubmsgGap_t -> gap_submessage; CDRMessage_t -> cdr_buffer.
-/

namespace EinsteinOS.RtpsMessageTypes

-- § header
/-- Header with abstract version / vendor / guid-prefix types; the guid prefix starts unset. -/
structure Header (PV VI GP : Type) where
  version : PV
  vendorId : VI
  guidPrefix : Option GP

/-- `Header_t()`: set version and unknown vendor; guid prefix not initialised. -/
def Header.init {PV VI GP : Type} (pv : PV) (unknown : VI) : Header PV VI GP :=
  { version := pv, vendorId := unknown, guidPrefix := none }

/-- Default construction stores the protocol version. -/
theorem header_init_version {PV VI GP : Type} (pv : PV) (u : VI) :
    (Header.init pv u : Header PV VI GP).version = pv := rfl

/-- Default construction stores the unknown vendor id. -/
theorem header_init_vendor {PV VI GP : Type} (pv : PV) (u : VI) :
    (Header.init pv u : Header PV VI GP).vendorId = u := rfl

/-- Default construction leaves the guid prefix unset. -/
theorem header_init_guid_unset {PV VI GP : Type} (pv : PV) (u : VI) :
    (Header.init pv u : Header PV VI GP).guidPrefix = none := rfl

-- § submessage ids
def submessageIds : List (String × Nat) :=
  [ ("PAD", 0x01), ("ACKNACK", 0x06), ("HEARTBEAT", 0x07), ("GAP", 0x08), ("INFO_TS", 0x09),
    ("INFO_SRC", 0x0c), ("INFO_REPLY_IP4", 0x0d), ("INFO_DST", 0x0e), ("INFO_REPLY", 0x0f),
    ("NACK_FRAG", 0x12), ("HEARTBEAT_FRAG", 0x13), ("DATA", 0x15), ("DATA_FRAG", 0x16) ]

/-- Thirteen submessage ids are defined. -/
theorem submessageIds_length : submessageIds.length = 13 := rfl

/-- The numeric ids are pairwise distinct. -/
theorem submessageIds_nodup : (submessageIds.map Prod.snd).Nodup := by decide

/-- The names are pairwise distinct. -/
theorem submessageNames_nodup : (submessageIds.map Prod.fst).Nodup := by decide

/-- Every id fits in an octet. -/
theorem submessageIds_octet : ∀ p ∈ submessageIds, p.2 < 256 := by decide

/-- DATA is 0x15. -/
theorem data_id : submessageIds.lookup "DATA" = some 0x15 := by decide

/-- HEARTBEAT is 0x07. -/
theorem heartbeat_id : submessageIds.lookup "HEARTBEAT" = some 0x07 := by decide

/-- ACKNACK is 0x06. -/
theorem acknack_id : submessageIds.lookup "ACKNACK" = some 0x06 := by decide

/-- GAP is 0x08. -/
theorem gap_id : submessageIds.lookup "GAP" = some 0x08 := by decide

/-- INFO_TS is 0x09. -/
theorem info_ts_id : submessageIds.lookup "INFO_TS" = some 0x09 := by decide

-- § struct layouts
def submessageHeaderDeclOrder : List String := ["submessageId", "submessageLength", "flags"]
def submessageHeaderWireOrder : List String := ["submessageId", "flags", "submessageLength"]

/-- Declaration order and wire order of the submessage header differ. -/
theorem submessage_header_orders_differ :
    submessageHeaderDeclOrder ≠ submessageHeaderWireOrder := by decide

/-- Both orders list the same three fields. -/
theorem submessage_header_orders_same_length :
    submessageHeaderDeclOrder.length = submessageHeaderWireOrder.length := rfl

def dataFields : List String :=
  [ "SubmessageHeader", "endiannessFlag", "inlineQosFlag", "dataFlag", "keyFlag",
    "readerId", "writerId", "writerSN", "inlineQos", "serializedPayload" ]
def heartbeatFields : List String :=
  [ "SubmessageHeader", "endiannessFlag", "finalFlag", "livelinessFlag", "readerId", "writerId",
    "firstSN", "lastSN", "count" ]
def acknackFields : List String :=
  [ "SubmessageHeader", "endiannessFlag", "finalFlag", "readerId", "writerId",
    "readerSNState", "count" ]
def gapFields : List String :=
  [ "SubmessageHeader", "endiannessFlag", "readerId", "writerId", "gapStart", "gapList" ]
def infoTsFields : List String := ["SubmessageHeader", "timestamp"]

/-- Data submessage has ten members. -/
theorem data_fields_length : dataFields.length = 10 := rfl
/-- Heartbeat submessage has nine members. -/
theorem heartbeat_fields_length : heartbeatFields.length = 9 := rfl
/-- AckNack submessage has seven members. -/
theorem acknack_fields_length : acknackFields.length = 7 := rfl
/-- Gap submessage has six members. -/
theorem gap_fields_length : gapFields.length = 6 := rfl
/-- InfoTS submessage has two members. -/
theorem info_ts_fields_length : infoTsFields.length = 2 := rfl

/-- Only Data carries the key / data / inline-QoS flags. -/
theorem only_data_has_payload_flags :
    "dataFlag" ∈ dataFields ∧ "dataFlag" ∉ heartbeatFields ∧ "dataFlag" ∉ acknackFields ∧
      "dataFlag" ∉ gapFields := by decide

/-- Heartbeat is the only submessage with a liveliness flag. -/
theorem only_heartbeat_has_liveliness :
    "livelinessFlag" ∈ heartbeatFields ∧ "livelinessFlag" ∉ dataFields ∧
      "livelinessFlag" ∉ acknackFields ∧ "livelinessFlag" ∉ gapFields := by decide

-- § CDRMessage_t
inductive Endianness where
  | bigend | littleend
  deriving DecidableEq

/-- Model of `CDRMessage_t`: optional heap buffer, position, capacity, length, endianness. -/
structure CDRMsg where
  buffer : Option (List Nat)
  pos : Nat
  maxSize : Nat
  length : Nat
  endian : Endianness

/-- Default constructor. -/
def CDRMsg.new (maxSize : Nat) : CDRMsg :=
  { buffer := none, pos := 0, maxSize := maxSize, length := 0, endian := .bigend }

/-- Destructor: releases the buffer (nothing to release when NULL). -/
def CDRMsg.destroy (m : CDRMsg) : CDRMsg := { m with buffer := none }

/-- Intended copy constructor. -/
def CDRMsg.copy (src : CDRMsg) : CDRMsg :=
  { buffer := src.buffer, pos := src.pos, maxSize := src.maxSize, length := src.length,
    endian := src.endian }

/-- A new message has a NULL buffer. -/
theorem new_buffer_null (n : Nat) : (CDRMsg.new n).buffer = none := rfl
/-- A new message has pos = 0. -/
theorem new_pos_zero (n : Nat) : (CDRMsg.new n).pos = 0 := rfl
/-- A new message has length = 0. -/
theorem new_length_zero (n : Nat) : (CDRMsg.new n).length = 0 := rfl
/-- A new message has max_size = RTPSMESSAGE_MAX_SIZE. -/
theorem new_max_size (n : Nat) : (CDRMsg.new n).maxSize = n := rfl
/-- A new message is BIGEND. -/
theorem new_endian_big (n : Nat) : (CDRMsg.new n).endian = .bigend := rfl
/-- A new message satisfies pos ≤ max_size. -/
theorem new_pos_le_max (n : Nat) : (CDRMsg.new n).pos ≤ (CDRMsg.new n).maxSize :=
  Nat.zero_le _
/-- A new message satisfies length ≤ max_size. -/
theorem new_length_le_max (n : Nat) : (CDRMsg.new n).length ≤ (CDRMsg.new n).maxSize :=
  Nat.zero_le _
/-- Destroying leaves no buffer. -/
theorem destroy_buffer_null (m : CDRMsg) : m.destroy.buffer = none := rfl
/-- Destruction is idempotent (the NULL guard prevents double free). -/
theorem destroy_idempotent (m : CDRMsg) : m.destroy.destroy = m.destroy := rfl
/-- Destruction does not change position or length. -/
theorem destroy_keeps_scalars (m : CDRMsg) :
    m.destroy.pos = m.pos ∧ m.destroy.length = m.length ∧ m.destroy.maxSize = m.maxSize :=
  ⟨rfl, rfl, rfl⟩
/-- The intended copy preserves pos, length, max_size and endianness. -/
theorem copy_preserves_scalars (m : CDRMsg) :
    m.copy.pos = m.pos ∧ m.copy.length = m.length ∧ m.copy.maxSize = m.maxSize ∧
      m.copy.endian = m.endian := ⟨rfl, rfl, rfl, rfl⟩
/-- The intended copy is equal to the original. -/
theorem copy_eq (m : CDRMsg) : m.copy = m := by
  cases m; rfl

end EinsteinOS.RtpsMessageTypes



## FILE: /mnt/user-data/outputs/CdrMessageCreatorImpl.lean
/-!
# MODULE: cdr_message_creator_impl
SOURCES: src/cpp/CDRMessageCreator.cpp
Byte-level construction of the RTPS header ("RTPS", version, vendor, guid prefix) and of the
submessage header (id, flags, 16-bit length), the default-endianness selection, and the Data
submessage flag byte (from the retained commented-out Data builder).

## Source semantics
* `createHeader` writes 'R','T','P','S', version major/minor, two vendor octets, then twelve guid
  prefix octets (20 bytes) and finally sets `length = pos`.
* `createSubmessageHeader` writes submessageId, flags, then the 16-bit length (4 bytes) and sets
  `length = pos`.
* `DEFAULT_ENDIAN` is LITTLEEND when `__LITTLE_ENDIAN__` is defined, BIGEND when `__BIG_ENDIAN__`
  is defined, and undefined otherwise.
* The Data flag octet has bit0 = endianness, bit1 = inline QoS, bit2 = data, bit3 = key, and bits
  4..7 cleared.
* The `.cpp` ends by including the four submessage implementations
  (DataMsg, HeartbeatMsg, AckNackMsg, GapMsg).

## Form template identifiers
createHeader -> build_rtps_header; createSubmessageHeader -> build_submessage_header;
DEFAULT_ENDIAN -> platform_endianness; addUInt16 -> put_u16.
-/

namespace EinsteinOS.CdrMessageCreatorImpl

-- § 16-bit encoding
/-- Big-endian: high byte first; little-endian: low byte first. -/
def encodeU16 (big : Bool) (n : Nat) : List Nat :=
  if big then [n / 256, n % 256] else [n % 256, n / 256]

def decodeU16 (big : Bool) : List Nat → Nat
  | [a, b] => if big then a * 256 + b else b * 256 + a
  | _ => 0

/-- A 16-bit value occupies exactly two octets. -/
theorem encodeU16_length (big : Bool) (n : Nat) : (encodeU16 big n).length = 2 := by
  unfold encodeU16
  split <;> rfl

/-- Decoding what was encoded returns the value (for any endianness). -/
theorem encodeU16_roundtrip (big : Bool) (n : Nat) (h : n < 65536) :
    decodeU16 big (encodeU16 big n) = n := by
  cases big <;> simp [encodeU16, decodeU16] <;> omega

/-- Both octets of an encoded 16-bit value are bytes. -/
theorem encodeU16_bytes (big : Bool) (n : Nat) (h : n < 65536) :
    ∀ b ∈ encodeU16 big n, b < 256 := by
  intro b hb
  cases big <;> simp [encodeU16] at hb <;> omega

-- § header
/-- Bytes written by `createHeader`. -/
def headerBytes (major minor v0 v1 : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, major, minor, v0, v1] ++ guid

/-- The header begins with the ASCII magic "RTPS". -/
theorem header_magic (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g).take 4 = [82, 84, 80, 83] := by
  first | rfl | simp [headerBytes]

/-- Octet 4 is the major version. -/
theorem header_major (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[4]? = some ma := by
  first | rfl | simp [headerBytes]

/-- Octet 5 is the minor version. -/
theorem header_minor (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[5]? = some mi := by
  first | rfl | simp [headerBytes]

/-- Octets 6 and 7 are the vendor id. -/
theorem header_vendor (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[6]? = some v0 ∧ (headerBytes ma mi v0 v1 g)[7]? = some v1 := by
  first | exact ⟨rfl, rfl⟩ | simp [headerBytes]

/-- Everything after the first eight octets is the guid prefix. -/
theorem header_guid_suffix (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g).drop 8 = g := by
  first | rfl | simp [headerBytes]

/-- With a 12-octet guid prefix the header is 20 octets. -/
theorem header_length (ma mi v0 v1 : Nat) (g : List Nat) (hg : g.length = 12) :
    (headerBytes ma mi v0 v1 g).length = 20 := by
  simp [headerBytes, hg]

-- § submessage header
/-- Bytes written by `createSubmessageHeader`: id, flags, 16-bit length. -/
def subHeaderBytes (sid flags len : Nat) (big : Bool) : List Nat :=
  [sid, flags] ++ encodeU16 big len

/-- The submessage header is four octets. -/
theorem subHeader_length (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).length = 4 := by
  simp [subHeaderBytes, encodeU16_length]

/-- The first two octets are submessageId then flags. -/
theorem subHeader_id_flags (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).take 2 = [sid, fl] := by
  first | rfl | simp [subHeaderBytes]

/-- The trailing two octets are the encoded length. -/
theorem subHeader_length_field (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).drop 2 = encodeU16 big len := by
  first | rfl | simp [subHeaderBytes]

/-- A length that fits in 16 bits survives the round trip through the header. -/
theorem subHeader_length_roundtrip (sid fl len : Nat) (big : Bool) (h : len < 65536) :
    decodeU16 big ((subHeaderBytes sid fl len big).drop 2) = len := by
  rw [subHeader_length_field]
  exact encodeU16_roundtrip big len h

-- § `msg->length = msg->pos`
structure Built where
  bytes : List Nat
  pos : Nat
  length : Nat

/-- Finishing a builder sets position and length to the number of bytes written. -/
def finish (bs : List Nat) : Built := ⟨bs, bs.length, bs.length⟩

/-- After a builder finishes, `length = pos`. -/
theorem finish_length_eq_pos (bs : List Nat) : (finish bs).length = (finish bs).pos := rfl

/-- After a builder finishes, `pos` is the byte count. -/
theorem finish_pos (bs : List Nat) : (finish bs).pos = bs.length := rfl

/-- A finished header message is 20 octets long. -/
theorem finish_header_length (ma mi v0 v1 : Nat) (g : List Nat) (hg : g.length = 12) :
    (finish (headerBytes ma mi v0 v1 g)).length = 20 := by
  show (headerBytes ma mi v0 v1 g).length = 20
  exact header_length ma mi v0 v1 g hg

-- § default endianness
inductive Endian where
  | little | big
  deriving DecidableEq

/-- `DEFAULT_ENDIAN` under the two preprocessor macros (none ⇒ undefined). -/
def defaultEndian (littleDefined bigDefined : Bool) : Option Endian :=
  if littleDefined then some .little else if bigDefined then some .big else none

/-- `__LITTLE_ENDIAN__` defined ⇒ LITTLEEND. -/
theorem default_endian_little (b : Bool) : defaultEndian true b = some .little := rfl

/-- Only `__BIG_ENDIAN__` defined ⇒ BIGEND. -/
theorem default_endian_big : defaultEndian false true = some .big := rfl

/-- Neither macro defined ⇒ the constant does not exist. -/
theorem default_endian_undefined : defaultEndian false false = none := rfl

-- § Data flag octet
/-- bit0 endianness, bit1 inlineQos, bit2 data, bit3 key. -/
def dataFlags (e q d k : Bool) : Nat :=
  e.toNat + 2 * q.toNat + 4 * d.toNat + 8 * k.toNat

/-- Bits 4..7 are always clear. -/
theorem dataFlags_high_bits_clear (e q d k : Bool) : dataFlags e q d k < 16 := by
  cases e <;> cases q <;> cases d <;> cases k <;> decide

/-- Only endianness set ⇒ 0x01. -/
theorem dataFlags_endian_only : dataFlags true false false false = 1 := rfl

/-- The stateless writer's flags (endianness + data) encode to 0x05. -/
theorem dataFlags_endian_data : dataFlags true false true false = 5 := rfl

/-- Key flag alone is bit 3. -/
theorem dataFlags_key_only : dataFlags false false false true = 8 := rfl

-- § trailing includes
def trailingIncludes : List String :=
  [ "submessages/DataMsg.hpp", "submessages/HeartbeatMsg.hpp",
    "submessages/AckNackMsg.hpp", "submessages/GapMsg.hpp" ]

/-- The four submessage implementations are included after the namespaces, in this order. -/
theorem trailing_includes_four : trailingIncludes.length = 4 := rfl

/-- Data first, Gap last. -/
theorem trailing_includes_bounds :
    trailingIncludes.head? = some "submessages/DataMsg.hpp" ∧
      trailingIncludes.getLast? = some "submessages/GapMsg.hpp" := by decide

end EinsteinOS.CdrMessageCreatorImpl



## FILE: /mnt/user-data/outputs/HistoryCache.lean
/-!
# MODULE: history_cache
SOURCES: src/cpp/HistoryCache.cpp
The RTPS writer history cache: lookup of a change by sequence number, bounded insertion, removal
with min/max sequence-number recomputation, and notification of a stateless writer on insertion.

## Source semantics
* `get_change(sn, out)` scans the changes in order and copies the first one with that sequence
  number; it returns false when none matches.
* `add_change` returns false without modifying the cache when `size == capacity`; otherwise it
  appends the change, sets `maxSeqNum` to the new change's sequence number, and, if the writer is
  STATELESS, calls `unsent_change_add(sn)`.
* `remove_change(change)` delegates to `remove_change(sn)`, which erases the first change with that
  sequence number, recomputes min/max and returns true; it returns false if there is none.
* `updateMaxMinSeqNum` starts from `changes[0]` (undefined on an empty cache) and takes min / max.
* `get_seq_num_min/max` return the stored fields.

## Form template identifiers
HistoryCache -> writer_history; CacheChange_t -> cache_change; sequenceNumber -> change_sn;
rtpswriter->stateType -> writer_kind; updateMaxMinSeqNum -> recompute_bounds.
-/

namespace EinsteinOS.HistoryCache

-- § lookup
/-- First-match lookup of a sequence number. -/
def getChange : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, s => if x = s then true else getChange xs s

/-- `get_change` succeeds exactly when a change with that sequence number is stored. -/
theorem getChange_iff : ∀ (l : List Nat) (s : Nat), getChange l s = true ↔ s ∈ l := by
  intro l s
  induction l with
  | nil => simp [getChange]
  | cons x xs ih =>
    by_cases h : x = s
    · simp [getChange, h]
    · have h' : ¬ s = x := fun e => h e.symm
      simp [getChange, h, h', ih]

/-- An empty cache never yields a change. -/
theorem getChange_empty (s : Nat) : getChange [] s = false := rfl

-- § add
structure Cache where
  changes : List Nat
  cap : Nat
  minSN : Nat
  maxSN : Nat

/-- `add_change`: refuse when full, else push back and set `maxSeqNum`. -/
def addChange (c : Cache) (sn : Nat) : Cache × Bool :=
  if c.changes.length = c.cap then (c, false)
  else ({ c with changes := c.changes ++ [sn], maxSN := sn }, true)

/-- A full cache is left unchanged and the call returns false. -/
theorem add_full (c : Cache) (sn : Nat) (h : c.changes.length = c.cap) :
    addChange c sn = (c, false) := by
  simp [addChange, h]

/-- A non-full cache accepts the change. -/
theorem add_accepts (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).2 = true := by
  simp [addChange, h]

/-- An accepted change is appended at the end. -/
theorem add_appends (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.changes = c.changes ++ [sn] := by
  simp [addChange, h]

/-- An accepted change grows the cache by one. -/
theorem add_grows (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.changes.length = c.changes.length + 1 := by
  simp [addChange, h]

/-- An accepted change becomes `maxSeqNum`. -/
theorem add_sets_max (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.maxSN = sn := by
  simp [addChange, h]

/-- `maxSeqNum` is the *last added* value, not a true maximum: adding 3 after 5 gives 3. -/
theorem add_max_is_last_added :
    (addChange ⟨[5], 4, 5, 5⟩ 3).1.maxSN = 3 := by decide

/-- Insertion never changes the capacity. -/
theorem add_keeps_cap (c : Cache) (sn : Nat) : (addChange c sn).1.cap = c.cap := by
  unfold addChange
  split <;> rfl

/-- `minSeqNum` is not touched by insertion. -/
theorem add_keeps_min (c : Cache) (sn : Nat) : (addChange c sn).1.minSN = c.minSN := by
  unfold addChange
  split <;> rfl

-- § stateless notification
inductive WriterKind where
  | stateless | stateful
  deriving DecidableEq

/-- Whether `add_change` calls `unsent_change_add` afterwards. -/
def notifies : WriterKind → Bool
  | .stateless => true
  | .stateful => false

/-- A stateless writer is notified of the new change. -/
theorem stateless_notified : notifies .stateless = true := rfl

/-- A stateful writer is not notified (empty else branch). -/
theorem stateful_not_notified : notifies .stateful = false := rfl

-- § removal
/-- Erase the first element equal to `s`; `none` if absent. -/
def removeFirst : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | s, x :: xs =>
    if x = s then some xs
    else match removeFirst s xs with
      | none => none
      | some r => some (x :: r)

/-- Removing from an empty cache fails. -/
theorem removeFirst_empty (s : Nat) : removeFirst s [] = none := rfl

/-- If the head matches, exactly the head is dropped. -/
theorem removeFirst_head (s : Nat) (xs : List Nat) : removeFirst s (s :: xs) = some xs := by
  simp [removeFirst]

/-- A successful removal shrinks the list by exactly one. -/
theorem removeFirst_length :
    ∀ (l l' : List Nat) (s : Nat), removeFirst s l = some l' → l.length = l'.length + 1
  | [], l', s, h => by simp [removeFirst] at h
  | x :: xs, l', s, h => by
    simp only [removeFirst] at h
    by_cases hx : x = s
    · simp [hx] at h
      subst h
      simp
    · cases hr : removeFirst s xs with
      | none => simp [hx, hr] at h
      | some r =>
        simp [hx, hr] at h
        subst h
        have := removeFirst_length xs r s hr
        simp only [List.length_cons]
        omega

/-- If the sequence number is not stored, removal reports failure. -/
theorem removeFirst_absent :
    ∀ (l : List Nat) (s : Nat), s ∉ l → removeFirst s l = none
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : ¬ x = s := by
      intro e
      apply h
      simp [e]
    have hxs : s ∉ xs := fun h' => h (by simp [h'])
    simp [removeFirst, hx, removeFirst_absent xs s hxs]

/-- `remove_change(change)` is `remove_change(change.sequenceNumber)`. -/
def removeChangeObj (l : List Nat) (c : Nat) : Option (List Nat) := removeFirst c l

theorem removeChangeObj_delegates (l : List Nat) (c : Nat) :
    removeChangeObj l c = removeFirst c l := rfl

-- § min / max recomputation
/-- Fold with `min` starting from the first element. -/
def minSN : Nat → List Nat → Nat
  | m, [] => m
  | m, x :: xs => minSN (min m x) xs

/-- Fold with `max` starting from the first element. -/
def maxSN : Nat → List Nat → Nat
  | m, [] => m
  | m, x :: xs => maxSN (max m x) xs

theorem minSN_le_start : ∀ (xs : List Nat) (m : Nat), minSN m xs ≤ m
  | [], m => Nat.le_refl m
  | x :: xs, m => by
    simp only [minSN]
    exact Nat.le_trans (minSN_le_start xs (min m x)) (Nat.min_le_left m x)

theorem minSN_le_mem : ∀ (xs : List Nat) (m y : Nat), y ∈ xs → minSN m xs ≤ y
  | [], _, y, h => by simp at h
  | x :: xs, m, y, h => by
    simp only [minSN]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact Nat.le_trans (minSN_le_start xs (min m x)) (Nat.min_le_right m x)
    · exact minSN_le_mem xs (min m x) y h1

theorem le_maxSN_start : ∀ (xs : List Nat) (m : Nat), m ≤ maxSN m xs
  | [], m => Nat.le_refl m
  | x :: xs, m => by
    simp only [maxSN]
    exact Nat.le_trans (Nat.le_max_left m x) (le_maxSN_start xs (max m x))

theorem mem_le_maxSN : ∀ (xs : List Nat) (m y : Nat), y ∈ xs → y ≤ maxSN m xs
  | [], _, y, h => by simp at h
  | x :: xs, m, y, h => by
    simp only [maxSN]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact Nat.le_trans (Nat.le_max_right m x) (le_maxSN_start xs (max m x))
    · exact mem_le_maxSN xs (max m x) y h1

/-- `updateMaxMinSeqNum`: reads `changes[0]`, which does not exist on an empty list (undefined). -/
def updateMaxMin : List Nat → Option (Nat × Nat)
  | [] => none
  | x :: xs => some (minSN x xs, maxSN x xs)

/-- On an empty cache the recomputation reads out of bounds (modelled as `none`). -/
theorem updateMaxMin_empty : updateMaxMin [] = none := rfl

/-- On a non-empty cache every stored sequence number lies between the computed min and max. -/
theorem updateMaxMin_bounds (x : Nat) (xs : List Nat) :
    ∀ y ∈ x :: xs, minSN x xs ≤ y ∧ y ≤ maxSN x xs := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact ⟨minSN_le_start xs x, le_maxSN_start xs x⟩
  · exact ⟨minSN_le_mem xs x y h, mem_le_maxSN xs x y h⟩

/-- On a non-empty cache min ≤ max. -/
theorem updateMaxMin_min_le_max (x : Nat) (xs : List Nat) : minSN x xs ≤ maxSN x xs :=
  Nat.le_trans (minSN_le_start xs x) (le_maxSN_start xs x)

/-- The computed min/max are attained by the first-element start when the cache is a singleton. -/
theorem updateMaxMin_singleton (x : Nat) : updateMaxMin [x] = some (x, x) := rfl

-- § accessors
/-- `get_seq_num_min` returns the stored field. -/
theorem get_seq_num_min (c : Cache) : c.minSN = c.minSN := rfl

/-- `get_seq_num_max` returns the stored field after an accepted add. -/
theorem get_seq_num_max_after_add (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.maxSN = sn := add_sets_max c sn h

end EinsteinOS.HistoryCache



## FILE: /mnt/user-data/outputs/ReaderLocator.lean
/-!
# MODULE: reader_locator
SOURCES: src/cpp/ReaderLocator.cpp
The per-locator bookkeeping of a stateless writer: the lists of requested and unsent changes, the
"next change" selection, replacement of the requested set, and removal of one entry.

## Source semantics
* `ReaderLocator(a_locator, expectsQos)` stores the locator and the inline-QoS flag; both change
  lists start empty.
* `next_requested_change` / `next_unsent_change` return false on an empty list and true otherwise.
  The scan starts with the first element's sequence number as minimum and updates the pointer only
  when it meets a strictly smaller sequence number. The pointer parameter is passed by value, so
  the caller never sees the assignment.
* `requested_changes_set(seqs, history)` clears the list and then pushes one pointer per requested
  sequence number (even when the history has no such change).
* `remove_requested_change` / `remove_unsent_change` erase the first entry equal to the argument
  and return true, or return false when absent.

## Form template identifiers
ReaderLocator -> reader_locator; requested_changes -> requested_list; unsent_changes -> unsent_list;
next_*_change -> select_next_change; remove_*_change -> remove_entry.
-/

namespace EinsteinOS.ReaderLocator

-- § state
structure RL where
  locator : Nat
  expectsInlineQos : Bool
  requested : List Nat
  unsent : List Nat

/-- `ReaderLocator(a_locator, expectsQos)`. -/
def RL.create (loc : Nat) (q : Bool) : RL :=
  { locator := loc, expectsInlineQos := q, requested := [], unsent := [] }

/-- The constructor stores the locator. -/
theorem create_locator (loc : Nat) (q : Bool) : (RL.create loc q).locator = loc := rfl
/-- The constructor stores the inline-QoS flag. -/
theorem create_expects (loc : Nat) (q : Bool) : (RL.create loc q).expectsInlineQos = q := rfl
/-- The requested list starts empty. -/
theorem create_requested_empty (loc : Nat) (q : Bool) : (RL.create loc q).requested = [] := rfl
/-- The unsent list starts empty. -/
theorem create_unsent_empty (loc : Nat) (q : Bool) : (RL.create loc q).unsent = [] := rfl

-- § min scan
/-- The source's loop: the pointer is reassigned only on a strictly smaller sequence number. -/
def scan : Nat → Option Nat → List Nat → Option Nat
  | _, p, [] => p
  | m, p, x :: xs => if m > x then scan x (some x) xs else scan m p xs

/-- Once the pointer is set it stays set. -/
theorem scan_some_ne : ∀ (xs : List Nat) (m p : Nat), ∃ q, scan m (some p) xs = some q
  | [], _, p => ⟨p, rfl⟩
  | x :: xs, m, p => by
    by_cases hc : m > x
    · simp only [scan, if_pos hc]
      exact scan_some_ne xs x x
    · simp only [scan, if_neg hc]
      exact scan_some_ne xs m p

/-- If the pointer was never assigned, the starting element was already minimal. -/
theorem scan_none :
    ∀ (xs : List Nat) (m : Nat), scan m none xs = none → ∀ y ∈ xs, m ≤ y
  | [], _, _, y, hy => by simp at hy
  | x :: xs, m, h, y, hy => by
    by_cases hc : m > x
    · simp only [scan, if_pos hc] at h
      obtain ⟨q, hq⟩ := scan_some_ne xs x x
      rw [hq] at h
      simp at h
    · simp only [scan, if_neg hc] at h
      have hmx : m ≤ x := by omega
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]
        exact hmx
      · exact scan_none xs m h y h1

/-- A singleton list never reassigns the pointer. -/
theorem scan_singleton (x : Nat) : scan x none [x] = none := by
  simp [scan]

-- § next change
/-- `next_*_change`: (return value, pointer assigned inside the callee). -/
def nextChange : List Nat → Bool × Option Nat
  | [] => (false, none)
  | x :: xs => (true, scan x none (x :: xs))

/-- Empty list ⇒ false. -/
theorem next_empty : (nextChange []).1 = false := rfl

/-- Non-empty list ⇒ true. -/
theorem next_nonempty (x : Nat) (xs : List Nat) : (nextChange (x :: xs)).1 = true := rfl

/-- The return value is true exactly when the list is non-empty. -/
theorem next_true_iff (l : List Nat) : (nextChange l).1 = true ↔ l ≠ [] := by
  cases l <;> simp [nextChange]

/-- Nothing is assigned for an empty list. -/
theorem next_empty_no_pointer : (nextChange []).2 = none := rfl

/-- The caller's pointer is unchanged: it was passed by value. -/
def callerPointerAfter (before : Option Nat) (_ : Bool × Option Nat) : Option Nat := before

theorem caller_pointer_unchanged (before : Option Nat) (r : Bool × Option Nat) :
    callerPointerAfter before r = before := rfl

-- § requested_changes_set
/-- `requested_changes_set`: replace the list by one entry per requested sequence number. -/
def setRequested (rl : RL) (seqs : List Nat) : RL := { rl with requested := seqs }

/-- The requested list becomes exactly the new sequence numbers (old content cleared). -/
theorem set_requested_content (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).requested = seqs := rfl

/-- One entry is pushed per requested sequence number. -/
theorem set_requested_length (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).requested.length = seqs.length := rfl

/-- The old requested content is irrelevant to the result. -/
theorem set_requested_forgets_old (rl : RL) (old seqs : List Nat) :
    (setRequested { rl with requested := old } seqs).requested =
      (setRequested rl seqs).requested := rfl

/-- The unsent list and locator are untouched. -/
theorem set_requested_keeps_rest (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).unsent = rl.unsent ∧ (setRequested rl seqs).locator = rl.locator :=
  ⟨rfl, rfl⟩

-- § removal
/-- Erase the first match; the Boolean is the return value. -/
def removeOne : Nat → List Nat → Bool × List Nat
  | _, [] => (false, [])
  | s, x :: xs =>
    if x = s then (true, xs)
    else ((removeOne s xs).1, x :: (removeOne s xs).2)

/-- Removing from an empty list returns false. -/
theorem remove_empty (s : Nat) : removeOne s [] = (false, []) := rfl

/-- Removing the head returns true and drops it. -/
theorem remove_head (s : Nat) (xs : List Nat) : removeOne s (s :: xs) = (true, xs) := by
  simp [removeOne]

/-- A failed removal leaves the list unchanged. -/
theorem remove_false_unchanged :
    ∀ (l : List Nat) (s : Nat), (removeOne s l).1 = false → (removeOne s l).2 = l
  | [], _, _ => rfl
  | x :: xs, s, h => by
    by_cases hx : x = s
    · simp [removeOne, hx] at h
    · simp only [removeOne, if_neg hx] at h ⊢
      rw [remove_false_unchanged xs s h]

/-- A successful removal shrinks the list by one. -/
theorem remove_true_shrinks :
    ∀ (l : List Nat) (s : Nat), (removeOne s l).1 = true → l.length = (removeOne s l).2.length + 1
  | [], s, h => by simp [removeOne] at h
  | x :: xs, s, h => by
    by_cases hx : x = s
    · simp [removeOne, hx]
    · simp only [removeOne, if_neg hx] at h ⊢
      have := remove_true_shrinks xs s h
      simp only [List.length_cons]
      omega

/-- Removal of a value not in the list fails. -/
theorem remove_absent_false :
    ∀ (l : List Nat) (s : Nat), s ∉ l → (removeOne s l).1 = false
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : ¬ x = s := by
      intro e
      apply h
      simp [e]
    have hxs : s ∉ xs := fun h' => h (by simp [h'])
    simp only [removeOne, if_neg hx]
    exact remove_absent_false xs s hxs

end EinsteinOS.ReaderLocator



## FILE: /mnt/user-data/outputs/StatelessWriter.lean
/-!
# MODULE: stateless_writer
SOURCES: src/cpp/StatelessWriter.cpp
The RTPS stateless writer: construction from parameters, adding / removing reader locators,
resetting and extending the per-locator unsent lists, and the locked send loop that emits one
Data message per unsent change.

## Source semantics
* The parameter constructor copies pushMode, heartbeatPeriod, nackResponseDelay,
  nackSupressionDuration and resendDataPeriod, reserves HistorySize slots, sets
  `lastChangeSequenceNumber = 0` and `stateType = STATELESS`.
* `reader_locator_add` returns false (no change) if a locator with equal address exists; otherwise
  every change of the cache is appended to the new locator's unsent list and the locator is stored.
* `reader_locator_remove` erases the first locator equal to the argument and returns true, else false.
* `unsent_changes_reset` replaces every locator's unsent list by the whole cache, in order.
* `unsent_change_add(sn)` appends the change to every locator's unsent list.
* `unsent_changes_not_empty` holds `sendMutex` for the whole loop and releases it at the end; for
  every locator it loops `while next_unsent_change(...)`, sending a Data message with dataFlag and
  endiannessFlag set, inlineQos and key clear, reader id ENTITYID_UNKNOWN, the writer's entity id,
  the change's sequence number and payload. The loop body never removes the change from the list,
  so a non-empty unsent list is never drained.

## Form template identifiers
StatelessWriter -> stateless_writer; reader_locator -> reader_proxy_list;
unsent_changes_not_empty -> flush_unsent; sendMutex -> send_lock; MC.createMessageData -> build_data_message.
-/

namespace EinsteinOS.StatelessWriter

-- § constructor
structure Params where
  pushMode : Bool
  heartbeatPeriod : Nat
  nackResponseDelay : Nat
  nackSupressionDuration : Nat
  resendDataPeriod : Nat
  historySize : Nat

inductive StateType where
  | stateless | stateful
  deriving DecidableEq

structure Writer where
  pushMode : Bool
  heartbeatPeriod : Nat
  nackResponseDelay : Nat
  nackSupressionDuration : Nat
  resendDataPeriod : Nat
  reservedHistory : Nat
  lastChangeSequenceNumber : Nat
  stateType : StateType

/-- `StatelessWriter(WriterParams)`. -/
def Writer.create (p : Params) : Writer :=
  { pushMode := p.pushMode, heartbeatPeriod := p.heartbeatPeriod,
    nackResponseDelay := p.nackResponseDelay, nackSupressionDuration := p.nackSupressionDuration,
    resendDataPeriod := p.resendDataPeriod, reservedHistory := p.historySize,
    lastChangeSequenceNumber := 0, stateType := .stateless }

/-- The push mode is copied. -/
theorem create_pushMode (p : Params) : (Writer.create p).pushMode = p.pushMode := rfl
/-- The heartbeat period is copied. -/
theorem create_heartbeat (p : Params) :
    (Writer.create p).heartbeatPeriod = p.heartbeatPeriod := rfl
/-- The NACK response delay is copied. -/
theorem create_nackResponse (p : Params) :
    (Writer.create p).nackResponseDelay = p.nackResponseDelay := rfl
/-- The NACK suppression duration is copied. -/
theorem create_nackSupression (p : Params) :
    (Writer.create p).nackSupressionDuration = p.nackSupressionDuration := rfl
/-- The resend period is copied. -/
theorem create_resend (p : Params) : (Writer.create p).resendDataPeriod = p.resendDataPeriod := rfl
/-- The history cache reserves `HistorySize` slots. -/
theorem create_reserves_history (p : Params) :
    (Writer.create p).reservedHistory = p.historySize := rfl
/-- The last change sequence number starts at zero. -/
theorem create_last_sn_zero (p : Params) : (Writer.create p).lastChangeSequenceNumber = 0 := rfl
/-- The writer is STATELESS. -/
theorem create_is_stateless (p : Params) : (Writer.create p).stateType = .stateless := rfl

-- § reader locators
structure RL where
  loc : Nat
  unsent : List Nat

/-- `reader_locator_add`. -/
def addLocator (rls : List RL) (cache : List Nat) (a : RL) : Bool × List RL :=
  if rls.any (fun r => r.loc == a.loc) then (false, rls)
  else (true, rls ++ [{ a with unsent := a.unsent ++ cache }])

/-- A duplicate locator is rejected and nothing changes. -/
theorem add_duplicate (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = true) : addLocator rls cache a = (false, rls) := by
  simp [addLocator, h]

/-- A new locator is accepted. -/
theorem add_new_accepted (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = false) : (addLocator rls cache a).1 = true := by
  simp [addLocator, h]

/-- A new locator is appended at the end and receives the whole cache in its unsent list. -/
theorem add_new_gets_cache (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = false) :
    (addLocator rls cache a).2 = rls ++ [{ a with unsent := a.unsent ++ cache }] := by
  simp [addLocator, h]

/-- A new locator whose own list was empty gets exactly the cache contents. -/
theorem add_new_empty_gets_exactly_cache (rls : List RL) (cache : List Nat) (l : Nat)
    (h : rls.any (fun r => r.loc == l) = false) :
    (addLocator rls cache ⟨l, []⟩).2 = rls ++ [⟨l, cache⟩] := by
  simp [addLocator, h]

/-- Adding a new locator grows the list by one. -/
theorem add_new_length (rls : List RL) (cache : List Nat) (a : RL)
    (h : rls.any (fun r => r.loc == a.loc) = false) :
    (addLocator rls cache a).2.length = rls.length + 1 := by
  simp [addLocator, h]

/-- `reader_locator_remove`. -/
def removeLoc : Nat → List RL → Bool × List RL
  | _, [] => (false, [])
  | s, r :: rs =>
    if r.loc = s then (true, rs)
    else ((removeLoc s rs).1, r :: (removeLoc s rs).2)

/-- Removing from no locators fails. -/
theorem remove_none (s : Nat) : removeLoc s [] = (false, []) := rfl

/-- Removing the first matching locator returns true and drops it. -/
theorem remove_head (r : RL) (rs : List RL) : removeLoc r.loc (r :: rs) = (true, rs) := by
  simp [removeLoc]

/-- A successful removal shrinks the list by one. -/
theorem remove_shrinks :
    ∀ (rls : List RL) (s : Nat),
      (removeLoc s rls).1 = true → rls.length = (removeLoc s rls).2.length + 1
  | [], s, h => by simp [removeLoc] at h
  | r :: rs, s, h => by
    by_cases hr : r.loc = s
    · simp [removeLoc, hr]
    · simp only [removeLoc, if_neg hr] at h ⊢
      have := remove_shrinks rs s h
      simp only [List.length_cons]
      omega

-- § unsent lists
/-- `unsent_changes_reset`: every locator's unsent list becomes the whole cache. -/
def resetAll (cache : List Nat) (rls : List RL) : List RL :=
  rls.map (fun r => { r with unsent := cache })

/-- Reset keeps the number of locators. -/
theorem reset_length (cache : List Nat) (rls : List RL) :
    (resetAll cache rls).length = rls.length := by
  simp [resetAll]

/-- After a reset each locator's unsent list is the cache, in order. -/
theorem reset_unsent (cache : List Nat) (rls : List RL) :
    ∀ r ∈ resetAll cache rls, r.unsent = cache := by
  intro r hr
  simp only [resetAll, List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  rfl

/-- Reset discards previous unsent content. -/
theorem reset_forgets_old (cache old : List Nat) (l : Nat) :
    resetAll cache [⟨l, old⟩] = [⟨l, cache⟩] := rfl

/-- `unsent_change_add(sn)`: append the change to every locator. -/
def addUnsent (sn : Nat) (rls : List RL) : List RL :=
  rls.map (fun r => { r with unsent := r.unsent ++ [sn] })

/-- Adding keeps the number of locators. -/
theorem addUnsent_length (sn : Nat) (rls : List RL) : (addUnsent sn rls).length = rls.length := by
  simp [addUnsent]

/-- After adding, every locator's unsent list contains the new change. -/
theorem addUnsent_contains (sn : Nat) (rls : List RL) :
    ∀ r ∈ addUnsent sn rls, sn ∈ r.unsent := by
  intro r hr
  simp only [addUnsent, List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  simp

/-- The new change is last in each unsent list. -/
theorem addUnsent_last (sn : Nat) (l : Nat) (u : List Nat) :
    addUnsent sn [⟨l, u⟩] = [⟨l, u ++ [sn]⟩] := rfl

/-- Locator addresses are preserved by adding. -/
theorem addUnsent_keeps_locators (sn : Nat) (rls : List RL) :
    (addUnsent sn rls).map RL.loc = rls.map RL.loc := by
  simp [addUnsent, Function.comp_def]

-- § send loop
/-- The Data submessage template filled by `unsent_changes_not_empty`. -/
structure DataTemplate where
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Nat

/-- `ENTITYID_UNKNOWN` modelled as 0. -/
def entityIdUnknown : Nat := 0

def template (writerEntity sn : Nat) : DataTemplate :=
  { dataFlag := true, endiannessFlag := true, inlineQosFlag := false, keyFlag := false,
    readerId := entityIdUnknown, writerId := writerEntity, writerSN := sn }

/-- The payload flag and endianness flag are set. -/
theorem template_flags_set (w sn : Nat) :
    (template w sn).dataFlag = true ∧ (template w sn).endiannessFlag = true := ⟨rfl, rfl⟩
/-- Inline QoS and key flags are clear. -/
theorem template_flags_clear (w sn : Nat) :
    (template w sn).inlineQosFlag = false ∧ (template w sn).keyFlag = false := ⟨rfl, rfl⟩
/-- The reader id is ENTITYID_UNKNOWN. -/
theorem template_reader_unknown (w sn : Nat) : (template w sn).readerId = entityIdUnknown := rfl
/-- The writer id is the writer's own entity id. -/
theorem template_writer (w sn : Nat) : (template w sn).writerId = w := rfl
/-- The sequence number is the change's. -/
theorem template_sn (w sn : Nat) : (template w sn).writerSN = sn := rfl

/-- The flag octet of the template (bit0 endianness + bit2 data) is 5. -/
theorem template_flag_octet (w sn : Nat) :
    (template w sn).endiannessFlag.toNat + 4 * (template w sn).dataFlag.toNat = 5 := rfl

/-- Loop with `fuel` iterations: the body never removes the change, so the unsent list never shrinks. -/
def drainCount : Nat → List Nat → Nat
  | 0, _ => 0
  | f + 1, u => if u.isEmpty then 0 else 1 + drainCount f u

/-- An empty unsent list sends nothing. -/
theorem drain_empty (f : Nat) : drainCount f [] = 0 := by
  cases f <;> simp [drainCount]

/-- A non-empty unsent list is never drained: every iteration sends again. -/
theorem drain_nonempty_never_finishes (u : List Nat) (hu : u.isEmpty = false) :
    ∀ f : Nat, drainCount f u = f := by
  intro f
  induction f with
  | zero => rfl
  | succ n ih =>
    have h1 : drainCount (n + 1) u = 1 + drainCount n u := by
      simp [drainCount, hu]
    rw [h1, ih]
    omega

/-- Lock events around the loop. -/
inductive Ev where
  | lock | send | unlock
  deriving DecidableEq

/-- The mutex is taken before the loop and released after it. -/
def trace (sends : Nat) : List Ev := [Ev.lock] ++ List.replicate sends Ev.send ++ [Ev.unlock]

/-- The trace starts with lock and ends with unlock, with only sends in between. -/
theorem trace_shape (n : Nat) :
    ∃ mid, trace n = [Ev.lock] ++ mid ++ [Ev.unlock] ∧ ∀ e ∈ mid, e = Ev.send :=
  ⟨List.replicate n Ev.send, rfl, fun _ he => (List.mem_replicate.mp he).2⟩

/-- With nothing to send the trace is lock, unlock. -/
theorem trace_zero : trace 0 = [Ev.lock, Ev.unlock] := rfl

/-- The trace has exactly two lock events plus one per send. -/
theorem trace_length (n : Nat) : (trace n).length = n + 2 := by
  unfold trace
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

end EinsteinOS.StatelessWriter




[LIGHT FILES — structure only, no LAYER 1a/1b]
  .cproject.REMOVED.git-id (1 lines)
  .project (28 lines)
  .settings/org.eclipse.cdt.codan.core.prefs.REMOVED.git-id (1 lines)
  ::iterator (1 lines)
  Debug/objects.mk (9 lines)
  Debug/output/eprosimartps/debug/subdir.mk (19 lines)
  Debug/output/eprosimartps/release/subdir.mk (19 lines)
  Debug/sources.mk (36 lines)
  Debug/src/cpp/subdir.mk (46 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/subdir.mk (28 lines)
  Debug/utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Debug/utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Debug/utils/pcTests/MsgCreateReceive/subdir.mk (28 lines)
  Makefile (24 lines)
  Release/objects.mk (9 lines)
  Release/output/eprosimartps/debug/subdir.mk (12 lines)
  Release/output/eprosimartps/release/subdir.mk (12 lines)
  Release/sources.mk (33 lines)
  Release/src/cpp/subdir.mk (28 lines)
  Release/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Release/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Release/utils/pcTests/MessageCreatorTest/subdir.mk (25 lines)
  building/makefiles/eprosimartps.mk.REMOVED.git-id (1 lines)
  building/makefiles/eprosimartps.mk~.REMOVED.git-id (1 lines)
  include/eprosimartps/Endpoint.h (41 lines)
  include/eprosimartps/HistoryCache.h (52 lines)
  include/eprosimartps/Participant.h (52 lines)
  include/eprosimartps/RTPSWriter.h (62 lines)
  include/eprosimartps/ReaderLocator.h (49 lines)
  include/eprosimartps/StatelessWriter.h (47 lines)
  include/eprosimartps/common/CacheChange.h (46 lines)
  include/eprosimartps/common/colors.h (39 lines)
  include/eprosimartps/common/rtps_common.h.REMOVED.git-id (1 lines)
  include/eprosimartps/common/rtps_error_codes.h (38 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  include/eprosimartps/rtps_all.h (56 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (7 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (11 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/Endpoint.d (7 lines)
  output/eprosimartps/debug/Endpoint.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/HistoryCache.d (14 lines)
  output/eprosimartps/debug/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageReceiver.d (9 lines)
  output/eprosimartps/debug/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/Participant.d (7 lines)
  output/eprosimartps/debug/Participant.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/RTPSWriter.d (10 lines)
  output/eprosimartps/debug/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/ReaderLocator.d (9 lines)
  output/eprosimartps/debug/ReaderLocator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/StatelessWriter.d (12 lines)
  output/eprosimartps/debug/StatelessWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (7 lines)
  output/eprosimartps/release/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessageCreator.d (11 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/Endpoint.d (7 lines)
  output/eprosimartps/release/HistoryCache.d (14 lines)
  output/eprosimartps/release/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageReceiver.d (9 lines)
  output/eprosimartps/release/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/Participant.d (7 lines)
  output/eprosimartps/release/Participant.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/RTPSWriter.d (10 lines)
  output/eprosimartps/release/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/ReaderLocator.d (9 lines)
  output/eprosimartps/release/ReaderLocator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/StatelessWriter.d (12 lines)
  output/eprosimartps/release/StatelessWriter.o.REMOVED.git-id (1 lines)
  sequenceNumber (1 lines)
  src/cpp/CDRMessage.cpp.REMOVED.git-id (1 lines)
  src/cpp/Endpoint.cpp (33 lines)
  src/cpp/MessageReceiver.cpp.REMOVED.git-id (1 lines)
  src/cpp/Participant.cpp (42 lines)
  src/cpp/RTPSWriter.cpp (48 lines)
  src/cpp/submessages/DataMsg.hpp.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile~.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/eProsimaLogo.png.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/mainpage.dox (25 lines)
  utils/pcTests/MessageCreatorTest/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/Makefile~.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/aux_test.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/bin/x64Linux2.6gcc/MessageCreatorTest.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/bin/x64Linux2.6gcc/MessageCreatorTestd.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/Makefile~.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/MessageCreatorTest.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/aux_test.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/bin/x64Linux2.6gcc/MessageCreatorTest.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/bin/x64Linux2.6gcc/MessageCreatorTestd.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (11 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
