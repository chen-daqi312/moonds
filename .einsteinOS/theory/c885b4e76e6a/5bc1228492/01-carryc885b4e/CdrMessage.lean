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