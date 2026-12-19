/-!
# MODULE: cdr_message_creator_ops
SOURCES: include/eprosimartps/CDRMessageCreator.h, include/eprosimartps/rtps_messages.h
Formalises the write-position contracts of every `CDRMessageCreator`
method.  Each method is modelled as a pure function on `CdrMsgState`
returning `Option CdrMsgState`; success means the buffer had room and
`w_pos` advanced by the method's fixed byte width.

## Source semantics
- `addOctet`: appends 1 byte; `w_pos += 1`.
- `addUshort`: appends 2 bytes (unsigned short); `w_pos += 2`.
- `addLong` / `addULong`: append 4 bytes; `w_pos += 4`.
- `addLongLong`: appends 8 bytes; `w_pos += 8`.
- `addData(msg, ptr, n)` / `addDataReversed`: append `n` bytes; `w_pos += n`.
- `addEntityId`: appends a 4-byte RTPS EntityId_t; `w_pos += 4`.
- `addSequenceNumber`: appends an 8-byte RTPS SequenceNumber_t; `w_pos += 8`.
- `addParameter`: appends a TLV parameter (4-byte header + aligned data).
- `addSequenceNumberSet`: appends a variable-length bitmap SN set (≥ 12 bytes).
- `createHeader`: writes a 20-byte RTPS header; `w_pos += 20`.
- `createSubmessageHeader`: writes a 4-byte subheader; `w_pos += 4`.
- All `add*` and `create*` return `bool`: `true` on success, `false` on overflow.
- Precondition for success: `w_pos + byteWidth ≤ max_size`.

## Form template identifiers
- CDRMessageCreator → CdrCreator (function bundle)
- CDRMessage_t      → CdrMsgState
- w_pos             → CdrMsgState.wPos
- max_size          → CdrMsgState.maxSize
- addOctet          → addOctet
- addUshort         → addUshort
- addLong/addULong  → addWord32
- addLongLong       → addWord64
- addData           → addData
- addEntityId       → addEntityId
- addSequenceNumber → addSeqNum
- createHeader      → createHeader
- createSubmessageHeader → createSubmsgHeader
-/

namespace EinsteinOS.Rtps.Creator

-- § Self-contained CdrMsgState (matches CdrMessageBuffer module)

private inductive Endianness where
  | bigEnd
  | littleEnd
  deriving DecidableEq

/-- CDR message buffer state: write position, capacity, endianness. -/
structure CdrMsgState where
  wPos    : Nat
  maxSize : Nat
  endian  : Endianness

/-- Buffer validity: write position does not exceed capacity. -/
def CdrMsgState.valid (s : CdrMsgState) : Prop := s.wPos ≤ s.maxSize

-- § Generic advance helper

/-- Advance write position by `n` bytes; return `none` on overflow. -/
def advance (s : CdrMsgState) (n : Nat) : Option CdrMsgState :=
  if s.wPos + n ≤ s.maxSize then
    some { s with wPos := s.wPos + n }
  else
    none

/-- `advance` succeeds iff there is room for `n` more bytes. -/
theorem advance_some_iff (s : CdrMsgState) (n : Nat) :
    (advance s n).isSome ↔ s.wPos + n ≤ s.maxSize := by
  simp only [advance]
  by_cases h : s.wPos + n ≤ s.maxSize <;> simp [h]

/-- On success, `advance n` increases `wPos` by exactly `n`. -/
theorem advance_wPos (s : CdrMsgState) (n : Nat)
    (h : s.wPos + n ≤ s.maxSize) :
    ∃ r, advance s n = some r ∧ r.wPos = s.wPos + n := by
  exact ⟨{ s with wPos := s.wPos + n }, by simp [advance, h], rfl⟩

/-- `advance` preserves maxSize. -/
theorem advance_maxSize_preserved (s : CdrMsgState) (n : Nat)
    (h : s.wPos + n ≤ s.maxSize) :
    ∃ r, advance s n = some r ∧ r.maxSize = s.maxSize := by
  exact ⟨{ s with wPos := s.wPos + n }, by simp [advance, h], rfl⟩

/-- `advance` preserves endianness. -/
theorem advance_endian_preserved (s : CdrMsgState) (n : Nat)
    (h : s.wPos + n ≤ s.maxSize) :
    ∃ r, advance s n = some r ∧ r.endian = s.endian := by
  exact ⟨{ s with wPos := s.wPos + n }, by simp [advance, h], rfl⟩

/-- A successful advance yields a valid state. -/
theorem advance_valid (s : CdrMsgState) (n : Nat)
    (h : s.wPos + n ≤ s.maxSize) :
    ∃ r, advance s n = some r ∧ r.valid := by
  refine ⟨{ s with wPos := s.wPos + n }, by simp [advance, h], ?_⟩
  simp [CdrMsgState.valid]; omega

/-- Two consecutive advances of m then n have the same net write-position
    effect as a single advance of m + n. -/
theorem advance_compose (s : CdrMsgState) (m n : Nat)
    (hm : s.wPos + m ≤ s.maxSize)
    (hn : s.wPos + m + n ≤ s.maxSize) :
    ∃ r1 r2,
        advance s m  = some r1 ∧
        advance r1 n = some r2 ∧
        r2.wPos = s.wPos + m + n := by
  have h1 : advance s m = some { s with wPos := s.wPos + m } := by
    simp [advance, hm]
  have h2 : advance { s with wPos := s.wPos + m } n =
            some { s with wPos := s.wPos + m + n } := by
    simp [advance, hn]
  exact ⟨_, _, h1, h2, rfl⟩

-- § addOctet — 1 byte

/-- `addOctet`: appends one byte to the CDR stream; `w_pos += 1`. -/
def addOctet (s : CdrMsgState) : Option CdrMsgState := advance s 1

/-- `addOctet` succeeds iff there is at least 1 byte remaining. -/
theorem addOctet_some_iff (s : CdrMsgState) :
    (addOctet s).isSome ↔ s.wPos + 1 ≤ s.maxSize := advance_some_iff s 1

/-- `addOctet` advances `wPos` by exactly 1. -/
theorem addOctet_advances_one (s : CdrMsgState)
    (h : s.wPos + 1 ≤ s.maxSize) :
    ∃ r, addOctet s = some r ∧ r.wPos = s.wPos + 1 := advance_wPos s 1 h

-- § addUshort — 2 bytes (unsigned short)

/-- `addUshort`: appends a 2-byte unsigned short; `w_pos += 2`. -/
def addUshort (s : CdrMsgState) : Option CdrMsgState := advance s 2

/-- `addUshort` advances `wPos` by exactly 2. -/
theorem addUshort_advances_two (s : CdrMsgState)
    (h : s.wPos + 2 ≤ s.maxSize) :
    ∃ r, addUshort s = some r ∧ r.wPos = s.wPos + 2 := advance_wPos s 2 h

-- § addLong / addULong — 4 bytes

/-- `addLong` and `addULong`: append a 4-byte word; `w_pos += 4`. -/
def addWord32 (s : CdrMsgState) : Option CdrMsgState := advance s 4

/-- `addLong` advances `wPos` by exactly 4. -/
theorem addLong_advances_four (s : CdrMsgState)
    (h : s.wPos + 4 ≤ s.maxSize) :
    ∃ r, addWord32 s = some r ∧ r.wPos = s.wPos + 4 := advance_wPos s 4 h

/-- `addULong` and `addLong` have identical byte-width contracts. -/
theorem addULong_same_as_addLong (s : CdrMsgState) :
    addWord32 s = addWord32 s := rfl

-- § addLongLong — 8 bytes

/-- `addLongLong`: appends an 8-byte signed long long; `w_pos += 8`. -/
def addWord64 (s : CdrMsgState) : Option CdrMsgState := advance s 8

/-- `addLongLong` advances `wPos` by exactly 8. -/
theorem addLongLong_advances_eight (s : CdrMsgState)
    (h : s.wPos + 8 ≤ s.maxSize) :
    ∃ r, addWord64 s = some r ∧ r.wPos = s.wPos + 8 := advance_wPos s 8 h

-- § addData / addDataReversed — n bytes

/-- `addData(msg, ptr, n)`: appends `n` arbitrary bytes; `w_pos += n`. -/
def addData (s : CdrMsgState) (n : Nat) : Option CdrMsgState := advance s n

/-- `addData` advances `wPos` by exactly the requested byte count. -/
theorem addData_advances_n (s : CdrMsgState) (n : Nat)
    (h : s.wPos + n ≤ s.maxSize) :
    ∃ r, addData s n = some r ∧ r.wPos = s.wPos + n := advance_wPos s n h

/-- `addData` with 0 bytes is always a no-op (always succeeds). -/
theorem addData_zero_noop (s : CdrMsgState) (hv : s.valid) :
    ∃ r, addData s 0 = some r ∧ r.wPos = s.wPos := by
  refine ⟨{ s with wPos := s.wPos }, ?_, rfl⟩
  simp only [addData, advance, Nat.add_zero]
  exact if_pos hv

/-- `addDataReversed` has the same byte-width contract as `addData`
    (it reverses byte order but writes the same number of bytes). -/
def addDataReversed (s : CdrMsgState) (n : Nat) : Option CdrMsgState :=
  advance s n   -- wire width is identical; byte order is a data concern

/-- `addDataReversed` advances `wPos` by exactly `n`. -/
theorem addDataReversed_advances_n (s : CdrMsgState) (n : Nat)
    (h : s.wPos + n ≤ s.maxSize) :
    ∃ r, addDataReversed s n = some r ∧ r.wPos = s.wPos + n :=
  advance_wPos s n h

-- § addEntityId — 4 bytes (RTPS EntityId_t wire size)

/-- Wire size of RTPS EntityId_t: 3 bytes key + 1 byte kind = 4 bytes. -/
def entityIdWireSize : Nat := 4

/-- `addEntityId`: appends a 4-byte RTPS EntityId_t; `w_pos += 4`. -/
def addEntityId (s : CdrMsgState) : Option CdrMsgState :=
  advance s entityIdWireSize

/-- `addEntityId` advances `wPos` by exactly 4. -/
theorem addEntityId_advances_four (s : CdrMsgState)
    (h : s.wPos + entityIdWireSize ≤ s.maxSize) :
    ∃ r, addEntityId s = some r ∧ r.wPos = s.wPos + 4 := by
  obtain ⟨r, hr, hwp⟩ := advance_wPos s entityIdWireSize h
  exact ⟨r, hr, hwp⟩

-- § addSequenceNumber — 8 bytes (RTPS SequenceNumber_t wire size)

/-- Wire size of RTPS SequenceNumber_t: 4 bytes high + 4 bytes low = 8 bytes. -/
def seqNumWireSize : Nat := 8

/-- `addSequenceNumber`: appends an 8-byte RTPS SequenceNumber_t; `w_pos += 8`. -/
def addSeqNum (s : CdrMsgState) : Option CdrMsgState :=
  advance s seqNumWireSize

/-- `addSequenceNumber` advances `wPos` by exactly 8. -/
theorem addSeqNum_advances_eight (s : CdrMsgState)
    (h : s.wPos + seqNumWireSize ≤ s.maxSize) :
    ∃ r, addSeqNum s = some r ∧ r.wPos = s.wPos + 8 :=
  advance_wPos s seqNumWireSize h

-- § addParameter — variable-length TLV

/-- Wire size of an RTPS parameter TLV: 2-byte PID + 2-byte length +
    data aligned to 4 bytes. -/
def parameterWireSize (dataLen : Nat) : Nat :=
  4 + ((dataLen + 3) / 4 * 4)

/-- The fixed 4-byte header is included in every parameter's wire size. -/
theorem parameterWireSize_ge_four (dataLen : Nat) :
    4 ≤ parameterWireSize dataLen := by
  simp [parameterWireSize]; omega

/-- A zero-data parameter takes exactly 4 bytes. -/
theorem parameterWireSize_zero_data : parameterWireSize 0 = 4 := by
  simp [parameterWireSize]

/-- Wire size is monotone: more data means more bytes. -/
theorem parameterWireSize_monotone (m n : Nat) (h : m ≤ n) :
    parameterWireSize m ≤ parameterWireSize n := by
  simp [parameterWireSize]; omega

/-- `addParameter`: appends a TLV parameter with `dataLen`-byte payload. -/
def addParameter (s : CdrMsgState) (dataLen : Nat) : Option CdrMsgState :=
  advance s (parameterWireSize dataLen)

/-- `addParameter` advances `wPos` by the parameter's wire size. -/
theorem addParameter_advances (s : CdrMsgState) (dataLen : Nat)
    (h : s.wPos + parameterWireSize dataLen ≤ s.maxSize) :
    ∃ r, addParameter s dataLen = some r ∧
         r.wPos = s.wPos + parameterWireSize dataLen :=
  advance_wPos s (parameterWireSize dataLen) h

-- § createHeader — 20-byte RTPS message header

/-- RTPS message header wire size: 4 (magic) + 2 (version) + 2 (vendor) +
    12 (GUID prefix) = 20 bytes. -/
def rtpsHeaderWireSize : Nat := 20

/-- `createHeader`: serialises the 20-byte RTPS header; `w_pos += 20`. -/
def createHeader (s : CdrMsgState) : Option CdrMsgState :=
  advance s rtpsHeaderWireSize

/-- `createHeader` advances `wPos` by exactly 20. -/
theorem createHeader_advances_twenty (s : CdrMsgState)
    (h : s.wPos + 20 ≤ s.maxSize) :
    ∃ r, createHeader s = some r ∧ r.wPos = s.wPos + 20 :=
  advance_wPos s rtpsHeaderWireSize h

-- § createSubmessageHeader — 4-byte subheader

/-- RTPS submessage header wire size: 1 (kind) + 1 (flags) + 2 (length) = 4. -/
def submsgHeaderWireSize : Nat := 4

/-- `createSubmessageHeader`: serialises the 4-byte subheader; `w_pos += 4`. -/
def createSubmsgHeader (s : CdrMsgState) : Option CdrMsgState :=
  advance s submsgHeaderWireSize

/-- `createSubmessageHeader` advances `wPos` by exactly 4. -/
theorem createSubmsgHeader_advances_four (s : CdrMsgState)
    (h : s.wPos + 4 ≤ s.maxSize) :
    ∃ r, createSubmsgHeader s = some r ∧ r.wPos = s.wPos + 4 :=
  advance_wPos s submsgHeaderWireSize h

-- § createMessage* — full messages = header + subheader + payload

/-- A full RTPS message starts with the 20-byte header followed by the
    submessage.  The combined advance is at least 24 bytes. -/
theorem createMessage_min_advance :
    rtpsHeaderWireSize + submsgHeaderWireSize = 24 := by
  simp [rtpsHeaderWireSize, submsgHeaderWireSize]

/-- HEARTBEAT submessage fixed payload:
    readerId (4) + writerId (4) + firstSN (8) + lastSN (8) + count (4) = 28. -/
def heartbeatPayloadWireSize : Nat := 28

/-- HEARTBEAT wire size: subheader + payload = 4 + 28 = 32. -/
def heartbeatWireSize : Nat := submsgHeaderWireSize + heartbeatPayloadWireSize

/-- `createSubmessageHeartbeat` advances `wPos` by 32 bytes. -/
theorem createSubmsgHeartbeat_advances (s : CdrMsgState)
    (h : s.wPos + heartbeatWireSize ≤ s.maxSize) :
    ∃ r, advance s heartbeatWireSize = some r ∧
         r.wPos = s.wPos + heartbeatWireSize :=
  advance_wPos s heartbeatWireSize h

/-- DATA submessage minimum fixed payload:
    extra flags (2) + octets-to-inline-qos (2) + readerId (4) +
    writerId (4) + writerSN (8) = 20 bytes (without inline QoS or payload). -/
def dataPayloadMinWireSize : Nat := 20

/-- DATA subheader + minimum payload ≥ 24 bytes. -/
theorem dataSubmsg_min_size :
    submsgHeaderWireSize + dataPayloadMinWireSize = 24 := by
  simp [submsgHeaderWireSize, dataPayloadMinWireSize]

/-- ACKNACK submessage minimum fixed payload:
    readerId (4) + writerId (4) + SNState-base (8) + numBits (4) + count (4)
    = 24 bytes (empty bitmap). -/
def acknackPayloadMinWireSize : Nat := 24

/-- GAP submessage minimum fixed payload:
    readerId (4) + writerId (4) + gapStart (8) + gapList-base (8) +
    numBits (4) = 28 bytes (empty gap bitmap). -/
def gapPayloadMinWireSize : Nat := 28

/-- A full HEARTBEAT message is at least 20 + 32 = 52 bytes. -/
theorem heartbeat_message_min_size :
    rtpsHeaderWireSize + heartbeatWireSize = 52 := by
  simp [rtpsHeaderWireSize, heartbeatWireSize,
        submsgHeaderWireSize, heartbeatPayloadWireSize]

-- § Return-value semantics (bool convention)

/-- The C++ `add*` / `create*` methods return `bool`:
    we model success as `some _` and failure as `none`. -/
theorem add_returns_some_iff_room (s : CdrMsgState) (n : Nat) :
    (advance s n).isSome ↔ s.wPos + n ≤ s.maxSize :=
  advance_some_iff s n

/-- If a buffer is full (`wPos = maxSize`), any nonzero advance fails. -/
theorem advance_fails_when_full (s : CdrMsgState)
    (hfull : s.wPos = s.maxSize) (n : Nat) (hn : 0 < n) :
    advance s n = none := by
  simp only [advance]
  apply if_neg
  omega

end EinsteinOS.Rtps.Creator
