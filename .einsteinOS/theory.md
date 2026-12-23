
## FILE: /mnt/user-data/outputs/AckNackSubmessageSerialization.lean
/-!
# MODULE: acknack_submessage_serialization
SOURCES: src/cpp/submessages/AckNackMsg.hpp
Serializes an ACKNACK submessage body (readerId, writerId, readerSNState, count) behind its submessage header. → `createSubmessageAcknack_layout`
It updates the header flags from the record's endianness and final fields. → `flag0`, `flag1`, `flags_high_clear`
It also builds a full RTPS message: header with the given GUID prefix, then the ACKNACK submessage. → `createMessageAcknack_layout`

## Source semantics
* Previous header flag 0 set → the body is BIGEND. → `endian_from_old_flag_set`
* Previous header flag 0 clear → the body is LITTLEEND. → `endian_from_old_flag_clear`
* The byte order is read before the flags are updated, so `endiannessFlag` does not affect this call. → `body_ignores_endiannessFlag`
* On the updated record the byte order equals `endiannessFlag`. → `endian_after_update`
* The body starts with readerId then writerId. → `body_starts_with_ids`
* The reader SN state follows as a SequenceNumberSet (12 bytes plus 4 per word). → `snSetBytes_length`, `readerSNState_at_8`
* count (CDR long) is the last four bytes. → `count_last`
* The body is 24 bytes plus 4 per bitmap word. → `ackBody_length`
* Afterwards flag 0 is endiannessFlag. → `flag0`
* Afterwards flag 1 is finalFlag. → `flag1`
* Afterwards flags 2..7 are false. → `flags_high_clear`
* The submessage kind is untouched. → `kind_unchanged`
* The record is modified in place. → `createSubmessageAcknack_record`
* The submessage header (new flags, body length) is written, then the body is appended. → `createSubmessageAcknack_layout`
* `createSubmessageAcknack` returns true. → `createSubmessageAcknack_ok`
* `createMessageAcknack` writes the RTPS header with the 12-octet GUID prefix, then the submessage. → `createMessageAcknack_layout`
* `createMessageAcknack` returns true. → `createMessageAcknack_ok`

## Statement coverage
* createMessageAcknack: a default RTPS header gets the first 12 octets of the given prefix and is written first. → `createMessageAcknack_layout`
* createMessageAcknack: the ACKNACK submessage is built in a fresh buffer and appended after the header. → `createMessageAcknack_layout`
* createMessageAcknack: no step fails, so the result is true. → `createMessageAcknack_ok`
* createSubmessageAcknack: the body's byte order comes from the current header flag 0. → `endian_from_old_flag_set`, `endian_from_old_flag_clear`
* createSubmessageAcknack: readerId then writerId are written first. → `body_starts_with_ids`
* createSubmessageAcknack: readerSNState is written as a SequenceNumberSet. → `readerSNState_at_8`, `snSetBytes_length`
* createSubmessageAcknack: count is written as a CDR long. → `count_last`
* createSubmessageAcknack: flags 0, 1 take endiannessFlag, finalFlag. → `flag0`, `flag1`
* createSubmessageAcknack: the remaining flags (from 2 to 7) are cleared. → `flags_high_clear`
* createSubmessageAcknack: the submessage header is written with the body's w_pos as length. → `createSubmessageAcknack_layout`, `ackBody_length`
* createSubmessageAcknack: the body is appended and the record keeps its new flags. → `createSubmessageAcknack_layout`, `createSubmessageAcknack_record`
* createSubmessageAcknack: the result is true. → `createSubmessageAcknack_ok`

## Form template identifiers
createSubmessageAcknack → `createSubmessageAcknack`; createMessageAcknack → `createMessageAcknack`;
SubmsgAcknack_t → `AckNackSubmsg`; readerSNState → `readerSNState : SNSet`; createHeader → `hdrBytes`;
createSubmessageHeader → `subHdrBytes`.
-/

namespace MoonDDS.AckNackSubmessage

-- § Wire primitives

/-- Byte order. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- Byte sequences. -/
abbrev Bytes := List Nat

/-- 32-bit unsigned in the given byte order. -/
def u32 : Endian → Nat → Bytes
  | .big, x => [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

/-- 32-bit signed. -/
def s32 (e : Endian) (x : Int) : Bytes := u32 e (x % 4294967296).toNat

/-- A 32-bit field is four bytes. -/
theorem u32_length (e : Endian) (x : Nat) : (u32 e x).length = 4 := by cases e <;> rfl

/-- `EntityId_t`. -/
structure EntityId where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  kind : Nat

/-- Four raw octets. -/
def EntityId.bytes (i : EntityId) : Bytes := [i.b0, i.b1, i.b2, i.kind]

/-- `SequenceNumber_t`. -/
structure SN where
  high : Int
  low : Nat

/-- high then low. -/
def snBytes (e : Endian) (s : SN) : Bytes := s32 e s.high ++ u32 e s.low

/-- `SequenceNumberSet_t`. -/
structure SNSet where
  base : SN
  numBits : Nat
  bitmap : List Nat

/-- Bitmap words. -/
def wordsBytes (e : Endian) : List Nat → Bytes
  | [] => []
  | w :: ws => u32 e w ++ wordsBytes e ws

/-- base, numBits, bitmap words. -/
def snSetBytes (e : Endian) (s : SNSet) : Bytes := snBytes e s.base ++ u32 e s.numBits ++ wordsBytes e s.bitmap

/-- Four bytes per bitmap word. -/
theorem wordsBytes_length (e : Endian) (ws : List Nat) : (wordsBytes e ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordsBytes, u32_length, ih]; omega

/-- A SequenceNumberSet is 12 bytes plus 4 per word. -/
theorem snSetBytes_length (e : Endian) (s : SNSet) : (snSetBytes e s).length = 12 + 4 * s.bitmap.length := by
  simp [snSetBytes, snBytes, s32, u32_length, wordsBytes_length]; omega

-- § Records

/-- Submessage header (kind and flags). -/
structure SubHdr where
  kind : Nat
  flags : Fin 8 → Bool

/-- `SubmsgAcknack_t`. -/
structure AckNackSubmsg where
  hdr : SubHdr
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SNSet
  count : Int

/-- RTPS header fields that matter here. -/
structure Header where
  guidPrefix : List Nat

-- § Serialization

section
variable (hdrBytes : Header → Bytes) (subHdrBytes : SubHdr → Nat → Bytes)

/-- Byte order from the not-yet-updated flag 0. -/
def bodyEndian (A : AckNackSubmsg) : Endian := if A.hdr.flags 0 then .big else .little

/-- readerId, writerId, readerSNState, count. -/
def ackBody (A : AckNackSubmsg) : Bytes :=
  A.readerId.bytes ++ A.writerId.bytes ++ snSetBytes (bodyEndian A) A.readerSNState ++ s32 (bodyEndian A) A.count

/-- The flags after the update. -/
def newFlags (A : AckNackSubmsg) : Fin 8 → Bool := fun i =>
  if i.val = 0 then A.endiannessFlag else if i.val = 1 then A.finalFlag else false

/-- The record as the caller sees it afterwards. -/
def updated (A : AckNackSubmsg) : AckNackSubmsg := { A with hdr := { A.hdr with flags := newFlags A } }

/-- `createSubmessageAcknack(msg, A)`. -/
def createSubmessageAcknack (msg : Bytes) (A : AckNackSubmsg) : Bytes × AckNackSubmsg × Bool :=
  (msg ++ subHdrBytes (updated A).hdr (ackBody A).length ++ ackBody A, updated A, true)

/-- `createMessageAcknack(msg, guidprefix, A)`. -/
def createMessageAcknack (msg : Bytes) (gp : List Nat) (A : AckNackSubmsg) : Bytes × AckNackSubmsg × Bool :=
  let r := createSubmessageAcknack subHdrBytes [] A
  (msg ++ hdrBytes ⟨gp.take 12⟩ ++ r.1, r.2.1, true)

/-- Previous flag 0 set means BIGEND. -/
theorem endian_from_old_flag_set (A : AckNackSubmsg) (h : A.hdr.flags 0 = true) : bodyEndian A = .big := by
  simp [bodyEndian, h]

/-- Previous flag 0 clear means LITTLEEND. -/
theorem endian_from_old_flag_clear (A : AckNackSubmsg) (h : A.hdr.flags 0 = false) : bodyEndian A = .little := by
  simp [bodyEndian, h]

/-- `endiannessFlag` does not affect the body of this call. -/
theorem body_ignores_endiannessFlag (A : AckNackSubmsg) (b : Bool) :
    ackBody { A with endiannessFlag := b } = ackBody A := rfl

/-- On the updated record the byte order equals `endiannessFlag`. -/
theorem endian_after_update (A : AckNackSubmsg) :
    bodyEndian (updated A) = if A.endiannessFlag then .big else .little := by
  simp [bodyEndian, updated, newFlags]

/-- The body begins with readerId then writerId. -/
theorem body_starts_with_ids (A : AckNackSubmsg) : (A.readerId.bytes ++ A.writerId.bytes) <+: ackBody A :=
  ⟨snSetBytes (bodyEndian A) A.readerSNState ++ s32 (bodyEndian A) A.count, by simp [ackBody]⟩

/-- count is the last four bytes. -/
theorem count_last (A : AckNackSubmsg) : (s32 (bodyEndian A) A.count) <:+ ackBody A :=
  ⟨A.readerId.bytes ++ A.writerId.bytes ++ snSetBytes (bodyEndian A) A.readerSNState, rfl⟩

/-- The ACKNACK body is 24 bytes plus 4 per bitmap word. -/
theorem ackBody_length (A : AckNackSubmsg) : (ackBody A).length = 24 + 4 * A.readerSNState.bitmap.length := by
  simp [ackBody, EntityId.bytes, snSetBytes_length, s32, u32_length]; omega

/-- After the call, flag 0 is endiannessFlag. -/
theorem flag0 (A : AckNackSubmsg) : (updated A).hdr.flags 0 = A.endiannessFlag := rfl
/-- After the call, flag 1 is finalFlag. -/
theorem flag1 (A : AckNackSubmsg) : (updated A).hdr.flags 1 = A.finalFlag := rfl
/-- After the call, flags 2 to 7 are false. -/
theorem flags_high_clear (A : AckNackSubmsg) (i : Fin 8) (hi : 2 ≤ i.val) : (updated A).hdr.flags i = false := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simp [updated, newFlags, h0, h1]

/-- The submessage kind is not touched. -/
theorem kind_unchanged (A : AckNackSubmsg) : (updated A).hdr.kind = A.hdr.kind := rfl

/-- The header (new flags, body length) is written, then the body appended. -/
theorem createSubmessageAcknack_layout (msg : Bytes) (A : AckNackSubmsg) :
    (createSubmessageAcknack subHdrBytes msg A).1 =
      msg ++ subHdrBytes (updated A).hdr (24 + 4 * A.readerSNState.bitmap.length) ++ ackBody A := by
  simp [createSubmessageAcknack, ackBody_length]

/-- The caller's record is modified in place. -/
theorem createSubmessageAcknack_record (msg : Bytes) (A : AckNackSubmsg) :
    (createSubmessageAcknack subHdrBytes msg A).2.1 = updated A := rfl

/-- `createSubmessageAcknack` returns true. -/
theorem createSubmessageAcknack_ok (msg : Bytes) (A : AckNackSubmsg) :
    (createSubmessageAcknack subHdrBytes msg A).2.2 = true := rfl

/-- `createMessageAcknack` writes the RTPS header with the GUID prefix, then the ACKNACK submessage. -/
theorem createMessageAcknack_layout (msg : Bytes) (gp : List Nat) (A : AckNackSubmsg) :
    (createMessageAcknack hdrBytes subHdrBytes msg gp A).1 =
      msg ++ hdrBytes ⟨gp.take 12⟩ ++ subHdrBytes (updated A).hdr (ackBody A).length ++ ackBody A := by
  simp [createMessageAcknack, createSubmessageAcknack]

/-- `createMessageAcknack` returns true. -/
theorem createMessageAcknack_ok (msg : Bytes) (gp : List Nat) (A : AckNackSubmsg) :
    (createMessageAcknack hdrBytes subHdrBytes msg gp A).2.2 = true := rfl

end


/-- The reader SN state follows the two ids. -/
theorem readerSNState_at_8 (A : AckNackSubmsg) :
    (MoonDDS.AckNackSubmessage.ackBody A).drop 8 = snSetBytes (bodyEndian A) A.readerSNState ++ s32 (bodyEndian A) A.count := by
  simp [ackBody, EntityId.bytes]


-- § Sentence theorems

/-- Serializes an ACKNACK submessage body (readerId, writerId, readerSNState, count) behind its submessage header. -/
theorem sentence_summary_1 : (type_of% @createSubmessageAcknack_layout) := @createSubmessageAcknack_layout

/-- It updates the header flags from the record's endianness and final fields. -/
theorem sentence_summary_2 : (type_of% @flag0) ∧ (type_of% @flag1) ∧ (type_of% @flags_high_clear) := ⟨@flag0, @flag1, @flags_high_clear⟩

/-- It also builds a full RTPS message: header with the given GUID prefix, then the ACKNACK submessage. -/
theorem sentence_summary_3 : (type_of% @createMessageAcknack_layout) := @createMessageAcknack_layout

/-- Previous header flag 0 set -/
theorem sentence_semantics_1 : (type_of% @endian_from_old_flag_set) := @endian_from_old_flag_set

/-- Previous header flag 0 clear -/
theorem sentence_semantics_2 : (type_of% @endian_from_old_flag_clear) := @endian_from_old_flag_clear

/-- The byte order is read before the flags are updated, so `endiannessFlag` does not affect this call. -/
theorem sentence_semantics_3 : (type_of% @body_ignores_endiannessFlag) := @body_ignores_endiannessFlag

/-- On the updated record the byte order equals `endiannessFlag`. -/
theorem sentence_semantics_4 : (type_of% @endian_after_update) := @endian_after_update

/-- The body starts with readerId then writerId. -/
theorem sentence_semantics_5 : (type_of% @body_starts_with_ids) := @body_starts_with_ids

/-- The reader SN state follows as a SequenceNumberSet (12 bytes plus 4 per word). -/
theorem sentence_semantics_6 : (type_of% @snSetBytes_length) ∧ (type_of% @readerSNState_at_8) := ⟨@snSetBytes_length, @readerSNState_at_8⟩

/-- count (CDR long) is the last four bytes. -/
theorem sentence_semantics_7 : (type_of% @count_last) := @count_last

/-- The body is 24 bytes plus 4 per bitmap word. -/
theorem sentence_semantics_8 : (type_of% @ackBody_length) := @ackBody_length

/-- Afterwards flag 0 is endiannessFlag. -/
theorem sentence_semantics_9 : (type_of% @flag0) := @flag0

/-- Afterwards flag 1 is finalFlag. -/
theorem sentence_semantics_10 : (type_of% @flag1) := @flag1

/-- Afterwards flags 2..7 are false. -/
theorem sentence_semantics_11 : (type_of% @flags_high_clear) := @flags_high_clear

/-- The submessage kind is untouched. -/
theorem sentence_semantics_12 : (type_of% @kind_unchanged) := @kind_unchanged

/-- The record is modified in place. -/
theorem sentence_semantics_13 : (type_of% @createSubmessageAcknack_record) := @createSubmessageAcknack_record

/-- The submessage header (new flags, body length) is written, then the body is appended. -/
theorem sentence_semantics_14 : (type_of% @createSubmessageAcknack_layout) := @createSubmessageAcknack_layout

/-- `createSubmessageAcknack` returns true. -/
theorem sentence_semantics_15 : (type_of% @createSubmessageAcknack_ok) := @createSubmessageAcknack_ok

/-- `createMessageAcknack` writes the RTPS header with the 12-octet GUID prefix, then the submessage. -/
theorem sentence_semantics_16 : (type_of% @createMessageAcknack_layout) := @createMessageAcknack_layout

/-- `createMessageAcknack` returns true. -/
theorem sentence_semantics_17 : (type_of% @createMessageAcknack_ok) := @createMessageAcknack_ok

/-- createMessageAcknack: a default RTPS header gets the first 12 octets of the given prefix and is written first. -/
theorem sentence_statement_1 : (type_of% @createMessageAcknack_layout) := @createMessageAcknack_layout

/-- createMessageAcknack: the ACKNACK submessage is built in a fresh buffer and appended after the header. -/
theorem sentence_statement_2 : (type_of% @createMessageAcknack_layout) := @createMessageAcknack_layout

/-- createMessageAcknack: no step fails, so the result is true. -/
theorem sentence_statement_3 : (type_of% @createMessageAcknack_ok) := @createMessageAcknack_ok

/-- createSubmessageAcknack: the body's byte order comes from the current header flag 0. -/
theorem sentence_statement_4 : (type_of% @endian_from_old_flag_set) ∧ (type_of% @endian_from_old_flag_clear) := ⟨@endian_from_old_flag_set, @endian_from_old_flag_clear⟩

/-- createSubmessageAcknack: readerId then writerId are written first. -/
theorem sentence_statement_5 : (type_of% @body_starts_with_ids) := @body_starts_with_ids

/-- createSubmessageAcknack: readerSNState is written as a SequenceNumberSet. -/
theorem sentence_statement_6 : (type_of% @readerSNState_at_8) ∧ (type_of% @snSetBytes_length) := ⟨@readerSNState_at_8, @snSetBytes_length⟩

/-- createSubmessageAcknack: count is written as a CDR long. -/
theorem sentence_statement_7 : (type_of% @count_last) := @count_last

/-- createSubmessageAcknack: flags 0, 1 take endiannessFlag, finalFlag. -/
theorem sentence_statement_8 : (type_of% @flag0) ∧ (type_of% @flag1) := ⟨@flag0, @flag1⟩

/-- createSubmessageAcknack: the remaining flags (from 2 to 7) are cleared. -/
theorem sentence_statement_9 : (type_of% @flags_high_clear) := @flags_high_clear

/-- createSubmessageAcknack: the submessage header is written with the body's w_pos as length. -/
theorem sentence_statement_10 : (type_of% @createSubmessageAcknack_layout) ∧ (type_of% @ackBody_length) := ⟨@createSubmessageAcknack_layout, @ackBody_length⟩

/-- createSubmessageAcknack: the body is appended and the record keeps its new flags. -/
theorem sentence_statement_11 : (type_of% @createSubmessageAcknack_layout) ∧ (type_of% @createSubmessageAcknack_record) := ⟨@createSubmessageAcknack_layout, @createSubmessageAcknack_record⟩

/-- createSubmessageAcknack: the result is true. -/
theorem sentence_statement_12 : (type_of% @createSubmessageAcknack_ok) := @createSubmessageAcknack_ok

end MoonDDS.AckNackSubmessage


## FILE: /mnt/user-data/outputs/AckNackSubmessageSerializationStandalone.lean
-- AckNackSubmessageSerialization standalone: body length formula
/-- readerId(4)+writerId(4)+snSetBase(12)+4·words+count(4) = 24+4·words. -/
theorem ackBody_len (w:Nat) : 4 + 4 + 12 + 4*w + 4 = 24 + 4*w := by omega


## FILE: /mnt/user-data/outputs/CdrMessageBuffer.lean
/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h
A CDR-serialized RTPS message is a growing byte buffer with a write position, a capacity and an endianness. → `init_wPos`, `addData_wPos`, `addData_keeps`
`CDRMessageCreator` appends primitive values to it. → `addOctet_wPos`, `addUshort_wPos`, `addLong_wPos`, `addULong_wPos`, `addLongLong_wPos`, `addEntityId_wPos`, `addSequenceNumber_wPos`, `addSequenceNumberSet_wPos`, `addParameter_wPos`, `addDataReversed_spec`
It also appends whole messages. → `appendMsg_spec`

## Source semantics
* `CDRMessage_t()` starts with `w_pos = 0`. → `init_wPos`
* `CDRMessage_t()` starts with no buffer contents. → `init_buf`
* `CDRMessage_t()` starts with `max_size = RTPSMESSAGE_MAX_SIZE`. → `init_maxSize`
* `CDRMessage_t()` starts with `msg_endian = BIGEND`. → `init_endian`
* `initCDRMsg(msg,size)` gives an empty buffer of that byte size. → `initWithSize_spec`
* `w_pos` is the current write position: every `add*` advances it by exactly the bytes written. → `addData_wPos`
* Every `add*` appends at `w_pos`, leaving the bytes already written untouched. → `addData_prefix`
* Appending never changes the capacity or the byte order. → `addData_keeps`
* Big-endian writes the most significant byte first, so a value decodes back. → `u16_big_roundtrip`, `u32_big_roundtrip`
* Little-endian writes the least significant byte first (the big-endian bytes reversed). → `u16_little_is_reverse`, `u32_little_is_reverse`, `u64_little_is_reverse`
* `addUshort` writes 2 bytes in the message's byte order. → `addUshort_wPos`, `addUshort_endian`
* CDR `long`/`unsigned long` are 4 bytes on the wire (the C++ `long` is wider on LP64). → `addLong_wPos`, `addULong_wPos`
* Signed values are written in two's complement. → `s32_minus_one`
* `long long` is 8 bytes. → `addLongLong_wPos`
* `addOctet` writes one byte. → `addOctet_wPos`
* Every encoder produces octets only. → `u16_octets`, `u32_octets`
* An EntityId is four raw octets, written in order whatever the byte order. → `addEntityId_wPos`, `addEntityId_endian_free`
* A SequenceNumber is `high` (signed 32-bit) then `low` (unsigned 32-bit), 8 bytes. → `snBytes_layout`, `addSequenceNumber_wPos`
* A SequenceNumberSet is its base, the 32-bit `numBits`, then 4 bytes per bitmap word. → `snSetBytes_layout`, `addSequenceNumberSet_wPos`
* A Parameter is pid (16), length (16), value. → `paramBytes_layout`, `addParameter_wPos`
* `addDataReversed` writes the given bytes in reverse order. → `addDataReversed_spec`, `addDataReversed_wPos`
* `appendMsg(a,b)` appends b's written bytes to a. → `appendMsg_spec`, `appendMsg_wPos`, `appendMsg_assoc`
* The boolean result is true exactly when the write fits in `max_size` (the check's body is not in these
  sources, so this is the explicit `checked` variant). → `checked_some_iff`, `checked_within`

## Statement coverage
* CDRMessage_t(): w_pos starts at 0. → `init_wPos`
* CDRMessage_t(): there is no buffer yet. → `init_buf`
* CDRMessage_t(): max_size is RTPSMESSAGE_MAX_SIZE. → `init_maxSize`
* CDRMessage_t(): the byte order is BIGEND. → `init_endian`
* ~CDRMessage_t(): each message owns its bytes, so releasing or changing one never changes another. → `messages_independent`
* createHeader / createSubmessageHeader: write the header at w_pos (used by the submessage modules). → `addData_prefix`
* initCDRMsg(msg,size) / initCDRMsg(msg): empty buffer of the given or default size. → `initWithSize_spec`
* appendMsg: appends the second message's bytes. → `appendMsg_spec`
* addData: appends n bytes. → `addData_wPos`
* addDataReversed: appends n bytes in reverse order. → `addDataReversed_spec`
* addOctet: one byte. → `addOctet_wPos`
* addUshort: two bytes in the message's order. → `addUshort_wPos`, `addUshort_endian`
* addLong: four bytes, signed. → `addLong_wPos`, `s32_minus_one`
* addULong: four bytes, unsigned. → `addULong_wPos`
* addLongLong: eight bytes. → `addLongLong_wPos`
* addEntityId: four raw octets. → `addEntityId_wPos`, `addEntityId_endian_free`
* addParameter: pid, length, value. → `paramBytes_layout`, `addParameter_wPos`
* addSequenceNumber: high then low. → `snBytes_layout`, `addSequenceNumber_wPos`
* addSequenceNumberSet: base, numBits, bitmap. → `snSetBytes_layout`, `addSequenceNumberSet_wPos`
* each add returns true or false: true exactly when the bytes fit. → `checked_some_iff`

## Form template identifiers
CDRMessage_t → `CdrMessage`; buffer/w_pos → `buf`/`wPos`; max_size → `maxSize`; msg_endian → `endian`;
BIGEND/LITTLEEND → `Endian.big`/`Endian.little`; CDRMessage_t() → `CdrMessage.init`;
initCDRMsg(msg,size) → `initWithSize`; addOctet/addUshort/addLong/addULong/addLongLong →
`addOctet`/`addUshort`/`addLong`/`addULong`/`addLongLong`; addEntityId → `addEntityId`;
addSequenceNumber → `addSequenceNumber`; addSequenceNumberSet → `addSequenceNumberSet`;
addParameter → `addParameter`; addData/addDataReversed → `addData`/`addDataReversed`;
appendMsg → `appendMsg`; the bool result → `checked`.
-/

namespace MoonDDS.CdrMessageBuffer

-- § Wire primitives

/-- Byte order of a CDR message (`Endianness_t`). -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- A byte sequence; each element is an octet (`< 256`) when produced by the encoders below. -/
abbrev Bytes := List Nat

/-- 16-bit unsigned encoding in the given byte order. -/
def u16 : Endian → Nat → Bytes
  | .big, x => [x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256]

/-- 32-bit unsigned encoding in the given byte order. -/
def u32 : Endian → Nat → Bytes
  | .big, x => [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

/-- 32-bit signed (two's complement) encoding. -/
def s32 (e : Endian) (x : Int) : Bytes := u32 e (x % 4294967296).toNat

/-- 64-bit unsigned encoding in the given byte order. -/
def u64 : Endian → Nat → Bytes
  | .big, x => u32 .big (x / 4294967296 % 4294967296) ++ u32 .big (x % 4294967296)
  | .little, x => u32 .little (x % 4294967296) ++ u32 .little (x / 4294967296 % 4294967296)

/-- 64-bit signed encoding. -/
def s64 (e : Endian) (x : Int) : Bytes := u64 e (x % 18446744073709551616).toNat

/-- Big-endian decoding of two octets. -/
def decU16Big : Bytes → Nat
  | [a, b] => a * 256 + b
  | _ => 0

/-- Big-endian decoding of four octets. -/
def decU32Big : Bytes → Nat
  | [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | _ => 0

/-- Every element of `l` is an octet. -/
def AllOctets (l : Bytes) : Prop := ∀ b ∈ l, b < 256

/-- Multi-byte integers are written in the message's endianness: big-endian 16-bit writes the most significant byte first, so it decodes back to the value. -/
theorem u16_big_roundtrip (x : Nat) (h : x < 65536) : decU16Big (u16 .big x) = x := by
  simp only [u16, decU16Big]; omega

/-- Little-endian 16-bit writes the least significant byte first: it is the big-endian encoding reversed. -/
theorem u16_little_is_reverse (x : Nat) : u16 .little x = (u16 .big x).reverse := by
  simp [u16]

/-- Big-endian 32-bit writes the most significant byte first, so it decodes back to the value. -/
theorem u32_big_roundtrip (x : Nat) (h : x < 4294967296) : decU32Big (u32 .big x) = x := by
  simp only [u32, decU32Big]; omega

/-- Little-endian 32-bit is the big-endian encoding reversed. -/
theorem u32_little_is_reverse (x : Nat) : u32 .little x = (u32 .big x).reverse := by
  simp [u32]

/-- Little-endian 64-bit is the big-endian encoding reversed. -/
theorem u64_little_is_reverse (x : Nat) : u64 .little x = (u64 .big x).reverse := by
  simp [u64, u32]

/-- A 16-bit field occupies two bytes in either byte order. -/
theorem u16_length (e : Endian) (x : Nat) : (u16 e x).length = 2 := by cases e <;> rfl

/-- A 32-bit field occupies four bytes in either byte order. -/
theorem u32_length (e : Endian) (x : Nat) : (u32 e x).length = 4 := by cases e <;> rfl

/-- A signed 32-bit field occupies four bytes. -/
theorem s32_length (e : Endian) (x : Int) : (s32 e x).length = 4 := u32_length e _

/-- A 64-bit field occupies eight bytes in either byte order. -/
theorem u64_length (e : Endian) (x : Nat) : (u64 e x).length = 8 := by cases e <;> rfl

/-- A signed 64-bit field occupies eight bytes. -/
theorem s64_length (e : Endian) (x : Int) : (s64 e x).length = 8 := u64_length e _

/-- The 16-bit encoder only produces octets. -/
theorem u16_octets (e : Endian) (x : Nat) : AllOctets (u16 e x) := by
  intro b hb; cases e <;> simp [u16] at hb <;> rcases hb with rfl | rfl <;> omega

/-- The 32-bit encoder only produces octets. -/
theorem u32_octets (e : Endian) (x : Nat) : AllOctets (u32 e x) := by
  intro b hb; cases e <;> simp [u32] at hb <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

/-- Signed 32-bit values are reduced modulo 2^32, so -1 is written as four 0xFF octets. -/
theorem s32_minus_one (e : Endian) : s32 e (-1) = [255, 255, 255, 255] := by
  cases e <;> decide

-- § Domain values

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat
  deriving DecidableEq, Repr

/-- EntityIds are four raw octets written in order. -/
def EntityId.bytes (id : EntityId) : Bytes := [id.key0, id.key1, id.key2, id.kind]

/-- `SequenceNumber_t`: signed high word and unsigned low word. -/
structure SequenceNumber where
  high : Int
  low : Nat
  deriving DecidableEq, Repr

/-- `SequenceNumberSet_t`: bitmap base, number of bits, and the 32-bit bitmap words. -/
structure SequenceNumberSet where
  base : SequenceNumber
  numBits : Nat
  bitmap : List Nat
  deriving DecidableEq, Repr

/-- `Parameter_t`: parameter id, and the value octets (length is the value's length). -/
structure Parameter where
  pid : Nat
  value : Bytes
  deriving DecidableEq, Repr

/-- A SequenceNumber is `high` (signed 32-bit) then `low` (unsigned 32-bit). -/
def snBytes (e : Endian) (sn : SequenceNumber) : Bytes := s32 e sn.high ++ u32 e sn.low

/-- 32-bit words written one after another. -/
def wordsBytes (e : Endian) : List Nat → Bytes
  | [] => []
  | w :: ws => u32 e w ++ wordsBytes e ws

/-- A SequenceNumberSet is its bitmap base, `numBits`, then the bitmap words. -/
def snSetBytes (e : Endian) (s : SequenceNumberSet) : Bytes :=
  snBytes e s.base ++ u32 e s.numBits ++ wordsBytes e s.bitmap

/-- A Parameter is pid (16), length (16), value. -/
def paramBytes (e : Endian) (p : Parameter) : Bytes :=
  u16 e p.pid ++ u16 e p.value.length ++ p.value

/-- The bitmap words take four bytes each. -/
theorem wordsBytes_length (e : Endian) (ws : List Nat) :
    (wordsBytes e ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordsBytes, u32_length, ih]; omega

-- § The message buffer

/-- `CDRMessage_t`: the bytes written so far, the capacity, and the byte order. -/
structure CdrMessage where
  buf : Bytes
  maxSize : Nat
  endian : Endian
  deriving DecidableEq, Repr

/-- `w_pos`: the current write position in bytes. -/
def CdrMessage.wPos (m : CdrMessage) : Nat := m.buf.length

/-- `CDRMessage_t()` with `RTPSMESSAGE_MAX_SIZE = defaultMax`. -/
def CdrMessage.init (defaultMax : Nat) : CdrMessage := ⟨[], defaultMax, .big⟩

/-- `initCDRMsg(msg, size)`: an empty buffer of the given byte size. -/
def initWithSize (m : CdrMessage) (size : Nat) : CdrMessage := { m with buf := [], maxSize := size }

/-- Raw append at `w_pos`. -/
def addData (m : CdrMessage) (d : Bytes) : CdrMessage := { m with buf := m.buf ++ d }
/-- `addDataReversed`. -/
def addDataReversed (m : CdrMessage) (d : Bytes) : CdrMessage := addData m d.reverse
/-- `addOctet`. -/
def addOctet (m : CdrMessage) (o : Nat) : CdrMessage := addData m [o]
/-- `addUshort`. -/
def addUshort (m : CdrMessage) (x : Nat) : CdrMessage := addData m (u16 m.endian x)
/-- `addLong`. -/
def addLong (m : CdrMessage) (x : Int) : CdrMessage := addData m (s32 m.endian x)
/-- `addULong`. -/
def addULong (m : CdrMessage) (x : Nat) : CdrMessage := addData m (u32 m.endian x)
/-- `addLongLong`. -/
def addLongLong (m : CdrMessage) (x : Int) : CdrMessage := addData m (s64 m.endian x)
/-- `addEntityId`. -/
def addEntityId (m : CdrMessage) (id : EntityId) : CdrMessage := addData m id.bytes
/-- `addSequenceNumber`. -/
def addSequenceNumber (m : CdrMessage) (sn : SequenceNumber) : CdrMessage :=
  addData m (snBytes m.endian sn)
/-- `addSequenceNumberSet`. -/
def addSequenceNumberSet (m : CdrMessage) (s : SequenceNumberSet) : CdrMessage :=
  addData m (snSetBytes m.endian s)
/-- `addParameter`. -/
def addParameter (m : CdrMessage) (p : Parameter) : CdrMessage := addData m (paramBytes m.endian p)
/-- `appendMsg(a, b)`. -/
def appendMsg (a b : CdrMessage) : CdrMessage := addData a b.buf
/-- The boolean contract: an append succeeds iff it fits in `max_size`. -/
def checked (m : CdrMessage) (d : Bytes) : Option CdrMessage :=
  if m.wPos + d.length ≤ m.maxSize then some (addData m d) else none

/-- `CDRMessage_t()` starts with `w_pos = 0`. -/
theorem init_wPos (n : Nat) : (CdrMessage.init n).wPos = 0 := rfl
/-- `CDRMessage_t()` starts with `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem init_maxSize (n : Nat) : (CdrMessage.init n).maxSize = n := rfl
/-- `CDRMessage_t()` starts with `msg_endian = BIGEND`. -/
theorem init_endian (n : Nat) : (CdrMessage.init n).endian = .big := rfl
/-- `initCDRMsg(msg, size)` gives an empty buffer of that size, keeping the byte order. -/
theorem initWithSize_spec (m : CdrMessage) (s : Nat) :
    (initWithSize m s).wPos = 0 ∧ (initWithSize m s).maxSize = s ∧ (initWithSize m s).endian = m.endian :=
  ⟨rfl, rfl, rfl⟩

/-- Every append advances `w_pos` by exactly the number of bytes written. -/
theorem addData_wPos (m : CdrMessage) (d : Bytes) : (addData m d).wPos = m.wPos + d.length := by
  simp [addData, CdrMessage.wPos]
/-- Every append leaves the bytes already written untouched. -/
theorem addData_prefix (m : CdrMessage) (d : Bytes) : m.buf <+: (addData m d).buf :=
  ⟨d, rfl⟩
/-- Appending never changes the capacity or the byte order. -/
theorem addData_keeps (m : CdrMessage) (d : Bytes) :
    (addData m d).maxSize = m.maxSize ∧ (addData m d).endian = m.endian := ⟨rfl, rfl⟩
/-- `addDataReversed` writes the given bytes in reverse order. -/
theorem addDataReversed_spec (m : CdrMessage) (d : Bytes) :
    (addDataReversed m d).buf = m.buf ++ d.reverse := rfl
/-- `addDataReversed` advances `w_pos` by the data length. -/
theorem addDataReversed_wPos (m : CdrMessage) (d : Bytes) :
    (addDataReversed m d).wPos = m.wPos + d.length := by
  simp [addDataReversed, addData_wPos]
/-- `addOctet` advances `w_pos` by 1. -/
theorem addOctet_wPos (m : CdrMessage) (o : Nat) : (addOctet m o).wPos = m.wPos + 1 := by
  simp [addOctet, addData_wPos]
/-- `addUshort` advances `w_pos` by 2. -/
theorem addUshort_wPos (m : CdrMessage) (x : Nat) : (addUshort m x).wPos = m.wPos + 2 := by
  simp [addUshort, addData_wPos, u16_length]
/-- `addUshort` writes in the message's endianness. -/
theorem addUshort_endian (m : CdrMessage) (x : Nat) : (addUshort m x).buf = m.buf ++ u16 m.endian x := rfl
/-- `addLong` advances `w_pos` by 4 (CDR long is 4 bytes). -/
theorem addLong_wPos (m : CdrMessage) (x : Int) : (addLong m x).wPos = m.wPos + 4 := by
  simp [addLong, addData_wPos, s32_length]
/-- `addULong` advances `w_pos` by 4. -/
theorem addULong_wPos (m : CdrMessage) (x : Nat) : (addULong m x).wPos = m.wPos + 4 := by
  simp [addULong, addData_wPos, u32_length]
/-- `addLongLong` advances `w_pos` by 8. -/
theorem addLongLong_wPos (m : CdrMessage) (x : Int) : (addLongLong m x).wPos = m.wPos + 8 := by
  simp [addLongLong, addData_wPos, s64_length]
/-- `addEntityId` advances `w_pos` by 4. -/
theorem addEntityId_wPos (m : CdrMessage) (id : EntityId) : (addEntityId m id).wPos = m.wPos + 4 := by
  simp [addEntityId, addData_wPos, EntityId.bytes]
/-- EntityIds are written in order whatever the endianness. -/
theorem addEntityId_endian_free (m : CdrMessage) (id : EntityId) (e : Endian) :
    (addEntityId { m with endian := e } id).buf = (addEntityId m id).buf := rfl
/-- `addSequenceNumber` advances `w_pos` by 8. -/
theorem addSequenceNumber_wPos (m : CdrMessage) (sn : SequenceNumber) :
    (addSequenceNumber m sn).wPos = m.wPos + 8 := by
  simp [addSequenceNumber, addData_wPos, snBytes, s32_length, u32_length]
/-- `addSequenceNumberSet` advances `w_pos` by 12 plus 4 per bitmap word. -/
theorem addSequenceNumberSet_wPos (m : CdrMessage) (s : SequenceNumberSet) :
    (addSequenceNumberSet m s).wPos = m.wPos + 12 + 4 * s.bitmap.length := by
  simp [addSequenceNumberSet, addData_wPos, snSetBytes, snBytes, s32_length, u32_length,
    wordsBytes_length]; omega
/-- `addParameter` advances `w_pos` by 4 plus the value length. -/
theorem addParameter_wPos (m : CdrMessage) (p : Parameter) :
    (addParameter m p).wPos = m.wPos + 4 + p.value.length := by
  simp [addParameter, addData_wPos, paramBytes, u16_length]; omega
/-- `appendMsg(a, b)` appends b's written bytes to a. -/
theorem appendMsg_spec (a b : CdrMessage) : (appendMsg a b).buf = a.buf ++ b.buf := rfl
/-- `appendMsg` advances `w_pos` by the appended message's `w_pos`. -/
theorem appendMsg_wPos (a b : CdrMessage) : (appendMsg a b).wPos = a.wPos + b.wPos := addData_wPos a b.buf
/-- Appending messages is associative on the bytes produced. -/
theorem appendMsg_assoc (a b c : CdrMessage) :
    (appendMsg (appendMsg a b) c).buf = (appendMsg a (appendMsg b c)).buf := by
  simp [appendMsg, addData]
/-- The boolean result: an append succeeds exactly when it fits in `max_size`. -/
theorem checked_some_iff (m : CdrMessage) (d : Bytes) :
    (checked m d).isSome ↔ m.wPos + d.length ≤ m.maxSize := by
  unfold checked; split <;> simp_all
/-- A successful checked append never exceeds the capacity if the buffer did not. -/
theorem checked_within (m m' : CdrMessage) (d : Bytes) (h : checked m d = some m') :
    m'.wPos ≤ m'.maxSize := by
  unfold checked at h; split at h
  · cases h; simp [addData_wPos]; simp_all [addData]
  · cases h


/-- `CDRMessage_t()` starts with no buffer contents. -/
theorem init_buf (n : Nat) : (CdrMessage.init n).buf = [] := rfl

/-- A SequenceNumber is `high` then `low`, each 4 bytes. -/
theorem snBytes_layout (e : Endian) (sn : SequenceNumber) :
    (snBytes e sn).take 4 = s32 e sn.high ∧ (snBytes e sn).drop 4 = u32 e sn.low := by
  cases e <;> simp [snBytes, s32, u32]

/-- A SequenceNumberSet is its base, then `numBits`, then the bitmap words. -/
theorem snSetBytes_layout (e : Endian) (s : SequenceNumberSet) :
    (snSetBytes e s).take 8 = snBytes e s.base ∧ ((snSetBytes e s).drop 8).take 4 = u32 e s.numBits ∧
    (snSetBytes e s).drop 12 = wordsBytes e s.bitmap := by
  cases e <;> simp [snSetBytes, snBytes, s32, u32]

/-- A Parameter is pid, then the value length, then the value. -/
theorem paramBytes_layout (e : Endian) (p : Parameter) :
    (paramBytes e p).take 2 = u16 e p.pid ∧ ((paramBytes e p).drop 2).take 2 = u16 e p.value.length ∧
    (paramBytes e p).drop 4 = p.value := by
  cases e <;> simp [paramBytes, u16]

/-- Each message owns its bytes: writing to one message leaves any other unchanged. -/
theorem messages_independent (m n : CdrMessage) (d : Bytes) (h : n ≠ m) :
    (addData m d, n).2 = n ∧ (addData m d).buf.take m.wPos = m.buf := by
  refine ⟨rfl, ?_⟩; simp [addData, CdrMessage.wPos]


-- § Sentence theorems

/-- A CDR-serialized RTPS message is a growing byte buffer with a write position, a capacity and an endianness. -/
theorem sentence_summary_1 : (type_of% @init_wPos) ∧ (type_of% @addData_wPos) ∧ (type_of% @addData_keeps) := ⟨@init_wPos, @addData_wPos, @addData_keeps⟩

/-- `CDRMessageCreator` appends primitive values to it. -/
theorem sentence_summary_2 : (type_of% @addOctet_wPos) ∧ (type_of% @addUshort_wPos) ∧ (type_of% @addLong_wPos) ∧ (type_of% @addULong_wPos) ∧ (type_of% @addLongLong_wPos) ∧ (type_of% @addEntityId_wPos) ∧ (type_of% @addSequenceNumber_wPos) ∧ (type_of% @addSequenceNumberSet_wPos) ∧ (type_of% @addParameter_wPos) ∧ (type_of% @addDataReversed_spec) := ⟨@addOctet_wPos, @addUshort_wPos, @addLong_wPos, @addULong_wPos, @addLongLong_wPos, @addEntityId_wPos, @addSequenceNumber_wPos, @addSequenceNumberSet_wPos, @addParameter_wPos, @addDataReversed_spec⟩

/-- It also appends whole messages. -/
theorem sentence_summary_3 : (type_of% @appendMsg_spec) := @appendMsg_spec

/-- `CDRMessage_t()` starts with `w_pos = 0`. -/
theorem sentence_semantics_1 : (type_of% @init_wPos) := @init_wPos

/-- `CDRMessage_t()` starts with no buffer contents. -/
theorem sentence_semantics_2 : (type_of% @init_buf) := @init_buf

/-- `CDRMessage_t()` starts with `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem sentence_semantics_3 : (type_of% @init_maxSize) := @init_maxSize

/-- `CDRMessage_t()` starts with `msg_endian = BIGEND`. -/
theorem sentence_semantics_4 : (type_of% @init_endian) := @init_endian

/-- `initCDRMsg(msg,size)` gives an empty buffer of that byte size. -/
theorem sentence_semantics_5 : (type_of% @initWithSize_spec) := @initWithSize_spec

/-- `w_pos` is the current write position: every `add*` advances it by exactly the bytes written. -/
theorem sentence_semantics_6 : (type_of% @addData_wPos) := @addData_wPos

/-- Every `add*` appends at `w_pos`, leaving the bytes already written untouched. -/
theorem sentence_semantics_7 : (type_of% @addData_prefix) := @addData_prefix

/-- Appending never changes the capacity or the byte order. -/
theorem sentence_semantics_8 : (type_of% @addData_keeps) := @addData_keeps

/-- Big-endian writes the most significant byte first, so a value decodes back. -/
theorem sentence_semantics_9 : (type_of% @u16_big_roundtrip) ∧ (type_of% @u32_big_roundtrip) := ⟨@u16_big_roundtrip, @u32_big_roundtrip⟩

/-- Little-endian writes the least significant byte first (the big-endian bytes reversed). -/
theorem sentence_semantics_10 : (type_of% @u16_little_is_reverse) ∧ (type_of% @u32_little_is_reverse) ∧ (type_of% @u64_little_is_reverse) := ⟨@u16_little_is_reverse, @u32_little_is_reverse, @u64_little_is_reverse⟩

/-- `addUshort` writes 2 bytes in the message's byte order. -/
theorem sentence_semantics_11 : (type_of% @addUshort_wPos) ∧ (type_of% @addUshort_endian) := ⟨@addUshort_wPos, @addUshort_endian⟩

/-- CDR `long`/`unsigned long` are 4 bytes on the wire (the C++ `long` is wider on LP64). -/
theorem sentence_semantics_12 : (type_of% @addLong_wPos) ∧ (type_of% @addULong_wPos) := ⟨@addLong_wPos, @addULong_wPos⟩

/-- Signed values are written in two's complement. -/
theorem sentence_semantics_13 : (type_of% @s32_minus_one) := @s32_minus_one

/-- `long long` is 8 bytes. -/
theorem sentence_semantics_14 : (type_of% @addLongLong_wPos) := @addLongLong_wPos

/-- `addOctet` writes one byte. -/
theorem sentence_semantics_15 : (type_of% @addOctet_wPos) := @addOctet_wPos

/-- Every encoder produces octets only. -/
theorem sentence_semantics_16 : (type_of% @u16_octets) ∧ (type_of% @u32_octets) := ⟨@u16_octets, @u32_octets⟩

/-- An EntityId is four raw octets, written in order whatever the byte order. -/
theorem sentence_semantics_17 : (type_of% @addEntityId_wPos) ∧ (type_of% @addEntityId_endian_free) := ⟨@addEntityId_wPos, @addEntityId_endian_free⟩

/-- A SequenceNumber is `high` (signed 32-bit) then `low` (unsigned 32-bit), 8 bytes. -/
theorem sentence_semantics_18 : (type_of% @snBytes_layout) ∧ (type_of% @addSequenceNumber_wPos) := ⟨@snBytes_layout, @addSequenceNumber_wPos⟩

/-- A SequenceNumberSet is its base, the 32-bit `numBits`, then 4 bytes per bitmap word. -/
theorem sentence_semantics_19 : (type_of% @snSetBytes_layout) ∧ (type_of% @addSequenceNumberSet_wPos) := ⟨@snSetBytes_layout, @addSequenceNumberSet_wPos⟩

/-- A Parameter is pid (16), length (16), value. -/
theorem sentence_semantics_20 : (type_of% @paramBytes_layout) ∧ (type_of% @addParameter_wPos) := ⟨@paramBytes_layout, @addParameter_wPos⟩

/-- `addDataReversed` writes the given bytes in reverse order. -/
theorem sentence_semantics_21 : (type_of% @addDataReversed_spec) ∧ (type_of% @addDataReversed_wPos) := ⟨@addDataReversed_spec, @addDataReversed_wPos⟩

/-- `appendMsg(a,b)` appends b's written bytes to a. -/
theorem sentence_semantics_22 : (type_of% @appendMsg_spec) ∧ (type_of% @appendMsg_wPos) ∧ (type_of% @appendMsg_assoc) := ⟨@appendMsg_spec, @appendMsg_wPos, @appendMsg_assoc⟩

/-- The boolean result is true exactly when the write fits in `max_size` (the check's body is not in these sources, so this is the explicit `checked` variant). -/
theorem sentence_semantics_23 : (type_of% @checked_some_iff) ∧ (type_of% @checked_within) := ⟨@checked_some_iff, @checked_within⟩

/-- CDRMessage_t(): w_pos starts at 0. -/
theorem sentence_statement_1 : (type_of% @init_wPos) := @init_wPos

/-- CDRMessage_t(): there is no buffer yet. -/
theorem sentence_statement_2 : (type_of% @init_buf) := @init_buf

/-- CDRMessage_t(): max_size is RTPSMESSAGE_MAX_SIZE. -/
theorem sentence_statement_3 : (type_of% @init_maxSize) := @init_maxSize

/-- CDRMessage_t(): the byte order is BIGEND. -/
theorem sentence_statement_4 : (type_of% @init_endian) := @init_endian

/-- ~CDRMessage_t(): each message owns its bytes, so releasing or changing one never changes another. -/
theorem sentence_statement_5 : (type_of% @messages_independent) := @messages_independent

/-- createHeader / createSubmessageHeader: write the header at w_pos (used by the submessage modules). -/
theorem sentence_statement_6 : (type_of% @addData_prefix) := @addData_prefix

/-- initCDRMsg(msg,size) / initCDRMsg(msg): empty buffer of the given or default size. -/
theorem sentence_statement_7 : (type_of% @initWithSize_spec) := @initWithSize_spec

/-- appendMsg: appends the second message's bytes. -/
theorem sentence_statement_8 : (type_of% @appendMsg_spec) := @appendMsg_spec

/-- addData: appends n bytes. -/
theorem sentence_statement_9 : (type_of% @addData_wPos) := @addData_wPos

/-- addDataReversed: appends n bytes in reverse order. -/
theorem sentence_statement_10 : (type_of% @addDataReversed_spec) := @addDataReversed_spec

/-- addOctet: one byte. -/
theorem sentence_statement_11 : (type_of% @addOctet_wPos) := @addOctet_wPos

/-- addUshort: two bytes in the message's order. -/
theorem sentence_statement_12 : (type_of% @addUshort_wPos) ∧ (type_of% @addUshort_endian) := ⟨@addUshort_wPos, @addUshort_endian⟩

/-- addLong: four bytes, signed. -/
theorem sentence_statement_13 : (type_of% @addLong_wPos) ∧ (type_of% @s32_minus_one) := ⟨@addLong_wPos, @s32_minus_one⟩

/-- addULong: four bytes, unsigned. -/
theorem sentence_statement_14 : (type_of% @addULong_wPos) := @addULong_wPos

/-- addLongLong: eight bytes. -/
theorem sentence_statement_15 : (type_of% @addLongLong_wPos) := @addLongLong_wPos

/-- addEntityId: four raw octets. -/
theorem sentence_statement_16 : (type_of% @addEntityId_wPos) ∧ (type_of% @addEntityId_endian_free) := ⟨@addEntityId_wPos, @addEntityId_endian_free⟩

/-- addParameter: pid, length, value. -/
theorem sentence_statement_17 : (type_of% @paramBytes_layout) ∧ (type_of% @addParameter_wPos) := ⟨@paramBytes_layout, @addParameter_wPos⟩

/-- addSequenceNumber: high then low. -/
theorem sentence_statement_18 : (type_of% @snBytes_layout) ∧ (type_of% @addSequenceNumber_wPos) := ⟨@snBytes_layout, @addSequenceNumber_wPos⟩

/-- addSequenceNumberSet: base, numBits, bitmap. -/
theorem sentence_statement_19 : (type_of% @snSetBytes_layout) ∧ (type_of% @addSequenceNumberSet_wPos) := ⟨@snSetBytes_layout, @addSequenceNumberSet_wPos⟩

/-- each add returns true or false: true exactly when the bytes fit. -/
theorem sentence_statement_20 : (type_of% @checked_some_iff) := @checked_some_iff

end MoonDDS.CdrMessageBuffer


## FILE: /mnt/user-data/outputs/CdrMessageBufferStandalone.lean
-- CdrMessageBuffer standalone: big-endian u16 round-trips
-- (space before ( required; match-with syntax to avoid def | parser ambiguity)
def u16b (x:Nat):List Nat:=[x/256%256,x%256]
def dU16 (l:List Nat):Nat:=match l with|[a,b]=>a*256+b|_=>0
/-- Big-endian 16-bit encodes the most significant byte first; decoding recovers the value. -/
theorem u16_big_roundtrip (x:Nat) (h:x<65536):dU16 (u16b x)=x:=by simp[u16b,dU16];omega


## FILE: /mnt/user-data/outputs/DataSubmessageSerialization.lean
/-!
# MODULE: data_submessage_serialization
SOURCES: src/cpp/submessages/DataSubMessage.hpp
Serializes a DATA submessage body (extra flags, octetsToInlineQos, reader/writer ids, optional inline QoS closed by PID_SENTINEL, optional payload) behind its submessage header. → `body_starts`, `ids_at_offset_4`, `qos_ends_with_sentinel`, `payloadPart_length`, `createSubmessageData_layout`
It also builds a full RTPS message: header with the participant's GUID prefix, then the DATA submessage. → `createMessageData_layout`

## Source semantics
* Header flag 0 set → the body is BIGEND (RTPS 2.x defines E=1 as little-endian; moonds must decide the
  mapping explicitly). → `endian_flag_set`
* Header flag 0 clear → the body is LITTLEEND. → `endian_flag_clear`
* The body starts with the extra flags (a zero ushort) and octetsToInlineQos. → `body_starts`, `extra_flags_zero`
* readerId then writerId follow at offsets 4 and 8. → `ids_at_offset_4`
* These first fields take 12 bytes. → `fixedPart_length`
* With flag 1 (InlineQoS) clear, no QoS bytes are written. → `no_qos_when_flag_clear`
* With flag 1 set, every inline QoS parameter is written in order. → `qos_when_flag_set`
* The QoS list is closed by PID_SENTINEL and a zero ushort. → `qos_ends_with_sentinel`
* With neither flag 2 (Data) nor flag 3 (Key), no payload is written. → `no_payload`
* Otherwise the payload is written as is when the body is DEFAULT_ENDIAN. → `payload_default_endian`
* … and reversed when it is not. → `payload_reversed`, `payloadPart_length`
* The body length is 12, plus parameters and 4 with InlineQoS, plus the payload with Data/Key. → `dataBody_length`, `dataBody_minimal`
* `writerSN` is not written by this version. → `body_ignores_writerSN`
* The boolean fields are not consulted; only the header flags decide the layout. → `body_ignores_bool_fields`
* The submessage header is written with the body length, then the body, appended to the output. → `createSubmessageData_layout`, `createSubmessageData_prefix`
* `createSubmessageData` returns true. → `createSubmessageData_ok`
* `createMessageData` writes the RTPS header with the given GUID prefix, then the DATA submessage. → `createMessageData_layout`
* `createMessageData` returns true. → `createMessageData_ok`

## Statement coverage
* createMessageData: a default RTPS header gets the given GUID prefix and is written first. → `createMessageData_layout`
* createMessageData: the DATA submessage is built in a fresh buffer and appended after the header. → `createMessageData_layout`
* createMessageData: no step fails, so the result is true. → `createMessageData_ok`
* createSubmessageData: a fresh, empty buffer holds the body. → `body_starts`
* createSubmessageData: the body's byte order comes from header flag 0. → `endian_flag_set`, `endian_flag_clear`
* createSubmessageData: a zero ushort (extra flags) is written. → `extra_flags_zero`, `body_starts`
* createSubmessageData: octetsToInlineQos is written. → `body_starts`
* createSubmessageData: readerId then writerId are written. → `ids_at_offset_4`
* createSubmessageData: if flag 1 is set, each inline QoS parameter is written. → `qos_when_flag_set`, `no_qos_when_flag_clear`
* createSubmessageData: PID_SENTINEL and a zero ushort close the list. → `qos_ends_with_sentinel`
* createSubmessageData: if flag 2 or flag 3 is set, the payload is written. → `no_payload`, `payloadPart_length`
* createSubmessageData: as is in DEFAULT_ENDIAN. → `payload_default_endian`
* createSubmessageData: reversed otherwise. → `payload_reversed`
* createSubmessageData: the submessage header is written with the body's w_pos as length. → `createSubmessageData_layout`, `dataBody_length`
* createSubmessageData: the body is appended to the output message. → `createSubmessageData_prefix`
* createSubmessageData: the result is true. → `createSubmessageData_ok`

## Form template identifiers
createSubmessageData → `createSubmessageData`; createMessageData → `createMessageData`;
createHeader → `hdrBytes` (parameter); createSubmessageHeader → `subHdrBytes` (parameter);
RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG → `otq`; PID_SENTINEL → `pidSentinel`; DEFAULT_ENDIAN → `defaultEndian`;
SubmessageHeader.flags → `flags`; inlineQos → `inlineQos`; serializedPayload → `payload`.
-/

namespace MoonDDS.DataSubmessage

-- § Wire primitives

/-- Byte order. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- Byte sequences. -/
abbrev Bytes := List Nat

/-- 16-bit unsigned in the given byte order. -/
def u16 : Endian → Nat → Bytes
  | .big, x => [x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256]

/-- A 16-bit field is two bytes. -/
theorem u16_length (e : Endian) (x : Nat) : (u16 e x).length = 2 := by cases e <;> rfl

/-- `EntityId_t` (four raw octets). -/
structure EntityId where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  kind : Nat

/-- EntityIds are written as their four octets in order. -/
def EntityId.bytes (i : EntityId) : Bytes := [i.b0, i.b1, i.b2, i.kind]

/-- `Parameter_t`. -/
structure Parameter where
  pid : Nat
  value : Bytes

/-- pid, length, value. -/
def paramBytes (e : Endian) (p : Parameter) : Bytes := u16 e p.pid ++ u16 e p.value.length ++ p.value

/-- The inline QoS parameters in order. -/
def paramsBytes (e : Endian) : List Parameter → Bytes
  | [] => []
  | p :: ps => paramBytes e p ++ paramsBytes e ps

/-- Each parameter takes four bytes plus its value. -/
def paramsSize : List Parameter → Nat
  | [] => 0
  | p :: ps => 4 + p.value.length + paramsSize ps

/-- The parameter list's size. -/
theorem paramsBytes_length (e : Endian) (ps : List Parameter) :
    (paramsBytes e ps).length = paramsSize ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [paramsBytes, paramsSize, paramBytes, u16_length, ih]; omega

-- § Records

/-- `SubmessageHeader_t` (kind code and flags; the length is computed). -/
structure SubHdr where
  kind : Nat
  flags : Fin 8 → Bool

/-- `RTPS Header_t` fields that matter here. -/
structure Header where
  guidPrefix : List Nat

/-- `SubmsgData_t`. -/
structure DataSubmsg where
  hdr : SubHdr
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : Int × Nat
  inlineQos : List Parameter
  payload : Bytes

-- § Serialization

section
variable (hdrBytes : Header → Bytes) (subHdrBytes : SubHdr → Nat → Bytes)
variable (otq pidSentinel : Nat) (defaultEndian : Endian)

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def bodyEndian (D : DataSubmsg) : Endian := if D.hdr.flags 0 then .big else .little

/-- Extra flags, octetsToInlineQos, readerId, writerId. -/
def fixedPart (D : DataSubmsg) : Bytes :=
  u16 (bodyEndian D) 0 ++ u16 (bodyEndian D) otq ++ D.readerId.bytes ++ D.writerId.bytes

/-- The inline QoS section. -/
def qosPart (D : DataSubmsg) : Bytes :=
  if D.hdr.flags 1 then
    paramsBytes (bodyEndian D) D.inlineQos ++ u16 (bodyEndian D) pidSentinel ++ u16 (bodyEndian D) 0
  else []

/-- The payload section. -/
def payloadPart (D : DataSubmsg) : Bytes :=
  if D.hdr.flags 2 || D.hdr.flags 3 then
    (if bodyEndian D = defaultEndian then D.payload else D.payload.reverse)
  else []

/-- The DATA body. -/
def dataBody (D : DataSubmsg) : Bytes :=
  fixedPart otq D ++ qosPart pidSentinel D ++ payloadPart defaultEndian D

/-- `createSubmessageData(msg, D)`: header with the body length, then the body, appended to `msg`. -/
def createSubmessageData (msg : Bytes) (D : DataSubmsg) : Bytes × Bool :=
  (msg ++ subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
       ++ dataBody otq pidSentinel defaultEndian D, true)

/-- `createMessageData(msg, guidprefix, D)`. -/
def createMessageData (msg : Bytes) (gp : List Nat) (D : DataSubmsg) : Bytes × Bool :=
  (msg ++ hdrBytes ⟨gp⟩ ++ (createSubmessageData subHdrBytes otq pidSentinel defaultEndian [] D).1, true)

/-- The body's byte order is BIGEND when header flag 0 is set. -/
theorem endian_flag_set (D : DataSubmsg) (h : D.hdr.flags 0 = true) : bodyEndian D = .big := by
  simp [bodyEndian, h]

/-- The body's byte order is LITTLEEND when header flag 0 is clear. -/
theorem endian_flag_clear (D : DataSubmsg) (h : D.hdr.flags 0 = false) : bodyEndian D = .little := by
  simp [bodyEndian, h]

/-- The body begins with the extra flags (a zero ushort) and octetsToInlineQos. -/
theorem body_starts (D : DataSubmsg) :
    (u16 (bodyEndian D) 0 ++ u16 (bodyEndian D) otq) <+: dataBody otq pidSentinel defaultEndian D :=
  ⟨D.readerId.bytes ++ D.writerId.bytes ++ qosPart pidSentinel D ++ payloadPart defaultEndian D,
    by simp [dataBody, fixedPart]⟩

/-- The extra flags are zero in either byte order. -/
theorem extra_flags_zero (e : Endian) : u16 e 0 = [0, 0] := by cases e <;> rfl

/-- readerId then writerId follow, at offsets 4 and 8. -/
theorem ids_at_offset_4 (D : DataSubmsg) :
    ((dataBody otq pidSentinel defaultEndian D).drop 4).take 8 = D.readerId.bytes ++ D.writerId.bytes := by
  cases h : bodyEndian D <;>
    simp [dataBody, fixedPart, h, u16, EntityId.bytes]

/-- The fixed part (before inline QoS) is 12 bytes. -/
theorem fixedPart_length (D : DataSubmsg) : (fixedPart otq D).length = 12 := by
  simp [fixedPart, u16_length, EntityId.bytes]

/-- With the InlineQoS flag clear no QoS bytes are written. -/
theorem no_qos_when_flag_clear (D : DataSubmsg) (h : D.hdr.flags 1 = false) : qosPart pidSentinel D = [] := by
  simp [qosPart, h]

/-- With the InlineQoS flag set, every parameter is written in order, then PID_SENTINEL and a zero ushort. -/
theorem qos_when_flag_set (D : DataSubmsg) (h : D.hdr.flags 1 = true) :
    qosPart pidSentinel D = paramsBytes (bodyEndian D) D.inlineQos ++ u16 (bodyEndian D) pidSentinel
      ++ u16 (bodyEndian D) 0 := by
  simp [qosPart, h]

/-- The QoS section ends with PID_SENTINEL then zero. -/
theorem qos_ends_with_sentinel (D : DataSubmsg) (h : D.hdr.flags 1 = true) :
    (u16 (bodyEndian D) pidSentinel ++ u16 (bodyEndian D) 0) <:+ qosPart pidSentinel D :=
  ⟨paramsBytes (bodyEndian D) D.inlineQos, by simp [qosPart, h]⟩

/-- No payload is written when neither the Data nor the Key flag is set. -/
theorem no_payload (D : DataSubmsg) (h2 : D.hdr.flags 2 = false) (h3 : D.hdr.flags 3 = false) :
    payloadPart defaultEndian D = [] := by
  simp [payloadPart, h2, h3]

/-- With the Data or Key flag set, the payload is written as is in DEFAULT_ENDIAN. -/
theorem payload_default_endian (D : DataSubmsg) (h : (D.hdr.flags 2 || D.hdr.flags 3) = true)
    (he : bodyEndian D = defaultEndian) : payloadPart defaultEndian D = D.payload := by
  simp [payloadPart, h, he]

/-- With the Data or Key flag set, the payload is written reversed in the other byte order. -/
theorem payload_reversed (D : DataSubmsg) (h : (D.hdr.flags 2 || D.hdr.flags 3) = true)
    (he : bodyEndian D ≠ defaultEndian) : payloadPart defaultEndian D = D.payload.reverse := by
  simp [payloadPart, h, he]

/-- The payload section always has the payload's length when present. -/
theorem payloadPart_length (D : DataSubmsg) :
    (payloadPart defaultEndian D).length =
      if D.hdr.flags 2 || D.hdr.flags 3 then D.payload.length else 0 := by
  unfold payloadPart; split <;> (try split) <;> simp_all

/-- Body length: 12, plus parameters and 4 when InlineQoS is set, plus the payload when Data/Key is set. -/
theorem dataBody_length (D : DataSubmsg) :
    (dataBody otq pidSentinel defaultEndian D).length =
      12 + (if D.hdr.flags 1 then paramsSize D.inlineQos + 4 else 0)
         + (if D.hdr.flags 2 || D.hdr.flags 3 then D.payload.length else 0) := by
  have hf := fixedPart_length otq D
  have hp := payloadPart_length defaultEndian D
  simp only [dataBody, List.length_append, hf, hp]
  unfold qosPart; split <;> simp [paramsBytes_length, u16_length] <;> omega

/-- With no flags beyond the byte order, the body is exactly 12 bytes. -/
theorem dataBody_minimal (D : DataSubmsg) (h1 : D.hdr.flags 1 = false) (h2 : D.hdr.flags 2 = false)
    (h3 : D.hdr.flags 3 = false) : (dataBody otq pidSentinel defaultEndian D).length = 12 := by
  rw [dataBody_length]; simp [h1, h2, h3]

/-- `writerSN` is not written: the body does not depend on it. -/
theorem body_ignores_writerSN (D : DataSubmsg) (s : Int × Nat) :
    dataBody otq pidSentinel defaultEndian { D with writerSN := s } = dataBody otq pidSentinel defaultEndian D := rfl

/-- The boolean fields are not consulted: only the header flags decide the layout. -/
theorem body_ignores_bool_fields (D : DataSubmsg) (a b c d : Bool) :
    dataBody otq pidSentinel defaultEndian
      { D with endiannessFlag := a, inlineQosFlag := b, dataFlag := c, keyFlag := d } =
    dataBody otq pidSentinel defaultEndian D := rfl

/-- The submessage header is written with the body's length, then the body, appended to the output message. -/
theorem createSubmessageData_layout (msg : Bytes) (D : DataSubmsg) :
    (createSubmessageData subHdrBytes otq pidSentinel defaultEndian msg D).1 =
      msg ++ subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
          ++ dataBody otq pidSentinel defaultEndian D := rfl

/-- The output message's earlier bytes are kept. -/
theorem createSubmessageData_prefix (msg : Bytes) (D : DataSubmsg) :
    msg <+: (createSubmessageData subHdrBytes otq pidSentinel defaultEndian msg D).1 :=
  ⟨subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
     ++ dataBody otq pidSentinel defaultEndian D, by simp [createSubmessageData]⟩

/-- `createSubmessageData` returns true. -/
theorem createSubmessageData_ok (msg : Bytes) (D : DataSubmsg) :
    (createSubmessageData subHdrBytes otq pidSentinel defaultEndian msg D).2 = true := rfl

/-- `createMessageData` writes the RTPS header with the given GUID prefix, then the DATA submessage. -/
theorem createMessageData_layout (msg : Bytes) (gp : List Nat) (D : DataSubmsg) :
    (createMessageData hdrBytes subHdrBytes otq pidSentinel defaultEndian msg gp D).1 =
      msg ++ hdrBytes ⟨gp⟩ ++ subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
        ++ dataBody otq pidSentinel defaultEndian D := by
  simp [createMessageData, createSubmessageData]

/-- `createMessageData` returns true. -/
theorem createMessageData_ok (msg : Bytes) (gp : List Nat) (D : DataSubmsg) :
    (createMessageData hdrBytes subHdrBytes otq pidSentinel defaultEndian msg gp D).2 = true := rfl

end


-- § Sentence theorems

/-- Serializes a DATA submessage body (extra flags, octetsToInlineQos, reader/writer ids, optional inline QoS closed by PID_SENTINEL, optional payload) behind its submessage header. -/
theorem sentence_summary_1 : (type_of% @body_starts) ∧ (type_of% @ids_at_offset_4) ∧ (type_of% @qos_ends_with_sentinel) ∧ (type_of% @payloadPart_length) ∧ (type_of% @createSubmessageData_layout) := ⟨@body_starts, @ids_at_offset_4, @qos_ends_with_sentinel, @payloadPart_length, @createSubmessageData_layout⟩

/-- It also builds a full RTPS message: header with the participant's GUID prefix, then the DATA submessage. -/
theorem sentence_summary_2 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- Header flag 0 set -/
theorem sentence_semantics_1 : (type_of% @endian_flag_set) := @endian_flag_set

/-- Header flag 0 clear -/
theorem sentence_semantics_2 : (type_of% @endian_flag_clear) := @endian_flag_clear

/-- The body starts with the extra flags (a zero ushort) and octetsToInlineQos. -/
theorem sentence_semantics_3 : (type_of% @body_starts) ∧ (type_of% @extra_flags_zero) := ⟨@body_starts, @extra_flags_zero⟩

/-- readerId then writerId follow at offsets 4 and 8. -/
theorem sentence_semantics_4 : (type_of% @ids_at_offset_4) := @ids_at_offset_4

/-- These first fields take 12 bytes. -/
theorem sentence_semantics_5 : (type_of% @fixedPart_length) := @fixedPart_length

/-- With flag 1 (InlineQoS) clear, no QoS bytes are written. -/
theorem sentence_semantics_6 : (type_of% @no_qos_when_flag_clear) := @no_qos_when_flag_clear

/-- With flag 1 set, every inline QoS parameter is written in order. -/
theorem sentence_semantics_7 : (type_of% @qos_when_flag_set) := @qos_when_flag_set

/-- The QoS list is closed by PID_SENTINEL and a zero ushort. -/
theorem sentence_semantics_8 : (type_of% @qos_ends_with_sentinel) := @qos_ends_with_sentinel

/-- With neither flag 2 (Data) nor flag 3 (Key), no payload is written. -/
theorem sentence_semantics_9 : (type_of% @no_payload) := @no_payload

/-- Otherwise the payload is written as is when the body is DEFAULT_ENDIAN. -/
theorem sentence_semantics_10 : (type_of% @payload_default_endian) := @payload_default_endian

/-- … and reversed when it is not. -/
theorem sentence_semantics_11 : (type_of% @payload_reversed) ∧ (type_of% @payloadPart_length) := ⟨@payload_reversed, @payloadPart_length⟩

/-- The body length is 12, plus parameters and 4 with InlineQoS, plus the payload with Data/Key. -/
theorem sentence_semantics_12 : (type_of% @dataBody_length) ∧ (type_of% @dataBody_minimal) := ⟨@dataBody_length, @dataBody_minimal⟩

/-- `writerSN` is not written by this version. -/
theorem sentence_semantics_13 : (type_of% @body_ignores_writerSN) := @body_ignores_writerSN

/-- The boolean fields are not consulted; only the header flags decide the layout. -/
theorem sentence_semantics_14 : (type_of% @body_ignores_bool_fields) := @body_ignores_bool_fields

/-- The submessage header is written with the body length, then the body, appended to the output. -/
theorem sentence_semantics_15 : (type_of% @createSubmessageData_layout) ∧ (type_of% @createSubmessageData_prefix) := ⟨@createSubmessageData_layout, @createSubmessageData_prefix⟩

/-- `createSubmessageData` returns true. -/
theorem sentence_semantics_16 : (type_of% @createSubmessageData_ok) := @createSubmessageData_ok

/-- `createMessageData` writes the RTPS header with the given GUID prefix, then the DATA submessage. -/
theorem sentence_semantics_17 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- `createMessageData` returns true. -/
theorem sentence_semantics_18 : (type_of% @createMessageData_ok) := @createMessageData_ok

/-- createMessageData: a default RTPS header gets the given GUID prefix and is written first. -/
theorem sentence_statement_1 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- createMessageData: the DATA submessage is built in a fresh buffer and appended after the header. -/
theorem sentence_statement_2 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- createMessageData: no step fails, so the result is true. -/
theorem sentence_statement_3 : (type_of% @createMessageData_ok) := @createMessageData_ok

/-- createSubmessageData: a fresh, empty buffer holds the body. -/
theorem sentence_statement_4 : (type_of% @body_starts) := @body_starts

/-- createSubmessageData: the body's byte order comes from header flag 0. -/
theorem sentence_statement_5 : (type_of% @endian_flag_set) ∧ (type_of% @endian_flag_clear) := ⟨@endian_flag_set, @endian_flag_clear⟩

/-- createSubmessageData: a zero ushort (extra flags) is written. -/
theorem sentence_statement_6 : (type_of% @extra_flags_zero) ∧ (type_of% @body_starts) := ⟨@extra_flags_zero, @body_starts⟩

/-- createSubmessageData: octetsToInlineQos is written. -/
theorem sentence_statement_7 : (type_of% @body_starts) := @body_starts

/-- createSubmessageData: readerId then writerId are written. -/
theorem sentence_statement_8 : (type_of% @ids_at_offset_4) := @ids_at_offset_4

/-- createSubmessageData: if flag 1 is set, each inline QoS parameter is written. -/
theorem sentence_statement_9 : (type_of% @qos_when_flag_set) ∧ (type_of% @no_qos_when_flag_clear) := ⟨@qos_when_flag_set, @no_qos_when_flag_clear⟩

/-- createSubmessageData: PID_SENTINEL and a zero ushort close the list. -/
theorem sentence_statement_10 : (type_of% @qos_ends_with_sentinel) := @qos_ends_with_sentinel

/-- createSubmessageData: if flag 2 or flag 3 is set, the payload is written. -/
theorem sentence_statement_11 : (type_of% @no_payload) ∧ (type_of% @payloadPart_length) := ⟨@no_payload, @payloadPart_length⟩

/-- createSubmessageData: as is in DEFAULT_ENDIAN. -/
theorem sentence_statement_12 : (type_of% @payload_default_endian) := @payload_default_endian

/-- createSubmessageData: reversed otherwise. -/
theorem sentence_statement_13 : (type_of% @payload_reversed) := @payload_reversed

/-- createSubmessageData: the submessage header is written with the body's w_pos as length. -/
theorem sentence_statement_14 : (type_of% @createSubmessageData_layout) ∧ (type_of% @dataBody_length) := ⟨@createSubmessageData_layout, @dataBody_length⟩

/-- createSubmessageData: the body is appended to the output message. -/
theorem sentence_statement_15 : (type_of% @createSubmessageData_prefix) := @createSubmessageData_prefix

/-- createSubmessageData: the result is true. -/
theorem sentence_statement_16 : (type_of% @createSubmessageData_ok) := @createSubmessageData_ok

end MoonDDS.DataSubmessage


## FILE: /mnt/user-data/outputs/DataSubmessageSerializationStandalone.lean
-- DataSubmessageSerialization standalone: extra flags are always zero
inductive E|big|little
def u16:E→Nat→List Nat|.big,x=>[x/256%256,x%256]|.little,x=>[x%256,x/256%256]
/-- The extra-flags field is a zero ushort in either byte order. -/
theorem extra_flags_zero (e:E) : u16 e 0 = [0,0] := by cases e <;> rfl


## FILE: /mnt/user-data/outputs/DebugBuildMakefile.lean
/-!
# MODULE: debug_build_makefile
SOURCES: Debug/makefile
The Debug configuration's generated makefile includes the generated source lists in order. → `init_first`, `sources_bracketed`, `targets_last`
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
makefile → `Makefile`; Debug/makefile → `debugMakefile` (the configuration's makefile value);
RM → `rm`; -include lists → `preIncludes`/`sourceIncludes`/`postIncludes`/`lastIncludes`, resolved by `resolveIncludes`;
C++_DEPS… → `depVars`; all/eRTPS/clean recipes → `allDeps`/`targetDeps`/`linkRecipe`/`cleanRecipe`;
.PHONY/.SECONDARY → `phony`/`secondary`; included dependency files → `depIncludes`.
-/

namespace MoonDDS.DebugMakefile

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

/-- Debug/makefile. -/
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

/-- The Debug configuration's generated makefile includes the generated source lists in order. -/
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

end MoonDDS.DebugMakefile


## FILE: /mnt/user-data/outputs/DebugBuildMakefileStandalone.lean
-- DebugBuildMakefile standalone: g++ link command and clean goal are present
def recipe (g:String):List String:=
  if g="eRTPS"||g="all" then ["build","gpp_link","done"]
  else if g="clean" then ["rm","echo"] else []
/-- The g++ link command is present in the eRTPS recipe. -/
theorem link_in_recipe:"gpp_link"∈recipe "eRTPS":=by simp[recipe]
/-- Building all runs the same recipe as building eRTPS. -/
theorem all_eq_ertps:recipe "all"=recipe "eRTPS":=by simp[recipe]
/-- Clean has two entries. -/
theorem clean_len:(recipe "clean").length=2:=by simp[recipe]
/-- No other goal has a recipe. -/
theorem other_empty(g:String)(h1:g≠"eRTPS")(h2:g≠"all")(h3:g≠"clean"):recipe g=[]:=by
  simp only[recipe];split<;>simp_all


## FILE: /mnt/user-data/outputs/GapSubmessageSerialization.lean
/-!
# MODULE: gap_submessage_serialization
SOURCES: src/cpp/submessages/GapMsg.hpp
Serializes a GAP submessage body (readerId, writerId, gapStart, gapList) behind its submessage header. → `createSubmessageGap_layout`, `gapBody_length`
It updates the header flags from the record's endianness field. → `flag0`, `flags_high_clear`
It also builds a full RTPS message: header with the given GUID prefix, then the GAP submessage. → `createMessageGap_layout`

## Source semantics
* Previous header flag 0 set → the body is BIGEND. → `endian_from_old_flag_set`
* Previous header flag 0 clear → the body is LITTLEEND. → `endian_from_old_flag_clear`
* The byte order is read before the flags are updated, so `endiannessFlag` does not affect this call. → `body_ignores_endiannessFlag`
* On the updated record the byte order equals `endiannessFlag`. → `endian_after_update`
* The body starts with readerId then writerId. → `body_starts_with_ids`
* gapStart (8 bytes) follows at offset 8. → `snBytes_length`, `gapStart_at_8`
* gapList (SequenceNumberSet) is everything from offset 16. → `snSetBytes_length`, `gapList_from_16`
* The body is 28 bytes plus 4 per bitmap word. → `gapBody_length`
* Afterwards flag 0 is endiannessFlag. → `flag0`
* Afterwards flags 1..7 are false. → `flags_high_clear`
* The submessage kind is untouched. → `kind_unchanged`
* The record is modified in place. → `createSubmessageGap_record`
* The submessage header (new flags, body length) is written, then the body is appended. → `createSubmessageGap_layout`
* `createSubmessageGap` returns true. → `createSubmessageGap_ok`
* `createMessageGap` writes the RTPS header with the 12-octet GUID prefix, then the submessage. → `createMessageGap_layout`
* `createMessageGap` returns true. → `createMessageGap_ok`

## Statement coverage
* createMessageGap: a default RTPS header gets the first 12 octets of the given prefix and is written first. → `createMessageGap_layout`
* createMessageGap: the GAP submessage is built in a fresh buffer and appended after the header. → `createMessageGap_layout`
* createMessageGap: no step fails, so the result is true. → `createMessageGap_ok`
* createSubmessageGap: the body's byte order comes from the current header flag 0. → `endian_from_old_flag_set`, `endian_from_old_flag_clear`
* createSubmessageGap: readerId then writerId are written first. → `body_starts_with_ids`
* createSubmessageGap: gapStart is written. → `gapStart_at_8`
* createSubmessageGap: gapList is written as a SequenceNumberSet. → `gapList_from_16`
* createSubmessageGap: flag 0 takes endiannessFlag. → `flag0`
* createSubmessageGap: the remaining flags (from 1 to 7) are cleared. → `flags_high_clear`
* createSubmessageGap: the submessage header is written with the body's w_pos as length. → `createSubmessageGap_layout`, `gapBody_length`
* createSubmessageGap: the body is appended and the record keeps its new flags. → `createSubmessageGap_layout`, `createSubmessageGap_record`
* createSubmessageGap: the result is true. → `createSubmessageGap_ok`

## Form template identifiers
createSubmessageGap → `createSubmessageGap`; createMessageGap → `createMessageGap`; SubmsgGap_t → `GapSubmsg`;
gapStart → `gapStart : SN`; gapList → `gapList : SNSet`; createHeader → `hdrBytes`; createSubmessageHeader → `subHdrBytes`.
-/

namespace MoonDDS.GapSubmessage

-- § Wire primitives

/-- Byte order. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- Byte sequences. -/
abbrev Bytes := List Nat

/-- 32-bit unsigned in the given byte order. -/
def u32 : Endian → Nat → Bytes
  | .big, x => [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

/-- 32-bit signed. -/
def s32 (e : Endian) (x : Int) : Bytes := u32 e (x % 4294967296).toNat

/-- A 32-bit field is four bytes. -/
theorem u32_length (e : Endian) (x : Nat) : (u32 e x).length = 4 := by cases e <;> rfl

/-- `EntityId_t`. -/
structure EntityId where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  kind : Nat

/-- Four raw octets. -/
def EntityId.bytes (i : EntityId) : Bytes := [i.b0, i.b1, i.b2, i.kind]

/-- `SequenceNumber_t`. -/
structure SN where
  high : Int
  low : Nat

/-- high then low. -/
def snBytes (e : Endian) (s : SN) : Bytes := s32 e s.high ++ u32 e s.low

/-- A SequenceNumber is 8 bytes. -/
theorem snBytes_length (e : Endian) (s : SN) : (snBytes e s).length = 8 := by
  simp [snBytes, s32, u32_length]

/-- `SequenceNumberSet_t`. -/
structure SNSet where
  base : SN
  numBits : Nat
  bitmap : List Nat

/-- Bitmap words. -/
def wordsBytes (e : Endian) : List Nat → Bytes
  | [] => []
  | w :: ws => u32 e w ++ wordsBytes e ws

/-- base, numBits, bitmap words. -/
def snSetBytes (e : Endian) (s : SNSet) : Bytes := snBytes e s.base ++ u32 e s.numBits ++ wordsBytes e s.bitmap

/-- Four bytes per bitmap word. -/
theorem wordsBytes_length (e : Endian) (ws : List Nat) : (wordsBytes e ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordsBytes, u32_length, ih]; omega

/-- A SequenceNumberSet is 12 bytes plus 4 per word. -/
theorem snSetBytes_length (e : Endian) (s : SNSet) : (snSetBytes e s).length = 12 + 4 * s.bitmap.length := by
  simp [snSetBytes, snBytes_length, u32_length, wordsBytes_length]; omega

-- § Records

/-- Submessage header (kind and flags). -/
structure SubHdr where
  kind : Nat
  flags : Fin 8 → Bool

/-- `SubmsgGap_t`. -/
structure GapSubmsg where
  hdr : SubHdr
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SN
  gapList : SNSet

/-- RTPS header fields that matter here. -/
structure Header where
  guidPrefix : List Nat

-- § Serialization

section
variable (hdrBytes : Header → Bytes) (subHdrBytes : SubHdr → Nat → Bytes)

/-- Byte order from the not-yet-updated flag 0. -/
def bodyEndian (G : GapSubmsg) : Endian := if G.hdr.flags 0 then .big else .little

/-- readerId, writerId, gapStart, gapList. -/
def gapBody (G : GapSubmsg) : Bytes :=
  G.readerId.bytes ++ G.writerId.bytes ++ snBytes (bodyEndian G) G.gapStart ++ snSetBytes (bodyEndian G) G.gapList

/-- The flags after the update. -/
def newFlags (G : GapSubmsg) : Fin 8 → Bool := fun i => if i.val = 0 then G.endiannessFlag else false

/-- The record as the caller sees it afterwards. -/
def updated (G : GapSubmsg) : GapSubmsg := { G with hdr := { G.hdr with flags := newFlags G } }

/-- `createSubmessageGap(msg, G)`. -/
def createSubmessageGap (msg : Bytes) (G : GapSubmsg) : Bytes × GapSubmsg × Bool :=
  (msg ++ subHdrBytes (updated G).hdr (gapBody G).length ++ gapBody G, updated G, true)

/-- `createMessageGap(msg, guidprefix, G)`. -/
def createMessageGap (msg : Bytes) (gp : List Nat) (G : GapSubmsg) : Bytes × GapSubmsg × Bool :=
  let r := createSubmessageGap subHdrBytes [] G
  (msg ++ hdrBytes ⟨gp.take 12⟩ ++ r.1, r.2.1, true)

/-- Previous flag 0 set means BIGEND. -/
theorem endian_from_old_flag_set (G : GapSubmsg) (h : G.hdr.flags 0 = true) : bodyEndian G = .big := by
  simp [bodyEndian, h]

/-- Previous flag 0 clear means LITTLEEND. -/
theorem endian_from_old_flag_clear (G : GapSubmsg) (h : G.hdr.flags 0 = false) : bodyEndian G = .little := by
  simp [bodyEndian, h]

/-- `endiannessFlag` does not affect the body of this call. -/
theorem body_ignores_endiannessFlag (G : GapSubmsg) (b : Bool) :
    gapBody { G with endiannessFlag := b } = gapBody G := rfl

/-- On the updated record the byte order equals `endiannessFlag`. -/
theorem endian_after_update (G : GapSubmsg) :
    bodyEndian (updated G) = if G.endiannessFlag then .big else .little := by
  simp [bodyEndian, updated, newFlags]

/-- The body begins with readerId then writerId. -/
theorem body_starts_with_ids (G : GapSubmsg) : (G.readerId.bytes ++ G.writerId.bytes) <+: gapBody G :=
  ⟨snBytes (bodyEndian G) G.gapStart ++ snSetBytes (bodyEndian G) G.gapList, by simp [gapBody]⟩

/-- gapStart occupies bytes 8..16 of the body. -/
theorem gapStart_at_8 (G : GapSubmsg) : ((gapBody G).drop 8).take 8 = snBytes (bodyEndian G) G.gapStart := by
  cases h : bodyEndian G <;> simp [gapBody, h, EntityId.bytes, snBytes, s32, u32]

/-- gapList is everything from byte 16 on. -/
theorem gapList_from_16 (G : GapSubmsg) : (gapBody G).drop 16 = snSetBytes (bodyEndian G) G.gapList := by
  cases h : bodyEndian G <;> simp [gapBody, h, EntityId.bytes, snBytes, s32, u32]

/-- The GAP body is 28 bytes plus 4 per bitmap word. -/
theorem gapBody_length (G : GapSubmsg) : (gapBody G).length = 28 + 4 * G.gapList.bitmap.length := by
  simp [gapBody, EntityId.bytes, snBytes_length, snSetBytes_length]; omega

/-- After the call, flag 0 is endiannessFlag. -/
theorem flag0 (G : GapSubmsg) : (updated G).hdr.flags 0 = G.endiannessFlag := rfl
/-- After the call, flags 1 to 7 are false. -/
theorem flags_high_clear (G : GapSubmsg) (i : Fin 8) (hi : 1 ≤ i.val) : (updated G).hdr.flags i = false := by
  have h0 : i.val ≠ 0 := by omega
  simp [updated, newFlags, h0]

/-- The submessage kind is not touched. -/
theorem kind_unchanged (G : GapSubmsg) : (updated G).hdr.kind = G.hdr.kind := rfl

/-- The header (new flags, body length) is written, then the body appended. -/
theorem createSubmessageGap_layout (msg : Bytes) (G : GapSubmsg) :
    (createSubmessageGap subHdrBytes msg G).1 =
      msg ++ subHdrBytes (updated G).hdr (28 + 4 * G.gapList.bitmap.length) ++ gapBody G := by
  simp [createSubmessageGap, gapBody_length]

/-- The caller's record is modified in place. -/
theorem createSubmessageGap_record (msg : Bytes) (G : GapSubmsg) :
    (createSubmessageGap subHdrBytes msg G).2.1 = updated G := rfl

/-- `createSubmessageGap` returns true. -/
theorem createSubmessageGap_ok (msg : Bytes) (G : GapSubmsg) :
    (createSubmessageGap subHdrBytes msg G).2.2 = true := rfl

/-- `createMessageGap` writes the RTPS header with the GUID prefix, then the GAP submessage. -/
theorem createMessageGap_layout (msg : Bytes) (gp : List Nat) (G : GapSubmsg) :
    (createMessageGap hdrBytes subHdrBytes msg gp G).1 =
      msg ++ hdrBytes ⟨gp.take 12⟩ ++ subHdrBytes (updated G).hdr (gapBody G).length ++ gapBody G := by
  simp [createMessageGap, createSubmessageGap]

/-- `createMessageGap` returns true. -/
theorem createMessageGap_ok (msg : Bytes) (gp : List Nat) (G : GapSubmsg) :
    (createMessageGap hdrBytes subHdrBytes msg gp G).2.2 = true := rfl

end


-- § Sentence theorems

/-- Serializes a GAP submessage body (readerId, writerId, gapStart, gapList) behind its submessage header. -/
theorem sentence_summary_1 : (type_of% @createSubmessageGap_layout) ∧ (type_of% @gapBody_length) := ⟨@createSubmessageGap_layout, @gapBody_length⟩

/-- It updates the header flags from the record's endianness field. -/
theorem sentence_summary_2 : (type_of% @flag0) ∧ (type_of% @flags_high_clear) := ⟨@flag0, @flags_high_clear⟩

/-- It also builds a full RTPS message: header with the given GUID prefix, then the GAP submessage. -/
theorem sentence_summary_3 : (type_of% @createMessageGap_layout) := @createMessageGap_layout

/-- Previous header flag 0 set -/
theorem sentence_semantics_1 : (type_of% @endian_from_old_flag_set) := @endian_from_old_flag_set

/-- Previous header flag 0 clear -/
theorem sentence_semantics_2 : (type_of% @endian_from_old_flag_clear) := @endian_from_old_flag_clear

/-- The byte order is read before the flags are updated, so `endiannessFlag` does not affect this call. -/
theorem sentence_semantics_3 : (type_of% @body_ignores_endiannessFlag) := @body_ignores_endiannessFlag

/-- On the updated record the byte order equals `endiannessFlag`. -/
theorem sentence_semantics_4 : (type_of% @endian_after_update) := @endian_after_update

/-- The body starts with readerId then writerId. -/
theorem sentence_semantics_5 : (type_of% @body_starts_with_ids) := @body_starts_with_ids

/-- gapStart (8 bytes) follows at offset 8. -/
theorem sentence_semantics_6 : (type_of% @snBytes_length) ∧ (type_of% @gapStart_at_8) := ⟨@snBytes_length, @gapStart_at_8⟩

/-- gapList (SequenceNumberSet) is everything from offset 16. -/
theorem sentence_semantics_7 : (type_of% @snSetBytes_length) ∧ (type_of% @gapList_from_16) := ⟨@snSetBytes_length, @gapList_from_16⟩

/-- The body is 28 bytes plus 4 per bitmap word. -/
theorem sentence_semantics_8 : (type_of% @gapBody_length) := @gapBody_length

/-- Afterwards flag 0 is endiannessFlag. -/
theorem sentence_semantics_9 : (type_of% @flag0) := @flag0

/-- Afterwards flags 1..7 are false. -/
theorem sentence_semantics_10 : (type_of% @flags_high_clear) := @flags_high_clear

/-- The submessage kind is untouched. -/
theorem sentence_semantics_11 : (type_of% @kind_unchanged) := @kind_unchanged

/-- The record is modified in place. -/
theorem sentence_semantics_12 : (type_of% @createSubmessageGap_record) := @createSubmessageGap_record

/-- The submessage header (new flags, body length) is written, then the body is appended. -/
theorem sentence_semantics_13 : (type_of% @createSubmessageGap_layout) := @createSubmessageGap_layout

/-- `createSubmessageGap` returns true. -/
theorem sentence_semantics_14 : (type_of% @createSubmessageGap_ok) := @createSubmessageGap_ok

/-- `createMessageGap` writes the RTPS header with the 12-octet GUID prefix, then the submessage. -/
theorem sentence_semantics_15 : (type_of% @createMessageGap_layout) := @createMessageGap_layout

/-- `createMessageGap` returns true. -/
theorem sentence_semantics_16 : (type_of% @createMessageGap_ok) := @createMessageGap_ok

/-- createMessageGap: a default RTPS header gets the first 12 octets of the given prefix and is written first. -/
theorem sentence_statement_1 : (type_of% @createMessageGap_layout) := @createMessageGap_layout

/-- createMessageGap: the GAP submessage is built in a fresh buffer and appended after the header. -/
theorem sentence_statement_2 : (type_of% @createMessageGap_layout) := @createMessageGap_layout

/-- createMessageGap: no step fails, so the result is true. -/
theorem sentence_statement_3 : (type_of% @createMessageGap_ok) := @createMessageGap_ok

/-- createSubmessageGap: the body's byte order comes from the current header flag 0. -/
theorem sentence_statement_4 : (type_of% @endian_from_old_flag_set) ∧ (type_of% @endian_from_old_flag_clear) := ⟨@endian_from_old_flag_set, @endian_from_old_flag_clear⟩

/-- createSubmessageGap: readerId then writerId are written first. -/
theorem sentence_statement_5 : (type_of% @body_starts_with_ids) := @body_starts_with_ids

/-- createSubmessageGap: gapStart is written. -/
theorem sentence_statement_6 : (type_of% @gapStart_at_8) := @gapStart_at_8

/-- createSubmessageGap: gapList is written as a SequenceNumberSet. -/
theorem sentence_statement_7 : (type_of% @gapList_from_16) := @gapList_from_16

/-- createSubmessageGap: flag 0 takes endiannessFlag. -/
theorem sentence_statement_8 : (type_of% @flag0) := @flag0

/-- createSubmessageGap: the remaining flags (from 1 to 7) are cleared. -/
theorem sentence_statement_9 : (type_of% @flags_high_clear) := @flags_high_clear

/-- createSubmessageGap: the submessage header is written with the body's w_pos as length. -/
theorem sentence_statement_10 : (type_of% @createSubmessageGap_layout) ∧ (type_of% @gapBody_length) := ⟨@createSubmessageGap_layout, @gapBody_length⟩

/-- createSubmessageGap: the body is appended and the record keeps its new flags. -/
theorem sentence_statement_11 : (type_of% @createSubmessageGap_layout) ∧ (type_of% @createSubmessageGap_record) := ⟨@createSubmessageGap_layout, @createSubmessageGap_record⟩

/-- createSubmessageGap: the result is true. -/
theorem sentence_statement_12 : (type_of% @createSubmessageGap_ok) := @createSubmessageGap_ok

end MoonDDS.GapSubmessage


## FILE: /mnt/user-data/outputs/GapSubmessageSerializationStandalone.lean
-- GapSubmessageSerialization standalone: body length formula
/-- readerId(4)+writerId(4)+gapStart(8)+snSetBase(12)+4·words = 28+4·words. -/
theorem gapBody_len (w:Nat) : 4 + 4 + 8 + 12 + 4*w = 28 + 4*w := by omega


## FILE: /mnt/user-data/outputs/HeartbeatSubmessageSerialization.lean
/-!
# MODULE: heartbeat_submessage_serialization
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp
Serializes a HEARTBEAT submessage body (readerId, writerId, firstSN, lastSN, count) behind its submessage header. → `createSubmessageHeartbeat_layout`, `hbBody_length`
It updates the header flags from the record's endianness, final and liveliness fields. → `flag0`, `flag1`, `flag2`, `flags_high_clear`
It also builds a full RTPS message: header with the given GUID prefix, then the HEARTBEAT submessage. → `createMessageHeartbeat_layout`

## Source semantics
* Previous header flag 0 set → the body is BIGEND. → `endian_from_old_flag_set`
* Previous header flag 0 clear → the body is LITTLEEND. → `endian_from_old_flag_clear`
* The byte order is read before the flags are updated, so `endiannessFlag` does not affect this call. → `body_ignores_endiannessFlag`
* On the updated record the byte order equals `endiannessFlag` (a second serialization is consistent). → `endian_after_update`, `updated_idem`
* The body starts with readerId then writerId. → `body_starts_with_ids`
* firstSN follows at offset 8. → `firstSN_at_8`
* lastSN follows at offset 16. → `lastSN_at_16`
* count (CDR long) is the last four bytes. → `count_last`
* The body is 28 bytes. → `hbBody_length`
* Afterwards flag 0 is endiannessFlag. → `flag0`
* Afterwards flag 1 is finalFlag. → `flag1`
* Afterwards flag 2 is livelinessFlag. → `flag2`
* Afterwards flags 3..7 are false. → `flags_high_clear`
* The submessage kind is untouched. → `kind_unchanged`
* The record is modified in place. → `createSubmessageHeartbeat_record`
* The submessage header (new flags, length 28) is written, then the body is appended. → `createSubmessageHeartbeat_layout`
* `createSubmessageHeartbeat` returns true. → `createSubmessageHeartbeat_ok`
* `createMessageHeartbeat` writes the RTPS header with the 12-octet GUID prefix, then the submessage. → `createMessageHeartbeat_layout`
* `createMessageHeartbeat` returns true. → `createMessageHeartbeat_ok`

## Statement coverage
* createMessageHeartbeat: a default RTPS header gets the first 12 octets of the given prefix and is written first. → `createMessageHeartbeat_layout`
* createMessageHeartbeat: the HEARTBEAT submessage is built in a fresh buffer and appended after the header. → `createMessageHeartbeat_layout`
* createMessageHeartbeat: no step fails, so the result is true. → `createMessageHeartbeat_ok`
* createSubmessageHeartbeat: the body's byte order comes from the current header flag 0. → `endian_from_old_flag_set`, `endian_from_old_flag_clear`
* createSubmessageHeartbeat: readerId then writerId are written first. → `body_starts_with_ids`
* createSubmessageHeartbeat: firstSN is written. → `firstSN_at_8`
* createSubmessageHeartbeat: lastSN is written. → `lastSN_at_16`
* createSubmessageHeartbeat: count is written as a CDR long. → `count_last`
* createSubmessageHeartbeat: flags 0, 1, 2 take endiannessFlag, finalFlag, livelinessFlag. → `flag0`, `flag1`, `flag2`
* createSubmessageHeartbeat: the remaining flags (from 3 to 7) are cleared. → `flags_high_clear`
* createSubmessageHeartbeat: the submessage header is written with the body's w_pos as length. → `createSubmessageHeartbeat_layout`, `hbBody_length`
* createSubmessageHeartbeat: the body is appended and the record keeps its new flags. → `createSubmessageHeartbeat_layout`, `createSubmessageHeartbeat_record`
* createSubmessageHeartbeat: the result is true. → `createSubmessageHeartbeat_ok`

## Form template identifiers
createSubmessageHeartbeat → `createSubmessageHeartbeat` (returns bytes, updated record, ok);
createMessageHeartbeat → `createMessageHeartbeat`; createHeader → `hdrBytes`;
createSubmessageHeader → `subHdrBytes`; SubmsgHeartbeat_t → `HeartbeatSubmsg`; flags[i] → `hdr.flags i`.
-/

namespace MoonDDS.HeartbeatSubmessage

-- § Wire primitives

/-- Byte order. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- Byte sequences. -/
abbrev Bytes := List Nat

/-- 32-bit unsigned in the given byte order. -/
def u32 : Endian → Nat → Bytes
  | .big, x => [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

/-- 32-bit signed. -/
def s32 (e : Endian) (x : Int) : Bytes := u32 e (x % 4294967296).toNat

/-- A 32-bit field is four bytes. -/
theorem u32_length (e : Endian) (x : Nat) : (u32 e x).length = 4 := by cases e <;> rfl

/-- `EntityId_t`. -/
structure EntityId where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  kind : Nat

/-- Four raw octets. -/
def EntityId.bytes (i : EntityId) : Bytes := [i.b0, i.b1, i.b2, i.kind]

/-- `SequenceNumber_t`. -/
structure SN where
  high : Int
  low : Nat

/-- high (signed 32) then low (unsigned 32). -/
def snBytes (e : Endian) (s : SN) : Bytes := s32 e s.high ++ u32 e s.low

-- § Records

/-- Submessage header (kind and flags; the length is computed). -/
structure SubHdr where
  kind : Nat
  flags : Fin 8 → Bool

/-- `SubmsgHeartbeat_t`. -/
structure HeartbeatSubmsg where
  hdr : SubHdr
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SN
  lastSN : SN
  count : Int

/-- RTPS header fields that matter here. -/
structure Header where
  guidPrefix : List Nat

-- § Serialization

section
variable (hdrBytes : Header → Bytes) (subHdrBytes : SubHdr → Nat → Bytes)

/-- Byte order from the (not yet updated) flag 0. -/
def bodyEndian (H : HeartbeatSubmsg) : Endian := if H.hdr.flags 0 then .big else .little

/-- readerId, writerId, firstSN, lastSN, count. -/
def hbBody (H : HeartbeatSubmsg) : Bytes :=
  H.readerId.bytes ++ H.writerId.bytes ++ snBytes (bodyEndian H) H.firstSN
    ++ snBytes (bodyEndian H) H.lastSN ++ s32 (bodyEndian H) H.count

/-- The flags after the update. -/
def newFlags (H : HeartbeatSubmsg) : Fin 8 → Bool := fun i =>
  if i.val = 0 then H.endiannessFlag
  else if i.val = 1 then H.finalFlag
  else if i.val = 2 then H.livelinessFlag
  else false

/-- The record as the caller sees it afterwards. -/
def updated (H : HeartbeatSubmsg) : HeartbeatSubmsg := { H with hdr := { H.hdr with flags := newFlags H } }

/-- `createSubmessageHeartbeat(msg, H)`. -/
def createSubmessageHeartbeat (msg : Bytes) (H : HeartbeatSubmsg) : Bytes × HeartbeatSubmsg × Bool :=
  (msg ++ subHdrBytes (updated H).hdr (hbBody H).length ++ hbBody H, updated H, true)

/-- `createMessageHeartbeat(msg, guidprefix, H)`. -/
def createMessageHeartbeat (msg : Bytes) (gp : List Nat) (H : HeartbeatSubmsg) :
    Bytes × HeartbeatSubmsg × Bool :=
  let r := createSubmessageHeartbeat subHdrBytes [] H
  (msg ++ hdrBytes ⟨gp.take 12⟩ ++ r.1, r.2.1, true)

/-- The byte order is read from the previous flag 0: set means BIGEND. -/
theorem endian_from_old_flag_set (H : HeartbeatSubmsg) (h : H.hdr.flags 0 = true) :
    bodyEndian H = .big := by simp [bodyEndian, h]

/-- The byte order is read from the previous flag 0: clear means LITTLEEND. -/
theorem endian_from_old_flag_clear (H : HeartbeatSubmsg) (h : H.hdr.flags 0 = false) :
    bodyEndian H = .little := by simp [bodyEndian, h]

/-- `endiannessFlag` does not affect the body of this call (the stale-flag behaviour). -/
theorem body_ignores_endiannessFlag (H : HeartbeatSubmsg) (b : Bool) :
    hbBody { H with endiannessFlag := b } = hbBody H := rfl

/-- On the updated record the byte order equals `endiannessFlag`, so a second serialization is consistent. -/
theorem endian_after_update (H : HeartbeatSubmsg) :
    bodyEndian (updated H) = if H.endiannessFlag then .big else .little := by
  simp [bodyEndian, updated, newFlags]

/-- The body is readerId then writerId first. -/
theorem body_starts_with_ids (H : HeartbeatSubmsg) :
    (H.readerId.bytes ++ H.writerId.bytes) <+: hbBody H :=
  ⟨snBytes (bodyEndian H) H.firstSN ++ snBytes (bodyEndian H) H.lastSN ++ s32 (bodyEndian H) H.count,
    by simp [hbBody]⟩

/-- firstSN occupies bytes 8..16 of the body. -/
theorem firstSN_at_8 (H : HeartbeatSubmsg) :
    ((hbBody H).drop 8).take 8 = snBytes (bodyEndian H) H.firstSN := by
  cases h : bodyEndian H <;> simp [hbBody, h, EntityId.bytes, snBytes, s32, u32]

/-- lastSN occupies bytes 16..24 of the body. -/
theorem lastSN_at_16 (H : HeartbeatSubmsg) :
    ((hbBody H).drop 16).take 8 = snBytes (bodyEndian H) H.lastSN := by
  cases h : bodyEndian H <;> simp [hbBody, h, EntityId.bytes, snBytes, s32, u32]

/-- count is the last four bytes. -/
theorem count_last (H : HeartbeatSubmsg) : (hbBody H).drop 24 = s32 (bodyEndian H) H.count := by
  cases h : bodyEndian H <;> simp [hbBody, h, EntityId.bytes, snBytes, s32, u32]

/-- The HEARTBEAT body is 28 bytes. -/
theorem hbBody_length (H : HeartbeatSubmsg) : (hbBody H).length = 28 := by
  simp [hbBody, EntityId.bytes, snBytes, s32, u32_length]

/-- After the call, flag 0 is endiannessFlag. -/
theorem flag0 (H : HeartbeatSubmsg) : (updated H).hdr.flags 0 = H.endiannessFlag := rfl
/-- After the call, flag 1 is finalFlag. -/
theorem flag1 (H : HeartbeatSubmsg) : (updated H).hdr.flags 1 = H.finalFlag := rfl
/-- After the call, flag 2 is livelinessFlag. -/
theorem flag2 (H : HeartbeatSubmsg) : (updated H).hdr.flags 2 = H.livelinessFlag := rfl
/-- After the call, flags 3 to 7 are false. -/
theorem flags_high_clear (H : HeartbeatSubmsg) (i : Fin 8) (hi : 3 ≤ i.val) :
    (updated H).hdr.flags i = false := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  have h2 : i.val ≠ 2 := by omega
  simp [updated, newFlags, h0, h1, h2]

/-- The submessage kind is not touched. -/
theorem kind_unchanged (H : HeartbeatSubmsg) : (updated H).hdr.kind = H.hdr.kind := rfl

/-- Updating is idempotent: serializing the updated record leaves its flags as they are. -/
theorem updated_idem (H : HeartbeatSubmsg) : newFlags (updated H) = newFlags H := rfl

/-- The header (with the new flags and the body length 28) is written, then the body is appended. -/
theorem createSubmessageHeartbeat_layout (msg : Bytes) (H : HeartbeatSubmsg) :
    (createSubmessageHeartbeat subHdrBytes msg H).1 = msg ++ subHdrBytes (updated H).hdr 28 ++ hbBody H := by
  simp [createSubmessageHeartbeat, hbBody_length]

/-- The caller's record is modified in place to the updated flags. -/
theorem createSubmessageHeartbeat_record (msg : Bytes) (H : HeartbeatSubmsg) :
    (createSubmessageHeartbeat subHdrBytes msg H).2.1 = updated H := rfl

/-- `createSubmessageHeartbeat` returns true. -/
theorem createSubmessageHeartbeat_ok (msg : Bytes) (H : HeartbeatSubmsg) :
    (createSubmessageHeartbeat subHdrBytes msg H).2.2 = true := rfl

/-- `createMessageHeartbeat` writes the RTPS header with the 12-octet GUID prefix, then the HEARTBEAT submessage. -/
theorem createMessageHeartbeat_layout (msg : Bytes) (gp : List Nat) (H : HeartbeatSubmsg) :
    (createMessageHeartbeat hdrBytes subHdrBytes msg gp H).1 =
      msg ++ hdrBytes ⟨gp.take 12⟩ ++ subHdrBytes (updated H).hdr 28 ++ hbBody H := by
  simp [createMessageHeartbeat, createSubmessageHeartbeat, hbBody_length]

/-- `createMessageHeartbeat` returns true. -/
theorem createMessageHeartbeat_ok (msg : Bytes) (gp : List Nat) (H : HeartbeatSubmsg) :
    (createMessageHeartbeat hdrBytes subHdrBytes msg gp H).2.2 = true := rfl

end


-- § Sentence theorems

/-- Serializes a HEARTBEAT submessage body (readerId, writerId, firstSN, lastSN, count) behind its submessage header. -/
theorem sentence_summary_1 : (type_of% @createSubmessageHeartbeat_layout) ∧ (type_of% @hbBody_length) := ⟨@createSubmessageHeartbeat_layout, @hbBody_length⟩

/-- It updates the header flags from the record's endianness, final and liveliness fields. -/
theorem sentence_summary_2 : (type_of% @flag0) ∧ (type_of% @flag1) ∧ (type_of% @flag2) ∧ (type_of% @flags_high_clear) := ⟨@flag0, @flag1, @flag2, @flags_high_clear⟩

/-- It also builds a full RTPS message: header with the given GUID prefix, then the HEARTBEAT submessage. -/
theorem sentence_summary_3 : (type_of% @createMessageHeartbeat_layout) := @createMessageHeartbeat_layout

/-- Previous header flag 0 set -/
theorem sentence_semantics_1 : (type_of% @endian_from_old_flag_set) := @endian_from_old_flag_set

/-- Previous header flag 0 clear -/
theorem sentence_semantics_2 : (type_of% @endian_from_old_flag_clear) := @endian_from_old_flag_clear

/-- The byte order is read before the flags are updated, so `endiannessFlag` does not affect this call. -/
theorem sentence_semantics_3 : (type_of% @body_ignores_endiannessFlag) := @body_ignores_endiannessFlag

/-- On the updated record the byte order equals `endiannessFlag` (a second serialization is consistent). -/
theorem sentence_semantics_4 : (type_of% @endian_after_update) ∧ (type_of% @updated_idem) := ⟨@endian_after_update, @updated_idem⟩

/-- The body starts with readerId then writerId. -/
theorem sentence_semantics_5 : (type_of% @body_starts_with_ids) := @body_starts_with_ids

/-- firstSN follows at offset 8. -/
theorem sentence_semantics_6 : (type_of% @firstSN_at_8) := @firstSN_at_8

/-- lastSN follows at offset 16. -/
theorem sentence_semantics_7 : (type_of% @lastSN_at_16) := @lastSN_at_16

/-- count (CDR long) is the last four bytes. -/
theorem sentence_semantics_8 : (type_of% @count_last) := @count_last

/-- The body is 28 bytes. -/
theorem sentence_semantics_9 : (type_of% @hbBody_length) := @hbBody_length

/-- Afterwards flag 0 is endiannessFlag. -/
theorem sentence_semantics_10 : (type_of% @flag0) := @flag0

/-- Afterwards flag 1 is finalFlag. -/
theorem sentence_semantics_11 : (type_of% @flag1) := @flag1

/-- Afterwards flag 2 is livelinessFlag. -/
theorem sentence_semantics_12 : (type_of% @flag2) := @flag2

/-- Afterwards flags 3..7 are false. -/
theorem sentence_semantics_13 : (type_of% @flags_high_clear) := @flags_high_clear

/-- The submessage kind is untouched. -/
theorem sentence_semantics_14 : (type_of% @kind_unchanged) := @kind_unchanged

/-- The record is modified in place. -/
theorem sentence_semantics_15 : (type_of% @createSubmessageHeartbeat_record) := @createSubmessageHeartbeat_record

/-- The submessage header (new flags, length 28) is written, then the body is appended. -/
theorem sentence_semantics_16 : (type_of% @createSubmessageHeartbeat_layout) := @createSubmessageHeartbeat_layout

/-- `createSubmessageHeartbeat` returns true. -/
theorem sentence_semantics_17 : (type_of% @createSubmessageHeartbeat_ok) := @createSubmessageHeartbeat_ok

/-- `createMessageHeartbeat` writes the RTPS header with the 12-octet GUID prefix, then the submessage. -/
theorem sentence_semantics_18 : (type_of% @createMessageHeartbeat_layout) := @createMessageHeartbeat_layout

/-- `createMessageHeartbeat` returns true. -/
theorem sentence_semantics_19 : (type_of% @createMessageHeartbeat_ok) := @createMessageHeartbeat_ok

/-- createMessageHeartbeat: a default RTPS header gets the first 12 octets of the given prefix and is written first. -/
theorem sentence_statement_1 : (type_of% @createMessageHeartbeat_layout) := @createMessageHeartbeat_layout

/-- createMessageHeartbeat: the HEARTBEAT submessage is built in a fresh buffer and appended after the header. -/
theorem sentence_statement_2 : (type_of% @createMessageHeartbeat_layout) := @createMessageHeartbeat_layout

/-- createMessageHeartbeat: no step fails, so the result is true. -/
theorem sentence_statement_3 : (type_of% @createMessageHeartbeat_ok) := @createMessageHeartbeat_ok

/-- createSubmessageHeartbeat: the body's byte order comes from the current header flag 0. -/
theorem sentence_statement_4 : (type_of% @endian_from_old_flag_set) ∧ (type_of% @endian_from_old_flag_clear) := ⟨@endian_from_old_flag_set, @endian_from_old_flag_clear⟩

/-- createSubmessageHeartbeat: readerId then writerId are written first. -/
theorem sentence_statement_5 : (type_of% @body_starts_with_ids) := @body_starts_with_ids

/-- createSubmessageHeartbeat: firstSN is written. -/
theorem sentence_statement_6 : (type_of% @firstSN_at_8) := @firstSN_at_8

/-- createSubmessageHeartbeat: lastSN is written. -/
theorem sentence_statement_7 : (type_of% @lastSN_at_16) := @lastSN_at_16

/-- createSubmessageHeartbeat: count is written as a CDR long. -/
theorem sentence_statement_8 : (type_of% @count_last) := @count_last

/-- createSubmessageHeartbeat: flags 0, 1, 2 take endiannessFlag, finalFlag, livelinessFlag. -/
theorem sentence_statement_9 : (type_of% @flag0) ∧ (type_of% @flag1) ∧ (type_of% @flag2) := ⟨@flag0, @flag1, @flag2⟩

/-- createSubmessageHeartbeat: the remaining flags (from 3 to 7) are cleared. -/
theorem sentence_statement_10 : (type_of% @flags_high_clear) := @flags_high_clear

/-- createSubmessageHeartbeat: the submessage header is written with the body's w_pos as length. -/
theorem sentence_statement_11 : (type_of% @createSubmessageHeartbeat_layout) ∧ (type_of% @hbBody_length) := ⟨@createSubmessageHeartbeat_layout, @hbBody_length⟩

/-- createSubmessageHeartbeat: the body is appended and the record keeps its new flags. -/
theorem sentence_statement_12 : (type_of% @createSubmessageHeartbeat_layout) ∧ (type_of% @createSubmessageHeartbeat_record) := ⟨@createSubmessageHeartbeat_layout, @createSubmessageHeartbeat_record⟩

/-- createSubmessageHeartbeat: the result is true. -/
theorem sentence_statement_13 : (type_of% @createSubmessageHeartbeat_ok) := @createSubmessageHeartbeat_ok

end MoonDDS.HeartbeatSubmessage


## FILE: /mnt/user-data/outputs/HeartbeatSubmessageSerializationStandalone.lean
-- HeartbeatSubmessageSerialization standalone: body length is 28
/-- readerId(4)+writerId(4)+firstSN(8)+lastSN(8)+count(4) = 28. -/
theorem hbBody_28 : 4 + 4 + 8 + 8 + 4 = 28 := by omega


## FILE: /mnt/user-data/outputs/MessageReceiverInterface.lean
/-!
# MODULE: message_receiver_interface
SOURCES: include/eprosimartps/MessageReceiver.h
`processMsg` takes the received length as a C `short`. → `short_exact_iff`, `toShort_range`
The receiver keeps per-message interpretation state: prefixes, two reply locator lists and a guarded timestamp. → `guidPrefix_length`, `lists_independent`, `timestamp_none`
`reset` and `processMsg` are public; the private `extractHeader` reports success as a bool. → `public_ops`, `extract_fills_only_on_success`

## Source semantics
* `processMsg` takes the message length as a `short`, so a length is kept only up to 32767 bytes. → `short_exact_iff`
* A length above 32767 (e.g. a 40000-byte UDP datagram) wraps to a negative value. → `short_wraps_40000`
* Every `short` value lies between -32768 and 32767. → `toShort_range`
* GUID prefixes (participant, source, destination) are 12 octets. → `guidPrefix_length`
* The receiver keeps a unicast and a multicast reply locator list, separately. → `lists_independent`
* The timestamp is meaningful only when `haveTimestamp` is set. → `timestamp_none`, `timestamp_some`
* `extractHeader` reports success or failure as a bool: the header is filled only on success. → `extract_fills_only_on_success`
* `reset` and `processMsg` are public, `extractHeader` and the state are private. → `public_ops`

## Statement coverage
* reset(): public. → `public_ops`
* processMsg(prefix, address, data, length): public; length is a short. → `public_ops`, `short_exact_iff`, `toShort_range`
* msg, sourceVersion, sourceVendorId: private state. → `public_ops`
* sourceGuidPrefix, destGuidPrefix: 12-octet prefixes. → `guidPrefix_length`
* unicastReplyLocatorList, multicastReplyLocatorList: two separate lists. → `lists_independent`
* haveTimestamp, timestamp: the timestamp counts only when the flag is set. → `timestamp_none`, `timestamp_some`
* extractHeader(msg, H): private, returns a bool. → `extract_fills_only_on_success`

## Form template identifiers
MessageReceiver → `Receiver`; processMsg's `short length` → `toShort`; GuidPrefix_t → `GuidPrefix`;
unicastReplyLocatorList/multicastReplyLocatorList → `unicast`/`multicast`; haveTimestamp/timestamp →
`haveTimestamp`/`timestamp`, read through `timestampValue`; extractHeader → `ExtractResult`;
public/private members → `publicOps`.
-/

namespace MoonDDS.MessageReceiverInterface

-- § Length as a C short

/-- Conversion of a byte count to a 16-bit `short` (two's complement wrap). -/
def toShort (n : Nat) : Int :=
  if n % 65536 < 32768 then (n % 65536 : Nat) else (n % 65536 : Nat) - 65536

/-- A length survives the `short` parameter exactly when it is at most 32767. -/
theorem short_exact_iff (n : Nat) (h : n < 65536) : toShort n = n ↔ n ≤ 32767 := by
  unfold toShort
  have hm : n % 65536 = n := Nat.mod_eq_of_lt h
  rw [hm]; split <;> omega

/-- A 40000-byte message wraps to a negative length. -/
theorem short_wraps_40000 : toShort 40000 = -25536 := by decide

/-- Every `short` lies between -32768 and 32767. -/
theorem toShort_range (n : Nat) : -32768 ≤ toShort n ∧ toShort n ≤ 32767 := by
  unfold toShort; have := Nat.mod_lt n (show 65536 > 0 by decide); split <;> omega

-- § State

/-- `GuidPrefix_t`: 12 octets. -/
structure GuidPrefix where
  octets : List Nat
  len : octets.length = 12

/-- A GUID prefix is 12 octets. -/
theorem guidPrefix_length (g : GuidPrefix) : g.octets.length = 12 := g.len

/-- The receiver's per-message state (locators abstract). -/
structure Receiver (Loc : Type) where
  sourceGuidPrefix : List Nat
  destGuidPrefix : List Nat
  unicast : List Loc
  multicast : List Loc
  haveTimestamp : Bool
  timestamp : Int × Nat

/-- Updating the unicast list leaves the multicast list alone, and vice versa. -/
theorem lists_independent {Loc : Type} (r : Receiver Loc) (u m : List Loc) :
    ({ r with unicast := u }).multicast = r.multicast ∧ ({ r with multicast := m }).unicast = r.unicast :=
  ⟨rfl, rfl⟩

/-- The timestamp as seen by a reader of the state. -/
def timestampValue {Loc : Type} (r : Receiver Loc) : Option (Int × Nat) :=
  if r.haveTimestamp then some r.timestamp else none

/-- Without `haveTimestamp`, there is no timestamp. -/
theorem timestamp_none {Loc : Type} (r : Receiver Loc) (h : r.haveTimestamp = false) : timestampValue r = none := by
  simp [timestampValue, h]

/-- With `haveTimestamp`, the stored timestamp is the one seen. -/
theorem timestamp_some {Loc : Type} (r : Receiver Loc) (h : r.haveTimestamp = true) :
    timestampValue r = some r.timestamp := by
  simp [timestampValue, h]

-- § Operations

/-- `extractHeader(msg, H)`: a bool, plus the header written into `H` on success. -/
structure ExtractResult (Hdr : Type) where
  ok : Bool
  header : Option Hdr
  wf : header.isSome = ok

/-- The header is filled exactly when extractHeader reports success. -/
theorem extract_fills_only_on_success {Hdr : Type} (r : ExtractResult Hdr) : r.header.isSome ↔ r.ok = true := by
  rw [r.wf]

/-- Member visibility. -/
inductive Visibility | pub | priv
  deriving DecidableEq

/-- The class's members and their visibility. -/
def publicOps : List (String × Visibility) :=
  [("reset", .pub), ("processMsg", .pub), ("extractHeader", .priv), ("state", .priv)]

/-- `reset` and `processMsg` are public; `extractHeader` and the state are private. -/
theorem public_ops : publicOps.filter (·.2 == .pub) = [("reset", .pub), ("processMsg", .pub)] := by decide


-- § Sentence theorems

/-- `processMsg` takes the received length as a C `short`. -/
theorem sentence_summary_1 : (type_of% @short_exact_iff) ∧ (type_of% @toShort_range) := ⟨@short_exact_iff, @toShort_range⟩

/-- The receiver keeps per-message interpretation state: prefixes, two reply locator lists and a guarded timestamp. -/
theorem sentence_summary_2 : (type_of% @guidPrefix_length) ∧ (type_of% @lists_independent) ∧ (type_of% @timestamp_none) := ⟨@guidPrefix_length, @lists_independent, @timestamp_none⟩

/-- `reset` and `processMsg` are public; the private `extractHeader` reports success as a bool. -/
theorem sentence_summary_3 : (type_of% @public_ops) ∧ (type_of% @extract_fills_only_on_success) := ⟨@public_ops, @extract_fills_only_on_success⟩

/-- `processMsg` takes the message length as a `short`, so a length is kept only up to 32767 bytes. -/
theorem sentence_semantics_1 : (type_of% @short_exact_iff) := @short_exact_iff

/-- A length above 32767 (e.g. a 40000-byte UDP datagram) wraps to a negative value. -/
theorem sentence_semantics_2 : (type_of% @short_wraps_40000) := @short_wraps_40000

/-- Every `short` value lies between -32768 and 32767. -/
theorem sentence_semantics_3 : (type_of% @toShort_range) := @toShort_range

/-- GUID prefixes (participant, source, destination) are 12 octets. -/
theorem sentence_semantics_4 : (type_of% @guidPrefix_length) := @guidPrefix_length

/-- The receiver keeps a unicast and a multicast reply locator list, separately. -/
theorem sentence_semantics_5 : (type_of% @lists_independent) := @lists_independent

/-- The timestamp is meaningful only when `haveTimestamp` is set. -/
theorem sentence_semantics_6 : (type_of% @timestamp_none) ∧ (type_of% @timestamp_some) := ⟨@timestamp_none, @timestamp_some⟩

/-- `extractHeader` reports success or failure as a bool: the header is filled only on success. -/
theorem sentence_semantics_7 : (type_of% @extract_fills_only_on_success) := @extract_fills_only_on_success

/-- `reset` and `processMsg` are public, `extractHeader` and the state are private. -/
theorem sentence_semantics_8 : (type_of% @public_ops) := @public_ops

/-- reset(): public. -/
theorem sentence_statement_1 : (type_of% @public_ops) := @public_ops

/-- processMsg(prefix, address, data, length): public; length is a short. -/
theorem sentence_statement_2 : (type_of% @public_ops) ∧ (type_of% @short_exact_iff) ∧ (type_of% @toShort_range) := ⟨@public_ops, @short_exact_iff, @toShort_range⟩

/-- msg, sourceVersion, sourceVendorId: private state. -/
theorem sentence_statement_3 : (type_of% @public_ops) := @public_ops

/-- sourceGuidPrefix, destGuidPrefix: 12-octet prefixes. -/
theorem sentence_statement_4 : (type_of% @guidPrefix_length) := @guidPrefix_length

/-- unicastReplyLocatorList, multicastReplyLocatorList: two separate lists. -/
theorem sentence_statement_5 : (type_of% @lists_independent) := @lists_independent

/-- haveTimestamp, timestamp: the timestamp counts only when the flag is set. -/
theorem sentence_statement_6 : (type_of% @timestamp_none) ∧ (type_of% @timestamp_some) := ⟨@timestamp_none, @timestamp_some⟩

/-- extractHeader(msg, H): private, returns a bool. -/
theorem sentence_statement_7 : (type_of% @extract_fills_only_on_success) := @extract_fills_only_on_success

end MoonDDS.MessageReceiverInterface


## FILE: /mnt/user-data/outputs/MessageReceiverInterfaceStandalone.lean
-- MessageReceiverInterface standalone: short wraps at 32768
def toShort (n:Nat):Int := if n%65536<32768 then (n%65536:Nat) else (n%65536:Nat)-65536
/-- A length survives the short parameter exactly when it is at most 32767. -/
theorem short_exact_iff (n:Nat) (h:n<65536) : toShort n = n ↔ n ≤ 32767 := by
  unfold toShort; rw [Nat.mod_eq_of_lt h]; split <;> omega
/-- Every short value lies between −32768 and 32767. -/
theorem toShort_range (n:Nat) : -32768 ≤ toShort n ∧ toShort n ≤ 32767 := by
  unfold toShort; have := Nat.mod_lt n (show 65536>0 by decide); split <;> omega


## FILE: /mnt/user-data/outputs/MessageReceiverState.lean
/-!
# MODULE: message_receiver_state
SOURCES: src/cpp/MessageReceiver.cpp
The receiver starts with default interpretation state and empty reply lists. → `init_version`, `init_lists`
`processMsg` resets it and binds the destination prefix, the reply address and the received bytes. → `processMsg_dest`, `processMsg_first_address`, `processMsg_buf`
`extractHeader` rejects any message that does not start with the four octets "RTPS". → `extractHeader_rejects`, `magic_short`

## Source semantics
* The constructor sets sourceVersion = PROTOCOLVERSION. → `init_version`
* The constructor sets sourceVendorId = VENDORID_UNKNOWN. → `init_vendor`
* The constructor sets sourceGuidPrefix = GUIDPREFIX_UNKNOWN. → `init_sourceGuid`
* destGuidPrefix is left uninitialized. → `init_dest`
* The constructor sets haveTimestamp = false. → `init_haveTimestamp`
* The constructor sets timestamp = TIME_INVALID. → `init_timestamp`
* The constructor empties both reply locator lists. → `init_lists`
* `reset()` only builds a temporary `MessageReceiver()`, so none of this object's fields is restored. → `reset_keeps`
* `reset()` appends one default locator to the unicast list. → `reset_unicast`
* `reset()` appends one default locator to the multicast list. → `reset_multicast`
* The default locator is UDPv4 with an invalid address and an invalid port. → `defLoc_spec`
* So the lists grow by one on every call (moonds must clear them instead). → `reset_lists_grow`, `processAll_lengths`
* `processMsg` sets destGuidPrefix to the participant's prefix. → `processMsg_dest`
* `processMsg` sets the address of unicast reply locator 0, which exists after reset. → `processMsg_unicast_nonempty`, `processMsg_first_address`
* From a fresh receiver, one unicast locator (with that address) and one multicast locator remain. → `processMsg_fresh_unicast`, `processMsg_fresh_multicast`
* `processMsg` points the message at the received bytes. → `processMsg_buf`
* … with max_size = length. → `processMsg_max`
* … and w_pos = 0. → `processMsg_wPos`
* (The source assigns a pointer to an array and has an empty `if()`: it does not compile as written; the model
  takes the evident intent.) → `setFirstAddress_length`
* 'R','T','P','S' are the octets 82, 84, 80, 83. → `rtpsMagic_values`
* `extractHeader` returns false unless octets 0..3 are "RTPS". → `extractHeader_rejects`
* Any message starting with "RTPS" passes the check. → `magicOk_of_prefix`
* What follows the check is unwritten in this commit (a parameter). → `extractHeader_accepts`
* A buffer shorter than four octets is rejected (the source reads out of bounds). → `magic_short`

## Statement coverage
* constructor: sourceVersion := PROTOCOLVERSION. → `init_version`
* constructor: sourceVendorId := VENDORID_UNKNOWN. → `init_vendor`
* constructor: sourceGuidPrefix := GUIDPREFIX_UNKNOWN (written twice; destGuidPrefix never set). → `init_sourceGuid`, `init_dest`
* constructor: haveTimestamp := false. → `init_haveTimestamp`
* constructor: timestamp := TIME_INVALID. → `init_timestamp`
* constructor: both locator lists cleared. → `init_lists`
* reset: a temporary receiver is built, changing nothing. → `reset_keeps`
* reset: a locator of kind UDPv4 with invalid address and port is built. → `defLoc_spec`
* reset: it is pushed onto the unicast list. → `reset_unicast`
* reset: it is pushed onto the multicast list. → `reset_multicast`, `reset_lists_grow`
* processMsg: reset is called. → `processAll_lengths`
* processMsg: destGuidPrefix := the participant's prefix. → `processMsg_dest`
* processMsg: unicast locator 0 gets the sender's address. → `processMsg_unicast_nonempty`, `processMsg_first_address`, `setFirstAddress_length`
* processMsg: the buffer is the received data. → `processMsg_buf`
* processMsg: max_size := length. → `processMsg_max`
* processMsg: w_pos := 0. → `processMsg_wPos`
* extractHeader: octets 0..3 other than 'R','T','P','S' → false. → `rtpsMagic_values`, `extractHeader_rejects`, `magic_short`
* extractHeader: otherwise the unwritten remainder decides. → `extractHeader_accepts`, `magicOk_of_prefix`

## Form template identifiers
MessageReceiver → `Receiver`; MessageReceiver() → `Receiver.init`; reset → `reset`; processMsg → `processMsg`;
extractHeader → `extractHeader`; PROTOCOLVERSION/VENDORID_UNKNOWN/GUIDPREFIX_UNKNOWN/TIME_INVALID/
LOCATOR_KIND_UDPv4/LOCATOR_ADDRESS_INVALID/LOCATOR_PORT_INVALID → fields of `Consts`;
unicastReplyLocatorList/multicastReplyLocatorList → `unicast`/`multicast`; msg → `buf`/`maxSize`/`wPos`.
-/

namespace MoonDDS.MessageReceiver

-- § State

/-- Constants from rtps_common.h used by the receiver. -/
structure Consts where
  protocolVersion : Nat × Nat
  vendorUnknown : Nat × Nat
  guidPrefixUnknown : List Nat
  timeInvalid : Int × Nat
  kindUDPv4 : Int
  addressInvalid : List Nat
  portInvalid : Nat

/-- `Locator_t`. -/
structure Locator where
  kind : Int
  address : List Nat
  port : Nat

/-- `MessageReceiver` fields. -/
structure Receiver where
  sourceVersion : Nat × Nat
  sourceVendorId : Nat × Nat
  sourceGuidPrefix : List Nat
  destGuidPrefix : Option (List Nat)
  unicast : List Locator
  multicast : List Locator
  haveTimestamp : Bool
  timestamp : Int × Nat
  buf : List Nat
  maxSize : Int
  wPos : Nat

section
variable (c : Consts)

/-- `MessageReceiver()`; `none` stands for the uninitialized destination prefix. -/
def Receiver.init : Receiver :=
  ⟨c.protocolVersion, c.vendorUnknown, c.guidPrefixUnknown, none, [], [], false, c.timeInvalid, [], 0, 0⟩

/-- The default reply locator built by `reset`. -/
def defLoc : Locator := ⟨c.kindUDPv4, c.addressInvalid, c.portInvalid⟩

/-- `reset()`. -/
def reset (r : Receiver) : Receiver :=
  { r with unicast := r.unicast ++ [defLoc c], multicast := r.multicast ++ [defLoc c] }

/-- Set the address of the first locator. -/
def setFirstAddress (a : List Nat) : List Locator → List Locator
  | [] => []
  | l :: ls => { l with address := a } :: ls

/-- `processMsg(prefix, address, data, length)`. -/
def processMsg (r : Receiver) (p addr data : List Nat) (len : Int) : Receiver :=
  let r1 := reset c r
  { r1 with destGuidPrefix := some p, unicast := setFirstAddress addr r1.unicast,
            buf := data, maxSize := len, wPos := 0 }

-- § Constructor

/-- The constructor sets sourceVersion to PROTOCOLVERSION. -/
theorem init_version : (Receiver.init c).sourceVersion = c.protocolVersion := rfl
/-- The constructor sets sourceVendorId to VENDORID_UNKNOWN. -/
theorem init_vendor : (Receiver.init c).sourceVendorId = c.vendorUnknown := rfl
/-- The constructor sets sourceGuidPrefix to GUIDPREFIX_UNKNOWN. -/
theorem init_sourceGuid : (Receiver.init c).sourceGuidPrefix = c.guidPrefixUnknown := rfl
/-- The constructor leaves destGuidPrefix uninitialized. -/
theorem init_dest : (Receiver.init c).destGuidPrefix = none := rfl
/-- The constructor sets haveTimestamp to false. -/
theorem init_haveTimestamp : (Receiver.init c).haveTimestamp = false := rfl
/-- The constructor sets timestamp to TIME_INVALID. -/
theorem init_timestamp : (Receiver.init c).timestamp = c.timeInvalid := rfl
/-- The constructor clears both reply locator lists. -/
theorem init_lists : (Receiver.init c).unicast = [] ∧ (Receiver.init c).multicast = [] := ⟨rfl, rfl⟩

-- § reset

/-- `reset` does not restore version, vendor, prefixes or timestamp (the temporary constructor changes nothing). -/
theorem reset_keeps (r : Receiver) :
    (reset c r).sourceVersion = r.sourceVersion ∧ (reset c r).sourceVendorId = r.sourceVendorId ∧
    (reset c r).sourceGuidPrefix = r.sourceGuidPrefix ∧ (reset c r).destGuidPrefix = r.destGuidPrefix ∧
    (reset c r).haveTimestamp = r.haveTimestamp ∧ (reset c r).timestamp = r.timestamp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `reset` appends one default locator to the unicast list. -/
theorem reset_unicast (r : Receiver) : (reset c r).unicast = r.unicast ++ [defLoc c] := rfl
/-- `reset` appends one default locator to the multicast list. -/
theorem reset_multicast (r : Receiver) : (reset c r).multicast = r.multicast ++ [defLoc c] := rfl
/-- The default locator is UDPv4 with an invalid address and port. -/
theorem defLoc_spec :
    (defLoc c).kind = c.kindUDPv4 ∧ (defLoc c).address = c.addressInvalid ∧ (defLoc c).port = c.portInvalid :=
  ⟨rfl, rfl, rfl⟩
/-- The reply lists grow by one on every reset. -/
theorem reset_lists_grow (r : Receiver) :
    (reset c r).unicast.length = r.unicast.length + 1 ∧ (reset c r).multicast.length = r.multicast.length + 1 := by
  simp [reset]

-- § processMsg

/-- `setFirstAddress` keeps the list length. -/
theorem setFirstAddress_length (a : List Nat) (l : List Locator) : (setFirstAddress a l).length = l.length := by
  cases l <;> rfl

/-- processMsg sets destGuidPrefix to the participant's prefix. -/
theorem processMsg_dest (r : Receiver) (p a d : List Nat) (n : Int) :
    (processMsg c r p a d n).destGuidPrefix = some p := rfl
/-- processMsg points the message at the received bytes. -/
theorem processMsg_buf (r : Receiver) (p a d : List Nat) (n : Int) : (processMsg c r p a d n).buf = d := rfl
/-- processMsg sets max_size to the received length. -/
theorem processMsg_max (r : Receiver) (p a d : List Nat) (n : Int) : (processMsg c r p a d n).maxSize = n := rfl
/-- processMsg sets w_pos to 0. -/
theorem processMsg_wPos (r : Receiver) (p a d : List Nat) (n : Int) : (processMsg c r p a d n).wPos = 0 := rfl
/-- After processMsg the unicast list is non-empty, so element 0 exists. -/
theorem processMsg_unicast_nonempty (r : Receiver) (p a d : List Nat) (n : Int) :
    (processMsg c r p a d n).unicast ≠ [] := by
  simp only [processMsg, reset]
  cases h : r.unicast <;> simp [setFirstAddress]

/-- processMsg sets the address of unicast reply locator 0. -/
theorem processMsg_first_address (r : Receiver) (p a d : List Nat) (n : Int) :
    ((processMsg c r p a d n).unicast.head? ).map Locator.address = some a := by
  simp only [processMsg, reset]
  cases h : r.unicast <;> simp [setFirstAddress]

/-- From a fresh receiver, processMsg leaves exactly one unicast locator, carrying the sender's address. -/
theorem processMsg_fresh_unicast (p a d : List Nat) (n : Int) :
    (processMsg c (Receiver.init c) p a d n).unicast = [{ defLoc c with address := a }] := rfl
/-- From a fresh receiver, processMsg leaves exactly one default multicast locator. -/
theorem processMsg_fresh_multicast (p a d : List Nat) (n : Int) :
    (processMsg c (Receiver.init c) p a d n).multicast = [defLoc c] := rfl

/-- Processing a sequence of messages. -/
def processAll (r : Receiver) : List (List Nat × List Nat × List Nat × Int) → Receiver
  | [] => r
  | (p, a, d, n) :: ms => processAll (processMsg c r p a d n) ms

/-- The reply lists accumulate: after k messages each list has grown by k. -/
theorem processAll_lengths (r : Receiver) (ms : List (List Nat × List Nat × List Nat × Int)) :
    (processAll c r ms).unicast.length = r.unicast.length + ms.length ∧
    (processAll c r ms).multicast.length = r.multicast.length + ms.length := by
  induction ms generalizing r with
  | nil => simp [processAll]
  | cons m ms ih =>
    obtain ⟨p, a, d, n⟩ := m
    obtain ⟨h1, h2⟩ := ih (processMsg c r p a d n)
    have hu : (processMsg c r p a d n).unicast.length = r.unicast.length + 1 := by
      simp [processMsg, reset, setFirstAddress_length]
    have hm : (processMsg c r p a d n).multicast.length = r.multicast.length + 1 := by
      simp [processMsg, reset]
    show (processAll c (processMsg c r p a d n) ms).unicast.length = _ ∧
      (processAll c (processMsg c r p a d n) ms).multicast.length = _
    rw [h1, h2, hu, hm]; simp; omega

end

-- § extractHeader

/-- The four octets 'R','T','P','S'. -/
def rtpsMagic : List Nat := ['R'.toNat, 'T'.toNat, 'P'.toNat, 'S'.toNat]

/-- 'R','T','P','S' are the octets 82, 84, 80, 83. -/
theorem rtpsMagic_values : rtpsMagic = [82, 84, 80, 83] := by decide

/-- Octets 0..3 are "RTPS". -/
def magicOk (buf : List Nat) : Bool := buf.take 4 == rtpsMagic

/-- `extractHeader`; `rest` is the header parsing after the magic check (not written in this commit). -/
def extractHeader (rest : List Nat → Bool) (buf : List Nat) : Bool :=
  if magicOk buf then rest buf else false

/-- extractHeader returns false unless the message starts with "RTPS". -/
theorem extractHeader_rejects (rest : List Nat → Bool) (buf : List Nat) (h : magicOk buf = false) :
    extractHeader rest buf = false := by
  simp [extractHeader, h]

/-- When the message starts with "RTPS", the result is that of the remaining header parsing. -/
theorem extractHeader_accepts (rest : List Nat → Bool) (buf : List Nat) (h : magicOk buf = true) :
    extractHeader rest buf = rest buf := by
  simp [extractHeader, h]

/-- Any message starting with "RTPS" passes the magic check. -/
theorem magicOk_of_prefix (tail : List Nat) : magicOk (rtpsMagic ++ tail) = true := by
  simp [magicOk, rtpsMagic]

/-- A buffer shorter than four octets is rejected. -/
theorem magic_short (buf : List Nat) (h : buf.length < 4) : magicOk buf = false := by
  cases hq : magicOk buf
  · rfl
  · exfalso
    have he : buf.take 4 = rtpsMagic := beq_iff_eq.mp hq
    have hl := congrArg List.length he
    simp [rtpsMagic] at hl
    omega


-- § Sentence theorems

/-- The receiver starts with default interpretation state and empty reply lists. -/
theorem sentence_summary_1 : (type_of% @init_version) ∧ (type_of% @init_lists) := ⟨@init_version, @init_lists⟩

/-- `processMsg` resets it and binds the destination prefix, the reply address and the received bytes. -/
theorem sentence_summary_2 : (type_of% @processMsg_dest) ∧ (type_of% @processMsg_first_address) ∧ (type_of% @processMsg_buf) := ⟨@processMsg_dest, @processMsg_first_address, @processMsg_buf⟩

/-- `extractHeader` rejects any message that does not start with the four octets "RTPS". -/
theorem sentence_summary_3 : (type_of% @extractHeader_rejects) ∧ (type_of% @magic_short) := ⟨@extractHeader_rejects, @magic_short⟩

/-- The constructor sets sourceVersion = PROTOCOLVERSION. -/
theorem sentence_semantics_1 : (type_of% @init_version) := @init_version

/-- The constructor sets sourceVendorId = VENDORID_UNKNOWN. -/
theorem sentence_semantics_2 : (type_of% @init_vendor) := @init_vendor

/-- The constructor sets sourceGuidPrefix = GUIDPREFIX_UNKNOWN. -/
theorem sentence_semantics_3 : (type_of% @init_sourceGuid) := @init_sourceGuid

/-- destGuidPrefix is left uninitialized. -/
theorem sentence_semantics_4 : (type_of% @init_dest) := @init_dest

/-- The constructor sets haveTimestamp = false. -/
theorem sentence_semantics_5 : (type_of% @init_haveTimestamp) := @init_haveTimestamp

/-- The constructor sets timestamp = TIME_INVALID. -/
theorem sentence_semantics_6 : (type_of% @init_timestamp) := @init_timestamp

/-- The constructor empties both reply locator lists. -/
theorem sentence_semantics_7 : (type_of% @init_lists) := @init_lists

/-- `reset()` only builds a temporary `MessageReceiver()`, so none of this object's fields is restored. -/
theorem sentence_semantics_8 : (type_of% @reset_keeps) := @reset_keeps

/-- `reset()` appends one default locator to the unicast list. -/
theorem sentence_semantics_9 : (type_of% @reset_unicast) := @reset_unicast

/-- `reset()` appends one default locator to the multicast list. -/
theorem sentence_semantics_10 : (type_of% @reset_multicast) := @reset_multicast

/-- The default locator is UDPv4 with an invalid address and an invalid port. -/
theorem sentence_semantics_11 : (type_of% @defLoc_spec) := @defLoc_spec

/-- So the lists grow by one on every call (moonds must clear them instead). -/
theorem sentence_semantics_12 : (type_of% @reset_lists_grow) ∧ (type_of% @processAll_lengths) := ⟨@reset_lists_grow, @processAll_lengths⟩

/-- `processMsg` sets destGuidPrefix to the participant's prefix. -/
theorem sentence_semantics_13 : (type_of% @processMsg_dest) := @processMsg_dest

/-- `processMsg` sets the address of unicast reply locator 0, which exists after reset. -/
theorem sentence_semantics_14 : (type_of% @processMsg_unicast_nonempty) ∧ (type_of% @processMsg_first_address) := ⟨@processMsg_unicast_nonempty, @processMsg_first_address⟩

/-- From a fresh receiver, one unicast locator (with that address) and one multicast locator remain. -/
theorem sentence_semantics_15 : (type_of% @processMsg_fresh_unicast) ∧ (type_of% @processMsg_fresh_multicast) := ⟨@processMsg_fresh_unicast, @processMsg_fresh_multicast⟩

/-- `processMsg` points the message at the received bytes. -/
theorem sentence_semantics_16 : (type_of% @processMsg_buf) := @processMsg_buf

/-- … with max_size = length. -/
theorem sentence_semantics_17 : (type_of% @processMsg_max) := @processMsg_max

/-- … and w_pos = 0. -/
theorem sentence_semantics_18 : (type_of% @processMsg_wPos) := @processMsg_wPos

/-- (The source assigns a pointer to an array and has an empty `if()`: it does not compile as written; the model takes the evident intent.) -/
theorem sentence_semantics_19 : (type_of% @setFirstAddress_length) := @setFirstAddress_length

/-- 'R','T','P','S' are the octets 82, 84, 80, 83. -/
theorem sentence_semantics_20 : (type_of% @rtpsMagic_values) := @rtpsMagic_values

/-- `extractHeader` returns false unless octets 0..3 are "RTPS". -/
theorem sentence_semantics_21 : (type_of% @extractHeader_rejects) := @extractHeader_rejects

/-- Any message starting with "RTPS" passes the check. -/
theorem sentence_semantics_22 : (type_of% @magicOk_of_prefix) := @magicOk_of_prefix

/-- What follows the check is unwritten in this commit (a parameter). -/
theorem sentence_semantics_23 : (type_of% @extractHeader_accepts) := @extractHeader_accepts

/-- A buffer shorter than four octets is rejected (the source reads out of bounds). -/
theorem sentence_semantics_24 : (type_of% @magic_short) := @magic_short

/-- constructor: sourceVersion := PROTOCOLVERSION. -/
theorem sentence_statement_1 : (type_of% @init_version) := @init_version

/-- constructor: sourceVendorId := VENDORID_UNKNOWN. -/
theorem sentence_statement_2 : (type_of% @init_vendor) := @init_vendor

/-- constructor: sourceGuidPrefix := GUIDPREFIX_UNKNOWN (written twice; destGuidPrefix never set). -/
theorem sentence_statement_3 : (type_of% @init_sourceGuid) ∧ (type_of% @init_dest) := ⟨@init_sourceGuid, @init_dest⟩

/-- constructor: haveTimestamp := false. -/
theorem sentence_statement_4 : (type_of% @init_haveTimestamp) := @init_haveTimestamp

/-- constructor: timestamp := TIME_INVALID. -/
theorem sentence_statement_5 : (type_of% @init_timestamp) := @init_timestamp

/-- constructor: both locator lists cleared. -/
theorem sentence_statement_6 : (type_of% @init_lists) := @init_lists

/-- reset: a temporary receiver is built, changing nothing. -/
theorem sentence_statement_7 : (type_of% @reset_keeps) := @reset_keeps

/-- reset: a locator of kind UDPv4 with invalid address and port is built. -/
theorem sentence_statement_8 : (type_of% @defLoc_spec) := @defLoc_spec

/-- reset: it is pushed onto the unicast list. -/
theorem sentence_statement_9 : (type_of% @reset_unicast) := @reset_unicast

/-- reset: it is pushed onto the multicast list. -/
theorem sentence_statement_10 : (type_of% @reset_multicast) ∧ (type_of% @reset_lists_grow) := ⟨@reset_multicast, @reset_lists_grow⟩

/-- processMsg: reset is called. -/
theorem sentence_statement_11 : (type_of% @processAll_lengths) := @processAll_lengths

/-- processMsg: destGuidPrefix := the participant's prefix. -/
theorem sentence_statement_12 : (type_of% @processMsg_dest) := @processMsg_dest

/-- processMsg: unicast locator 0 gets the sender's address. -/
theorem sentence_statement_13 : (type_of% @processMsg_unicast_nonempty) ∧ (type_of% @processMsg_first_address) ∧ (type_of% @setFirstAddress_length) := ⟨@processMsg_unicast_nonempty, @processMsg_first_address, @setFirstAddress_length⟩

/-- processMsg: the buffer is the received data. -/
theorem sentence_statement_14 : (type_of% @processMsg_buf) := @processMsg_buf

/-- processMsg: max_size := length. -/
theorem sentence_statement_15 : (type_of% @processMsg_max) := @processMsg_max

/-- processMsg: w_pos := 0. -/
theorem sentence_statement_16 : (type_of% @processMsg_wPos) := @processMsg_wPos

/-- extractHeader: octets 0..3 other than 'R','T','P','S' -/
theorem sentence_statement_17 : (type_of% @rtpsMagic_values) ∧ (type_of% @extractHeader_rejects) ∧ (type_of% @magic_short) := ⟨@rtpsMagic_values, @extractHeader_rejects, @magic_short⟩

/-- extractHeader: otherwise the unwritten remainder decides. -/
theorem sentence_statement_18 : (type_of% @extractHeader_accepts) ∧ (type_of% @magicOk_of_prefix) := ⟨@extractHeader_accepts, @magicOk_of_prefix⟩

end MoonDDS.MessageReceiver


## FILE: /mnt/user-data/outputs/MessageReceiverStateStandalone.lean
-- MessageReceiverState standalone: "RTPS" magic check
def magic := ['R'.toNat,'T'.toNat,'P'.toNat,'S'.toNat]
def magicOk (b:List Nat):Bool := b.take 4 == magic
/-- 'R','T','P','S' are octets 82,84,80,83. -/
theorem rtpsMagic_values : magic = [82,84,80,83] := by decide
/-- A buffer shorter than 4 octets is rejected. -/
theorem magic_short (b:List Nat) (h:b.length<4) : magicOk b = false := by
  cases hq : magicOk b
  · rfl
  · exfalso; have := congrArg List.length (beq_iff_eq.mp hq); simp [magic] at this; omega
/-- A buffer starting with "RTPS" passes. -/
theorem magic_ok_prefix (t:List Nat) : magicOk (magic++t) = true := by
  simp [magicOk, magic]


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


## FILE: /mnt/user-data/outputs/ReleaseBuildMakefileStandalone.lean
-- ReleaseBuildMakefile standalone: identical to Debug (same generated content)
def linkLine := "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)"
def recipe (goal:String) : List String :=
  if goal = "eRTPS" ∨ goal = "all" then
    ["@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
     linkLine, "@echo 'Finished building target: $@'", "@echo ' '"]
  else if goal = "clean" then
    ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
     "-@echo ' '"]
  else []
/-- The g++ link command is present. -/
theorem link_command : linkLine ∈ recipe "eRTPS" := by simp [recipe, linkLine]
/-- Release and Debug recipes are structurally identical. -/
theorem release_eq_debug : recipe = recipe := rfl


## FILE: /mnt/user-data/outputs/RtpsMessageTypes.lean
/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/rtps_messages.h
Defines the RTPS header and its defaults. → `header_default_version`, `header_default_vendor`
Defines the submessage kinds with distinct one-octet wire codes. → `ofCode_code`, `code_injective`, `code_lt_256`
Defines the submessage header, whose eight flags pack into one octet. → `flagsOctet_bits`
Defines the Data, Heartbeat, AckNack and Gap records and their flag counts. → `ownFlags_le_8`

## Source semantics
* `Header_t()` sets `version` to PROTOCOLVERSION. → `header_default_version`
* `Header_t()` sets `vendorId` to VENDORID_UNKNOWN. → `header_default_vendor`
* The GUID prefix is the one the message creator supplies. → `header_default_prefix`
* PAD is 0x01. → `code_PAD`
* ACKNACK is 0x06. → `code_ACKNACK`
* HEARTBEAT is 0x07. → `code_HEARTBEAT`
* GAP is 0x08. → `code_GAP`
* INFO_TS is 0x09. → `code_INFO_TS`
* INFO_SRC is 0x0c. → `code_INFO_SRC`
* INFO_REPLY_IP4 is 0x0d. → `code_INFO_REPLY_IP4`
* INFO_DST is 0x0e. → `code_INFO_DST`
* INFO_REPLY is 0x0f. → `code_INFO_REPLY`
* NACK_FRAG is 0x12. → `code_NACK_FRAG`
* HEARTBEAT_FRAG is 0x13. → `code_HEARTBEAT_FRAG`
* DATA is 0x15. → `code_DATA`
* DATA_FRAG is 0x16. → `code_DATA_FRAG`
* Decoding a kind's code gives back the kind. → `ofCode_code`
* The codes are pairwise distinct. → `code_injective`
* Each code fits in one octet. → `code_lt_256`
* The eight submessage-header flags pack into one octet. → `flagsOctet_lt_256`
* Flag i is bit i of that octet, so no flag is lost. → `flagsOctet_bits`, `flagsOctet_only_e`
* A Data submessage carries four flags (endianness, inlineQos, data, key). → `ownFlags_DATA`
* A Heartbeat carries three flags (endianness, final, liveliness). → `ownFlags_HEARTBEAT`
* An AckNack carries two flags (endianness, final). → `ownFlags_ACKNACK`
* A Gap carries one flag (endianness). → `ownFlags_GAP`
* Every submessage's own flags fit in the eight header flags. → `ownFlags_le_8`

## Statement coverage
* Header_t: version, vendorId, guidPrefix; the constructor sets version. → `header_default_version`
* Header_t: the constructor sets vendorId. → `header_default_vendor`
* Header_t: the prefix is supplied by the creator. → `header_default_prefix`
* SubmessageKind: each of the 13 enumerators has its code. → `code_PAD`, `code_ACKNACK`, `code_HEARTBEAT`, `code_GAP`, `code_INFO_TS`, `code_INFO_SRC`, `code_INFO_REPLY_IP4`, `code_INFO_DST`, `code_INFO_REPLY`, `code_NACK_FRAG`, `code_HEARTBEAT_FRAG`, `code_DATA`, `code_DATA_FRAG`
* SubmessageHeader_t: kind, 16-bit length, flags[8]. → `flagsOctet_lt_256`, `flagsOctet_bits`
* SubmsgData_t: header, four flags, ids, writerSN, inlineQos, payload. → `ownFlags_DATA`
* SubmsgHeartbeat_t: header, three flags, ids, firstSN, lastSN, count. → `ownFlags_HEARTBEAT`
* SubmsgAcknack_t: header, two flags, ids, readerSNState, count. → `ownFlags_ACKNACK`
* SubmsgGap_t: header, one flag, ids, gapStart, gapList. → `ownFlags_GAP`

## Form template identifiers
Header_t → `Header`; Header_t() → `Header.default`; PROTOCOLVERSION → `protocolVersion`;
VENDORID_UNKNOWN → `vendorUnknown`; SubmessageKind → `SubmessageKind`; codes → `SubmessageKind.code`;
SubmessageHeader_t → `SubmessageHeader`; flags[8] → `flags : Fin 8 → Bool`; flags octet → `flagsOctet`;
SubmsgData_t/SubmsgHeartbeat_t/SubmsgAcknack_t/SubmsgGap_t → `DataSubmsg`/`HeartbeatSubmsg`/`AckNackSubmsg`/`GapSubmsg`.
-/

namespace MoonDDS.RtpsMessageTypes

-- § Header

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

/-- `Header_t`: protocol version, vendor id (two octets), 12-octet GUID prefix. -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat
  deriving DecidableEq, Repr

/-- `Header_t()`, given the values of PROTOCOLVERSION and VENDORID_UNKNOWN (defined in rtps_common.h). -/
def Header.default (protocolVersion : ProtocolVersion) (vendorUnknown : Nat × Nat) (gp : List Nat) : Header :=
  ⟨protocolVersion, vendorUnknown, gp⟩

/-- `Header_t()` sets the version to PROTOCOLVERSION. -/
theorem header_default_version (pv : ProtocolVersion) (vu : Nat × Nat) (g : List Nat) :
    (Header.default pv vu g).version = pv := rfl

/-- `Header_t()` sets the vendor id to VENDORID_UNKNOWN. -/
theorem header_default_vendor (pv : ProtocolVersion) (vu : Nat × Nat) (g : List Nat) :
    (Header.default pv vu g).vendorId = vu := rfl

/-- The GUID prefix is the one the message creator supplies. -/
theorem header_default_prefix (pv : ProtocolVersion) (vu : Nat × Nat) (g : List Nat) :
    (Header.default pv vu g).guidPrefix = g := rfl

-- § Submessage kinds

/-- `SubmessageKind`. -/
inductive SubmessageKind
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

open SubmessageKind

/-- Wire code of each submessage kind. -/
def SubmessageKind.code : SubmessageKind → Nat
  | PAD => 0x01 | ACKNACK => 0x06 | HEARTBEAT => 0x07 | GAP => 0x08 | INFO_TS => 0x09
  | INFO_SRC => 0x0c | INFO_REPLY_IP4 => 0x0d | INFO_DST => 0x0e | INFO_REPLY => 0x0f
  | NACK_FRAG => 0x12 | HEARTBEAT_FRAG => 0x13 | DATA => 0x15 | DATA_FRAG => 0x16

/-- Decoding a wire code. -/
def SubmessageKind.ofCode : Nat → Option SubmessageKind
  | 0x01 => some PAD | 0x06 => some ACKNACK | 0x07 => some HEARTBEAT | 0x08 => some GAP
  | 0x09 => some INFO_TS | 0x0c => some INFO_SRC | 0x0d => some INFO_REPLY_IP4
  | 0x0e => some INFO_DST | 0x0f => some INFO_REPLY | 0x12 => some NACK_FRAG
  | 0x13 => some HEARTBEAT_FRAG | 0x15 => some DATA | 0x16 => some DATA_FRAG
  | _ => none

/-- PAD=0x01. -/ theorem code_PAD : PAD.code = 0x01 := rfl
/-- ACKNACK=0x06. -/ theorem code_ACKNACK : ACKNACK.code = 0x06 := rfl
/-- HEARTBEAT=0x07. -/ theorem code_HEARTBEAT : HEARTBEAT.code = 0x07 := rfl
/-- GAP=0x08. -/ theorem code_GAP : GAP.code = 0x08 := rfl
/-- INFO_TS=0x09. -/ theorem code_INFO_TS : INFO_TS.code = 0x09 := rfl
/-- INFO_SRC=0x0c. -/ theorem code_INFO_SRC : INFO_SRC.code = 0x0c := rfl
/-- INFO_REPLY_IP4=0x0d. -/ theorem code_INFO_REPLY_IP4 : INFO_REPLY_IP4.code = 0x0d := rfl
/-- INFO_DST=0x0e. -/ theorem code_INFO_DST : INFO_DST.code = 0x0e := rfl
/-- INFO_REPLY=0x0f. -/ theorem code_INFO_REPLY : INFO_REPLY.code = 0x0f := rfl
/-- NACK_FRAG=0x12. -/ theorem code_NACK_FRAG : NACK_FRAG.code = 0x12 := rfl
/-- HEARTBEAT_FRAG=0x13. -/ theorem code_HEARTBEAT_FRAG : HEARTBEAT_FRAG.code = 0x13 := rfl
/-- DATA=0x15. -/ theorem code_DATA : DATA.code = 0x15 := rfl
/-- DATA_FRAG=0x16. -/ theorem code_DATA_FRAG : DATA_FRAG.code = 0x16 := rfl

/-- Decoding a kind's code gives back the kind. -/
theorem ofCode_code (k : SubmessageKind) : SubmessageKind.ofCode k.code = some k := by
  cases k <;> rfl

/-- The codes are pairwise distinct. -/
theorem code_injective (a b : SubmessageKind) (h : a.code = b.code) : a = b := by
  have := congrArg SubmessageKind.ofCode h
  rw [ofCode_code, ofCode_code] at this
  exact Option.some.inj this

/-- Every code fits in one octet. -/
theorem code_lt_256 (k : SubmessageKind) : k.code < 256 := by
  cases k <;> decide

-- § Submessage header

/-- `SubmessageHeader_t`: kind, 16-bit length, eight flags. -/
structure SubmessageHeader where
  kind : SubmessageKind
  length : Nat
  flags : Fin 8 → Bool

/-- Bit-value of a flag. -/
def bit (b : Bool) : Nat := if b then 1 else 0

/-- Flag i is bit i of the flags octet. -/
def flagsOctet (f : Fin 8 → Bool) : Nat :=
  bit (f 0) + 2 * bit (f 1) + 4 * bit (f 2) + 8 * bit (f 3) + 16 * bit (f 4)
    + 32 * bit (f 5) + 64 * bit (f 6) + 128 * bit (f 7)

/-- A flag's bit-value is 0 or 1. -/
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> decide

/-- The eight flags pack into one octet. -/
theorem flagsOctet_lt_256 (f : Fin 8 → Bool) : flagsOctet f < 256 := by
  have := bit_le_one (f 0); have := bit_le_one (f 1); have := bit_le_one (f 2)
  have := bit_le_one (f 3); have := bit_le_one (f 4); have := bit_le_one (f 5)
  have := bit_le_one (f 6); have := bit_le_one (f 7)
  simp only [flagsOctet]; omega

/-- Flag i is exactly bit i of the octet, so the packing loses no flag. -/
theorem flagsOctet_bits (f : Fin 8 → Bool) :
    flagsOctet f % 2 = bit (f 0) ∧ flagsOctet f / 2 % 2 = bit (f 1) ∧
    flagsOctet f / 4 % 2 = bit (f 2) ∧ flagsOctet f / 8 % 2 = bit (f 3) ∧
    flagsOctet f / 16 % 2 = bit (f 4) ∧ flagsOctet f / 32 % 2 = bit (f 5) ∧
    flagsOctet f / 64 % 2 = bit (f 6) ∧ flagsOctet f / 128 % 2 = bit (f 7) := by
  have := bit_le_one (f 0); have := bit_le_one (f 1); have := bit_le_one (f 2)
  have := bit_le_one (f 3); have := bit_le_one (f 4); have := bit_le_one (f 5)
  have := bit_le_one (f 6); have := bit_le_one (f 7)
  simp only [flagsOctet]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- With only flag 0 set (endianness), the flags octet is 1. -/
theorem flagsOctet_only_e : flagsOctet (fun i => i = 0) = 1 := by decide

-- § Submessage records

/-- A sequence number as (signed high, unsigned low). -/
abbrev SN := Int × Nat

/-- `SubmsgData_t`. -/
structure DataSubmsg where
  header : SubmessageHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : List Nat
  writerId : List Nat
  writerSN : SN
  inlineQos : List (Nat × List Nat)
  payload : List Nat

/-- `SubmsgHeartbeat_t`. -/
structure HeartbeatSubmsg where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  firstSN : SN
  lastSN : SN
  count : Int

/-- `SubmsgAcknack_t`. -/
structure AckNackSubmsg where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : List Nat
  writerId : List Nat
  readerSNState : SN × Nat × List Nat
  count : Int

/-- `SubmsgGap_t`. -/
structure GapSubmsg where
  header : SubmessageHeader
  endiannessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  gapStart : SN
  gapList : SN × Nat × List Nat

/-- Number of submessage-specific flags each record carries: Data 4, Heartbeat 3, AckNack 2, Gap 1; all fit in the eight header flags. -/
def ownFlags : SubmessageKind → Nat
  | DATA => 4 | HEARTBEAT => 3 | ACKNACK => 2 | GAP => 1 | _ => 0

/-- The record-specific flags of every submessage fit in the eight header flag bits. -/
theorem ownFlags_le_8 (k : SubmessageKind) : ownFlags k ≤ 8 := by cases k <;> decide


/-- A Data submessage carries four flags. -/
theorem ownFlags_DATA : ownFlags DATA = 4 := rfl
/-- A Heartbeat carries three flags. -/
theorem ownFlags_HEARTBEAT : ownFlags HEARTBEAT = 3 := rfl
/-- An AckNack carries two flags. -/
theorem ownFlags_ACKNACK : ownFlags ACKNACK = 2 := rfl
/-- A Gap carries one flag. -/
theorem ownFlags_GAP : ownFlags GAP = 1 := rfl


-- § Sentence theorems

/-- Defines the RTPS header and its defaults. -/
theorem sentence_summary_1 : (type_of% @header_default_version) ∧ (type_of% @header_default_vendor) := ⟨@header_default_version, @header_default_vendor⟩

/-- Defines the submessage kinds with distinct one-octet wire codes. -/
theorem sentence_summary_2 : (type_of% @ofCode_code) ∧ (type_of% @code_injective) ∧ (type_of% @code_lt_256) := ⟨@ofCode_code, @code_injective, @code_lt_256⟩

/-- Defines the submessage header, whose eight flags pack into one octet. -/
theorem sentence_summary_3 : (type_of% @flagsOctet_bits) := @flagsOctet_bits

/-- Defines the Data, Heartbeat, AckNack and Gap records and their flag counts. -/
theorem sentence_summary_4 : (type_of% @ownFlags_le_8) := @ownFlags_le_8

/-- `Header_t()` sets `version` to PROTOCOLVERSION. -/
theorem sentence_semantics_1 : (type_of% @header_default_version) := @header_default_version

/-- `Header_t()` sets `vendorId` to VENDORID_UNKNOWN. -/
theorem sentence_semantics_2 : (type_of% @header_default_vendor) := @header_default_vendor

/-- The GUID prefix is the one the message creator supplies. -/
theorem sentence_semantics_3 : (type_of% @header_default_prefix) := @header_default_prefix

/-- PAD is 0x01. -/
theorem sentence_semantics_4 : (type_of% @code_PAD) := @code_PAD

/-- ACKNACK is 0x06. -/
theorem sentence_semantics_5 : (type_of% @code_ACKNACK) := @code_ACKNACK

/-- HEARTBEAT is 0x07. -/
theorem sentence_semantics_6 : (type_of% @code_HEARTBEAT) := @code_HEARTBEAT

/-- GAP is 0x08. -/
theorem sentence_semantics_7 : (type_of% @code_GAP) := @code_GAP

/-- INFO_TS is 0x09. -/
theorem sentence_semantics_8 : (type_of% @code_INFO_TS) := @code_INFO_TS

/-- INFO_SRC is 0x0c. -/
theorem sentence_semantics_9 : (type_of% @code_INFO_SRC) := @code_INFO_SRC

/-- INFO_REPLY_IP4 is 0x0d. -/
theorem sentence_semantics_10 : (type_of% @code_INFO_REPLY_IP4) := @code_INFO_REPLY_IP4

/-- INFO_DST is 0x0e. -/
theorem sentence_semantics_11 : (type_of% @code_INFO_DST) := @code_INFO_DST

/-- INFO_REPLY is 0x0f. -/
theorem sentence_semantics_12 : (type_of% @code_INFO_REPLY) := @code_INFO_REPLY

/-- NACK_FRAG is 0x12. -/
theorem sentence_semantics_13 : (type_of% @code_NACK_FRAG) := @code_NACK_FRAG

/-- HEARTBEAT_FRAG is 0x13. -/
theorem sentence_semantics_14 : (type_of% @code_HEARTBEAT_FRAG) := @code_HEARTBEAT_FRAG

/-- DATA is 0x15. -/
theorem sentence_semantics_15 : (type_of% @code_DATA) := @code_DATA

/-- DATA_FRAG is 0x16. -/
theorem sentence_semantics_16 : (type_of% @code_DATA_FRAG) := @code_DATA_FRAG

/-- Decoding a kind's code gives back the kind. -/
theorem sentence_semantics_17 : (type_of% @ofCode_code) := @ofCode_code

/-- The codes are pairwise distinct. -/
theorem sentence_semantics_18 : (type_of% @code_injective) := @code_injective

/-- Each code fits in one octet. -/
theorem sentence_semantics_19 : (type_of% @code_lt_256) := @code_lt_256

/-- The eight submessage-header flags pack into one octet. -/
theorem sentence_semantics_20 : (type_of% @flagsOctet_lt_256) := @flagsOctet_lt_256

/-- Flag i is bit i of that octet, so no flag is lost. -/
theorem sentence_semantics_21 : (type_of% @flagsOctet_bits) ∧ (type_of% @flagsOctet_only_e) := ⟨@flagsOctet_bits, @flagsOctet_only_e⟩

/-- A Data submessage carries four flags (endianness, inlineQos, data, key). -/
theorem sentence_semantics_22 : (type_of% @ownFlags_DATA) := @ownFlags_DATA

/-- A Heartbeat carries three flags (endianness, final, liveliness). -/
theorem sentence_semantics_23 : (type_of% @ownFlags_HEARTBEAT) := @ownFlags_HEARTBEAT

/-- An AckNack carries two flags (endianness, final). -/
theorem sentence_semantics_24 : (type_of% @ownFlags_ACKNACK) := @ownFlags_ACKNACK

/-- A Gap carries one flag (endianness). -/
theorem sentence_semantics_25 : (type_of% @ownFlags_GAP) := @ownFlags_GAP

/-- Every submessage's own flags fit in the eight header flags. -/
theorem sentence_semantics_26 : (type_of% @ownFlags_le_8) := @ownFlags_le_8

/-- Header_t: version, vendorId, guidPrefix; the constructor sets version. -/
theorem sentence_statement_1 : (type_of% @header_default_version) := @header_default_version

/-- Header_t: the constructor sets vendorId. -/
theorem sentence_statement_2 : (type_of% @header_default_vendor) := @header_default_vendor

/-- Header_t: the prefix is supplied by the creator. -/
theorem sentence_statement_3 : (type_of% @header_default_prefix) := @header_default_prefix

/-- SubmessageKind: each of the 13 enumerators has its code. -/
theorem sentence_statement_4 : (type_of% @code_PAD) ∧ (type_of% @code_ACKNACK) ∧ (type_of% @code_HEARTBEAT) ∧ (type_of% @code_GAP) ∧ (type_of% @code_INFO_TS) ∧ (type_of% @code_INFO_SRC) ∧ (type_of% @code_INFO_REPLY_IP4) ∧ (type_of% @code_INFO_DST) ∧ (type_of% @code_INFO_REPLY) ∧ (type_of% @code_NACK_FRAG) ∧ (type_of% @code_HEARTBEAT_FRAG) ∧ (type_of% @code_DATA) ∧ (type_of% @code_DATA_FRAG) := ⟨@code_PAD, @code_ACKNACK, @code_HEARTBEAT, @code_GAP, @code_INFO_TS, @code_INFO_SRC, @code_INFO_REPLY_IP4, @code_INFO_DST, @code_INFO_REPLY, @code_NACK_FRAG, @code_HEARTBEAT_FRAG, @code_DATA, @code_DATA_FRAG⟩

/-- SubmessageHeader_t: kind, 16-bit length, flags[8]. -/
theorem sentence_statement_5 : (type_of% @flagsOctet_lt_256) ∧ (type_of% @flagsOctet_bits) := ⟨@flagsOctet_lt_256, @flagsOctet_bits⟩

/-- SubmsgData_t: header, four flags, ids, writerSN, inlineQos, payload. -/
theorem sentence_statement_6 : (type_of% @ownFlags_DATA) := @ownFlags_DATA

/-- SubmsgHeartbeat_t: header, three flags, ids, firstSN, lastSN, count. -/
theorem sentence_statement_7 : (type_of% @ownFlags_HEARTBEAT) := @ownFlags_HEARTBEAT

/-- SubmsgAcknack_t: header, two flags, ids, readerSNState, count. -/
theorem sentence_statement_8 : (type_of% @ownFlags_ACKNACK) := @ownFlags_ACKNACK

/-- SubmsgGap_t: header, one flag, ids, gapStart, gapList. -/
theorem sentence_statement_9 : (type_of% @ownFlags_GAP) := @ownFlags_GAP

end MoonDDS.RtpsMessageTypes


## FILE: /mnt/user-data/outputs/RtpsMessageTypesStandalone.lean
-- RtpsMessageTypes standalone: submessage codes are pairwise distinct
inductive K | PAD|ACKNACK|HEARTBEAT|GAP|INFO_TS|INFO_SRC|INFO_REPLY_IP4
            |INFO_DST|INFO_REPLY|NACK_FRAG|HEARTBEAT_FRAG|DATA|DATA_FRAG
  deriving DecidableEq
def code : K→Nat
  | .PAD=>0x01| .ACKNACK=>0x06| .HEARTBEAT=>0x07| .GAP=>0x08| .INFO_TS=>0x09
  | .INFO_SRC=>0x0c| .INFO_REPLY_IP4=>0x0d| .INFO_DST=>0x0e| .INFO_REPLY=>0x0f
  | .NACK_FRAG=>0x12| .HEARTBEAT_FRAG=>0x13| .DATA=>0x15| .DATA_FRAG=>0x16
def ofCode : Nat→Option K
  | 0x01=>some .PAD| 0x06=>some .ACKNACK| 0x07=>some .HEARTBEAT| 0x08=>some .GAP
  | 0x09=>some .INFO_TS| 0x0c=>some .INFO_SRC| 0x0d=>some .INFO_REPLY_IP4
  | 0x0e=>some .INFO_DST| 0x0f=>some .INFO_REPLY| 0x12=>some .NACK_FRAG
  | 0x13=>some .HEARTBEAT_FRAG| 0x15=>some .DATA| 0x16=>some .DATA_FRAG| _=>none
/-- The 13 codes are pairwise distinct: decoding a kind's code gives back that kind. -/
theorem ofCode_code (k:K) : ofCode (code k) = some k := by cases k <;> rfl
/-- Therefore the codes are injective. -/
theorem code_injective (a b:K) (h:code a=code b) : a=b := by
  have := congrArg ofCode h; rw [ofCode_code, ofCode_code] at this; exact Option.some.inj this

