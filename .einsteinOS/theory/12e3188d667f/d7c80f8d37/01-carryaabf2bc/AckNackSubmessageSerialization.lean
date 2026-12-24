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