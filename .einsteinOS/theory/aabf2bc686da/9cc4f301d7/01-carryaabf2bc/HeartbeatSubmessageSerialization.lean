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