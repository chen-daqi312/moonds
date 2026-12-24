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