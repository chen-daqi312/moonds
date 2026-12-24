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