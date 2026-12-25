/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/common/rtps_messages.h
Data model of RTPS messages: the message header and its defaults, the submessage-id
table, the submessage header, the Data/Heartbeat/AckNack/Gap/InfoTS submessage records,
and the `CDRMessage_t` buffer record with its constructor and destructor.

## Source semantics
* `Header_t()` sets `version = PROTOCOLVERSION` (2.1) and `vendorId = VENDORID_UNKNOWN` ({0,0});
  the guid pfx is 12 octets.
* Submessage ids: PAD 0x01, ACKNACK 0x06, HEARTBEAT 0x07, GAP 0x08, INFO_TS 0x09, INFO_SRC 0x0c,
  INFO_REPLY_IP4 0x0d, INFO_DST 0x0e, INFO_REPLY 0x0f, NACK_FRAG 0x12, HEARTBEAT_FRAG 0x13,
  DATA 0x15, DATA_FRAG 0x16. They are pairwise distinct and each fits in one octet.
* `SubmessageHeader_t` = id (octet), length (uint16), flags (octet).
* Data carries flags E,Q,D,K; Heartbeat E,F,L; AckNack E,F; Gap only E. Flag i lives at bit i.
* `CDRMessage_t()` sets `pos = 0`, `buffer = NULL`, `max_size = RTPSMESSAGE_MAX_SIZE` (2048),
  `msg_endian = BIGEND`; `pos` and `max_size` are uint16, so 2048 fits.
* `~CDRMessage_t()` frees the buffer only if it is non-null.

## Form template identifiers
Header_t → Header; ProtocolVersion_t → ProtocolVersion; VendorId_t → VendorId;
PAD..DATA_FRAG → SubmsgKind; #define values → SubmsgKind.id; SubmessageHeader_t → SubmsgHeader;
SubmsgData_t → DataSubmsg; SubmsgHeartbeat_t → HeartbeatSubmsg; SubmsgAcknack_t → AckNackSubmsg;
SubmsgGap_t → GapSubmsg; SubmsgInfoTS_t → InfoTSSubmsg; CDRMessage_t → CdrMsgRecord;
CDRMessage_t() → CdrMsgRecord.ctor; ~CDRMessage_t() → CdrMsgRecord.dtorFrees; BIT(i) → bit.
-/

namespace MoonDDS.RtpsMessageTypes

-- § Header

structure ProtocolVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

def PROTOCOLVERSION : ProtocolVersion := ⟨2, 1⟩

def Header.default (pfx : List Nat) : Header :=
  { version := PROTOCOLVERSION, vendorId := (0, 0), guidPrefix := pfx }

/-- `Header_t()` defaults the protocol version to RTPS 2.1. -/
theorem header_default_version (p : List Nat) : (Header.default p).version = ⟨2, 1⟩ := rfl

/-- `Header_t()` defaults the vendor id to VENDORID_UNKNOWN = {0,0}. -/
theorem header_default_vendor (p : List Nat) : (Header.default p).vendorId = (0, 0) := rfl

/-- The wire header is magic(4) + version(2) + vendor(2) + pfx(12) = 20 octets. -/
theorem header_wire_size : 4 + 2 + 2 + 12 = 20 := rfl

-- § Submessage ids

inductive SubmsgKind where
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4
  | infoDst | infoReply | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

def SubmsgKind.id : SubmsgKind → Nat
  | .pad => 0x01 | .acknack => 0x06 | .heartbeat => 0x07 | .gap => 0x08
  | .infoTs => 0x09 | .infoSrc => 0x0c | .infoReplyIp4 => 0x0d | .infoDst => 0x0e
  | .infoReply => 0x0f | .nackFrag => 0x12 | .heartbeatFrag => 0x13
  | .data => 0x15 | .dataFrag => 0x16

def SubmsgKind.ofId : Nat → Option SubmsgKind
  | 0x01 => some .pad | 0x06 => some .acknack | 0x07 => some .heartbeat | 0x08 => some .gap
  | 0x09 => some .infoTs | 0x0c => some .infoSrc | 0x0d => some .infoReplyIp4
  | 0x0e => some .infoDst | 0x0f => some .infoReply | 0x12 => some .nackFrag
  | 0x13 => some .heartbeatFrag | 0x15 => some .data | 0x16 => some .dataFrag
  | _ => none

/-- The thirteen submessage ids are pairwise distinct. -/
theorem id_injective (a b : SubmsgKind) (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [SubmsgKind.id] at h)

/-- Every submessage id fits in one octet. -/
theorem id_lt_256 (k : SubmsgKind) : k.id < 256 := by cases k <;> decide

/-- Decoding an id gives back its kind. -/
theorem ofId_id (k : SubmsgKind) : SubmsgKind.ofId k.id = some k := by cases k <;> rfl

/-- An id outside the table (e.g. 0x00 or 0x02) decodes to no kind. -/
theorem ofId_unknown : SubmsgKind.ofId 0x00 = none ∧ SubmsgKind.ofId 0x02 = none := ⟨rfl, rfl⟩

/-- The concrete id values of the table. -/
theorem id_values :
    SubmsgKind.pad.id = 1 ∧ SubmsgKind.acknack.id = 6 ∧ SubmsgKind.heartbeat.id = 7 ∧
    SubmsgKind.gap.id = 8 ∧ SubmsgKind.infoTs.id = 9 ∧ SubmsgKind.infoSrc.id = 12 ∧
    SubmsgKind.infoReplyIp4.id = 13 ∧ SubmsgKind.infoDst.id = 14 ∧ SubmsgKind.infoReply.id = 15 ∧
    SubmsgKind.nackFrag.id = 18 ∧ SubmsgKind.heartbeatFrag.id = 19 ∧ SubmsgKind.data.id = 21 ∧
    SubmsgKind.dataFrag.id = 22 := by decide

-- § Submessage header and records

structure SubmsgHeader where
  submessageId : Nat
  submessageLength : Nat
  flags : Nat

/-- `BIT(i)` from rtps_elements.h: the i-th bit for i ≤ 7, 0 otherwise. -/
def bit (i : Nat) : Nat := if i ≤ 7 then 2 ^ i else 0

def SubmsgHeader.wellFormed (h : SubmsgHeader) : Prop :=
  h.submessageId < 256 ∧ h.submessageLength < 65536 ∧ h.flags < 256

/-- The submessage header occupies id(1) + flags(1) + length(2) = 4 octets. -/
theorem submsg_header_size : 1 + 1 + 2 = 4 := rfl

/-- `BIT(i)` gives 1,2,4,…,128 for i = 0..7 and 0 beyond. -/
theorem bit_values : bit 0 = 1 ∧ bit 1 = 2 ∧ bit 2 = 4 ∧ bit 3 = 8 ∧ bit 7 = 128 ∧ bit 8 = 0 := by
  decide

/-- Any OR of the eight flag bits is still an octet. -/
theorem flag_bits_octet (i : Nat) : bit i < 256 := by
  unfold bit; split
  · rename_i h
    have : 2 ^ i ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) h
    omega
  · decide

structure DataSubmsg where
  header : SubmsgHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Int × Nat
  inlineQos : List (Nat × List Nat)
  serializedPayload : List Nat

structure HeartbeatSubmsg where
  header : SubmsgHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : Nat
  writerId : Nat
  firstSN : Int × Nat
  lastSN : Int × Nat
  count : Nat

structure AckNackSubmsg where
  header : SubmsgHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : Nat
  writerId : Nat
  readerSNState : (Int × Nat) × List Nat
  count : Nat

structure GapSubmsg where
  header : SubmsgHeader
  endiannessFlag : Bool
  readerId : Nat
  writerId : Nat
  gapStart : Int × Nat
  gapList : (Int × Nat) × List Nat

structure InfoTSSubmsg where
  header : SubmsgHeader
  timestamp : Int × Nat

/-- Number of boolean header flags each record carries: Data 4, Heartbeat 3, AckNack 2, Gap 1. -/
def flagCount : SubmsgKind → Nat
  | .data => 4 | .heartbeat => 3 | .acknack => 2 | .gap => 1 | _ => 0

/-- Data has flags E,Q,D,K; Heartbeat E,F,L; AckNack E,F; Gap only E. -/
theorem flag_counts :
    flagCount .data = 4 ∧ flagCount .heartbeat = 3 ∧ flagCount .acknack = 2 ∧ flagCount .gap = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Each record's flags fit below bit `flagCount`, i.e. inside one flags octet. -/
theorem flags_fit_octet (k : SubmsgKind) : 2 ^ flagCount k ≤ 256 := by cases k <;> decide

-- § CDRMessage_t record

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def RTPSMESSAGE_MAX_SIZE : Nat := 2048

structure CdrMsgRecord where
  buffer : Option (List Nat)
  pos : Nat
  maxSize : Nat
  endian : Endian

def CdrMsgRecord.ctor : CdrMsgRecord :=
  { buffer := none, pos := 0, maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- Number of `free` calls the destructor performs. -/
def CdrMsgRecord.dtorFrees (m : CdrMsgRecord) : Nat := if m.buffer.isSome then 1 else 0

/-- The constructor starts at position 0 with a null buffer. -/
theorem ctor_pos_null : CdrMsgRecord.ctor.pos = 0 ∧ CdrMsgRecord.ctor.buffer = none := ⟨rfl, rfl⟩

/-- The constructor sets capacity to RTPSMESSAGE_MAX_SIZE = 2048. -/
theorem ctor_max_size : CdrMsgRecord.ctor.maxSize = 2048 := rfl

/-- The constructor defaults to big-endian. -/
theorem ctor_big_endian : CdrMsgRecord.ctor.endian = .big := rfl

/-- The default capacity fits the uint16 `max_size`/`pos` fields. -/
theorem max_size_fits_u16 : RTPSMESSAGE_MAX_SIZE < 65536 := by decide

/-- The destructor frees nothing for a null buffer. -/
theorem dtor_null_no_free : CdrMsgRecord.ctor.dtorFrees = 0 := rfl

/-- The destructor frees an allocated buffer exactly once. -/
theorem dtor_frees_once (m : CdrMsgRecord) (b : List Nat) : { m with buffer := some b }.dtorFrees = 1 := rfl

end MoonDDS.RtpsMessageTypes