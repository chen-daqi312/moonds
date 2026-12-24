/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/rtps_messages.h
Data model of an RTPS message as the reference declares it: the message header, the
submessage-kind enumeration with its wire codes, the submessage header, the four
submessage records (DATA, HEARTBEAT, ACKNACK, GAP) and the serialized CDR message buffer.

## Source semantics
* `Header_t` holds a protocol version, a vendor id and a 12-octet GUID prefix; its
  constructor sets the version to the library protocol version and the vendor to
  VENDORID_UNKNOWN (octets 0,0); the GUID prefix keeps its own default.
* `SubmessageKind` assigns fixed one-octet codes: PAD 0x01, ACKNACK 0x06, HEARTBEAT 0x07,
  GAP 0x08, INFO_TS 0x09, INFO_SRC 0x0c, INFO_REPLY_IP4 0x0d, INFO_DST 0x0e, INFO_REPLY 0x0f,
  NACK_FRAG 0x12, HEARTBEAT_FRAG 0x13, DATA 0x15, DATA_FRAG 0x16. Codes are pairwise distinct.
* `SubmessageHeader_t` = (kind, 16-bit length, flags octet).
* DATA carries 4 flags (endianness, inlineQos, data, key), reader/writer ids, a writer
  sequence number, an inline-QoS parameter list and a serialized payload.
  HEARTBEAT carries 3 flags (endianness, final, liveliness), ids, first/last SN and a count.
  ACKNACK carries 2 flags (endianness, final), ids, a reader SN-set state and a count.
  GAP carries 1 flag (endianness), ids, a gap start SN and a gap SN-set.
* `CDRMessage_t` default: pos 0, no buffer, max_size = RTPSMESSAGE_MAX_SIZE, endianness BIGEND.
  pos / max_size / length are uint16 fields (values are stored modulo 65536).
  The destructor frees the buffer only when it is non-null.

## Form template identifiers
Header_t → Header; ProtocolVersion_t → ProtocolVersion; VendorId_t → VendorId;
GuidPrefix_t → GuidPrefix (List of octets); SubmessageKind → SubmessageKind, its value → SubmessageKind.code;
SubmessageHeader_t → SubmessageHeader; SubmsgData_t → SubmsgData; SubmsgHeartbeat_t → SubmsgHeartbeat;
SubmsgAcknack_t → SubmsgAcknack; SubmsgGap_t → SubmsgGap; CDRMessage_t → CdrMessage;
CDRMessage_t() → CdrMessage.default; ~CDRMessage_t → CdrMessage.release;
RTPSMESSAGE_MAX_SIZE → maxSizeDefault (parameter); PROTOCOLVERSION → pv (parameter);
BIGEND/LITTLEEND → Endian.big/Endian.little; uint16 field store → storeU16.
-/

namespace MoonDDS.RtpsMessageTypes

-- § Basic identifiers

/-- Message endianness, `Endianness_t`. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- Protocol version: major and minor octets. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

/-- Vendor id: two octets. -/
structure VendorId where
  v0 : Nat
  v1 : Nat
  deriving DecidableEq, Repr

/-- `VENDORID_UNKNOWN`: both octets zero (RTPS value). -/
def vendorUnknown : VendorId := ⟨0, 0⟩

/-- Sequence number: signed high word (32-bit pattern) and unsigned low word. -/
structure SequenceNumber where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

/-- Inline parameter: id, length, value octets. -/
structure Parameter where
  parameterId : Nat
  length : Nat
  value : List Nat
  deriving DecidableEq, Repr

-- § Header

/-- RTPS message header `Header_t`. -/
structure Header where
  version : ProtocolVersion
  vendorId : VendorId
  guidPrefix : List Nat
  deriving DecidableEq, Repr

/-- `Header_t()`: version from PROTOCOLVERSION, vendor unknown, GUID prefix default-constructed. -/
def Header.default (pv : ProtocolVersion) (gp0 : List Nat) : Header :=
  { version := pv, vendorId := vendorUnknown, guidPrefix := gp0 }

/-- The constructor sets the version to the library protocol version. -/
theorem header_default_version (pv : ProtocolVersion) (gp0 : List Nat) :
    (Header.default pv gp0).version = pv := rfl

/-- The constructor sets the vendor id to VENDORID_UNKNOWN. -/
theorem header_default_vendor (pv : ProtocolVersion) (gp0 : List Nat) :
    (Header.default pv gp0).vendorId = ⟨0, 0⟩ := rfl

/-- The constructor leaves the GUID prefix at its own default value. -/
theorem header_default_guid (pv : ProtocolVersion) (gp0 : List Nat) :
    (Header.default pv gp0).guidPrefix = gp0 := rfl

/-- The destructor does nothing: header values are fully determined by their fields. -/
theorem header_ext (a b : Header) (h1 : a.version = b.version) (h2 : a.vendorId = b.vendorId)
    (h3 : a.guidPrefix = b.guidPrefix) : a = b := by
  cases a; cases b; simp_all

-- § Submessage kinds

/-- The submessage kinds of the reference enumeration. -/
inductive SubmessageKind where
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4
  | infoDst | infoReply | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

/-- Wire code of each submessage kind. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .pad => 0x01
  | .acknack => 0x06
  | .heartbeat => 0x07
  | .gap => 0x08
  | .infoTs => 0x09
  | .infoSrc => 0x0c
  | .infoReplyIp4 => 0x0d
  | .infoDst => 0x0e
  | .infoReply => 0x0f
  | .nackFrag => 0x12
  | .heartbeatFrag => 0x13
  | .data => 0x15
  | .dataFrag => 0x16

/-- PAD = 0x01. -/
theorem code_pad : SubmessageKind.pad.code = 0x01 := rfl
/-- ACKNACK = 0x06. -/
theorem code_acknack : SubmessageKind.acknack.code = 0x06 := rfl
/-- HEARTBEAT = 0x07. -/
theorem code_heartbeat : SubmessageKind.heartbeat.code = 0x07 := rfl
/-- GAP = 0x08. -/
theorem code_gap : SubmessageKind.gap.code = 0x08 := rfl
/-- INFO_TS = 0x09. -/
theorem code_infoTs : SubmessageKind.infoTs.code = 0x09 := rfl
/-- INFO_SRC = 0x0c. -/
theorem code_infoSrc : SubmessageKind.infoSrc.code = 0x0c := rfl
/-- INFO_REPLY_IP4 = 0x0d. -/
theorem code_infoReplyIp4 : SubmessageKind.infoReplyIp4.code = 0x0d := rfl
/-- INFO_DST = 0x0e. -/
theorem code_infoDst : SubmessageKind.infoDst.code = 0x0e := rfl
/-- INFO_REPLY = 0x0f. -/
theorem code_infoReply : SubmessageKind.infoReply.code = 0x0f := rfl
/-- NACK_FRAG = 0x12. -/
theorem code_nackFrag : SubmessageKind.nackFrag.code = 0x12 := rfl
/-- HEARTBEAT_FRAG = 0x13. -/
theorem code_heartbeatFrag : SubmessageKind.heartbeatFrag.code = 0x13 := rfl
/-- DATA = 0x15. -/
theorem code_data : SubmessageKind.data.code = 0x15 := rfl
/-- DATA_FRAG = 0x16. -/
theorem code_dataFrag : SubmessageKind.dataFrag.code = 0x16 := rfl

/-- Every code fits in one octet. -/
theorem code_lt_256 (k : SubmessageKind) : k.code < 256 := by
  cases k <;> decide

/-- Codes are pairwise distinct: the code determines the kind. -/
theorem code_injective (a b : SubmessageKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [SubmessageKind.code] at h)

/-- Decoding a submessage id octet. -/
def SubmessageKind.ofCode : Nat → Option SubmessageKind
  | 0x01 => some .pad
  | 0x06 => some .acknack
  | 0x07 => some .heartbeat
  | 0x08 => some .gap
  | 0x09 => some .infoTs
  | 0x0c => some .infoSrc
  | 0x0d => some .infoReplyIp4
  | 0x0e => some .infoDst
  | 0x0f => some .infoReply
  | 0x12 => some .nackFrag
  | 0x13 => some .heartbeatFrag
  | 0x15 => some .data
  | 0x16 => some .dataFrag
  | _ => none

/-- Decoding inverts encoding. -/
theorem ofCode_code (k : SubmessageKind) : SubmessageKind.ofCode k.code = some k := by
  cases k <;> rfl

/-- Octet 0x00 (and any unlisted octet such as 0x02) is not a submessage kind. -/
theorem ofCode_unknown : SubmessageKind.ofCode 0 = none ∧ SubmessageKind.ofCode 2 = none :=
  ⟨rfl, rfl⟩

-- § Submessage header and submessage records

/-- `SubmessageHeader_t`: kind, 16-bit length, flags octet. -/
structure SubmessageHeader where
  submessageId : SubmessageKind
  submessageLength : Nat
  flags : Nat
  deriving DecidableEq, Repr

/-- `SubmsgData_t`. -/
structure SubmsgData where
  header : SubmessageHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : List Nat
  writerId : List Nat
  writerSN : SequenceNumber
  inlineQos : List Parameter
  serializedPayload : List Nat

/-- `SubmsgHeartbeat_t`. -/
structure SubmsgHeartbeat where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  firstSN : SequenceNumber
  lastSN : SequenceNumber
  count : Nat

/-- `SubmsgAcknack_t` (SN-set kept abstract as its type parameter). -/
structure SubmsgAcknack (SNSet : Type) where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : List Nat
  writerId : List Nat
  readerSNState : SNSet
  count : Nat

/-- `SubmsgGap_t` (SN-set kept abstract as its type parameter). -/
structure SubmsgGap (SNSet : Type) where
  header : SubmessageHeader
  endiannessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  gapStart : SequenceNumber
  gapList : SNSet

/-- The boolean flags carried by each record, in declaration order. -/
def SubmsgData.flagList (d : SubmsgData) : List Bool :=
  [d.endiannessFlag, d.inlineQosFlag, d.dataFlag, d.keyFlag]
/-- Heartbeat flags. -/
def SubmsgHeartbeat.flagList (h : SubmsgHeartbeat) : List Bool :=
  [h.endiannessFlag, h.finalFlag, h.livelinessFlag]
/-- AckNack flags. -/
def SubmsgAcknack.flagList {S : Type} (a : SubmsgAcknack S) : List Bool :=
  [a.endiannessFlag, a.finalFlag]
/-- Gap flags. -/
def SubmsgGap.flagList {S : Type} (g : SubmsgGap S) : List Bool :=
  [g.endiannessFlag]

/-- DATA carries four flags, the first being endianness. -/
theorem data_flags (d : SubmsgData) :
    d.flagList.length = 4 ∧ d.flagList.head? = some d.endiannessFlag := ⟨rfl, rfl⟩
/-- HEARTBEAT carries three flags, the first being endianness. -/
theorem heartbeat_flags (h : SubmsgHeartbeat) :
    h.flagList.length = 3 ∧ h.flagList.head? = some h.endiannessFlag := ⟨rfl, rfl⟩
/-- ACKNACK carries two flags, the first being endianness. -/
theorem acknack_flags {S : Type} (a : SubmsgAcknack S) :
    a.flagList.length = 2 ∧ a.flagList.head? = some a.endiannessFlag := ⟨rfl, rfl⟩
/-- GAP carries only the endianness flag. -/
theorem gap_flags {S : Type} (g : SubmsgGap S) :
    g.flagList = [g.endiannessFlag] := rfl

-- § CDR message buffer

/-- uint16 field store: the value kept is the argument modulo 65536. -/
def storeU16 (n : Nat) : Nat := n % 65536

/-- A uint16 field always holds a value below 65536. -/
theorem storeU16_lt (n : Nat) : storeU16 n < 65536 := Nat.mod_lt _ (by decide)

/-- A uint16 field stores small values exactly. -/
theorem storeU16_of_lt (n : Nat) (h : n < 65536) : storeU16 n = n := Nat.mod_eq_of_lt h

/-- `CDRMessage_t`: buffer (none = NULL), write position, capacity, length, endianness. -/
structure CdrMessage where
  buffer : Option (List Nat)
  pos : Nat
  maxSize : Nat
  length : Nat
  msgEndian : Endian
  deriving DecidableEq, Repr

/-- `CDRMessage_t()`; `length` is left uninitialised by the source and is a parameter here. -/
def CdrMessage.default (maxSizeDefault len0 : Nat) : CdrMessage :=
  { buffer := none, pos := 0, maxSize := storeU16 maxSizeDefault, length := len0,
    msgEndian := .big }

/-- A fresh message starts at position 0. -/
theorem default_pos (m l : Nat) : (CdrMessage.default m l).pos = 0 := rfl
/-- A fresh message has no buffer. -/
theorem default_buffer (m l : Nat) : (CdrMessage.default m l).buffer = none := rfl
/-- A fresh message has capacity RTPSMESSAGE_MAX_SIZE (as stored in a uint16). -/
theorem default_maxSize (m l : Nat) (h : m < 65536) : (CdrMessage.default m l).maxSize = m := by
  simp [CdrMessage.default, storeU16_of_lt m h]
/-- A fresh message is big-endian. -/
theorem default_endian (m l : Nat) : (CdrMessage.default m l).msgEndian = .big := rfl

/-- `~CDRMessage_t`: frees the buffer when it is non-null; otherwise nothing happens. -/
def CdrMessage.release (c : CdrMessage) : CdrMessage :=
  match c.buffer with
  | some _ => { c with buffer := none }
  | none => c

/-- After destruction no buffer remains. -/
theorem release_buffer (c : CdrMessage) : c.release.buffer = none := by
  unfold CdrMessage.release; split <;> simp_all

/-- Destroying a message without buffer changes nothing. -/
theorem release_null (c : CdrMessage) (h : c.buffer = none) : c.release = c := by
  simp [CdrMessage.release, h]

/-- Destruction is idempotent (no double free). -/
theorem release_idem (c : CdrMessage) : c.release.release = c.release :=
  release_null _ (release_buffer c)

/-- Destruction touches only the buffer. -/
theorem release_keeps (c : CdrMessage) :
    c.release.pos = c.pos ∧ c.release.maxSize = c.maxSize ∧ c.release.msgEndian = c.msgEndian := by
  unfold CdrMessage.release; split <;> simp

end MoonDDS.RtpsMessageTypes