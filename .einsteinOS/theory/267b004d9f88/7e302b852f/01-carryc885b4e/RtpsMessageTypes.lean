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