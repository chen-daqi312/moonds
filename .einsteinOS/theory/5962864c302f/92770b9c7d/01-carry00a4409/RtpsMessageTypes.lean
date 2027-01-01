/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/common/rtps_messages.h
The RTPS message header, the submessage id constants, the submessage structures and the
`CDRMessage_t` buffer type including its constructors/destructor behaviour.

## Source semantics
* Submessage ids: PAD=0x01, ACKNACK=0x06, HEARTBEAT=0x07, GAP=0x08, INFO_TS=0x09, INFO_SRC=0x0c,
  INFO_REPLY_IP4=0x0d, INFO_DST=0x0e, INFO_REPLY=0x0f, NACK_FRAG=0x12, HEARTBEAT_FRAG=0x13,
  DATA=0x15, DATA_FRAG=0x16.
* `Header_t()` initialises version and vendor id from the protocol macros.
* `CDRMessage_t()` allocates `RTPSMESSAGE_MAX_SIZE` bytes, pos = length = 0, big endian.
* `~CDRMessage_t()` frees the buffer if it is non-null.
* The copy constructor copies pos/length/max_size/endianness but allocates only `length` bytes and
  copies no payload (and frees an uninitialised pointer first - undefined behaviour).
* `pos`, `max_size` and `length` are 16-bit.

## Form template identifiers
Header_t -> Header ; SubmessageHeader_t -> SubHeader ; SubmsgData_t -> DataSub ;
SubmsgHeartbeat_t -> HeartbeatSub ; SubmsgAcknack_t -> AcknackSub ; SubmsgGap_t -> GapSub ;
SubmsgInfoTS_t -> InfoTsSub ; CDRMessage_t -> CdrMsg ; RTPSMESSAGE_MAX_SIZE -> maxMsgSize
-/

namespace RtpsMessageTypes

-- § submessage ids
abbrev PAD : Nat := 0x01
abbrev ACKNACK : Nat := 0x06
abbrev HEARTBEAT : Nat := 0x07
abbrev GAP : Nat := 0x08
abbrev INFO_TS : Nat := 0x09
abbrev INFO_SRC : Nat := 0x0c
abbrev INFO_REPLY_IP4 : Nat := 0x0d
abbrev INFO_DST : Nat := 0x0e
abbrev INFO_REPLY : Nat := 0x0f
abbrev NACK_FRAG : Nat := 0x12
abbrev HEARTBEAT_FRAG : Nat := 0x13
abbrev DATA : Nat := 0x15
abbrev DATA_FRAG : Nat := 0x16

/-- PAD is 0x01. -/
theorem pad_id : PAD = 1 := rfl
/-- ACKNACK is 0x06. -/
theorem acknack_id : ACKNACK = 6 := rfl
/-- HEARTBEAT is 0x07. -/
theorem heartbeat_id : HEARTBEAT = 7 := rfl
/-- GAP is 0x08. -/
theorem gap_id : GAP = 8 := rfl
/-- INFO_TS is 0x09. -/
theorem info_ts_id : INFO_TS = 9 := rfl
/-- INFO_SRC is 0x0c. -/
theorem info_src_id : INFO_SRC = 12 := rfl
/-- INFO_REPLY_IP4 is 0x0d. -/
theorem info_reply_ip4_id : INFO_REPLY_IP4 = 13 := rfl
/-- INFO_DST is 0x0e. -/
theorem info_dst_id : INFO_DST = 14 := rfl
/-- INFO_REPLY is 0x0f. -/
theorem info_reply_id : INFO_REPLY = 15 := rfl
/-- NACK_FRAG is 0x12. -/
theorem nack_frag_id : NACK_FRAG = 18 := rfl
/-- HEARTBEAT_FRAG is 0x13. -/
theorem heartbeat_frag_id : HEARTBEAT_FRAG = 19 := rfl
/-- DATA is 0x15. -/
theorem data_id : DATA = 21 := rfl
/-- DATA_FRAG is 0x16. -/
theorem data_frag_id : DATA_FRAG = 22 := rfl

/-- All submessage ids are pairwise different, so a receiver can dispatch on them. -/
theorem submessage_ids_nodup :
    [PAD, ACKNACK, HEARTBEAT, GAP, INFO_TS, INFO_SRC, INFO_REPLY_IP4, INFO_DST, INFO_REPLY,
     NACK_FRAG, HEARTBEAT_FRAG, DATA, DATA_FRAG].Nodup := by
  decide

/-- Every submessage id fits in one octet. -/
theorem submessage_ids_octet :
    ∀ i ∈ [PAD, ACKNACK, HEARTBEAT, GAP, INFO_TS, INFO_SRC, INFO_REPLY_IP4, INFO_DST, INFO_REPLY,
           NACK_FRAG, HEARTBEAT_FRAG, DATA, DATA_FRAG], i < 256 := by
  decide

-- § header and submessage structures
structure Header where
  version : Nat × Nat
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- `Header_t()`: version and vendor come from the protocol macros. -/
def mkHeader (pv : Nat × Nat) (vid : Nat × Nat) (g : List Nat) : Header :=
  { version := pv, vendorId := vid, guidPrefix := g }

/-- The default header takes the protocol version from the macro. -/
theorem header_version (pv vid g) : (mkHeader pv vid g).version = pv := rfl

/-- The default header takes the vendor id from the macro. -/
theorem header_vendor (pv vid g) : (mkHeader pv vid g).vendorId = vid := rfl

structure SubHeader where
  submessageId : Nat
  submessageLength : Nat
  flags : Nat

structure DataSub where
  hdr : SubHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Nat
  inlineQos : List Nat
  payload : List Nat

structure HeartbeatSub where
  hdr : SubHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : Nat
  writerId : Nat
  firstSN : Nat
  lastSN : Nat
  count : Nat

structure AcknackSub where
  hdr : SubHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : Nat
  writerId : Nat
  readerSNState : List Nat
  count : Nat

structure GapSub where
  hdr : SubHeader
  endiannessFlag : Bool
  readerId : Nat
  writerId : Nat
  gapStart : Nat
  gapList : List Nat

structure InfoTsSub where
  hdr : SubHeader
  timestamp : Nat × Nat

/-- A Data submessage carries its inline QoS as a list (possibly empty). -/
theorem dataSub_inlineQos_list (d : DataSub) : d.inlineQos.length ≥ 0 := Nat.zero_le _

-- § CDRMessage_t
/-- Model of `CDRMessage_t`: `bufCap` is the allocated size of `buffer`, `content` the initialised bytes. -/
structure CdrMsg where
  pos : Nat
  maxSize : Nat
  length : Nat
  bufCap : Nat
  content : List Nat
  bigEndian : Bool
  freed : Bool

/-- `CDRMessage_t()`. -/
def defaultMsg (maxMsgSize : Nat) : CdrMsg :=
  { pos := 0, maxSize := maxMsgSize, length := 0, bufCap := maxMsgSize, content := [],
    bigEndian := true, freed := false }

/-- `CDRMessage_t(CDRMessage_t&)`: allocates `length` bytes, copies no payload. -/
def copyMsg (src : CdrMsg) : CdrMsg :=
  { pos := src.pos, maxSize := src.maxSize, length := src.length, bufCap := src.length,
    content := [], bigEndian := src.bigEndian, freed := false }

/-- `~CDRMessage_t()`: free the buffer. -/
def destroyMsg (m : CdrMsg) : CdrMsg := { m with freed := true }

/-- The default constructor starts at position zero. -/
theorem default_pos (n : Nat) : (defaultMsg n).pos = 0 := rfl

/-- The default constructor starts empty. -/
theorem default_length (n : Nat) : (defaultMsg n).length = 0 := rfl

/-- The default constructor allocates the full maximum size. -/
theorem default_bufCap (n : Nat) : (defaultMsg n).bufCap = (defaultMsg n).maxSize := rfl

/-- The default constructor is big endian. -/
theorem default_bigEndian (n : Nat) : (defaultMsg n).bigEndian = true := rfl

/-- A default message satisfies length ≤ max_size. -/
theorem default_length_le (n : Nat) : (defaultMsg n).length ≤ (defaultMsg n).maxSize :=
  Nat.zero_le _

/-- The copy constructor copies position, capacity and length fields. -/
theorem copy_fields (s : CdrMsg) :
    (copyMsg s).pos = s.pos ∧ (copyMsg s).maxSize = s.maxSize ∧ (copyMsg s).length = s.length :=
  ⟨rfl, rfl, rfl⟩

/-- The copy constructor copies the endianness. -/
theorem copy_endian (s : CdrMsg) : (copyMsg s).bigEndian = s.bigEndian := rfl

/-- The copy allocates only `length` bytes. -/
theorem copy_bufCap (s : CdrMsg) : (copyMsg s).bufCap = s.length := rfl

/-- The copy does not carry the payload. -/
theorem copy_no_payload (s : CdrMsg) : (copyMsg s).content = [] := rfl

/-- A copy of a partly filled message has a buffer smaller than its declared `max_size`. -/
theorem copy_cap_lt_max (s : CdrMsg) (h : s.length < s.maxSize) :
    (copyMsg s).bufCap < (copyMsg s).maxSize := h

/-- The destructor frees the buffer. -/
theorem destroy_frees (m : CdrMsg) : (destroyMsg m).freed = true := rfl

/-- The destructor does not change the logical fields. -/
theorem destroy_keeps_length (m : CdrMsg) : (destroyMsg m).length = m.length := rfl

-- § 16-bit fields
/-- Truncation to `uint16_t`. -/
def toU16 (n : Nat) : Nat := n % 65536

/-- Sizes below 65536 survive storage in the 16-bit fields. -/
theorem u16_faithful (n : Nat) (h : n < 65536) : toU16 n = n := Nat.mod_eq_of_lt h

/-- Larger sizes wrap around. -/
theorem u16_wraps (n : Nat) : toU16 (n + 65536) = toU16 n := by
  unfold toU16
  omega

end RtpsMessageTypes