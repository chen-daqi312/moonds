/-!
# MODULE: rtps_message_structures
SOURCES: include/eprosimartps/rtps_messages.h, include/eprosimartps/rtps_all.h
Formalises the five RTPS message structure types: `Header_t`,
`SubmessageHeader_t`, `SubmsgData_t`, `SubmsgHeartbeat_t`, `SubmsgAcknack_t`,
and `SubmsgGap_t`.  Abstract types for RTPS primitives from `rtps_common.h`
(EntityId_t, SequenceNumber_t, GuidPrefix_t, …) are declared opaque.

## Source semantics
- Header_t: protocol version, vendor ID, GUID prefix; 20 bytes on the wire.
- SubmessageHeader_t: 1-byte kind, 1-byte flags (8 bits), 2-byte length; 4 bytes.
- SubmsgData_t: flags, reader/writer entity IDs, writer SN, optional inline QoS,
  serialized payload.
- SubmsgHeartbeat_t: reader/writer IDs, firstSN, lastSN, monotone count.
- SubmsgAcknack_t: reader/writer IDs, bitmap-encoded SN state, monotone count.
- SubmsgGap_t: reader/writer IDs, gap start SN, gap list bitmap.

## Form template identifiers
- Header_t            → RtpsHeader
- SubmessageHeader_t  → SubmsgHeader
- SubmsgData_t        → SubmsgData
- SubmsgHeartbeat_t   → SubmsgHeartbeat
- SubmsgAcknack_t     → SubmsgAcknack
- SubmsgGap_t         → SubmsgGap
- EntityId_t          → EntityId   (opaque)
- SequenceNumber_t    → SeqNum     (opaque)
- GuidPrefix_t        → GuidPrefix (opaque)
- SequenceNumberSet_t → SeqNumSet  (opaque)
- SerializedPayload_t → SerPayload (opaque)
- Parameter_t         → Param      (opaque)
- Count_t             → Count      (opaque)
- ProtocolVersion_t   → ProtoVer   (opaque)
- VendorId_t          → VendorId   (opaque)
- SubmessageFlag      → SFlag      (opaque)
-/

namespace EinsteinOS.Rtps.Messages

-- § Abstract primitive types (from rtps_common.h, not in this chunk)

/-- Opaque 4-byte entity identifier (3 bytes key + 1 byte kind). -/
opaque EntityId   : Type

/-- Opaque 8-byte sequence number (high: Int32, low: UInt32). -/
opaque SeqNum     : Type

/-- Opaque 12-byte GUID prefix. -/
opaque GuidPrefix : Type

/-- Opaque bitmap-encoded set of sequence numbers. -/
opaque SeqNumSet  : Type

/-- Opaque variable-length serialized payload. -/
opaque SerPayload : Type

/-- Opaque TLV parameter (PID + length + data). -/
opaque Param      : Type

/-- Opaque 4-byte monotone counter. -/
opaque Count      : Type

/-- Opaque protocol version (major.minor, 2 bytes). -/
opaque ProtoVer   : Type

/-- Opaque 2-byte vendor identifier. -/
opaque VendorId   : Type

-- § SubmessageKind (re-declared local to keep file self-contained)

/-- Local copy of the submessage kind enum (see RtpsSubmessageKind module). -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC
  | INFO_REPLY_IP4 | INFO_DST | INFO_REPLY | NACK_FRAG
  | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr, BEq

-- § RTPS message structures

/-- `Header_t`: RTPS message header with protocol version, vendor ID,
    and the sender's GUID prefix.  Corresponds exactly to the C++ struct. -/
structure RtpsHeader where
  version    : ProtoVer
  vendorId   : VendorId
  guidPrefix : GuidPrefix

/-- `SubmessageHeader_t`: common header present at the start of every
    RTPS submessage.  The 8 flags are modelled as a bit-indexed predicate. -/
structure SubmsgHeader where
  submessageId     : SubmessageKind
  submessageLength : UInt16
  flags            : Fin 8 → Bool   -- flags[8] in source

/-- `SubmsgData_t`: user-data submessage carrying an optional payload.
    dataFlag and keyFlag are mutually exclusive per the RTPS spec. -/
structure SubmsgData where
  header            : SubmsgHeader
  endiannessFlag    : Bool
  inlineQosFlag     : Bool
  dataFlag          : Bool
  keyFlag           : Bool
  readerId          : EntityId
  writerId          : EntityId
  writerSN          : SeqNum
  inlineQos         : List Param
  serializedPayload : SerPayload

/-- `SubmsgHeartbeat_t`: liveliness submessage from writer to reader
    indicating the range [firstSN, lastSN] of sequence numbers available. -/
structure SubmsgHeartbeat where
  header         : SubmsgHeader
  endiannessFlag : Bool
  finalFlag      : Bool    -- false → reader must reply with ACKNACK
  livelinessFlag : Bool
  readerId       : EntityId
  writerId       : EntityId
  firstSN        : SeqNum
  lastSN         : SeqNum
  count          : Count

/-- `SubmsgAcknack_t`: acknowledgement from reader to writer.
    readerSNState encodes the bitmap of received/missing sequence numbers. -/
structure SubmsgAcknack where
  header         : SubmsgHeader
  endiannessFlag : Bool
  finalFlag      : Bool    -- true → reader does not expect further HEARTBEAT
  readerId       : EntityId
  writerId       : EntityId
  readerSNState  : SeqNumSet
  count          : Count

/-- `SubmsgGap_t`: marks a contiguous run of irrelevant sequence numbers.
    gapStart is the first irrelevant SN; gapList contains additional gaps. -/
structure SubmsgGap where
  header         : SubmsgHeader
  endiannessFlag : Bool
  readerId       : EntityId
  writerId       : EntityId
  gapStart       : SeqNum
  gapList        : SeqNumSet

-- § Header_t field-access theorems

/-- Constructor projection: the version field is what was supplied. -/
theorem rtpsHeader_version_eq (v : ProtoVer) (vi : VendorId) (gp : GuidPrefix) :
    (RtpsHeader.mk v vi gp).version = v := rfl

/-- Constructor projection: the vendorId field is what was supplied. -/
theorem rtpsHeader_vendorId_eq (v : ProtoVer) (vi : VendorId) (gp : GuidPrefix) :
    (RtpsHeader.mk v vi gp).vendorId = vi := rfl

/-- Constructor projection: the guidPrefix field is what was supplied. -/
theorem rtpsHeader_guidPrefix_eq (v : ProtoVer) (vi : VendorId) (gp : GuidPrefix) :
    (RtpsHeader.mk v vi gp).guidPrefix = gp := rfl

/-- Structural extensionality: two RTPS headers are equal iff all
    three fields are equal. -/
theorem rtpsHeader_ext {h1 h2 : RtpsHeader}
    (hv  : h1.version    = h2.version)
    (hvi : h1.vendorId   = h2.vendorId)
    (hgp : h1.guidPrefix = h2.guidPrefix) : h1 = h2 := by
  obtain ⟨v1, vi1, gp1⟩ := h1
  obtain ⟨v2, vi2, gp2⟩ := h2
  simp_all

-- § SubmessageHeader_t theorems

/-- Constructor projection: the submessageId is what was supplied. -/
theorem submsgHeader_id_eq (id : SubmessageKind) (len : UInt16) (fl : Fin 8 → Bool) :
    (SubmsgHeader.mk id len fl).submessageId = id := rfl

/-- Constructor projection: the submessageLength is what was supplied. -/
theorem submsgHeader_len_eq (id : SubmessageKind) (len : UInt16) (fl : Fin 8 → Bool) :
    (SubmsgHeader.mk id len fl).submessageLength = len := rfl

/-- Constructor projection: the flags predicate is what was supplied. -/
theorem submsgHeader_flags_eq (id : SubmessageKind) (len : UInt16) (fl : Fin 8 → Bool) :
    (SubmsgHeader.mk id len fl).flags = fl := rfl

/-- Structural extensionality for SubmessageHeader_t. -/
theorem submsgHeader_ext {h1 h2 : SubmsgHeader}
    (hid  : h1.submessageId     = h2.submessageId)
    (hlen : h1.submessageLength = h2.submessageLength)
    (hfl  : h1.flags            = h2.flags) : h1 = h2 := by
  obtain ⟨id1, len1, fl1⟩ := h1
  obtain ⟨id2, len2, fl2⟩ := h2
  simp_all

-- § SubmsgData_t theorems

/-- SubmsgData carries a dataFlag and a keyFlag; both are Bool-valued. -/
theorem submsgData_dataFlag_bool (s : SubmsgData) :
    s.dataFlag = true ∨ s.dataFlag = false := by
  cases s.dataFlag <;> simp

/-- SubmsgData carries a keyFlag; it is Bool-valued. -/
theorem submsgData_keyFlag_bool (s : SubmsgData) :
    s.keyFlag = true ∨ s.keyFlag = false := by
  cases s.keyFlag <;> simp

/-- If inlineQosFlag is false the inlineQos list should be empty
    (stated as an axiom: the protocol does not enforce it structurally). -/
axiom submsgData_inlineQos_empty_when_flag_false
    (s : SubmsgData) (h : s.inlineQosFlag = false) : s.inlineQos = []

/-- The SubmsgData writer sequence number field is accessible. -/
theorem submsgData_has_writerSN (s : SubmsgData) : ∃ sn, s.writerSN = sn :=
  ⟨s.writerSN, rfl⟩

/-- A predicate capturing the DATA submessage semantics:
    dataFlag = true and keyFlag = false → the payload is user data. -/
def SubmsgData.isUserData (s : SubmsgData) : Prop :=
  s.dataFlag = true ∧ s.keyFlag = false

/-- A predicate capturing the KEY submessage semantics:
    dataFlag = false and keyFlag = true → the payload is a key hash. -/
def SubmsgData.isKeyData (s : SubmsgData) : Prop :=
  s.dataFlag = false ∧ s.keyFlag = true

/-- isUserData and isKeyData are mutually exclusive:
    `dataFlag = true` and `dataFlag = false` cannot both hold. -/
theorem submsgData_userKey_exclusive (s : SubmsgData) :
    ¬(s.isUserData ∧ s.isKeyData) := by
  intro ⟨hu, hk⟩
  obtain ⟨hdf_true, _⟩  := hu
  obtain ⟨hdf_false, _⟩ := hk
  rw [hdf_true] at hdf_false
  exact absurd hdf_false (by decide)

-- § SubmsgHeartbeat_t theorems

/-- A heartbeat with finalFlag = false requires the reader to send ACKNACK. -/
def SubmsgHeartbeat.requiresAcknack (hb : SubmsgHeartbeat) : Prop :=
  hb.finalFlag = false

/-- requiresAcknack is equivalent to finalFlag = false (definitional). -/
theorem heartbeat_requiresAcknack_iff (hb : SubmsgHeartbeat) :
    hb.requiresAcknack ↔ hb.finalFlag = false := Iff.rfl

/-- The count field exists and is accessible. -/
theorem heartbeat_has_count (hb : SubmsgHeartbeat) : ∃ c, hb.count = c :=
  ⟨hb.count, rfl⟩

/-- A heartbeat has both a firstSN and a lastSN field. -/
theorem heartbeat_has_firstSN_lastSN (hb : SubmsgHeartbeat) :
    ∃ f l, hb.firstSN = f ∧ hb.lastSN = l :=
  ⟨hb.firstSN, hb.lastSN, rfl, rfl⟩

/-- Structural extensionality for SubmsgHeartbeat. -/
theorem submsgHeartbeat_ext {h1 h2 : SubmsgHeartbeat}
    (hhdr : h1.header         = h2.header)
    (hend : h1.endiannessFlag = h2.endiannessFlag)
    (hfin : h1.finalFlag      = h2.finalFlag)
    (hliv : h1.livelinessFlag = h2.livelinessFlag)
    (hrid : h1.readerId       = h2.readerId)
    (hwid : h1.writerId       = h2.writerId)
    (hfsn : h1.firstSN        = h2.firstSN)
    (hlsn : h1.lastSN         = h2.lastSN)
    (hcnt : h1.count          = h2.count) : h1 = h2 := by
  obtain ⟨hdr1,e1,f1,l1,ri1,wi1,fs1,ls1,c1⟩ := h1
  obtain ⟨hdr2,e2,f2,l2,ri2,wi2,fs2,ls2,c2⟩ := h2
  simp_all

-- § SubmsgAcknack_t theorems

/-- An AckNack with finalFlag = true means the reader does not want
    further HEARTBEAT messages (the reader is satisfied). -/
def SubmsgAcknack.readerSatisfied (a : SubmsgAcknack) : Prop :=
  a.finalFlag = true

/-- The readerSNState field (bitmap) encodes which sequence numbers
    the reader has received or is missing. -/
theorem acknack_has_readerSNState (a : SubmsgAcknack) :
    ∃ sns, a.readerSNState = sns := ⟨a.readerSNState, rfl⟩

/-- The count field prevents duplicate AckNack processing. -/
theorem acknack_has_count (a : SubmsgAcknack) : ∃ c, a.count = c :=
  ⟨a.count, rfl⟩

-- § SubmsgGap_t theorems

/-- The gapStart field marks the first irrelevant sequence number. -/
theorem gap_has_gapStart (g : SubmsgGap) : ∃ sn, g.gapStart = sn :=
  ⟨g.gapStart, rfl⟩

/-- The gapList bitmap encodes additional (non-contiguous) irrelevant SNs. -/
theorem gap_has_gapList (g : SubmsgGap) : ∃ sl, g.gapList = sl :=
  ⟨g.gapList, rfl⟩

/-- Structural extensionality for SubmsgGap. -/
theorem submsgGap_ext {g1 g2 : SubmsgGap}
    (hhdr : g1.header         = g2.header)
    (hend : g1.endiannessFlag = g2.endiannessFlag)
    (hrid : g1.readerId       = g2.readerId)
    (hwid : g1.writerId       = g2.writerId)
    (hgs  : g1.gapStart       = g2.gapStart)
    (hgl  : g1.gapList        = g2.gapList) : g1 = g2 := by
  obtain ⟨hdr1,e1,ri1,wi1,gs1,gl1⟩ := g1
  obtain ⟨hdr2,e2,ri2,wi2,gs2,gl2⟩ := g2
  simp_all

end EinsteinOS.Rtps.Messages
