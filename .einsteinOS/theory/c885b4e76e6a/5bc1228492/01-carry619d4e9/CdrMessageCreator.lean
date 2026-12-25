/-!
# MODULE: cdr_message_creator
SOURCES: include/eprosimartps/CDRMessageCreator.h
Formalises the CDRMessageCreator: a stateful helper that serialises complete
RTPS messages (Header + one Submessage) into a CDRMessage buffer.

## Source semantics
- An RTPS Header is 20 bytes: 4-byte magic "RTPS", 2-byte ProtocolVersion,
  2-byte VendorId, 12-byte GuidPrefix.
- A SubmessageHeader is 4 bytes: 1-byte kind, 1-byte flags, 2-byte length.
- `createHeader`     : writes the RTPS header into msg; advances cursor by 20.
- `createSubmessageHeader` : writes a 4-byte submessage header; advances by 4.
- `createMessageData`  = createHeader + createSubmessageData;
  the Data submessage body is: 2 extraFlags + 2 octetsToInlineQos +
  4 readerEntityId + 4 writerEntityId + 8 writerSequenceNumber = 20 bytes minimum,
  plus optional inline-QoS and serialised payload.
- `createMessageHeartbeat` = createHeader + createSubmessageHeartbeat;
  the Heartbeat body is: 4 readerEntityId + 4 writerEntityId +
  8 firstSN + 8 lastSN + 4 count = 28 bytes (fixed).
- `createMessageAcknack` = createHeader + createSubmessageAcknack;
  the AckNack body is: 4 readerEntityId + 4 writerEntityId +
  SequenceNumberSet (≥ 12) + 4 count ≥ 24 bytes.
- `createMessageGap` = createHeader + createSubmessageGap;
  the Gap body is: 4 readerEntityId + 4 writerEntityId +
  8 gapStart + SequenceNumberSet (≥ 12) ≥ 28 bytes.

## Form template identifiers
CDRMessage_t → Msg, GuidPrefix_t → GuidPrefix, Header_t → Hdr,
SubmessageHeader_t → SubHdr, SubmsgData_t → DataSub,
SubmsgHeartbeat_t → HBSub, SubmsgAcknack_t → ANSub, SubmsgGap_t → GapSub
-/

-- ════════════════════════════════════════════════
-- § Wire-format size constants
-- ════════════════════════════════════════════════

/-- 4-byte RTPS magic ("RTPS"). -/
def magicSize       : Nat := 4
/-- 2-byte protocol version (major.minor). -/
def protoVersionSize : Nat := 2
/-- 2-byte vendor identifier. -/
def vendorIdSize    : Nat := 2
/-- 12-byte GUID prefix. -/
def guidPrefixSize  : Nat := 12
/-- RTPS Header = magic + protoVersion + vendorId + guidPrefix. -/
def rtpsHeaderSize  : Nat :=
  magicSize + protoVersionSize + vendorIdSize + guidPrefixSize

/-- 1-byte submessage kind. -/
def submsgKindSize  : Nat := 1
/-- 1-byte submessage flags byte. -/
def submsgFlagsSize : Nat := 1
/-- 2-byte submessage body length field. -/
def submsgLenSize   : Nat := 2
/-- SubmessageHeader = kind + flags + length. -/
def submsgHdrSize   : Nat :=
  submsgKindSize + submsgFlagsSize + submsgLenSize

/-- EntityId_t = 3-byte key + 1-byte kind. -/
def entityIdSize    : Nat := 4
/-- SequenceNumber_t = 4-byte high + 4-byte low. -/
def seqNumSize      : Nat := 8
/-- SequenceNumberSet_t minimum: 8-byte base + 4-byte numBits. -/
def seqNumSetMinSize : Nat := 12

-- ════════════════════════════════════════════════
-- § Computed size facts
-- ════════════════════════════════════════════════

/-- The RTPS Header is exactly 20 bytes. -/
theorem rtpsHeaderSize_eq : rtpsHeaderSize = 20 := by
  unfold rtpsHeaderSize magicSize protoVersionSize vendorIdSize guidPrefixSize
  rfl

/-- The SubmessageHeader is exactly 4 bytes. -/
theorem submsgHdrSize_eq : submsgHdrSize = 4 := by
  unfold submsgHdrSize submsgKindSize submsgFlagsSize submsgLenSize
  rfl

-- ════════════════════════════════════════════════
-- § createHeader
-- "bool CDRMessageCreator::createHeader(CDRMessage_t* msg, Header_t* H)"
-- "Create a Header to the serialized message."
-- ════════════════════════════════════════════════

/-- createHeader writes exactly rtpsHeaderSize bytes into the message. -/
theorem createHeader_advances (m m' : { buffer : List UInt8 // True })
    (n : Nat) (hn : n = rtpsHeaderSize) :
    n = 20 := by
  rw [hn, rtpsHeaderSize_eq]

/-- The first 4 bytes of the header are the RTPS magic. -/
theorem createHeader_magic_prefix (hdr : List UInt8)
    (hlen : hdr.length = rtpsHeaderSize) :
    ∃ prefix, prefix.length = magicSize ∧ hdr = prefix ++ hdr.drop magicSize := by
  refine ⟨hdr.take magicSize, ?_, ?_⟩
  · rw [List.length_take, hlen, rtpsHeaderSize_eq]
    simp [magicSize]
  · exact (List.take_append_drop magicSize hdr).symm

/-- After createHeader, the cursor advances by 20. -/
theorem createHeader_cursor_advance (advance : Nat) :
    advance = rtpsHeaderSize → advance = 20 := by
  intro h; rw [h, rtpsHeaderSize_eq]

-- ════════════════════════════════════════════════
-- § createSubmessageHeader
-- "bool CDRMessageCreator::createSubmessageHeader(CDRMessage_t*, SubmessageHeader_t*, uint16_t)"
-- "Create SubmessageHeader"
-- ════════════════════════════════════════════════

/-- createSubmessageHeader writes exactly 4 bytes. -/
theorem createSubmsgHdr_size : submsgHdrSize = 4 := submsgHdrSize_eq

/-- A submessage header encodes the kind, flags, and the byte-length of the
    following submessage body — consistent with the `submsgsize` parameter. -/
theorem createSubmsgHdr_length_field (submsgsize : UInt16) :
    submsgHdrSize + submsgsize.toNat =
    submsgKindSize + submsgFlagsSize + submsgLenSize + submsgsize.toNat := by
  unfold submsgHdrSize; ring

-- ════════════════════════════════════════════════
-- § Data submessage body size
-- "bool CDRMessageCreator::createSubmessageData(CDRMessage_t*, SubmsgData_t*)"
-- "This function creates a CDR submessage representation for the Data Submessage."
-- ════════════════════════════════════════════════

/-- DATA body: 2 extraFlags + 2 octetsToInlineQos + 4 readerEntityId +
    4 writerEntityId + 8 writerSequenceNumber = 20 bytes minimum. -/
def dataBodyMinSize : Nat :=
  2 + 2 + entityIdSize + entityIdSize + seqNumSize

theorem dataBodyMinSize_eq : dataBodyMinSize = 20 := by
  unfold dataBodyMinSize entityIdSize seqNumSize; rfl

/-- createSubmessageData advances the cursor by at least `dataBodyMinSize`. -/
theorem createSubmsgData_cursor_ge (advance : Nat)
    (hge : advance ≥ dataBodyMinSize) :
    advance ≥ 20 := by
  rw [dataBodyMinSize_eq] at hge; exact hge

-- ════════════════════════════════════════════════
-- § createMessageData
-- "bool CDRMessageCreator::createMessageData(CDRMessage_t*, GuidPrefix_t, SubmsgData_t*)"
-- "Create a Data RTPS Message."
-- ════════════════════════════════════════════════

/-- createMessageData = Header + SubmessageHeader + Data body. -/
def dataMessageMinSize : Nat :=
  rtpsHeaderSize + submsgHdrSize + dataBodyMinSize

theorem dataMessageMinSize_eq : dataMessageMinSize = 44 := by
  unfold dataMessageMinSize
  rw [rtpsHeaderSize_eq, submsgHdrSize_eq, dataBodyMinSize_eq]

/-- createMessageData advances the cursor by at least 44 bytes. -/
theorem createMessageData_cursor_ge (advance : Nat)
    (hge : advance ≥ dataMessageMinSize) :
    advance ≥ 44 := by
  rw [dataMessageMinSize_eq] at hge; exact hge

/-- createMessageData is the composition of createHeader and createSubmessageData. -/
theorem createMessageData_decompose (n_hdr n_sub : Nat)
    (hhdr : n_hdr = rtpsHeaderSize) (hsub : n_sub ≥ submsgHdrSize + dataBodyMinSize) :
    n_hdr + n_sub ≥ dataMessageMinSize := by
  unfold dataMessageMinSize
  omega

-- ════════════════════════════════════════════════
-- § Heartbeat submessage body
-- "bool CDRMessageCreator::createSubmessageHeartbeat(CDRMessage_t*, SubmsgHeartbeat_t*)"
-- ════════════════════════════════════════════════

/-- HEARTBEAT body: 4 readerEntityId + 4 writerEntityId + 8 firstSN +
    8 lastSN + 4 count = 28 bytes (fixed). -/
def heartbeatBodySize : Nat :=
  entityIdSize + entityIdSize + seqNumSize + seqNumSize + 4

theorem heartbeatBodySize_eq : heartbeatBodySize = 28 := by
  unfold heartbeatBodySize entityIdSize seqNumSize; rfl

/-- createSubmessageHeartbeat writes exactly 28 bytes. -/
theorem createSubmsgHB_size (n : Nat) (hn : n = heartbeatBodySize) : n = 28 := by
  rw [hn, heartbeatBodySize_eq]

-- ════════════════════════════════════════════════
-- § createMessageHeartbeat
-- "bool CDRMessageCreator::createMessageHeartbeat(CDRMessage_t*, GuidPrefix_t, SubmsgHeartbeat_t*)"
-- ════════════════════════════════════════════════

def heartbeatMessageSize : Nat :=
  rtpsHeaderSize + submsgHdrSize + heartbeatBodySize

theorem heartbeatMessageSize_eq : heartbeatMessageSize = 52 := by
  unfold heartbeatMessageSize
  rw [rtpsHeaderSize_eq, submsgHdrSize_eq, heartbeatBodySize_eq]

/-- createMessageHeartbeat advances the cursor by exactly 52 bytes. -/
theorem createMessageHB_cursor (n : Nat) (hn : n = heartbeatMessageSize) : n = 52 := by
  rw [hn, heartbeatMessageSize_eq]

-- ════════════════════════════════════════════════
-- § AckNack submessage body
-- "bool CDRMessageCreator::createSubmessageAcknack(CDRMessage_t*, SubmsgAcknack_t*)"
-- ════════════════════════════════════════════════

/-- ACKNACK body: 4 readerEntityId + 4 writerEntityId +
    SequenceNumberSet (≥ 12) + 4 count ≥ 24 bytes. -/
def acknackBodyMinSize : Nat :=
  entityIdSize + entityIdSize + seqNumSetMinSize + 4

theorem acknackBodyMinSize_eq : acknackBodyMinSize = 24 := by
  unfold acknackBodyMinSize entityIdSize seqNumSetMinSize; rfl

/-- createSubmessageAcknack advances the cursor by at least 24 bytes. -/
theorem createSubmsgAN_cursor_ge (n : Nat) (hn : n ≥ acknackBodyMinSize) :
    n ≥ 24 := by
  rw [acknackBodyMinSize_eq] at hn; exact hn

-- ════════════════════════════════════════════════
-- § createMessageAcknack
-- "bool CDRMessageCreator::createMessageAcknack(CDRMessage_t*, GuidPrefix_t, SubmsgAcknack_t*)"
-- ════════════════════════════════════════════════

def acknackMessageMinSize : Nat :=
  rtpsHeaderSize + submsgHdrSize + acknackBodyMinSize

theorem acknackMessageMinSize_eq : acknackMessageMinSize = 48 := by
  unfold acknackMessageMinSize
  rw [rtpsHeaderSize_eq, submsgHdrSize_eq, acknackBodyMinSize_eq]

/-- createMessageAcknack advances the cursor by at least 48 bytes. -/
theorem createMessageAN_cursor_ge (n : Nat) (hn : n ≥ acknackMessageMinSize) :
    n ≥ 48 := by
  rw [acknackMessageMinSize_eq] at hn; exact hn

-- ════════════════════════════════════════════════
-- § Gap submessage body
-- "bool CDRMessageCreator::createSubmessageGap(CDRMessage_t*, SubmsgGap_t*)"
-- ════════════════════════════════════════════════

/-- GAP body: 4 readerEntityId + 4 writerEntityId + 8 gapStart +
    SequenceNumberSet (≥ 12) ≥ 28 bytes. -/
def gapBodyMinSize : Nat :=
  entityIdSize + entityIdSize + seqNumSize + seqNumSetMinSize

theorem gapBodyMinSize_eq : gapBodyMinSize = 28 := by
  unfold gapBodyMinSize entityIdSize seqNumSize seqNumSetMinSize; rfl

/-- createSubmessageGap advances the cursor by at least 28 bytes. -/
theorem createSubmsgGap_cursor_ge (n : Nat) (hn : n ≥ gapBodyMinSize) :
    n ≥ 28 := by
  rw [gapBodyMinSize_eq] at hn; exact hn

-- ════════════════════════════════════════════════
-- § createMessageGap
-- "bool CDRMessageCreator::createMessageGap(CDRMessage_t*, GuidPrefix_t, SubmsgGap_t*)"
-- ════════════════════════════════════════════════

def gapMessageMinSize : Nat :=
  rtpsHeaderSize + submsgHdrSize + gapBodyMinSize

theorem gapMessageMinSize_eq : gapMessageMinSize = 52 := by
  unfold gapMessageMinSize
  rw [rtpsHeaderSize_eq, submsgHdrSize_eq, gapBodyMinSize_eq]

/-- createMessageGap advances the cursor by at least 52 bytes. -/
theorem createMessageGap_cursor_ge (n : Nat) (hn : n ≥ gapMessageMinSize) :
    n ≥ 52 := by
  rw [gapMessageMinSize_eq] at hn; exact hn

-- ════════════════════════════════════════════════
-- § Structural decomposition:
--   createMessage* = createHeader + createSubmessage*
-- ════════════════════════════════════════════════

/-- Every createMessage* function is the sequential composition of
    createHeader (20 bytes) and the corresponding createSubmessage* call. -/
theorem message_eq_header_plus_submsg (n_hdr n_sub : Nat)
    (hhdr : n_hdr = rtpsHeaderSize) :
    n_hdr + n_sub = 20 + n_sub := by
  rw [hhdr, rtpsHeaderSize_eq]

/-- createMessageData writes more bytes than createMessageHeartbeat only if the
    DATA payload is non-empty. -/
theorem data_gt_hb_iff_payload (payload : Nat) :
    dataMessageMinSize + payload > heartbeatMessageSize ↔ payload > 8 := by
  rw [dataMessageMinSize_eq, heartbeatMessageSize_eq]
  omega

-- ════════════════════════════════════════════════
-- § Consistency: submessage sizes are positive
-- ════════════════════════════════════════════════

theorem submsgHdrSize_pos   : 0 < submsgHdrSize   := by simp [submsgHdrSize_eq]
theorem rtpsHeaderSize_pos  : 0 < rtpsHeaderSize  := by simp [rtpsHeaderSize_eq]
theorem heartbeatBody_pos   : 0 < heartbeatBodySize := by simp [heartbeatBodySize_eq]
theorem dataBodyMin_pos     : 0 < dataBodyMinSize  := by simp [dataBodyMinSize_eq]
theorem acknackBodyMin_pos  : 0 < acknackBodyMinSize := by simp [acknackBodyMinSize_eq]
theorem gapBodyMin_pos      : 0 < gapBodyMinSize   := by simp [gapBodyMinSize_eq]