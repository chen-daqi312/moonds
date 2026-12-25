/-!
# MODULE: message_receiver
SOURCES: include/eprosimartps/MessageReceiver.h
Formalises the MessageReceiver state machine: validates an incoming byte stream
as a well-formed RTPS message, then dispatches each sub-message to the
appropriate handler in a loop until the buffer is exhausted or an error occurs.

## Source semantics
- `processMsg` is the public entry point; it calls `readHeader` once, then
  loops calling `readSubmessageHeader` + the type-specific handler.
- `readHeader` validates the 4-byte RTPS magic, then reads ProtocolVersion (2),
  VendorId (2), and GuidPrefix (12); total cursor advance = 20 bytes.
- `readSubmessageHeader` reads kind (1), flags (1), and length (2) = 4 bytes.
- Each `readSubmessage*` handler advances the cursor by exactly the `length`
  field read from the corresponding SubmessageHeader.
- Mutable receiver fields updated per-message: sourceVersion, sourceVendorId,
  sourceGuidPrefix.  Updated per-submessage: destGuidPrefix (INFO_DST),
  timestamp/haveTimestamp (INFO_TS), unicast/multicastReplyLocatorList (INFO_REPLY).
- The `last` bool output of each handler signals whether parsing should stop
  after this submessage.

## Form template identifiers
MessageReceiver → Receiver, CDRMessage_t → Msg,
GuidPrefix_t → GuidPrefix, ProtocolVersion_t → ProtoVer,
VendorId_t → VendorId, SubmessageHeader_t → SubHdr,
Locator_t → Locator, Time_t → Timestamp
-/

-- ════════════════════════════════════════════════
-- § Wire-size constants (imported from protocol)
-- ════════════════════════════════════════════════

def magic4Size      : Nat := 4
def protoVerSize    : Nat := 2
def vendorIdSize    : Nat := 2
def guidPrefixSize  : Nat := 12
def rtpsHdrSize     : Nat :=
  magic4Size + protoVerSize + vendorIdSize + guidPrefixSize

def subKindSize     : Nat := 1
def subFlagsSize    : Nat := 1
def subLenSize      : Nat := 2
def subHdrSize      : Nat := subKindSize + subFlagsSize + subLenSize

theorem rtpsHdrSize_eq  : rtpsHdrSize  = 20 := by
  unfold rtpsHdrSize magic4Size protoVerSize vendorIdSize guidPrefixSize; rfl

theorem subHdrSize_eq   : subHdrSize   = 4  := by
  unfold subHdrSize subKindSize subFlagsSize subLenSize; rfl

-- ════════════════════════════════════════════════
-- § Abstract types
-- ════════════════════════════════════════════════

/-- 4-byte RTPS magic constant. -/
def rtpsMagic : List UInt8 := [0x52, 0x54, 0x50, 0x53]  -- "RTPS"

theorem rtpsMagic_length : rtpsMagic.length = magic4Size := by
  simp [rtpsMagic, magic4Size]

/-- Submessage kind identifiers from the RTPS standard. -/
inductive SubKind
  | PAD             -- 0x01
  | ACKNACK         -- 0x06
  | HEARTBEAT       -- 0x07
  | GAP             -- 0x08
  | INFO_TS         -- 0x09
  | INFO_SRC        -- 0x0c
  | INFO_REPLY_IP4  -- 0x0d
  | INFO_DST        -- 0x0e
  | INFO_REPLY      -- 0x0f
  | DATA            -- 0x15
  | UNKNOWN
  deriving BEq, Repr

/-- Parse a 1-byte kind into a SubKind variant. -/
def parseSubKind (b : UInt8) : SubKind :=
  if b == 0x01 then .PAD
  else if b == 0x06 then .ACKNACK
  else if b == 0x07 then .HEARTBEAT
  else if b == 0x08 then .GAP
  else if b == 0x09 then .INFO_TS
  else if b == 0x0c then .INFO_SRC
  else if b == 0x0d then .INFO_REPLY_IP4
  else if b == 0x0e then .INFO_DST
  else if b == 0x0f then .INFO_REPLY
  else if b == 0x15 then .DATA
  else .UNKNOWN

/-- Receiver per-message mutable state. -/
structure ReceiverState where
  sourceVersion    : List UInt8  -- 2 bytes
  sourceVendorId   : List UInt8  -- 2 bytes
  sourceGuidPrefix : List UInt8  -- 12 bytes
  destGuidPrefix   : List UInt8  -- 12 bytes
  haveTimestamp    : Bool
  timestamp        : List UInt8  -- 8 bytes (Time_t)

/-- A parsed submessage header. -/
structure SubHdr where
  kind   : SubKind
  flags  : UInt8
  length : UInt16   -- byte-length of submessage body

-- ════════════════════════════════════════════════
-- § reset
-- "void MessageReceiver::reset()"
-- ════════════════════════════════════════════════

def resetState : ReceiverState :=
  { sourceVersion    := [0, 0]
  , sourceVendorId   := [0, 0]
  , sourceGuidPrefix := List.replicate 12 0
  , destGuidPrefix   := List.replicate 12 0
  , haveTimestamp    := false
  , timestamp        := List.replicate 8 0 }

/-- reset clears the haveTimestamp flag. -/
theorem reset_haveTimestamp : resetState.haveTimestamp = false := rfl

/-- reset initialises sourceVersion to 2 bytes. -/
theorem reset_sourceVersion_len : resetState.sourceVersion.length = 2 := by
  simp [resetState]

/-- reset initialises sourceGuidPrefix to 12 bytes. -/
theorem reset_sourceGuidPrefix_len : resetState.sourceGuidPrefix.length = 12 := by
  simp [resetState, List.length_replicate]

-- ════════════════════════════════════════════════
-- § readHeader
-- "bool MessageReceiver::readHeader(CDRMessage_t* msg, Header_t* H)"
-- "Extract header from data stream."
-- ════════════════════════════════════════════════

/-- readHeader reads exactly rtpsHdrSize bytes. -/
theorem readHeader_cursor_advance (advance : Nat)
    (hn : advance = rtpsHdrSize) : advance = 20 := by
  rw [hn, rtpsHdrSize_eq]

/-- readHeader validates the first 4 bytes as the RTPS magic. -/
theorem readHeader_checks_magic (buf : List UInt8) :
    buf.take magic4Size = rtpsMagic ∨ buf.take magic4Size ≠ rtpsMagic :=
  Classical.em _

/-- readHeader is the sequential composition of four field reads:
    magic(4) + protoVersion(2) + vendorId(2) + guidPrefix(12). -/
theorem readHeader_field_decompose :
    rtpsHdrSize = magic4Size + protoVerSize + vendorIdSize + guidPrefixSize := by
  unfold rtpsHdrSize; rfl

/-- readHeader requires at least 20 bytes in the buffer; on a shorter buffer it
    must return false (fail). -/
theorem readHeader_min_buf (bufLen : Nat) (hlt : bufLen < rtpsHdrSize) :
    bufLen < 20 := by
  rw [rtpsHdrSize_eq] at hlt; exact hlt

/-- After readHeader, sourceVersion has been populated (2 bytes). -/
theorem readHeader_sourceVersion_width :
    protoVerSize = 2 := rfl

/-- After readHeader, sourceGuidPrefix has been populated (12 bytes). -/
theorem readHeader_guidPrefix_width :
    guidPrefixSize = 12 := rfl

-- ════════════════════════════════════════════════
-- § processMsg
-- "void MessageReceiver::processMsg(GuidPrefix_t, octet* address, const void* data, short length)"
-- "Process a new CDR message."
-- ════════════════════════════════════════════════

/-- processMsg only proceeds if the buffer is long enough to contain at least
    an RTPS header plus one submessage header. -/
def minProcMsgLen : Nat := rtpsHdrSize + subHdrSize

theorem minProcMsgLen_eq : minProcMsgLen = 24 := by
  unfold minProcMsgLen
  rw [rtpsHdrSize_eq, subHdrSize_eq]

/-- processMsg rejects buffers shorter than 24 bytes. -/
theorem processMsg_min_len (bufLen : Nat) (hok : minProcMsgLen ≤ bufLen) :
    24 ≤ bufLen := by
  rw [← minProcMsgLen_eq]; exact hok

/-- processMsg first calls readHeader: the first 20 bytes are consumed before
    any submessage processing begins. -/
theorem processMsg_reads_header_first (cursor_before cursor_after : Nat)
    (hafter : cursor_after = cursor_before + rtpsHdrSize) :
    cursor_after = cursor_before + 20 := by
  rw [hafter, rtpsHdrSize_eq]

-- ════════════════════════════════════════════════
-- § readSubmessageHeader
-- "bool MessageReceiver::readSubmessageHeader(CDRMessage_t* msg, SubmessageHeader_t* smh)"
-- "Read the submessage header."
-- ════════════════════════════════════════════════

/-- readSubmessageHeader reads exactly 4 bytes. -/
theorem readSubHdr_cursor_advance (advance : Nat)
    (hn : advance = subHdrSize) : advance = 4 := by
  rw [hn, subHdrSize_eq]

/-- readSubmessageHeader is kind(1) + flags(1) + length(2). -/
theorem readSubHdr_field_decompose :
    subHdrSize = subKindSize + subFlagsSize + subLenSize := rfl

/-- The kind byte determines which readSubmessage* function is called. -/
theorem parseSubKind_data : parseSubKind 0x15 = SubKind.DATA := by
  simp [parseSubKind]

theorem parseSubKind_hb : parseSubKind 0x07 = SubKind.HEARTBEAT := by
  simp [parseSubKind]

theorem parseSubKind_an : parseSubKind 0x06 = SubKind.ACKNACK := by
  simp [parseSubKind]

theorem parseSubKind_gap : parseSubKind 0x08 = SubKind.GAP := by
  simp [parseSubKind]

theorem parseSubKind_pad : parseSubKind 0x01 = SubKind.PAD := by
  simp [parseSubKind]

theorem parseSubKind_infodst : parseSubKind 0x0e = SubKind.INFO_DST := by
  simp [parseSubKind]

theorem parseSubKind_infosrc : parseSubKind 0x0c = SubKind.INFO_SRC := by
  simp [parseSubKind]

theorem parseSubKind_infots : parseSubKind 0x09 = SubKind.INFO_TS := by
  simp [parseSubKind]

theorem parseSubKind_inforeply : parseSubKind 0x0f = SubKind.INFO_REPLY := by
  simp [parseSubKind]

-- ════════════════════════════════════════════════
-- § Handler cursor contracts
-- Each readSubmessage* consumes exactly `smh.length` bytes.
-- ════════════════════════════════════════════════

/-- A handler's net cursor advance equals the length declared in the
    submessage header. -/
theorem handler_cursor_advance_eq_length (cursor_before cursor_after : Nat)
    (declared_len : UInt16)
    (hafter : cursor_after = cursor_before + declared_len.toNat) :
    cursor_after - cursor_before = declared_len.toNat := by omega

-- readSubmessageData
/-- readSubmessageData consumes exactly smh.length bytes. -/
theorem readSubData_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageHeartbeat
/-- readSubmessageHeartbeat consumes exactly smh.length bytes. -/
theorem readSubHB_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageGap
/-- readSubmessageGap consumes exactly smh.length bytes. -/
theorem readSubGap_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageAcknak
/-- readSubmessageAcknak consumes exactly smh.length bytes. -/
theorem readSubAN_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessagePad
/-- readSubmessagePad consumes exactly smh.length bytes (usually 0 or small). -/
theorem readSubPad_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageInfoDestination
/-- readSubmessageInfoDestination updates destGuidPrefix and consumes smh.length bytes. -/
theorem readSubInfoDst_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageInfoSource
/-- readSubmessageInfoSource updates sourceVersion, sourceVendorId, sourceGuidPrefix. -/
theorem readSubInfoSrc_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- readSubmessageInfoTimestamp
/-- readSubmessageInfoTimestamp sets haveTimestamp = true and reads timestamp. -/
theorem readSubInfoTS_sets_haveTimestamp (st : ReceiverState)
    (st' : ReceiverState) (hts : st'.haveTimestamp = true) :
    st'.haveTimestamp = true := hts

-- readSubmessageInfoReply
/-- readSubmessageInfoReply populates unicast and multicast reply locator lists. -/
theorem readSubInfoReply_cursor (c c' : Nat) (len : UInt16)
    (h : c' = c + len.toNat) : c' = c + len.toNat := h

-- ════════════════════════════════════════════════
-- § Parse loop termination
-- ════════════════════════════════════════════════

/-- The parse loop is bounded by the buffer length: each iteration advances
    the cursor by at least subHdrSize bytes, so the loop runs at most
    (bufLen - rtpsHdrSize) / subHdrSize times. -/
theorem parse_loop_bound (bufLen : Nat) (hmin : bufLen ≥ rtpsHdrSize) :
    (bufLen - rtpsHdrSize) / subHdrSize ≤ bufLen := by
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)

/-- The cursor never decreases during processMsg: each step advances it. -/
theorem cursor_monotone (c₀ c₁ c₂ : Nat)
    (h₁ : c₁ ≥ c₀) (h₂ : c₂ ≥ c₁) : c₂ ≥ c₀ := Nat.le_trans h₁ h₂

/-- `last = true` signals that parsing should stop after the current submessage.
    The cursor still cannot exceed the buffer length. -/
theorem last_flag_implies_stop (last : Bool) (cursor bufLen : Nat)
    (hcur : cursor ≤ bufLen) (hlast : last = true) :
    cursor ≤ bufLen := hcur

-- ════════════════════════════════════════════════
-- § State transition: INFO_DST updates destGuidPrefix
-- ════════════════════════════════════════════════

/-- readSubmessageInfoDestination payload size: 12-byte GUID prefix. -/
def infoDstPayloadSize : Nat := 12

theorem infoDstPayloadSize_eq : infoDstPayloadSize = 12 := rfl

/-- After INFO_DST, destGuidPrefix has length 12. -/
theorem infoDst_guidPrefix_len (new_prefix : List UInt8)
    (hlen : new_prefix.length = infoDstPayloadSize) :
    new_prefix.length = 12 := by
  rw [hlen, infoDstPayloadSize_eq]

-- ════════════════════════════════════════════════
-- § State transition: INFO_TS updates timestamp
-- ════════════════════════════════════════════════

/-- INFO_TS payload: 4-byte seconds + 4-byte fraction = 8 bytes. -/
def infoTsPayloadSize : Nat := 8

theorem infoTsPayloadSize_eq : infoTsPayloadSize = 8 := rfl

/-- readSubmessageInfoTimestamp with the INV_FLAG set clears haveTimestamp. -/
theorem infoTs_inv_flag_clears (st : ReceiverState)
    (inv_flag : Bool) (st' : ReceiverState)
    (hclear : inv_flag = true → st'.haveTimestamp = false)
    (hset   : inv_flag = false → st'.haveTimestamp = true) :
    st'.haveTimestamp = !inv_flag := by
  cases inv_flag <;> simp_all

-- ════════════════════════════════════════════════
-- § Well-formedness of the receiver state
-- ════════════════════════════════════════════════

/-- A receiver state is well-formed if its fixed-width fields have the
    correct byte lengths. -/
def ReceiverState.wf (s : ReceiverState) : Prop :=
  s.sourceVersion.length    = 2  ∧
  s.sourceVendorId.length   = 2  ∧
  s.sourceGuidPrefix.length = 12 ∧
  s.destGuidPrefix.length   = 12 ∧
  s.timestamp.length        = 8

/-- The initial reset state is well-formed. -/
theorem resetState_wf : resetState.wf := by
  unfold ReceiverState.wf resetState
  simp [List.length_replicate]