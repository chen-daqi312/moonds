/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h, include/eprosimartps/rtps_all.h
Formalises the `CDRMessage_t` struct: its three semantically relevant
fields (`w_pos`, `max_size`, `msg_endian`), the buffer validity invariant
(`w_pos ≤ max_size`), and the contracts of `initCDRMsg` (default and sized).
Heap allocation and deallocation (`free`) are abstracted away.

## Source semantics
- `w_pos = 0` in the default constructor: write position starts at zero.
- `buffer = 0` in the default constructor: unallocated until `initCDRMsg`.
- `max_size = RTPSMESSAGE_MAX_SIZE` in the default constructor.
- `msg_endian = BIGEND` in the default constructor.
- `~CDRMessage_t()` calls `free(buffer)`: the buffer is heap-managed.
- `initCDRMsg(msg)`: resets `w_pos ← 0`, `max_size ← RTPSMESSAGE_MAX_SIZE`.
- `initCDRMsg(msg, n)`: resets `w_pos ← 0`, `max_size ← n`.
- Invariant: `w_pos ≤ max_size` must hold after every mutation.

## Form template identifiers
- CDRMessage_t            → CdrMsgState
- w_pos                   → CdrMsgState.wPos
- max_size                → CdrMsgState.maxSize
- msg_endian              → CdrMsgState.endian
- RTPSMESSAGE_MAX_SIZE    → rtpsMessageMaxSize
- Endianness_t / BIGEND   → Endianness / Endianness.bigEnd
-/

namespace EinsteinOS.Rtps

-- § Local Endianness (self-contained copy; see RtpsEndianness module)

/-- Wire endianness, matching C++ `Endianness_t`. -/
private inductive Endianness where
  | bigEnd    -- BIGEND    = 0x0
  | littleEnd -- LITTLEEND = 0x1
  deriving DecidableEq

-- § Default message size constant

/-- `RTPSMESSAGE_MAX_SIZE`: the default buffer capacity in bytes.
    The source uses this macro as the default `max_size`; the value
    is left abstract here pending the rtps_common module. -/
opaque rtpsMessageMaxSize : Nat

-- § CDRMessage_t state model

/-- Abstract state of a `CDRMessage_t`, tracking only the fields
    relevant to serialization: write position, capacity, and endianness.
    The raw `buffer` pointer is omitted (heap-managed). -/
structure CdrMsgState where
  wPos    : Nat        -- w_pos:    current write position in bytes
  maxSize : Nat        -- max_size: total buffer capacity in bytes
  endian  : Endianness -- msg_endian: byte order for serialization

-- § Default constructor semantics

/-- Default-constructed `CDRMessage_t` state: matches the C++ constructor
    `w_pos = 0; max_size = RTPSMESSAGE_MAX_SIZE; msg_endian = BIGEND`. -/
def defaultCdrMsg : CdrMsgState :=
  { wPos := 0, maxSize := rtpsMessageMaxSize, endian := .bigEnd }

/-- "w_pos = 0" — write position starts at zero after default construction. -/
theorem defaultCdrMsg_wPos_zero : defaultCdrMsg.wPos = 0 := rfl

/-- "max_size = RTPSMESSAGE_MAX_SIZE" — capacity equals the max-size constant. -/
theorem defaultCdrMsg_maxSize_eq : defaultCdrMsg.maxSize = rtpsMessageMaxSize := rfl

/-- "msg_endian = BIGEND" — default endianness is big-endian. -/
theorem defaultCdrMsg_endian_bigEnd : defaultCdrMsg.endian = .bigEnd := rfl

-- § Buffer validity invariant

/-- A `CdrMsgState` is valid when the write position does not exceed
    the buffer capacity: `w_pos ≤ max_size`. -/
def CdrMsgState.valid (s : CdrMsgState) : Prop := s.wPos ≤ s.maxSize

/-- The default-constructed state is valid: 0 ≤ RTPSMESSAGE_MAX_SIZE. -/
theorem defaultCdrMsg_valid : defaultCdrMsg.valid := Nat.zero_le _

/-- Validity is monotone: if `s` is valid and `s.wPos` decreases, still valid. -/
theorem valid_of_wPos_le {s : CdrMsgState} {n : Nat}
    (hv : s.valid) (hn : n ≤ s.wPos) :
    CdrMsgState.valid { s with wPos := n } := by
  simp [CdrMsgState.valid] at *
  omega

-- § initCDRMsg — sized variant

/-- Effect of `initCDRMsg(msg, n)`: resets write position to 0
    and sets `max_size` to the requested byte count. -/
def initCdrMsgSized (n : Nat) : CdrMsgState :=
  { wPos := 0, maxSize := n, endian := .bigEnd }

/-- After `initCDRMsg(msg, n)`, write position is 0. -/
theorem initCdrMsgSized_wPos_zero (n : Nat) :
    (initCdrMsgSized n).wPos = 0 := rfl

/-- After `initCDRMsg(msg, n)`, max_size equals the requested size. -/
theorem initCdrMsgSized_maxSize_eq (n : Nat) :
    (initCdrMsgSized n).maxSize = n := rfl

/-- After `initCDRMsg(msg, n)`, the buffer is valid (0 ≤ n). -/
theorem initCdrMsgSized_valid (n : Nat) :
    (initCdrMsgSized n).valid := by
  simp [CdrMsgState.valid, initCdrMsgSized]

/-- `initCDRMsg(msg, n)` preserves the BIGEND default endianness. -/
theorem initCdrMsgSized_endian (n : Nat) :
    (initCdrMsgSized n).endian = .bigEnd := rfl

-- § initCDRMsg — default-size variant

/-- Effect of `initCDRMsg(msg)` (default overload): equivalent to
    `initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE)`. -/
def initCdrMsg : CdrMsgState := initCdrMsgSized rtpsMessageMaxSize

/-- The default `initCDRMsg` is identical to `defaultCdrMsg`. -/
theorem initCdrMsg_eq_default : initCdrMsg = defaultCdrMsg := rfl

/-- After the default `initCDRMsg`, the write position is 0. -/
theorem initCdrMsg_wPos_zero : initCdrMsg.wPos = 0 := rfl

/-- After the default `initCDRMsg`, the max_size is RTPSMESSAGE_MAX_SIZE. -/
theorem initCdrMsg_maxSize_eq : initCdrMsg.maxSize = rtpsMessageMaxSize := rfl

-- § appendMsg semantics

/-- Abstract model of `appendMsg(dst, src)`: the write position of `dst`
    advances by exactly `src.w_pos` bytes, provided the combined count
    fits within `dst.max_size`. Returns `none` if the buffer would overflow. -/
def appendMsg (dst src : CdrMsgState) : Option CdrMsgState :=
  if dst.wPos + src.wPos ≤ dst.maxSize then
    some { dst with wPos := dst.wPos + src.wPos }
  else
    none

/-- `appendMsg` succeeds iff the combined count fits in the destination. -/
theorem appendMsg_some_iff (dst src : CdrMsgState) :
    (appendMsg dst src).isSome ↔ dst.wPos + src.wPos ≤ dst.maxSize := by
  simp only [appendMsg]
  by_cases h : dst.wPos + src.wPos ≤ dst.maxSize <;> simp [h]

/-- On success, `appendMsg` advances `dst.wPos` by exactly `src.wPos`. -/
theorem appendMsg_wPos (dst src : CdrMsgState)
    (h : dst.wPos + src.wPos ≤ dst.maxSize) :
    ∃ r, appendMsg dst src = some r ∧ r.wPos = dst.wPos + src.wPos := by
  refine ⟨{ dst with wPos := dst.wPos + src.wPos }, ?_, rfl⟩
  simp [appendMsg, h]

/-- `appendMsg` preserves the buffer's max_size field. -/
theorem appendMsg_maxSize_preserved (dst src : CdrMsgState)
    (h : dst.wPos + src.wPos ≤ dst.maxSize) :
    ∃ r, appendMsg dst src = some r ∧ r.maxSize = dst.maxSize := by
  refine ⟨{ dst with wPos := dst.wPos + src.wPos }, ?_, rfl⟩
  simp [appendMsg, h]

/-- `appendMsg` preserves the buffer's endianness field. -/
theorem appendMsg_endian_preserved (dst src : CdrMsgState)
    (h : dst.wPos + src.wPos ≤ dst.maxSize) :
    ∃ r, appendMsg dst src = some r ∧ r.endian = dst.endian := by
  refine ⟨{ dst with wPos := dst.wPos + src.wPos }, ?_, rfl⟩
  simp [appendMsg, h]

/-- The result of a successful `appendMsg` is valid. -/
theorem appendMsg_valid (dst src : CdrMsgState)
    (hdst : dst.valid)
    (h    : dst.wPos + src.wPos ≤ dst.maxSize) :
    ∃ r, appendMsg dst src = some r ∧ r.valid := by
  refine ⟨{ dst with wPos := dst.wPos + src.wPos }, ?_, ?_⟩
  · simp [appendMsg, h]
  · simp [CdrMsgState.valid]; omega

/-- `appendMsg` with an empty source (wPos = 0) is a no-op. -/
theorem appendMsg_empty_src (dst : CdrMsgState) (src : CdrMsgState)
    (hsrc : src.wPos = 0) (hv : dst.valid) :
    ∃ r, appendMsg dst src = some r ∧ r.wPos = dst.wPos := by
  refine ⟨{ dst with wPos := dst.wPos + src.wPos }, ?_, ?_⟩
  · simp only [appendMsg, hsrc, Nat.add_zero, if_pos hv]
  · simp [hsrc]

end EinsteinOS.Rtps
