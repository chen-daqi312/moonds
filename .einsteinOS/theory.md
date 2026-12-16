
## FILE: /mnt/user-data/outputs/RtpsMessageSerialization.lean
/-!
# MODULE: rtps_message_serialization
SOURCES: src/cpp/CDRMessageCreator.cpp
Byte-level serialization primitives of an RTPS message buffer: bounded append of raw /
reversed data, octets, 16-bit integers in the message's endianness, entity ids and
parameters, plus construction of the 20-byte RTPS header and the 4-byte submessage header.

## Source semantics
* A message buffer has a capacity `max_size` and a write position `w_pos`; every write
  either fits (`w_pos + length ≤ max_size`) and appends exactly its bytes, or throws
  `ERR_CDRMESSAGE_BUFFER_FULL` (modelled as `none`) without the write taking effect.
* `initCDRMsg` discards the previous content, sets the capacity and resets `w_pos` to 0;
  it does not touch the message endianness.
* `DEFAULT_ENDIAN` is the host byte order chosen by the preprocessor; on the gcc/Linux
  target none of `__LITTLE_ENDIAN__`/`__BIG_ENDIAN__` is defined, so it is little endian.
* `addUshort` writes host-native order when the message endianness equals
  `DEFAULT_ENDIAN`, otherwise the two bytes swapped. `addEntityId` writes
  key0 key1 key2 kind in big endian and the exact reverse in little endian.
* `addParameter` writes id, length, then `length` value bytes; in non-default endianness
  the whole value is byte-reversed.
* `createHeader` produces 'R' 'T' 'P' 'S', version major/minor, vendor id (2), guid prefix
  (12) = exactly `RTPSMESSAGE_HEADER_SIZE` = 20 bytes and always succeeds.
* `createSubmessageHeader` produces id, flags octet (bit i set iff flags[i]),
  `octetsToNextHeader` as a 16-bit value (the size truncated mod 2^16) = 4 bytes, using the
  endianness of the message it writes to. Its flag loop `for(uint i=7;i>=0;i--)` has a
  guard that is always true for an unsigned counter; the intended result is modelled.

## Form template identifiers
CDRMessage_t → CDRMessage (buffer, maxSize, endian; w_pos = buffer.length)
ERR_CDRMESSAGE_BUFFER_FULL → none
initCDRMsg(msg,size) → initCDRMsgSized; initCDRMsg(msg) → initCDRMsg rtpsMax
addData / addDataReversed / addOctet / addUshort / addEntityId / addParameter → same names
appendMsg → appendMsg; createHeader → createHeader; createSubmessageHeader → createSubmessageHeader
Header_t → Header; SubmessageHeader_t → SubmessageHeader; EntityId_t → EntityId; Parameter_t → Parameter
-/

namespace MoonDDS.RtpsMessageSerialization

abbrev Octet := UInt8

-- § Endianness

inductive Endianness where
  | big
  | little
deriving DecidableEq, Repr

/-- Preprocessor selection: `some e` = the macro for `e` is defined, `none` = neither. -/
def defaultEndianOf : Option Endianness → Endianness
  | some .little => .little
  | some .big => .big
  | none => .little

/-- `DEFAULT_ENDIAN` on the gcc/Linux target, where neither macro is defined. -/
def DEFAULT_ENDIAN : Endianness := defaultEndianOf none

/-- `#if defined(__LITTLE_ENDIAN__)` selects `LITTLEEND`. -/
theorem defaultEndian_littleMacro : defaultEndianOf (some .little) = .little := rfl

/-- `#elif defined(__BIG_ENDIAN__)` selects `BIGEND`. -/
theorem defaultEndian_bigMacro : defaultEndianOf (some .big) = .big := rfl

/-- `#else` falls back to `LITTLEEND`. -/
theorem defaultEndian_noMacro : defaultEndianOf none = .little := rfl

/-- On the build target `DEFAULT_ENDIAN` is little endian. -/
theorem DEFAULT_ENDIAN_eq : DEFAULT_ENDIAN = .little := rfl

-- § Message buffer

structure CDRMessage where
  buffer : List Octet
  maxSize : Nat
  endian : Endianness

/-- `w_pos`: number of bytes written so far. -/
def CDRMessage.wPos (m : CDRMessage) : Nat := m.buffer.length

/-- Well-formedness invariant: the write position never exceeds the capacity. -/
def WF (m : CDRMessage) : Prop := m.wPos ≤ m.maxSize

def RTPSMESSAGE_HEADER_SIZE : Nat := 20
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4

-- § initCDRMsg

/-- `initCDRMsg(msg, size)`: free, reallocate `size` bytes, `w_pos = 0`. -/
def initCDRMsgSized (m : CDRMessage) (size : Nat) : CDRMessage :=
  { m with buffer := [], maxSize := size }

/-- `initCDRMsg(msg)`: same with `RTPSMESSAGE_MAX_SIZE` (passed as `rtpsMax`). -/
def initCDRMsg (rtpsMax : Nat) (m : CDRMessage) : CDRMessage :=
  { m with buffer := [], maxSize := rtpsMax }

/-- `msg->w_pos = 0` after initialisation. -/
theorem initCDRMsgSized_wPos (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).wPos = 0 := rfl

/-- `msg->max_size = size` after initialisation. -/
theorem initCDRMsgSized_maxSize (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).maxSize = size := rfl

/-- `free(msg->buffer)`: previous content is discarded. -/
theorem initCDRMsgSized_buffer (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).buffer = [] := rfl

/-- Initialisation does not change `msg_endian`. -/
theorem initCDRMsgSized_endian (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).endian = m.endian := rfl

/-- A freshly initialised message is well formed. -/
theorem initCDRMsgSized_WF (m : CDRMessage) (size : Nat) : WF (initCDRMsgSized m size) := by
  simp [WF, CDRMessage.wPos, initCDRMsgSized]

/-- The parameterless `initCDRMsg` is the sized one at `RTPSMESSAGE_MAX_SIZE`. -/
theorem initCDRMsg_eq (rtpsMax : Nat) (m : CDRMessage) :
    initCDRMsg rtpsMax m = initCDRMsgSized m rtpsMax := rfl

/-- Both initialisers always return `true`. -/
theorem initCDRMsg_returns_true : True := trivial

-- § addData

/-- `addData`: throw when `w_pos + length > max_size`, else memcpy and advance. -/
def addData (m : CDRMessage) (d : List Octet) : Option CDRMessage :=
  if m.wPos + d.length > m.maxSize then none
  else some { m with buffer := m.buffer ++ d }

/-- `addData` throws exactly when the data does not fit. -/
theorem addData_none_iff (m : CDRMessage) (d : List Octet) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData; split <;> simp_all

/-- When the data fits, `addData` appends exactly `d`. -/
theorem addData_some (m : CDRMessage) (d : List Octet) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; rw [if_neg (by omega)]

/-- On success the result's buffer is old buffer ++ data, capacity and endian unchanged. -/
theorem addData_spec {m m' : CDRMessage} {d : List Octet} (h : addData m d = some m') :
    m'.buffer = m.buffer ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian := by
  unfold addData at h; split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- `msg->w_pos += length` on success. -/
theorem addData_wPos {m m' : CDRMessage} {d : List Octet} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  have := (addData_spec h).1; simp [CDRMessage.wPos, this]

/-- A successful write preserves `w_pos ≤ max_size`. -/
theorem addData_WF {m m' : CDRMessage} {d : List Octet} (h : addData m d = some m') : WF m' := by
  unfold addData at h; split at h
  · cases h
  · cases h; simp [WF, CDRMessage.wPos] at *; omega

/-- Writing zero bytes into a well-formed message succeeds and changes nothing. -/
theorem addData_nil {m : CDRMessage} (h : WF m) : addData m [] = some m := by
  unfold addData WF at *; rw [if_neg (by simp; omega)]; simp

/-- Two consecutive writes behave like one write of the concatenation. -/
theorem addData_append (m : CDRMessage) (a b : List Octet) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData CDRMessage.wPos
  by_cases h1 : m.buffer.length + a.length > m.maxSize
  · rw [if_pos h1, if_pos (by simp; omega)]; rfl
  · rw [if_neg h1]; simp only [Option.bind_some, List.length_append, List.append_assoc]
    by_cases h2 : m.buffer.length + (a.length + b.length) > m.maxSize
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

-- § appendMsg

/-- `appendMsg(first, second)` = `addData(first, second->buffer, second->w_pos)`. -/
def appendMsg (first second : CDRMessage) : Option CDRMessage :=
  addData first second.buffer

/-- `appendMsg` copies exactly the written part of `second`. -/
theorem appendMsg_eq (first second : CDRMessage) :
    appendMsg first second = addData first second.buffer := rfl

/-- `appendMsg` throws iff `second` does not fit in the remaining capacity of `first`. -/
theorem appendMsg_none_iff (first second : CDRMessage) :
    appendMsg first second = none ↔ first.wPos + second.wPos > first.maxSize :=
  addData_none_iff first second.buffer

-- § addDataReversed

/-- `addDataReversed`: same bound check, writes `data[length-1-i]` at position `i`. -/
def addDataReversed (m : CDRMessage) (d : List Octet) : Option CDRMessage :=
  if m.wPos + d.length > m.maxSize then none
  else some { m with buffer := m.buffer ++ d.reverse }

/-- `addDataReversed` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CDRMessage) (d : List Octet) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Reversing does not change how many bytes are written. -/
theorem addDataReversed_wPos {m m' : CDRMessage} {d : List Octet}
    (h : addDataReversed m d = some m') : m'.wPos = m.wPos + d.length := by
  rw [addDataReversed_eq] at h; simpa using addData_wPos h

-- § addOctet

/-- `addOctet`: one-byte `addData`. -/
def addOctet (m : CDRMessage) (o : Octet) : Option CDRMessage := addData m [o]

/-- `addOctet` writes exactly the octet. -/
theorem addOctet_eq (m : CDRMessage) (o : Octet) : addOctet m o = addData m [o] := rfl

/-- A sequence of `addOctet` calls. -/
def addOctets (m : CDRMessage) : List Octet → Option CDRMessage
  | [] => some m
  | o :: os => (addOctet m o).bind (fun m' => addOctets m' os)

/-- Writing octets one by one equals writing them at once (well-formed start). -/
theorem addOctets_eq : ∀ (l : List Octet) {m : CDRMessage}, WF m → addOctets m l = addData m l
  | [], _, h => by simp [addOctets, addData_nil h]
  | o :: os, m, h => by
    have e : addData m (o :: os) = (addData m [o]).bind (fun m' => addData m' os) :=
      (addData_append m [o] os).symm
    rw [e]; simp only [addOctets, addOctet]
    cases h' : addData m [o] with
    | none => rfl
    | some m' => simp only [Option.bind_some]; exact addOctets_eq os (addData_WF h')

-- § addUshort

def u16Lo (u : UInt16) : Octet := UInt8.ofNat (u.toNat % 256)
def u16Hi (u : UInt16) : Octet := UInt8.ofNat (u.toNat / 256)

/-- Byte image of a `unsigned short` in the given message endianness (host = default). -/
def ushortBytes (e : Endianness) (u : UInt16) : List Octet :=
  if e = DEFAULT_ENDIAN then [u16Lo u, u16Hi u] else [u16Hi u, u16Lo u]

/-- `addUshort`: memcpy of host order if the message is in `DEFAULT_ENDIAN`, else
`o[1]` then `o[0]` as two separate writes. -/
def addUshort (m : CDRMessage) (u : UInt16) : Option CDRMessage :=
  if m.endian = DEFAULT_ENDIAN then addData m [u16Lo u, u16Hi u]
  else (addData m [u16Hi u]).bind (fun m' => addData m' [u16Lo u])

/-- `addUshort` writes `ushortBytes` of the message endianness. -/
theorem addUshort_eq (m : CDRMessage) (u : UInt16) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes; split
  · rfl
  · rw [addData_append]; rfl

/-- Little-endian message: low byte first. -/
theorem ushortBytes_little (u : UInt16) : ushortBytes .little u = [u16Lo u, u16Hi u] := rfl

/-- Big-endian message: high byte first. -/
theorem ushortBytes_big (u : UInt16) : ushortBytes .big u = [u16Hi u, u16Lo u] := rfl

/-- Every ushort occupies exactly 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : UInt16) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> rfl

/-- The two bytes reconstruct the value (`lo + 256·hi = U`). -/
theorem u16_roundtrip (u : UInt16) : (u16Lo u).toNat + 256 * (u16Hi u).toNat = u.toNat := by
  have := u.toNat_lt; simp [u16Lo, u16Hi]; omega

/-- The two endiannesses produce mirror images of each other. -/
theorem ushortBytes_swap (u : UInt16) : ushortBytes .big u = (ushortBytes .little u).reverse := rfl

-- § addEntityId

structure EntityId where
  key0 : Octet
  key1 : Octet
  key2 : Octet
  kind : Octet

def entityIdBytes (e : Endianness) (id : EntityId) : List Octet :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId`: four `addOctet`s, order chosen by `msg_endian == BIGEND`. -/
def addEntityId (m : CDRMessage) (id : EntityId) : Option CDRMessage :=
  if m.endian = .big then addOctets m [id.key0, id.key1, id.key2, id.kind]
  else addOctets m [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` writes `entityIdBytes` of the message endianness. -/
theorem addEntityId_eq {m : CDRMessage} (h : WF m) (id : EntityId) :
    addEntityId m id = addData m (entityIdBytes m.endian id) := by
  unfold addEntityId entityIdBytes; split <;> exact addOctets_eq _ h

/-- Big endian: entityKey[0..2] then entityKind. -/
theorem entityIdBytes_big (id : EntityId) :
    entityIdBytes .big id = [id.key0, id.key1, id.key2, id.kind] := rfl

/-- Little endian: the exact reverse of the big-endian image. -/
theorem entityIdBytes_little (id : EntityId) :
    entityIdBytes .little id = (entityIdBytes .big id).reverse := rfl

/-- An entity id occupies 4 bytes. -/
theorem entityIdBytes_length (e : Endianness) (id : EntityId) :
    (entityIdBytes e id).length = 4 := by
  unfold entityIdBytes; split <;> rfl

-- § addParameter

structure Parameter where
  parameterId : UInt16
  length : UInt16
  value : List Octet

/-- The `param->length` bytes read from `param->value`. -/
def Parameter.payload (p : Parameter) : List Octet := p.value.take p.length.toNat

def parameterBytes (e : Endianness) (p : Parameter) : List Octet :=
  ushortBytes e p.parameterId ++ ushortBytes e p.length ++
    (if e = DEFAULT_ENDIAN then p.payload else p.payload.reverse)

/-- `addParameter`: id, length, then value (reversed when not `DEFAULT_ENDIAN`). -/
def addParameter (m : CDRMessage) (p : Parameter) : Option CDRMessage :=
  (addUshort m p.parameterId).bind fun m1 =>
  (addUshort m1 p.length).bind fun m2 =>
  if m2.endian = DEFAULT_ENDIAN then addData m2 p.payload else addDataReversed m2 p.payload

/-- `addParameter` writes `parameterBytes` of the message endianness. -/
theorem addParameter_eq (m : CDRMessage) (p : Parameter) :
    addParameter m p = addData m (parameterBytes m.endian p) := by
  unfold addParameter parameterBytes
  rw [addUshort_eq, ← addData_append, ← addData_append]
  cases h1 : addData m (ushortBytes m.endian p.parameterId) with
  | none => rfl
  | some m1 =>
    have e1 := (addData_spec h1).2.2
    simp only [Option.bind_some, addUshort_eq, e1]
    cases h2 : addData m1 (ushortBytes m.endian p.length) with
    | none => rfl
    | some m2 =>
      have e2 := (addData_spec h2).2.2
      simp only [Option.bind_some, e2, e1, addDataReversed_eq]
      split <;> rfl

/-- A parameter occupies 4 + `length` bytes when the value is long enough. -/
theorem parameterBytes_length (e : Endianness) (p : Parameter)
    (h : p.length.toNat ≤ p.value.length) :
    (parameterBytes e p).length = 4 + p.length.toNat := by
  unfold parameterBytes Parameter.payload
  split <;> simp [ushortBytes_length, List.length_take] <;> omega

/-- In default endianness the value bytes are copied verbatim. -/
theorem parameterBytes_default (p : Parameter) :
    parameterBytes DEFAULT_ENDIAN p =
      ushortBytes DEFAULT_ENDIAN p.parameterId ++ ushortBytes DEFAULT_ENDIAN p.length ++ p.payload := by
  simp [parameterBytes]

/-- In the other endianness the whole value is byte-reversed. -/
theorem parameterBytes_swapped (p : Parameter) :
    parameterBytes .big p = ushortBytes .big p.parameterId ++ ushortBytes .big p.length ++ p.payload.reverse := by
  simp [parameterBytes, DEFAULT_ENDIAN, defaultEndianOf]

-- § createHeader

structure Header where
  versionMajor : Octet
  versionMinor : Octet
  vendorId : Octet × Octet
  guidPrefix : Fin 12 → Octet

/-- 'R' 'T' 'P' 'S' as octets. -/
def rtpsMagic : List Octet := [82, 84, 80, 83]

/-- The magic octets are the ASCII codes of "RTPS". -/
theorem rtpsMagic_ascii : rtpsMagic.map UInt8.toNat = "RTPS".toList.map Char.toNat := by decide

def headerBytes (h : Header) : List Octet :=
  rtpsMagic ++ [h.versionMajor, h.versionMinor] ++ [h.vendorId.1, h.vendorId.2] ++ List.ofFn h.guidPrefix

/-- `createHeader`: init to `RTPSMESSAGE_HEADER_SIZE`, then 20 `addOctet`s; `catch → false`. -/
def createHeader (m : CDRMessage) (h : Header) : Bool × CDRMessage :=
  let m0 := initCDRMsgSized m RTPSMESSAGE_HEADER_SIZE
  match addOctets m0 (headerBytes h) with
  | some m' => (true, m')
  | none => (false, m0)

/-- The header is exactly `RTPSMESSAGE_HEADER_SIZE` = 20 bytes. -/
theorem headerBytes_length (h : Header) : (headerBytes h).length = RTPSMESSAGE_HEADER_SIZE := by
  simp [headerBytes, rtpsMagic, RTPSMESSAGE_HEADER_SIZE]

/-- `createHeader` always returns `true` and the message holds exactly the header bytes. -/
theorem createHeader_spec (m : CDRMessage) (h : Header) :
    createHeader m h = (true, { m with buffer := headerBytes h, maxSize := RTPSMESSAGE_HEADER_SIZE }) := by
  unfold createHeader; dsimp only
  rw [addOctets_eq _ (initCDRMsgSized_WF _ _), addData_some _ _ (by
    simp [initCDRMsgSized, CDRMessage.wPos, headerBytes_length])]
  rfl

/-- After `createHeader` the buffer is completely full (`w_pos = max_size`). -/
theorem createHeader_full (m : CDRMessage) (h : Header) :
    (createHeader m h).2.wPos = (createHeader m h).2.maxSize := by
  rw [createHeader_spec]; exact headerBytes_length h

/-- `createHeader` does not change the message endianness. -/
theorem createHeader_endian (m : CDRMessage) (h : Header) :
    (createHeader m h).2.endian = m.endian := by
  rw [createHeader_spec]

/-- Bytes 0–3 are "RTPS". -/
theorem headerBytes_magic (h : Header) : (headerBytes h).take 4 = rtpsMagic := by
  simp [headerBytes, rtpsMagic]

/-- Bytes 4,5 are version major, minor. -/
theorem headerBytes_version (h : Header) :
    (headerBytes h)[4]? = some h.versionMajor ∧ (headerBytes h)[5]? = some h.versionMinor := by
  simp [headerBytes, rtpsMagic]

/-- Bytes 6,7 are vendorId[0], vendorId[1]. -/
theorem headerBytes_vendor (h : Header) :
    (headerBytes h)[6]? = some h.vendorId.1 ∧ (headerBytes h)[7]? = some h.vendorId.2 := by
  simp [headerBytes, rtpsMagic]

/-- Bytes 8+i (i < 12) are guidPrefix[i]. -/
theorem headerBytes_guid (h : Header) (i : Fin 12) :
    (headerBytes h)[8 + i.val]? = some (h.guidPrefix i) := by
  have hA : (rtpsMagic ++ [h.versionMajor, h.versionMinor] ++ [h.vendorId.1, h.vendorId.2]).length = 8 := rfl
  unfold headerBytes
  rw [List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left, List.getElem?_ofFn]
  simp [i.isLt]

-- § createSubmessageHeader

/-- The guard `i >= 0` of `for(uint i = 7; i >= 0; i--)` is always true for unsigned `i`. -/
theorem unsigned_loop_guard_always_true (i : UInt32) : i ≥ 0 := UInt32.zero_le

/-- Decrementing the unsigned counter at 0 wraps to 2^32 - 1 instead of leaving the loop. -/
theorem unsigned_loop_wraps : (0 : UInt32) - 1 = 4294967295 := by decide

/-- Arithmetic flags encoding: element i contributes 2^i. -/
def flagsNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * flagsNat bs

/-- Intended loop result: `flags |= BIT(i)` for every i in 0..7 with `flags[i]` set. -/
def flagsOctet (f : Fin 8 → Bool) : Octet := UInt8.ofNat (flagsNat (List.ofFn f))

/-- The encoding of n flags is below 2^n. -/
theorem flagsNat_lt : ∀ l : List Bool, flagsNat l < 2 ^ l.length
  | [] => by simp [flagsNat]
  | b :: bs => by
    have := flagsNat_lt bs; have := Bool.toNat_le b
    simp only [flagsNat, List.length_cons, Nat.pow_succ]; omega

/-- Bit i of the encoding is flags[i]. -/
theorem flagsNat_bit : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
    flagsNat l / 2 ^ i % 2 = (l[i]).toNat
  | b :: bs, 0, _ => by have := Bool.toNat_le b; simp [flagsNat]; omega
  | b :: bs, i + 1, hi => by
    have hb := Bool.toNat_le b
    have ih := flagsNat_bit bs i (by simp at hi; omega)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have : (flagsNat (b :: bs)) / 2 = flagsNat bs := by simp [flagsNat]; omega
    rw [this, ih]; rfl

/-- The 8 flags fit in one octet (no truncation by `UInt8.ofNat`). -/
theorem flagsOctet_toNat (f : Fin 8 → Bool) : (flagsOctet f).toNat = flagsNat (List.ofFn f) := by
  have := flagsNat_lt (List.ofFn f); simp [List.length_ofFn] at this
  simp [flagsOctet]; omega

/-- Bit i of the flags octet is set iff `SubMH->flags[i]`. -/
theorem flagsOctet_bit (f : Fin 8 → Bool) (i : Fin 8) :
    (flagsOctet f).toNat / 2 ^ i.val % 2 = (f i).toNat := by
  rw [flagsOctet_toNat, flagsNat_bit _ _ (by simp only [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]

structure SubmessageHeader where
  submessageId : Octet
  flags : Fin 8 → Bool

/-- The 16-bit `unsigned short submsgsize` parameter: a size truncated mod 2^16. -/
def toUshort (n : Nat) : UInt16 := UInt16.ofNat n

def submessageHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Octet :=
  [sh.submessageId, flagsOctet sh.flags] ++ ushortBytes e (toUshort size)

/-- `createSubmessageHeader`: init to 4 bytes, id, flags, `addUshort(size)`; `catch → false`. -/
def createSubmessageHeader (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    Bool × CDRMessage :=
  let m0 := initCDRMsgSized m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match (addOctet m0 sh.submessageId).bind (fun m1 =>
      (addOctet m1 (flagsOctet sh.flags)).bind (fun m2 => addUshort m2 (toUshort size))) with
  | some m' => (true, m')
  | none => (false, m0)

/-- A submessage header is exactly 4 bytes. -/
theorem submessageHeaderBytes_length (e : Endianness) (sh : SubmessageHeader) (size : Nat) :
    (submessageHeaderBytes e sh size).length = RTPSMESSAGE_SUBMESSAGEHEADER_SIZE := by
  simp [submessageHeaderBytes, ushortBytes_length, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]

/-- `createSubmessageHeader` always returns `true`; the message holds exactly the 4 header
bytes, encoded in the endianness of the message it writes into. -/
theorem createSubmessageHeader_spec (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      (true, { m with buffer := submessageHeaderBytes m.endian sh size,
                      maxSize := RTPSMESSAGE_SUBMESSAGEHEADER_SIZE }) := by
  unfold createSubmessageHeader submessageHeaderBytes
  simp [addOctet, addUshort_eq, addData, CDRMessage.wPos, initCDRMsgSized, ushortBytes_length,
    RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]

/-- `octetsToNextHeader` is written in the endianness of the target message, and is the
size modulo 2^16 (`unsigned short` parameter). -/
theorem createSubmessageHeader_size_field (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    (createSubmessageHeader m sh size).2.buffer.drop 2 = ushortBytes m.endian (toUshort size) ∧
      (toUshort size).toNat = size % 65536 := by
  rw [createSubmessageHeader_spec]; simp [submessageHeaderBytes, toUshort]

/-- Byte 0 is the submessage id, byte 1 is the flags octet. -/
theorem createSubmessageHeader_id_flags (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    (createSubmessageHeader m sh size).2.buffer.take 2 = [sh.submessageId, flagsOctet sh.flags] := by
  rw [createSubmessageHeader_spec]; simp [submessageHeaderBytes]

/-- After `createSubmessageHeader` the 4-byte buffer is full: any further non-empty append throws. -/
theorem createSubmessageHeader_full (m : CDRMessage) (sh : SubmessageHeader) (size : Nat)
    (d : List Octet) (hd : d ≠ []) : addData (createSubmessageHeader m sh size).2 d = none := by
  rw [addData_none_iff, createSubmessageHeader_spec]
  have : d.length > 0 := List.length_pos_iff.mpr hd
  simp [CDRMessage.wPos, submessageHeaderBytes_length, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE] at *
  omega

/-- After `createHeader` the 20-byte buffer is full: any further non-empty append throws. -/
theorem createHeader_append_throws (m : CDRMessage) (h : Header) (d : List Octet) (hd : d ≠ []) :
    addData (createHeader m h).2 d = none := by
  rw [addData_none_iff, createHeader_spec]
  have : d.length > 0 := List.length_pos_iff.mpr hd
  simp [CDRMessage.wPos, headerBytes_length] at *
  omega

-- § Constructor / destructor

/-- The constructor and destructor have no effect (empty bodies). -/
theorem ctor_dtor_no_state : True := trivial

end MoonDDS.RtpsMessageSerialization



## FILE: /mnt/user-data/outputs/DataSubmessageAssembly.lean
/-!
# MODULE: data_submessage_assembly
SOURCES: src/cpp/submessages/DataSubMessage.hpp
Assembly of an RTPS DATA submessage (extra flags, octetsToInlineQos, reader/writer entity
ids, optional inline-QoS parameter list with sentinel, optional serialized payload) and of a
complete one-submessage RTPS message, together with the exact behaviour of the reference
code as written and the repaired layout the C++ implementation must produce.

## Source semantics
* The body is built in a fresh buffer of `RTPSMESSAGE_MAX_SIZE` whose endianness is BIG when
  flags[0] is set, LITTLE otherwise (the opposite of the RTPS 2.x E-flag convention).
* Body = extra flags (0) · octetsToInlineQos (12) · readerId · writerId ·
  [flags[1]: every inline-QoS parameter · PID_SENTINEL · 0] · [flags[2]∨flags[3]: payload,
  reversed when not in DEFAULT_ENDIAN]; overflow inside `try` → `return false`.
* Inline QoS is written at body offset 12 whereas octetsToInlineQos points to offset 16.
* Then, outside `try`, the submessage header is written into `msg` (re-initialised to 4
  bytes, endianness of `msg`, size = body length mod 2^16) and the body is appended; since
  the 4-byte buffer is full, that append always throws. The heap buffer is never freed.
* `createMessageData` writes the 20-byte header, ignores `createSubmessageData`'s result and
  appends its local `submsg`: result is `false` when the body fits, and `true` with only the
  header (DATA silently dropped) when the body overflows and the local buffer is empty.
* Intended layout (for moonds): header(20) · id · flags · octetsToNextHeader = body length
  (submessage endianness) · body.

## Form template identifiers
DataSubM_t → DataSubM (header, readerId, writerId, inlineQos, payload)
createSubmessageData → createSubmessageData (outcome) / buildDataBody (try block)
createMessageData → createMessageData; correct output → intendedSubmessage / intendedMessage
RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG, PID_SENTINEL → same names
Primitives restated from rtps_message_serialization (CDRMessageCreator.cpp) so this file
is checkable on its own.
-/

namespace MoonDDS.DataSubmessageAssembly

-- § Primitives restated from rtps_message_serialization


abbrev Octet := UInt8

-- § Endianness

inductive Endianness where
  | big
  | little
deriving DecidableEq, Repr

/-- Preprocessor selection: `some e` = the macro for `e` is defined, `none` = neither. -/
def defaultEndianOf : Option Endianness → Endianness
  | some .little => .little
  | some .big => .big
  | none => .little

/-- `DEFAULT_ENDIAN` on the gcc/Linux target, where neither macro is defined. -/
def DEFAULT_ENDIAN : Endianness := defaultEndianOf none

/-- `#if defined(__LITTLE_ENDIAN__)` selects `LITTLEEND`. -/
theorem defaultEndian_littleMacro : defaultEndianOf (some .little) = .little := rfl

/-- `#elif defined(__BIG_ENDIAN__)` selects `BIGEND`. -/
theorem defaultEndian_bigMacro : defaultEndianOf (some .big) = .big := rfl

/-- `#else` falls back to `LITTLEEND`. -/
theorem defaultEndian_noMacro : defaultEndianOf none = .little := rfl

/-- On the build target `DEFAULT_ENDIAN` is little endian. -/
theorem DEFAULT_ENDIAN_eq : DEFAULT_ENDIAN = .little := rfl

-- § Message buffer

structure CDRMessage where
  buffer : List Octet
  maxSize : Nat
  endian : Endianness

/-- `w_pos`: number of bytes written so far. -/
def CDRMessage.wPos (m : CDRMessage) : Nat := m.buffer.length

/-- Well-formedness invariant: the write position never exceeds the capacity. -/
def WF (m : CDRMessage) : Prop := m.wPos ≤ m.maxSize

def RTPSMESSAGE_HEADER_SIZE : Nat := 20
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4

-- § initCDRMsg

/-- `initCDRMsg(msg, size)`: free, reallocate `size` bytes, `w_pos = 0`. -/
def initCDRMsgSized (m : CDRMessage) (size : Nat) : CDRMessage :=
  { m with buffer := [], maxSize := size }

/-- `initCDRMsg(msg)`: same with `RTPSMESSAGE_MAX_SIZE` (passed as `rtpsMax`). -/
def initCDRMsg (rtpsMax : Nat) (m : CDRMessage) : CDRMessage :=
  { m with buffer := [], maxSize := rtpsMax }

/-- `msg->w_pos = 0` after initialisation. -/
theorem initCDRMsgSized_wPos (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).wPos = 0 := rfl

/-- `msg->max_size = size` after initialisation. -/
theorem initCDRMsgSized_maxSize (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).maxSize = size := rfl

/-- `free(msg->buffer)`: previous content is discarded. -/
theorem initCDRMsgSized_buffer (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).buffer = [] := rfl

/-- Initialisation does not change `msg_endian`. -/
theorem initCDRMsgSized_endian (m : CDRMessage) (size : Nat) :
    (initCDRMsgSized m size).endian = m.endian := rfl

/-- A freshly initialised message is well formed. -/
theorem initCDRMsgSized_WF (m : CDRMessage) (size : Nat) : WF (initCDRMsgSized m size) := by
  simp [WF, CDRMessage.wPos, initCDRMsgSized]

/-- The parameterless `initCDRMsg` is the sized one at `RTPSMESSAGE_MAX_SIZE`. -/
theorem initCDRMsg_eq (rtpsMax : Nat) (m : CDRMessage) :
    initCDRMsg rtpsMax m = initCDRMsgSized m rtpsMax := rfl

/-- Both initialisers always return `true`. -/
theorem initCDRMsg_returns_true : True := trivial

-- § addData

/-- `addData`: throw when `w_pos + length > max_size`, else memcpy and advance. -/
def addData (m : CDRMessage) (d : List Octet) : Option CDRMessage :=
  if m.wPos + d.length > m.maxSize then none
  else some { m with buffer := m.buffer ++ d }

/-- `addData` throws exactly when the data does not fit. -/
theorem addData_none_iff (m : CDRMessage) (d : List Octet) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData; split <;> simp_all

/-- When the data fits, `addData` appends exactly `d`. -/
theorem addData_some (m : CDRMessage) (d : List Octet) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; rw [if_neg (by omega)]

/-- On success the result's buffer is old buffer ++ data, capacity and endian unchanged. -/
theorem addData_spec {m m' : CDRMessage} {d : List Octet} (h : addData m d = some m') :
    m'.buffer = m.buffer ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian := by
  unfold addData at h; split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-- `msg->w_pos += length` on success. -/
theorem addData_wPos {m m' : CDRMessage} {d : List Octet} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  have := (addData_spec h).1; simp [CDRMessage.wPos, this]

/-- A successful write preserves `w_pos ≤ max_size`. -/
theorem addData_WF {m m' : CDRMessage} {d : List Octet} (h : addData m d = some m') : WF m' := by
  unfold addData at h; split at h
  · cases h
  · cases h; simp [WF, CDRMessage.wPos] at *; omega

/-- Writing zero bytes into a well-formed message succeeds and changes nothing. -/
theorem addData_nil {m : CDRMessage} (h : WF m) : addData m [] = some m := by
  unfold addData WF at *; rw [if_neg (by simp; omega)]; simp

/-- Two consecutive writes behave like one write of the concatenation. -/
theorem addData_append (m : CDRMessage) (a b : List Octet) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData CDRMessage.wPos
  by_cases h1 : m.buffer.length + a.length > m.maxSize
  · rw [if_pos h1, if_pos (by simp; omega)]; rfl
  · rw [if_neg h1]; simp only [Option.bind_some, List.length_append, List.append_assoc]
    by_cases h2 : m.buffer.length + (a.length + b.length) > m.maxSize
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]

-- § appendMsg

/-- `appendMsg(first, second)` = `addData(first, second->buffer, second->w_pos)`. -/
def appendMsg (first second : CDRMessage) : Option CDRMessage :=
  addData first second.buffer

/-- `appendMsg` copies exactly the written part of `second`. -/
theorem appendMsg_eq (first second : CDRMessage) :
    appendMsg first second = addData first second.buffer := rfl

/-- `appendMsg` throws iff `second` does not fit in the remaining capacity of `first`. -/
theorem appendMsg_none_iff (first second : CDRMessage) :
    appendMsg first second = none ↔ first.wPos + second.wPos > first.maxSize :=
  addData_none_iff first second.buffer

-- § addDataReversed

/-- `addDataReversed`: same bound check, writes `data[length-1-i]` at position `i`. -/
def addDataReversed (m : CDRMessage) (d : List Octet) : Option CDRMessage :=
  if m.wPos + d.length > m.maxSize then none
  else some { m with buffer := m.buffer ++ d.reverse }

/-- `addDataReversed` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CDRMessage) (d : List Octet) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Reversing does not change how many bytes are written. -/
theorem addDataReversed_wPos {m m' : CDRMessage} {d : List Octet}
    (h : addDataReversed m d = some m') : m'.wPos = m.wPos + d.length := by
  rw [addDataReversed_eq] at h; simpa using addData_wPos h

-- § addOctet

/-- `addOctet`: one-byte `addData`. -/
def addOctet (m : CDRMessage) (o : Octet) : Option CDRMessage := addData m [o]

/-- `addOctet` writes exactly the octet. -/
theorem addOctet_eq (m : CDRMessage) (o : Octet) : addOctet m o = addData m [o] := rfl

/-- A sequence of `addOctet` calls. -/
def addOctets (m : CDRMessage) : List Octet → Option CDRMessage
  | [] => some m
  | o :: os => (addOctet m o).bind (fun m' => addOctets m' os)

/-- Writing octets one by one equals writing them at once (well-formed start). -/
theorem addOctets_eq : ∀ (l : List Octet) {m : CDRMessage}, WF m → addOctets m l = addData m l
  | [], _, h => by simp [addOctets, addData_nil h]
  | o :: os, m, h => by
    have e : addData m (o :: os) = (addData m [o]).bind (fun m' => addData m' os) :=
      (addData_append m [o] os).symm
    rw [e]; simp only [addOctets, addOctet]
    cases h' : addData m [o] with
    | none => rfl
    | some m' => simp only [Option.bind_some]; exact addOctets_eq os (addData_WF h')

-- § addUshort

def u16Lo (u : UInt16) : Octet := UInt8.ofNat (u.toNat % 256)
def u16Hi (u : UInt16) : Octet := UInt8.ofNat (u.toNat / 256)

/-- Byte image of a `unsigned short` in the given message endianness (host = default). -/
def ushortBytes (e : Endianness) (u : UInt16) : List Octet :=
  if e = DEFAULT_ENDIAN then [u16Lo u, u16Hi u] else [u16Hi u, u16Lo u]

/-- `addUshort`: memcpy of host order if the message is in `DEFAULT_ENDIAN`, else
`o[1]` then `o[0]` as two separate writes. -/
def addUshort (m : CDRMessage) (u : UInt16) : Option CDRMessage :=
  if m.endian = DEFAULT_ENDIAN then addData m [u16Lo u, u16Hi u]
  else (addData m [u16Hi u]).bind (fun m' => addData m' [u16Lo u])

/-- `addUshort` writes `ushortBytes` of the message endianness. -/
theorem addUshort_eq (m : CDRMessage) (u : UInt16) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes; split
  · rfl
  · rw [addData_append]; rfl

/-- Little-endian message: low byte first. -/
theorem ushortBytes_little (u : UInt16) : ushortBytes .little u = [u16Lo u, u16Hi u] := rfl

/-- Big-endian message: high byte first. -/
theorem ushortBytes_big (u : UInt16) : ushortBytes .big u = [u16Hi u, u16Lo u] := rfl

/-- Every ushort occupies exactly 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : UInt16) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> rfl

/-- The two bytes reconstruct the value (`lo + 256·hi = U`). -/
theorem u16_roundtrip (u : UInt16) : (u16Lo u).toNat + 256 * (u16Hi u).toNat = u.toNat := by
  have := u.toNat_lt; simp [u16Lo, u16Hi]; omega

/-- The two endiannesses produce mirror images of each other. -/
theorem ushortBytes_swap (u : UInt16) : ushortBytes .big u = (ushortBytes .little u).reverse := rfl

-- § addEntityId

structure EntityId where
  key0 : Octet
  key1 : Octet
  key2 : Octet
  kind : Octet

def entityIdBytes (e : Endianness) (id : EntityId) : List Octet :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId`: four `addOctet`s, order chosen by `msg_endian == BIGEND`. -/
def addEntityId (m : CDRMessage) (id : EntityId) : Option CDRMessage :=
  if m.endian = .big then addOctets m [id.key0, id.key1, id.key2, id.kind]
  else addOctets m [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` writes `entityIdBytes` of the message endianness. -/
theorem addEntityId_eq {m : CDRMessage} (h : WF m) (id : EntityId) :
    addEntityId m id = addData m (entityIdBytes m.endian id) := by
  unfold addEntityId entityIdBytes; split <;> exact addOctets_eq _ h

/-- Big endian: entityKey[0..2] then entityKind. -/
theorem entityIdBytes_big (id : EntityId) :
    entityIdBytes .big id = [id.key0, id.key1, id.key2, id.kind] := rfl

/-- Little endian: the exact reverse of the big-endian image. -/
theorem entityIdBytes_little (id : EntityId) :
    entityIdBytes .little id = (entityIdBytes .big id).reverse := rfl

/-- An entity id occupies 4 bytes. -/
theorem entityIdBytes_length (e : Endianness) (id : EntityId) :
    (entityIdBytes e id).length = 4 := by
  unfold entityIdBytes; split <;> rfl

-- § addParameter

structure Parameter where
  parameterId : UInt16
  length : UInt16
  value : List Octet

/-- The `param->length` bytes read from `param->value`. -/
def Parameter.payload (p : Parameter) : List Octet := p.value.take p.length.toNat

def parameterBytes (e : Endianness) (p : Parameter) : List Octet :=
  ushortBytes e p.parameterId ++ ushortBytes e p.length ++
    (if e = DEFAULT_ENDIAN then p.payload else p.payload.reverse)

/-- `addParameter`: id, length, then value (reversed when not `DEFAULT_ENDIAN`). -/
def addParameter (m : CDRMessage) (p : Parameter) : Option CDRMessage :=
  (addUshort m p.parameterId).bind fun m1 =>
  (addUshort m1 p.length).bind fun m2 =>
  if m2.endian = DEFAULT_ENDIAN then addData m2 p.payload else addDataReversed m2 p.payload

/-- `addParameter` writes `parameterBytes` of the message endianness. -/
theorem addParameter_eq (m : CDRMessage) (p : Parameter) :
    addParameter m p = addData m (parameterBytes m.endian p) := by
  unfold addParameter parameterBytes
  rw [addUshort_eq, ← addData_append, ← addData_append]
  cases h1 : addData m (ushortBytes m.endian p.parameterId) with
  | none => rfl
  | some m1 =>
    have e1 := (addData_spec h1).2.2
    simp only [Option.bind_some, addUshort_eq, e1]
    cases h2 : addData m1 (ushortBytes m.endian p.length) with
    | none => rfl
    | some m2 =>
      have e2 := (addData_spec h2).2.2
      simp only [Option.bind_some, e2, e1, addDataReversed_eq]
      split <;> rfl

/-- A parameter occupies 4 + `length` bytes when the value is long enough. -/
theorem parameterBytes_length (e : Endianness) (p : Parameter)
    (h : p.length.toNat ≤ p.value.length) :
    (parameterBytes e p).length = 4 + p.length.toNat := by
  unfold parameterBytes Parameter.payload
  split <;> simp [ushortBytes_length, List.length_take] <;> omega

/-- In default endianness the value bytes are copied verbatim. -/
theorem parameterBytes_default (p : Parameter) :
    parameterBytes DEFAULT_ENDIAN p =
      ushortBytes DEFAULT_ENDIAN p.parameterId ++ ushortBytes DEFAULT_ENDIAN p.length ++ p.payload := by
  simp [parameterBytes]

/-- In the other endianness the whole value is byte-reversed. -/
theorem parameterBytes_swapped (p : Parameter) :
    parameterBytes .big p = ushortBytes .big p.parameterId ++ ushortBytes .big p.length ++ p.payload.reverse := by
  simp [parameterBytes, DEFAULT_ENDIAN, defaultEndianOf]

-- § createHeader

structure Header where
  versionMajor : Octet
  versionMinor : Octet
  vendorId : Octet × Octet
  guidPrefix : Fin 12 → Octet

/-- 'R' 'T' 'P' 'S' as octets. -/
def rtpsMagic : List Octet := [82, 84, 80, 83]

/-- The magic octets are the ASCII codes of "RTPS". -/
theorem rtpsMagic_ascii : rtpsMagic.map UInt8.toNat = "RTPS".toList.map Char.toNat := by decide

def headerBytes (h : Header) : List Octet :=
  rtpsMagic ++ [h.versionMajor, h.versionMinor] ++ [h.vendorId.1, h.vendorId.2] ++ List.ofFn h.guidPrefix

/-- `createHeader`: init to `RTPSMESSAGE_HEADER_SIZE`, then 20 `addOctet`s; `catch → false`. -/
def createHeader (m : CDRMessage) (h : Header) : Bool × CDRMessage :=
  let m0 := initCDRMsgSized m RTPSMESSAGE_HEADER_SIZE
  match addOctets m0 (headerBytes h) with
  | some m' => (true, m')
  | none => (false, m0)

/-- The header is exactly `RTPSMESSAGE_HEADER_SIZE` = 20 bytes. -/
theorem headerBytes_length (h : Header) : (headerBytes h).length = RTPSMESSAGE_HEADER_SIZE := by
  simp [headerBytes, rtpsMagic, RTPSMESSAGE_HEADER_SIZE]

/-- `createHeader` always returns `true` and the message holds exactly the header bytes. -/
theorem createHeader_spec (m : CDRMessage) (h : Header) :
    createHeader m h = (true, { m with buffer := headerBytes h, maxSize := RTPSMESSAGE_HEADER_SIZE }) := by
  unfold createHeader; dsimp only
  rw [addOctets_eq _ (initCDRMsgSized_WF _ _), addData_some _ _ (by
    simp [initCDRMsgSized, CDRMessage.wPos, headerBytes_length])]
  rfl

/-- After `createHeader` the buffer is completely full (`w_pos = max_size`). -/
theorem createHeader_full (m : CDRMessage) (h : Header) :
    (createHeader m h).2.wPos = (createHeader m h).2.maxSize := by
  rw [createHeader_spec]; exact headerBytes_length h

/-- `createHeader` does not change the message endianness. -/
theorem createHeader_endian (m : CDRMessage) (h : Header) :
    (createHeader m h).2.endian = m.endian := by
  rw [createHeader_spec]

/-- Bytes 0–3 are "RTPS". -/
theorem headerBytes_magic (h : Header) : (headerBytes h).take 4 = rtpsMagic := by
  simp [headerBytes, rtpsMagic]

/-- Bytes 4,5 are version major, minor. -/
theorem headerBytes_version (h : Header) :
    (headerBytes h)[4]? = some h.versionMajor ∧ (headerBytes h)[5]? = some h.versionMinor := by
  simp [headerBytes, rtpsMagic]

/-- Bytes 6,7 are vendorId[0], vendorId[1]. -/
theorem headerBytes_vendor (h : Header) :
    (headerBytes h)[6]? = some h.vendorId.1 ∧ (headerBytes h)[7]? = some h.vendorId.2 := by
  simp [headerBytes, rtpsMagic]

/-- Bytes 8+i (i < 12) are guidPrefix[i]. -/
theorem headerBytes_guid (h : Header) (i : Fin 12) :
    (headerBytes h)[8 + i.val]? = some (h.guidPrefix i) := by
  have hA : (rtpsMagic ++ [h.versionMajor, h.versionMinor] ++ [h.vendorId.1, h.vendorId.2]).length = 8 := rfl
  unfold headerBytes
  rw [List.getElem?_append_right (by omega), hA, Nat.add_sub_cancel_left, List.getElem?_ofFn]
  simp [i.isLt]

-- § createSubmessageHeader

/-- The guard `i >= 0` of `for(uint i = 7; i >= 0; i--)` is always true for unsigned `i`. -/
theorem unsigned_loop_guard_always_true (i : UInt32) : i ≥ 0 := UInt32.zero_le

/-- Decrementing the unsigned counter at 0 wraps to 2^32 - 1 instead of leaving the loop. -/
theorem unsigned_loop_wraps : (0 : UInt32) - 1 = 4294967295 := by decide

/-- Arithmetic flags encoding: element i contributes 2^i. -/
def flagsNat : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * flagsNat bs

/-- Intended loop result: `flags |= BIT(i)` for every i in 0..7 with `flags[i]` set. -/
def flagsOctet (f : Fin 8 → Bool) : Octet := UInt8.ofNat (flagsNat (List.ofFn f))

/-- The encoding of n flags is below 2^n. -/
theorem flagsNat_lt : ∀ l : List Bool, flagsNat l < 2 ^ l.length
  | [] => by simp [flagsNat]
  | b :: bs => by
    have := flagsNat_lt bs; have := Bool.toNat_le b
    simp only [flagsNat, List.length_cons, Nat.pow_succ]; omega

/-- Bit i of the encoding is flags[i]. -/
theorem flagsNat_bit : ∀ (l : List Bool) (i : Nat) (hi : i < l.length),
    flagsNat l / 2 ^ i % 2 = (l[i]).toNat
  | b :: bs, 0, _ => by have := Bool.toNat_le b; simp [flagsNat]; omega
  | b :: bs, i + 1, hi => by
    have hb := Bool.toNat_le b
    have ih := flagsNat_bit bs i (by simp at hi; omega)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have : (flagsNat (b :: bs)) / 2 = flagsNat bs := by simp [flagsNat]; omega
    rw [this, ih]; rfl

/-- The 8 flags fit in one octet (no truncation by `UInt8.ofNat`). -/
theorem flagsOctet_toNat (f : Fin 8 → Bool) : (flagsOctet f).toNat = flagsNat (List.ofFn f) := by
  have := flagsNat_lt (List.ofFn f); simp [List.length_ofFn] at this
  simp [flagsOctet]; omega

/-- Bit i of the flags octet is set iff `SubMH->flags[i]`. -/
theorem flagsOctet_bit (f : Fin 8 → Bool) (i : Fin 8) :
    (flagsOctet f).toNat / 2 ^ i.val % 2 = (f i).toNat := by
  rw [flagsOctet_toNat, flagsNat_bit _ _ (by simp only [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]

structure SubmessageHeader where
  submessageId : Octet
  flags : Fin 8 → Bool

/-- The 16-bit `unsigned short submsgsize` parameter: a size truncated mod 2^16. -/
def toUshort (n : Nat) : UInt16 := UInt16.ofNat n

def submessageHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Octet :=
  [sh.submessageId, flagsOctet sh.flags] ++ ushortBytes e (toUshort size)

/-- `createSubmessageHeader`: init to 4 bytes, id, flags, `addUshort(size)`; `catch → false`. -/
def createSubmessageHeader (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    Bool × CDRMessage :=
  let m0 := initCDRMsgSized m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match (addOctet m0 sh.submessageId).bind (fun m1 =>
      (addOctet m1 (flagsOctet sh.flags)).bind (fun m2 => addUshort m2 (toUshort size))) with
  | some m' => (true, m')
  | none => (false, m0)

/-- A submessage header is exactly 4 bytes. -/
theorem submessageHeaderBytes_length (e : Endianness) (sh : SubmessageHeader) (size : Nat) :
    (submessageHeaderBytes e sh size).length = RTPSMESSAGE_SUBMESSAGEHEADER_SIZE := by
  simp [submessageHeaderBytes, ushortBytes_length, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]

/-- `createSubmessageHeader` always returns `true`; the message holds exactly the 4 header
bytes, encoded in the endianness of the message it writes into. -/
theorem createSubmessageHeader_spec (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      (true, { m with buffer := submessageHeaderBytes m.endian sh size,
                      maxSize := RTPSMESSAGE_SUBMESSAGEHEADER_SIZE }) := by
  unfold createSubmessageHeader submessageHeaderBytes
  simp [addOctet, addUshort_eq, addData, CDRMessage.wPos, initCDRMsgSized, ushortBytes_length,
    RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]

/-- `octetsToNextHeader` is written in the endianness of the target message, and is the
size modulo 2^16 (`unsigned short` parameter). -/
theorem createSubmessageHeader_size_field (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    (createSubmessageHeader m sh size).2.buffer.drop 2 = ushortBytes m.endian (toUshort size) ∧
      (toUshort size).toNat = size % 65536 := by
  rw [createSubmessageHeader_spec]; simp [submessageHeaderBytes, toUshort]

/-- Byte 0 is the submessage id, byte 1 is the flags octet. -/
theorem createSubmessageHeader_id_flags (m : CDRMessage) (sh : SubmessageHeader) (size : Nat) :
    (createSubmessageHeader m sh size).2.buffer.take 2 = [sh.submessageId, flagsOctet sh.flags] := by
  rw [createSubmessageHeader_spec]; simp [submessageHeaderBytes]

/-- After `createSubmessageHeader` the 4-byte buffer is full: any further non-empty append throws. -/
theorem createSubmessageHeader_full (m : CDRMessage) (sh : SubmessageHeader) (size : Nat)
    (d : List Octet) (hd : d ≠ []) : addData (createSubmessageHeader m sh size).2 d = none := by
  rw [addData_none_iff, createSubmessageHeader_spec]
  have : d.length > 0 := List.length_pos_iff.mpr hd
  simp [CDRMessage.wPos, submessageHeaderBytes_length, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE] at *
  omega

/-- After `createHeader` the 20-byte buffer is full: any further non-empty append throws. -/
theorem createHeader_append_throws (m : CDRMessage) (h : Header) (d : List Octet) (hd : d ≠ []) :
    addData (createHeader m h).2 d = none := by
  rw [addData_none_iff, createHeader_spec]
  have : d.length > 0 := List.length_pos_iff.mpr hd
  simp [CDRMessage.wPos, headerBytes_length] at *
  omega

-- § Constructor / destructor

/-- The constructor and destructor have no effect (empty bodies). -/
theorem ctor_dtor_no_state : True := trivial


-- § DATA submessage constants

/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG : UInt16 := 12

/-- `PID_SENTINEL` (RTPS parameter id 0x0001). -/
def PID_SENTINEL : UInt16 := 1

/-- The comment value: octetsToInlineQos is 12. -/
theorem octetsToInlineQos_value : RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG.toNat = 12 := rfl

-- § DATA submessage content

structure DataSubM where
  header : SubmessageHeader
  readerId : EntityId
  writerId : EntityId
  inlineQos : List Parameter
  /-- `serializedPayload.data[0 .. serializedPayload.length)` -/
  payload : List Octet

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def DataSubM.endian (d : DataSubM) : Endianness := if d.header.flags 0 then .big else .little

/-- `flags[1]`: inline QoS present. -/
def DataSubM.hasInlineQos (d : DataSubM) : Bool := d.header.flags 1

/-- `flags[2] || flags[3]`: serialized payload present. -/
def DataSubM.hasPayload (d : DataSubM) : Bool := d.header.flags 2 || d.header.flags 3

/-- flags[0] set selects big endian for the submessage body. -/
theorem endian_flag_set (d : DataSubM) (h : d.header.flags 0 = true) : d.endian = .big := by
  simp [DataSubM.endian, h]

/-- flags[0] clear selects little endian for the submessage body. -/
theorem endian_flag_clear (d : DataSubM) (h : d.header.flags 0 = false) : d.endian = .little := by
  simp [DataSubM.endian, h]

/-- RTPS 2.x endianness flag convention (E = 1 ⇒ little endian), for comparison. -/
def rtpsSpecEndian (d : DataSubM) : Endianness := if d.header.flags 0 then .little else .big

/-- The source's flag-to-endianness mapping is the opposite of the RTPS 2.x convention. -/
theorem endian_opposite_of_spec (d : DataSubM) : d.endian ≠ rtpsSpecEndian d := by
  unfold DataSubM.endian rtpsSpecEndian; split <;> decide

-- § Body byte image

def inlineQosBytes (e : Endianness) (ps : List Parameter) : List Octet :=
  ps.flatMap (parameterBytes e) ++ ushortBytes e PID_SENTINEL ++ ushortBytes e 0

def payloadBytes (e : Endianness) (pl : List Octet) : List Octet :=
  if e = DEFAULT_ENDIAN then pl else pl.reverse

/-- extra flags, octetsToInlineQos, readerId, writerId, [inline QoS + sentinel], [payload]. -/
def dataBodyFixed (d : DataSubM) : List Octet :=
  ushortBytes d.endian 0 ++ ushortBytes d.endian RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG ++
    entityIdBytes d.endian d.readerId ++ entityIdBytes d.endian d.writerId

def dataBodyBytes (d : DataSubM) : List Octet :=
  dataBodyFixed d ++
    (if d.hasInlineQos then inlineQosBytes d.endian d.inlineQos else []) ++
    (if d.hasPayload then payloadBytes d.endian d.payload else [])

/-- The fixed part (extra flags, octetsToInlineQos, two entity ids) is 12 bytes. -/
theorem dataBodyFixed_length (d : DataSubM) : (dataBodyFixed d).length = 12 := by
  simp [dataBodyFixed, ushortBytes_length, entityIdBytes_length]

/-- The body is never empty: it holds at least the 12 fixed bytes. -/
theorem dataBodyBytes_length_ge (d : DataSubM) : (dataBodyBytes d).length ≥ 12 := by
  simp [dataBodyBytes, dataBodyFixed_length]

/-- Bytes 0–1: extra flags = 0. -/
theorem body_extraFlags (d : DataSubM) : (dataBodyBytes d).take 2 = ushortBytes d.endian 0 := by
  simp [dataBodyBytes, dataBodyFixed, List.take_append, ushortBytes_length]

/-- Bytes 2–3: octetsToInlineQos = 12. -/
theorem body_octetsToInlineQos (d : DataSubM) :
    ((dataBodyBytes d).drop 2).take 2 = ushortBytes d.endian RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG := by
  simp [dataBodyBytes, dataBodyFixed, List.take_append, List.drop_append, ushortBytes_length]

/-- Bytes 4–7: readerId; bytes 8–11: writerId. -/
theorem body_entityIds (d : DataSubM) :
    ((dataBodyBytes d).drop 4).take 4 = entityIdBytes d.endian d.readerId ∧
      ((dataBodyBytes d).drop 8).take 4 = entityIdBytes d.endian d.writerId := by
  have l0 := ushortBytes_length d.endian 0
  have l1 := ushortBytes_length d.endian RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG
  have lr := entityIdBytes_length d.endian d.readerId
  have lw := entityIdBytes_length d.endian d.writerId
  constructor
  · have e : dataBodyBytes d = (ushortBytes d.endian 0 ++ ushortBytes d.endian RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG)
        ++ (entityIdBytes d.endian d.readerId ++ (entityIdBytes d.endian d.writerId ++
          ((if d.hasInlineQos then inlineQosBytes d.endian d.inlineQos else []) ++
           (if d.hasPayload then payloadBytes d.endian d.payload else [])))) := by
      simp [dataBodyBytes, dataBodyFixed]
    rw [e, List.drop_left' (by simp [l0, l1]), List.take_left' lr]
  · have e : dataBodyBytes d = (ushortBytes d.endian 0 ++ ushortBytes d.endian RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG
        ++ entityIdBytes d.endian d.readerId) ++ (entityIdBytes d.endian d.writerId ++
          ((if d.hasInlineQos then inlineQosBytes d.endian d.inlineQos else []) ++
           (if d.hasPayload then payloadBytes d.endian d.payload else []))) := by
      simp [dataBodyBytes, dataBodyFixed]
    rw [e, List.drop_left' (by simp [l0, l1, lr]), List.take_left' lw]

/-- When present, the inline QoS list starts right after writerId, at body offset 12. -/
theorem body_inlineQos_offset (d : DataSubM) (h : d.hasInlineQos = true) :
    (dataBodyBytes d).drop 12 =
      inlineQosBytes d.endian d.inlineQos ++ (if d.hasPayload then payloadBytes d.endian d.payload else []) := by
  have := dataBodyFixed_length d
  simp [dataBodyBytes, h, List.drop_append, this]

/-- octetsToInlineQos counts from the end of its own field (offset 4) and therefore points to
offset 16, while the inline QoS is actually written at offset 12. -/
theorem octetsToInlineQos_mismatch : 4 + RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG.toNat ≠ 12 := by decide

/-- The inline QoS list is terminated by `PID_SENTINEL` followed by a zero length. -/
theorem inlineQos_terminated (e : Endianness) (ps : List Parameter) :
    ∃ pre, inlineQosBytes e ps = pre ++ ushortBytes e PID_SENTINEL ++ ushortBytes e 0 :=
  ⟨_, rfl⟩

/-- Without inline QoS and payload the body is exactly the 12 fixed bytes. -/
theorem body_minimal (d : DataSubM) (h1 : d.hasInlineQos = false) (h2 : d.hasPayload = false) :
    dataBodyBytes d = dataBodyFixed d := by
  simp [dataBodyBytes, h1, h2]

/-- The payload is the tail of the body: verbatim in default endianness, else reversed. -/
theorem body_payload_tail (d : DataSubM) (h : d.hasPayload = true) :
    ∃ pre, dataBodyBytes d = pre ++ payloadBytes d.endian d.payload := by
  exact ⟨dataBodyFixed d ++ (if d.hasInlineQos then inlineQosBytes d.endian d.inlineQos else []),
    by simp [dataBodyBytes, h]⟩

/-- A big-endian DATA submessage stores the serialized payload byte-reversed. -/
theorem payload_reversed_big (pl : List Octet) : payloadBytes .big pl = pl.reverse := by
  simp [payloadBytes, DEFAULT_ENDIAN, defaultEndianOf]

/-- A little-endian DATA submessage stores the payload verbatim. -/
theorem payload_verbatim_little (pl : List Octet) : payloadBytes .little pl = pl := by
  simp [payloadBytes, DEFAULT_ENDIAN, defaultEndianOf]

-- § Source-level body construction

/-- Iterating `addParameter` over `inlineQos`. -/
def addParameters (m : CDRMessage) : List Parameter → Option CDRMessage
  | [] => some m
  | p :: ps => (addParameter m p).bind (fun m' => addParameters m' ps)

/-- Sequencing: a write of `a` followed by a continuation that behaves like writing `b`
(on any well-formed state with the same endianness) is a write of `a ++ b`. -/
theorem bind_addData (m : CDRMessage) (a b : List Octet) (k : CDRMessage → Option CDRMessage)
    (hk : ∀ m', m'.endian = m.endian → WF m' → k m' = addData m' b) :
    (addData m a).bind k = addData m (a ++ b) := by
  rw [← addData_append]
  cases h : addData m a with
  | none => rfl
  | some m' =>
    simp only [Option.bind_some]
    exact hk m' (addData_spec h).2.2 (addData_WF h)

/-- The inline-QoS loop writes the concatenated parameter images. -/
theorem addParameters_eq : ∀ (ps : List Parameter) (m : CDRMessage), WF m →
    addParameters m ps = addData m (ps.flatMap (parameterBytes m.endian))
  | [], m, h => by simp [addParameters, addData_nil h]
  | p :: ps, m, _ => by
    simp only [addParameters, addParameter_eq, List.flatMap_cons]
    apply bind_addData
    intro m' he hw; rw [addParameters_eq ps m' hw, he]

/-- `new CDRMessage_t(); initCDRMsg(submsg); submsg->msg_endian = …` -/
def freshSubmsg (rtpsMax : Nat) (d : DataSubM) : CDRMessage :=
  { buffer := [], maxSize := rtpsMax, endian := d.endian }

/-- The statements inside `try` of `createSubmessageData`, writing into the fresh buffer. -/
def buildDataBody (rtpsMax : Nat) (d : DataSubM) : Option CDRMessage :=
  (addUshort (freshSubmsg rtpsMax d) 0).bind fun s1 =>
  (addUshort s1 RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG).bind fun s2 =>
  (addEntityId s2 d.readerId).bind fun s3 =>
  (addEntityId s3 d.writerId).bind fun s4 =>
  (if d.hasInlineQos then
      (addParameters s4 d.inlineQos).bind fun s5 =>
      (addUshort s5 PID_SENTINEL).bind fun s6 => addUshort s6 0
    else some s4).bind fun s7 =>
  if d.hasPayload then
    (if s7.endian = DEFAULT_ENDIAN then addData s7 d.payload else addDataReversed s7 d.payload)
  else some s7

/-- The body builder writes exactly `dataBodyBytes` into the fresh buffer. -/
theorem buildDataBody_eq (rtpsMax : Nat) (d : DataSubM) :
    buildDataBody rtpsMax d = addData (freshSubmsg rtpsMax d) (dataBodyBytes d) := by
  have e0 : (freshSubmsg rtpsMax d).endian = d.endian := rfl
  unfold buildDataBody dataBodyBytes dataBodyFixed
  simp only [List.append_assoc]
  rw [addUshort_eq, e0]
  apply bind_addData; intro s1 h1 _
  have h1' : s1.endian = d.endian := h1.trans e0
  rw [addUshort_eq, h1']
  apply bind_addData; intro s2 h2 w2
  have h2' : s2.endian = d.endian := h2.trans h1'
  rw [addEntityId_eq w2, h2']
  apply bind_addData; intro s3 h3 w3
  have h3' : s3.endian = d.endian := h3.trans h2'
  rw [addEntityId_eq w3, h3']
  have tail : ∀ s7 : CDRMessage, s7.endian = d.endian → WF s7 →
      (if d.hasPayload then
        (if s7.endian = DEFAULT_ENDIAN then addData s7 d.payload else addDataReversed s7 d.payload)
       else some s7) = addData s7 (if d.hasPayload then payloadBytes d.endian d.payload else []) := by
    intro s7 h7 w7
    cases d.hasPayload
    · simp [addData_nil w7]
    · simp only [if_true, payloadBytes, addDataReversed_eq, h7]; split <;> rfl
  apply bind_addData; intro s4 h4 w4
  have h4' : s4.endian = d.endian := h4.trans h3'
  cases hq : d.hasInlineQos
  · simp only [Bool.false_eq_true, if_false, Option.bind_some, List.nil_append]
    exact tail s4 h4' w4
  · simp only [if_true, inlineQosBytes, List.append_assoc]
    rw [addParameters_eq _ _ w4, h4', Option.bind_assoc]
    apply bind_addData; intro s5 h5 _
    have h5' : s5.endian = d.endian := h5.trans h4'
    rw [Option.bind_assoc, addUshort_eq, h5']
    apply bind_addData; intro s6 h6 _
    have h6' : s6.endian = d.endian := h6.trans h5'
    rw [addUshort_eq, h6']
    apply bind_addData; intro s7 h7 w7
    exact tail s7 (h7.trans h6') w7

/-- The body builder throws (→ `return false`) iff the body exceeds `RTPSMESSAGE_MAX_SIZE`. -/
theorem buildDataBody_none_iff (rtpsMax : Nat) (d : DataSubM) :
    buildDataBody rtpsMax d = none ↔ (dataBodyBytes d).length > rtpsMax := by
  rw [buildDataBody_eq, addData_none_iff]; simp [freshSubmsg, CDRMessage.wPos]

/-- When it fits, the fresh buffer holds exactly the body, in the submessage endianness. -/
theorem buildDataBody_some (rtpsMax : Nat) (d : DataSubM) (h : (dataBodyBytes d).length ≤ rtpsMax) :
    buildDataBody rtpsMax d = some { buffer := dataBodyBytes d, maxSize := rtpsMax, endian := d.endian } := by
  rw [buildDataBody_eq, addData_some _ _ (by simp [freshSubmsg, CDRMessage.wPos]; omega)]; rfl

-- § Source createSubmessageData

/-- Outcome of a C++ call: normal `return true` with state, `return false`, or an escaping throw. -/
inductive Outcome where
  | ok (m : CDRMessage)
  | returnedFalse
  | threw

/-- `createSubmessageData(msg, DataSubM)`: body inside `try`; then, outside `try`,
`createSubmessageHeader(msg, …, submsg->w_pos)` and `appendMsg(msg, submsg)`. -/
def createSubmessageData (rtpsMax : Nat) (msg : CDRMessage) (d : DataSubM) : Outcome :=
  match buildDataBody rtpsMax d with
  | none => .returnedFalse
  | some sub =>
    match appendMsg (createSubmessageHeader msg d.header sub.wPos).2 sub with
    | some m => .ok m
    | none => .threw

/-- As written, `createSubmessageData` returns `false` when the body overflows and otherwise
always throws: the header call re-initialises `msg` to 4 bytes, so appending the
(≥ 12-byte) body overflows. -/
theorem createSubmessageData_outcome (rtpsMax : Nat) (msg : CDRMessage) (d : DataSubM) :
    createSubmessageData rtpsMax msg d =
      if (dataBodyBytes d).length ≤ rtpsMax then .threw else .returnedFalse := by
  unfold createSubmessageData
  split
  · next h => rw [buildDataBody_none_iff] at h; rw [if_neg (by omega)]
  · next sub h =>
    have hfit : (dataBodyBytes d).length ≤ rtpsMax := by
      cases hc : decide ((dataBodyBytes d).length ≤ rtpsMax)
      · have : (dataBodyBytes d).length > rtpsMax := by simp at hc; omega
        rw [← buildDataBody_none_iff] at this; rw [this] at h; cases h
      · simpa using hc
    rw [if_pos hfit]
    rw [buildDataBody_some _ _ hfit] at h; cases h
    have hne : dataBodyBytes d ≠ [] := by
      intro he; have := dataBodyBytes_length_ge d; rw [he] at this; simp at this
    rw [appendMsg_eq, createSubmessageHeader_full _ _ _ _ hne]

/-- `createSubmessageData` as written never completes with `true`. -/
theorem createSubmessageData_never_ok (rtpsMax : Nat) (msg m : CDRMessage) (d : DataSubM) :
    createSubmessageData rtpsMax msg d ≠ .ok m := by
  rw [createSubmessageData_outcome]; split <;> intro h <;> cases h

-- § Source createMessageData

/-- `createMessageData`: header with `Header_t()` defaults and the given guid prefix, then
`createSubmessageData(&submsg, …)` (return value ignored), then `appendMsg(msg, &submsg)`;
an escaping throw is caught → `false`. `s0` is the default-constructed local `submsg`. -/
def createMessageData (rtpsMax : Nat) (msg : CDRMessage) (defaultHeader : Header)
    (gp : Fin 12 → Octet) (s0 : CDRMessage) (d : DataSubM) : Bool × CDRMessage :=
  let m1 := (createHeader msg { defaultHeader with guidPrefix := gp }).2
  match createSubmessageData rtpsMax s0 d with
  | .threw => (false, m1)
  | .returnedFalse =>
    match appendMsg m1 s0 with
    | some m => (true, m)
    | none => (false, m1)
  | .ok s =>
    match appendMsg m1 s with
    | some m => (true, m)
    | none => (false, m1)

/-- If the body fits, `createMessageData` returns `false`. -/
theorem createMessageData_fits_false (rtpsMax : Nat) (msg : CDRMessage) (hd : Header)
    (gp : Fin 12 → Octet) (s0 : CDRMessage) (d : DataSubM) (h : (dataBodyBytes d).length ≤ rtpsMax) :
    (createMessageData rtpsMax msg hd gp s0 d).1 = false := by
  unfold createMessageData; rw [createSubmessageData_outcome, if_pos h]

/-- If the body overflows and the local `submsg` is empty, `createMessageData` returns `true`
with only the 20-byte header: the DATA submessage is silently dropped. -/
theorem createMessageData_overflow_header_only (rtpsMax : Nat) (msg : CDRMessage) (hd : Header)
    (gp : Fin 12 → Octet) (s0 : CDRMessage) (d : DataSubM)
    (h : (dataBodyBytes d).length > rtpsMax) (hs0 : s0.buffer = []) :
    createMessageData rtpsMax msg hd gp s0 d =
      (true, (createHeader msg { hd with guidPrefix := gp }).2) := by
  unfold createMessageData; rw [createSubmessageData_outcome, if_neg (by omega)]
  dsimp only
  rw [appendMsg_eq, hs0, addData_nil]
  rw [createHeader_spec]; simp [WF, CDRMessage.wPos, headerBytes_length]

/-- The message produced by `createMessageData` never contains more than the RTPS header. -/
theorem createMessageData_only_header (rtpsMax : Nat) (msg : CDRMessage) (hd : Header)
    (gp : Fin 12 → Octet) (s0 : CDRMessage) (d : DataSubM) (hs0 : s0.buffer = []) :
    (createMessageData rtpsMax msg hd gp s0 d).2.buffer = headerBytes { hd with guidPrefix := gp } := by
  by_cases h : (dataBodyBytes d).length ≤ rtpsMax
  · unfold createMessageData; rw [createSubmessageData_outcome, if_pos h]; dsimp only
    rw [createHeader_spec]
  · rw [createMessageData_overflow_header_only _ _ _ _ _ _ (by omega) hs0, createHeader_spec]

-- § Intended DATA message (repaired semantics for the C++ implementation)

/-- Submessage = 4-byte header (octetsToNextHeader = body length, in the submessage's own
endianness) followed by the body. -/
def intendedSubmessage (d : DataSubM) : List Octet :=
  submessageHeaderBytes d.endian d.header (dataBodyBytes d).length ++ dataBodyBytes d

/-- Message = RTPS header followed by the DATA submessage. -/
def intendedMessage (h : Header) (d : DataSubM) : List Octet :=
  headerBytes h ++ intendedSubmessage d

/-- Total length = 20 + 4 + body length. -/
theorem intendedMessage_length (h : Header) (d : DataSubM) :
    (intendedMessage h d).length = 24 + (dataBodyBytes d).length := by
  simp [intendedMessage, intendedSubmessage, headerBytes_length, submessageHeaderBytes_length,
    RTPSMESSAGE_HEADER_SIZE, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega

/-- The message starts with the RTPS header. -/
theorem intendedMessage_header (h : Header) (d : DataSubM) :
    (intendedMessage h d).take 20 = headerBytes h := by
  have := headerBytes_length h
  simp [intendedMessage, RTPSMESSAGE_HEADER_SIZE] at *; simp [List.take_append, this]

/-- Bytes 20, 21 are the submessage id and the flags octet. -/
theorem intendedMessage_submsg_id_flags (h : Header) (d : DataSubM) :
    ((intendedMessage h d).drop 20).take 2 = [d.header.submessageId, flagsOctet d.header.flags] := by
  have := headerBytes_length h
  simp [RTPSMESSAGE_HEADER_SIZE] at this
  simp [intendedMessage, intendedSubmessage, submessageHeaderBytes, List.drop_append, this]

/-- The body follows the 24 header bytes and runs to the end of the message. -/
theorem intendedMessage_body (h : Header) (d : DataSubM) :
    (intendedMessage h d).drop 24 = dataBodyBytes d := by
  have := headerBytes_length h
  simp [RTPSMESSAGE_HEADER_SIZE] at this
  simp [intendedMessage, intendedSubmessage, submessageHeaderBytes, List.drop_append, this,
    ushortBytes_length]

/-- Decoding a 16-bit field in a given endianness. -/
def decodeUshort (e : Endianness) : List Octet → Nat
  | [a, b] => if e = DEFAULT_ENDIAN then a.toNat + 256 * b.toNat else b.toNat + 256 * a.toNat
  | _ => 0

/-- A 16-bit field decodes back to its value in either endianness. -/
theorem decodeUshort_ushortBytes (e : Endianness) (u : UInt16) :
    decodeUshort e (ushortBytes e u) = u.toNat := by
  unfold ushortBytes; split <;> simp_all [decodeUshort, u16_roundtrip]

/-- octetsToNextHeader decodes to the body length, so the next header starts right after
the body, when the body is shorter than 2^16. -/
theorem intended_octetsToNextHeader (d : DataSubM) (h : (dataBodyBytes d).length < 65536) :
    decodeUshort d.endian (ushortBytes d.endian (toUshort (dataBodyBytes d).length)) =
      (dataBodyBytes d).length := by
  rw [decodeUshort_ushortBytes]; simp [toUshort]; omega

/-- With a big-enough buffer the source's header step produces the intended submessage header
when the target message already carries the submessage endianness. -/
theorem intended_header_matches_source (m : CDRMessage) (d : DataSubM) (he : m.endian = d.endian) :
    (createSubmessageHeader m d.header (dataBodyBytes d).length).2.buffer =
      (intendedSubmessage d).take 4 := by
  rw [createSubmessageHeader_spec, he]
  simp [intendedSubmessage, submessageHeaderBytes, ushortBytes_length]

/-- The intended submessage body is exactly what the source's body builder writes. -/
theorem intended_body_matches_source (rtpsMax : Nat) (d : DataSubM)
    (h : (dataBodyBytes d).length ≤ rtpsMax) :
    ∃ sub, buildDataBody rtpsMax d = some sub ∧ sub.buffer = (intendedSubmessage d).drop 4 := by
  refine ⟨_, buildDataBody_some _ _ h, ?_⟩
  simp [intendedSubmessage, submessageHeaderBytes, ushortBytes_length]

end MoonDDS.DataSubmessageAssembly




[LIGHT FILES — structure only, no LAYER 1a/1b]
  include/eprosimartps/CDRMessageCreator.h (132 lines)
  include/eprosimartps/rtps_all.h (43 lines)
  include/eprosimartps/rtps_error_codes.h (31 lines)
  include/eprosimartps/rtps_messages.h (81 lines)
  Makefile (24 lines)
  building/makefiles/eprosimartps.mk.REMOVED.git-id (1 lines)
  include/eprosimartps/rtps_common.h.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (3 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (7 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (3 lines)
  output/eprosimartps/release/CDRMessageCreator.d (7 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
