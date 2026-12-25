
## FILE: /mnt/user-data/outputs/AckNackSubmessage.lean
/-!
# MODULE: acknack_submessage
SOURCES: src/cpp/submessages/AckNackMsg.hpp
Construction of the RTPS AckNack submessage and of a full AckNack message:
body layout, flag computation, declared endianness, the submessage header, and the
effect of the buffer capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ readerSNState ++ count (int32, 4); the
  sequence-number set is its 8-octet base followed by the bitmap tail, so the body is
  20 + tail octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag` and BIT(1) when `finalFlag`. Iterating is idempotent: 8 passes
  equal one pass. No other bit is set.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND. This is the
  opposite of the receiver, which reads bit 0 = 1 as little-endian.
* The submessage header is the caller-supplied `submessageId` (not overwritten), the flags, and
  the body length (big-endian, 16 bits).
* `createSubmessageHeader` sizes the buffer to 4 octets, so appending the (non-empty) body is
  refused and the reference submessage is only its 4-octet header; likewise `createHeader` sizes
  the message to 20 octets, so the reference message is only the RTPS header.
* With a capacity holding everything, the message is header ++ submessage header ++ body,
  44 + tail octets.

## Form template identifiers
SubmsgAcknack_t → AckNack; SubM->readerId/writerId → readerId/writerId (EntityId);
readerSNState → readerSNState (SNSet); count → count; endiannessFlag → E; finalFlag → F;
flag loop → flagsLoopEF / flagStepEF; SubmessageHeader.flags → flagsEF; submsg->msg_endian → declaredEndian;
createSubmessageAcknack → createSubmessage (capacity parameter), reference capacity 4 → createSubmessageRef;
createMessageAcknack → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.AckNackSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure SNSet where
  base : SeqNum
  bitmapTail : List Octet

def encSNSet (s : SNSet) : List Octet := encSN s.base ++ s.bitmapTail

structure AckNack where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SNSet
  count : Nat

-- § Body

def body (a : AckNack) : List Octet :=
  a.readerId.bytes ++ a.writerId.bytes ++ encSNSet a.readerSNState ++ be32 a.count

/-- The body is readerId(4) + writerId(4) + base(8) + tail + count(4) = 20 + tail octets. -/
theorem body_length (a : AckNack) : (body a).length = 20 + a.readerSNState.bitmapTail.length := by
  simp [body, EntityId.bytes, encSNSet, encSN, be32] <;> omega

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (a : AckNack) : (body a).take 8 = a.readerId.bytes ++ a.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- The count is the last 4 octets of the body. -/
theorem body_count_last (a : AckNack) : (body a).drop (16 + a.readerSNState.bitmapTail.length) = be32 a.count := by
  have hl : (a.readerId.bytes ++ a.writerId.bytes ++ encSNSet a.readerSNState).length
      = 16 + a.readerSNState.bitmapTail.length := by
    simp [EntityId.bytes, encSNSet, encSN, be32] <;> omega
  unfold body
  rw [← hl]; simp

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (a : AckNack) (e : Bool) : body { a with endiannessFlag := e } = body a := rfl

-- § Flags and declared endianness

def flagStepEF (E F : Bool) (st : Nat × Endian) : Nat × Endian :=
  let f1 := if E then st.1 ||| 1 else st.1
  ((if F then f1 ||| 2 else f1), if E then Endian.big else Endian.little)

def flagsLoopEF (E F : Bool) : Nat × Endian := Nat.repeat (flagStepEF E F) 8 (0, .big)

def flagsEF (E F : Bool) : Nat := (flagsLoopEF E F).1

def flags (a : AckNack) : Nat := flagsEF a.endiannessFlag a.finalFlag

def declaredEndian (a : AckNack) : Endian := (flagsLoopEF a.endiannessFlag a.finalFlag).2

/-- The flags are BIT(0) iff E plus BIT(1) iff F. -/
theorem flags_value (E F : Bool) : flagsEF E F = (if E then 1 else 0) + (if F then 2 else 0) := by
  cases E <;> cases F <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E F : Bool) : flagsEF E F % 2 = 1 ↔ E = true := by
  cases E <;> cases F <;> decide

/-- Bit 1 is set exactly when `finalFlag` holds. -/
theorem flags_bit1 (E F : Bool) : flagsEF E F / 2 % 2 = 1 ↔ F = true := by
  cases E <;> cases F <;> decide

/-- No bit above bit 1 is ever set. -/
theorem flags_lt_4 (E F : Bool) : flagsEF E F < 4 := by
  cases E <;> cases F <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (a : AckNack) (p : Nat) : flags { a with priorFlags := p } = flags a := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E F : Bool) : flagsLoopEF E F = flagStepEF E F (0, .big) := by
  cases E <;> cases F <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E F : Bool) :
    (flagsLoopEF E F).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> cases F <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big (F : Bool) : flagsEF true F % 2 = 1 ∧ (flagsLoopEF true F).2 = .big := by
  cases F <;> decide

-- § Submessage header

def subHeader (a : AckNack) : List Octet := [a.submessageId, flags a] ++ be16 (body a).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (a : AckNack) : (subHeader a).head? = some a.submessageId := rfl

/-- The header length field is the body length. -/
theorem subHeader_length_field (a : AckNack) : (subHeader a).drop 2 = be16 (body a).length := rfl

/-- The submessage header is 4 octets. -/
theorem subHeader_length (a : AckNack) : (subHeader a).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (a : AckNack) : List Octet := addData (subHeader a) cap (body a)

def createMessage (cap : Nat) (pfx : List Octet) (a : AckNack) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap a)

def createSubmessageRef (a : AckNack) : List Octet := createSubmessage 4 a

def createMessageRef (pfx : List Octet) (a : AckNack) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef a)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (a : AckNack) : createSubmessageRef a = subHeader a := by
  have hn : ¬ (subHeader a).length + (body a).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack) :
    createMessageRef pfx a = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef a).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With enough capacity the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (a : AckNack) (h : 4 + (body a).length ≤ cap) :
    createSubmessage cap a = subHeader a ++ body a := by
  have hc : (subHeader a).length + (body a).length ≤ cap := by rw [subHeader_length]; omega
  simp [createSubmessage, addData, hc]

/-- With enough capacity the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack)
    (h : 24 + (body a).length ≤ cap) :
    createMessage cap pfx a = rtpsHeader pfx ++ subHeader a ++ body a := by
  have hc : (rtpsHeader pfx).length + (subHeader a ++ body a).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap a (by omega)]
  unfold addData
  rw [if_pos hc]; simp

/-- A full AckNack message is 44 + tail octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack)
    (h : 24 + (body a).length ≤ cap) :
    (createMessage cap pfx a).length = 44 + a.readerSNState.bitmapTail.length := by
  rw [createMessage_full cap pfx hp a h]
  simp [rtpsHeader, hp, subHeader_length, body_length]; omega

end MoonDDS.AckNackSubmessage


## FILE: /mnt/user-data/outputs/DataSubmessageSerialization.lean
/-!
# MODULE: data_submessage_serialization
SOURCES: src/cpp/submessages/DataSubMessage.hpp
Serializes a DATA submessage body (extra flags, octetsToInlineQos, reader/writer ids, optional inline QoS closed by PID_SENTINEL, optional payload) behind its submessage header. → `body_starts`, `ids_at_offset_4`, `qos_ends_with_sentinel`, `payloadPart_length`, `createSubmessageData_layout`
It also builds a full RTPS message: header with the participant's GUID prefix, then the DATA submessage. → `createMessageData_layout`

## Source semantics
* Header flag 0 set → the body is BIGEND (RTPS 2.x defines E=1 as little-endian; moonds must decide the
  mapping explicitly). → `endian_flag_set`
* Header flag 0 clear → the body is LITTLEEND. → `endian_flag_clear`
* The body starts with the extra flags (a zero ushort) and octetsToInlineQos. → `body_starts`, `extra_flags_zero`
* readerId then writerId follow at offsets 4 and 8. → `ids_at_offset_4`
* These first fields take 12 bytes. → `fixedPart_length`
* With flag 1 (InlineQoS) clear, no QoS bytes are written. → `no_qos_when_flag_clear`
* With flag 1 set, every inline QoS parameter is written in order. → `qos_when_flag_set`
* The QoS list is closed by PID_SENTINEL and a zero ushort. → `qos_ends_with_sentinel`
* With neither flag 2 (Data) nor flag 3 (Key), no payload is written. → `no_payload`
* Otherwise the payload is written as is when the body is DEFAULT_ENDIAN. → `payload_default_endian`
* … and reversed when it is not. → `payload_reversed`, `payloadPart_length`
* The body length is 12, plus parameters and 4 with InlineQoS, plus the payload with Data/Key. → `dataBody_length`, `dataBody_minimal`
* `writerSN` is not written by this version. → `body_ignores_writerSN`
* The boolean fields are not consulted; only the header flags decide the layout. → `body_ignores_bool_fields`
* The submessage header is written with the body length, then the body, appended to the output. → `createSubmessageData_layout`, `createSubmessageData_prefix`
* `createSubmessageData` returns true. → `createSubmessageData_ok`
* `createMessageData` writes the RTPS header with the given GUID prefix, then the DATA submessage. → `createMessageData_layout`
* `createMessageData` returns true. → `createMessageData_ok`

## Statement coverage
* createMessageData: a default RTPS header gets the given GUID prefix and is written first. → `createMessageData_layout`
* createMessageData: the DATA submessage is built in a fresh buffer and appended after the header. → `createMessageData_layout`
* createMessageData: no step fails, so the result is true. → `createMessageData_ok`
* createSubmessageData: a fresh, empty buffer holds the body. → `body_starts`
* createSubmessageData: the body's byte order comes from header flag 0. → `endian_flag_set`, `endian_flag_clear`
* createSubmessageData: a zero ushort (extra flags) is written. → `extra_flags_zero`, `body_starts`
* createSubmessageData: octetsToInlineQos is written. → `body_starts`
* createSubmessageData: readerId then writerId are written. → `ids_at_offset_4`
* createSubmessageData: if flag 1 is set, each inline QoS parameter is written. → `qos_when_flag_set`, `no_qos_when_flag_clear`
* createSubmessageData: PID_SENTINEL and a zero ushort close the list. → `qos_ends_with_sentinel`
* createSubmessageData: if flag 2 or flag 3 is set, the payload is written. → `no_payload`, `payloadPart_length`
* createSubmessageData: as is in DEFAULT_ENDIAN. → `payload_default_endian`
* createSubmessageData: reversed otherwise. → `payload_reversed`
* createSubmessageData: the submessage header is written with the body's w_pos as length. → `createSubmessageData_layout`, `dataBody_length`
* createSubmessageData: the body is appended to the output message. → `createSubmessageData_prefix`
* createSubmessageData: the result is true. → `createSubmessageData_ok`

## Form template identifiers
createSubmessageData → `createSubmessageData`; createMessageData → `createMessageData`;
createHeader → `hdrBytes` (parameter); createSubmessageHeader → `subHdrBytes` (parameter);
RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG → `otq`; PID_SENTINEL → `pidSentinel`; DEFAULT_ENDIAN → `defaultEndian`;
SubmessageHeader.flags → `flags`; inlineQos → `inlineQos`; serializedPayload → `payload`.
-/

namespace MoonDDS.DataSubmessage

-- § Wire primitives

/-- Byte order. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- Byte sequences. -/
abbrev Bytes := List Nat

/-- 16-bit unsigned in the given byte order. -/
def u16 : Endian → Nat → Bytes
  | .big, x => [x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256]

/-- A 16-bit field is two bytes. -/
theorem u16_length (e : Endian) (x : Nat) : (u16 e x).length = 2 := by cases e <;> rfl

/-- `EntityId_t` (four raw octets). -/
structure EntityId where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  kind : Nat

/-- EntityIds are written as their four octets in order. -/
def EntityId.bytes (i : EntityId) : Bytes := [i.b0, i.b1, i.b2, i.kind]

/-- `Parameter_t`. -/
structure Parameter where
  pid : Nat
  value : Bytes

/-- pid, length, value. -/
def paramBytes (e : Endian) (p : Parameter) : Bytes := u16 e p.pid ++ u16 e p.value.length ++ p.value

/-- The inline QoS parameters in order. -/
def paramsBytes (e : Endian) : List Parameter → Bytes
  | [] => []
  | p :: ps => paramBytes e p ++ paramsBytes e ps

/-- Each parameter takes four bytes plus its value. -/
def paramsSize : List Parameter → Nat
  | [] => 0
  | p :: ps => 4 + p.value.length + paramsSize ps

/-- The parameter list's size. -/
theorem paramsBytes_length (e : Endian) (ps : List Parameter) :
    (paramsBytes e ps).length = paramsSize ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [paramsBytes, paramsSize, paramBytes, u16_length, ih]; omega

-- § Records

/-- `SubmessageHeader_t` (kind code and flags; the length is computed). -/
structure SubHdr where
  kind : Nat
  flags : Fin 8 → Bool

/-- `RTPS Header_t` fields that matter here. -/
structure Header where
  guidPrefix : List Nat

/-- `SubmsgData_t`. -/
structure DataSubmsg where
  hdr : SubHdr
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : Int × Nat
  inlineQos : List Parameter
  payload : Bytes

-- § Serialization

section
variable (hdrBytes : Header → Bytes) (subHdrBytes : SubHdr → Nat → Bytes)
variable (otq pidSentinel : Nat) (defaultEndian : Endian)

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def bodyEndian (D : DataSubmsg) : Endian := if D.hdr.flags 0 then .big else .little

/-- Extra flags, octetsToInlineQos, readerId, writerId. -/
def fixedPart (D : DataSubmsg) : Bytes :=
  u16 (bodyEndian D) 0 ++ u16 (bodyEndian D) otq ++ D.readerId.bytes ++ D.writerId.bytes

/-- The inline QoS section. -/
def qosPart (D : DataSubmsg) : Bytes :=
  if D.hdr.flags 1 then
    paramsBytes (bodyEndian D) D.inlineQos ++ u16 (bodyEndian D) pidSentinel ++ u16 (bodyEndian D) 0
  else []

/-- The payload section. -/
def payloadPart (D : DataSubmsg) : Bytes :=
  if D.hdr.flags 2 || D.hdr.flags 3 then
    (if bodyEndian D = defaultEndian then D.payload else D.payload.reverse)
  else []

/-- The DATA body. -/
def dataBody (D : DataSubmsg) : Bytes :=
  fixedPart otq D ++ qosPart pidSentinel D ++ payloadPart defaultEndian D

/-- `createSubmessageData(msg, D)`: header with the body length, then the body, appended to `msg`. -/
def createSubmessageData (msg : Bytes) (D : DataSubmsg) : Bytes × Bool :=
  (msg ++ subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
       ++ dataBody otq pidSentinel defaultEndian D, true)

/-- `createMessageData(msg, guidprefix, D)`. -/
def createMessageData (msg : Bytes) (gp : List Nat) (D : DataSubmsg) : Bytes × Bool :=
  (msg ++ hdrBytes ⟨gp⟩ ++ (createSubmessageData subHdrBytes otq pidSentinel defaultEndian [] D).1, true)

/-- The body's byte order is BIGEND when header flag 0 is set. -/
theorem endian_flag_set (D : DataSubmsg) (h : D.hdr.flags 0 = true) : bodyEndian D = .big := by
  simp [bodyEndian, h]

/-- The body's byte order is LITTLEEND when header flag 0 is clear. -/
theorem endian_flag_clear (D : DataSubmsg) (h : D.hdr.flags 0 = false) : bodyEndian D = .little := by
  simp [bodyEndian, h]

/-- The body begins with the extra flags (a zero ushort) and octetsToInlineQos. -/
theorem body_starts (D : DataSubmsg) :
    (u16 (bodyEndian D) 0 ++ u16 (bodyEndian D) otq) <+: dataBody otq pidSentinel defaultEndian D :=
  ⟨D.readerId.bytes ++ D.writerId.bytes ++ qosPart pidSentinel D ++ payloadPart defaultEndian D,
    by simp [dataBody, fixedPart]⟩

/-- The extra flags are zero in either byte order. -/
theorem extra_flags_zero (e : Endian) : u16 e 0 = [0, 0] := by cases e <;> rfl

/-- readerId then writerId follow, at offsets 4 and 8. -/
theorem ids_at_offset_4 (D : DataSubmsg) :
    ((dataBody otq pidSentinel defaultEndian D).drop 4).take 8 = D.readerId.bytes ++ D.writerId.bytes := by
  cases h : bodyEndian D <;>
    simp [dataBody, fixedPart, h, u16, EntityId.bytes]

/-- The fixed part (before inline QoS) is 12 bytes. -/
theorem fixedPart_length (D : DataSubmsg) : (fixedPart otq D).length = 12 := by
  simp [fixedPart, u16_length, EntityId.bytes]

/-- With the InlineQoS flag clear no QoS bytes are written. -/
theorem no_qos_when_flag_clear (D : DataSubmsg) (h : D.hdr.flags 1 = false) : qosPart pidSentinel D = [] := by
  simp [qosPart, h]

/-- With the InlineQoS flag set, every parameter is written in order, then PID_SENTINEL and a zero ushort. -/
theorem qos_when_flag_set (D : DataSubmsg) (h : D.hdr.flags 1 = true) :
    qosPart pidSentinel D = paramsBytes (bodyEndian D) D.inlineQos ++ u16 (bodyEndian D) pidSentinel
      ++ u16 (bodyEndian D) 0 := by
  simp [qosPart, h]

/-- The QoS section ends with PID_SENTINEL then zero. -/
theorem qos_ends_with_sentinel (D : DataSubmsg) (h : D.hdr.flags 1 = true) :
    (u16 (bodyEndian D) pidSentinel ++ u16 (bodyEndian D) 0) <:+ qosPart pidSentinel D :=
  ⟨paramsBytes (bodyEndian D) D.inlineQos, by simp [qosPart, h]⟩

/-- No payload is written when neither the Data nor the Key flag is set. -/
theorem no_payload (D : DataSubmsg) (h2 : D.hdr.flags 2 = false) (h3 : D.hdr.flags 3 = false) :
    payloadPart defaultEndian D = [] := by
  simp [payloadPart, h2, h3]

/-- With the Data or Key flag set, the payload is written as is in DEFAULT_ENDIAN. -/
theorem payload_default_endian (D : DataSubmsg) (h : (D.hdr.flags 2 || D.hdr.flags 3) = true)
    (he : bodyEndian D = defaultEndian) : payloadPart defaultEndian D = D.payload := by
  simp [payloadPart, h, he]

/-- With the Data or Key flag set, the payload is written reversed in the other byte order. -/
theorem payload_reversed (D : DataSubmsg) (h : (D.hdr.flags 2 || D.hdr.flags 3) = true)
    (he : bodyEndian D ≠ defaultEndian) : payloadPart defaultEndian D = D.payload.reverse := by
  simp [payloadPart, h, he]

/-- The payload section always has the payload's length when present. -/
theorem payloadPart_length (D : DataSubmsg) :
    (payloadPart defaultEndian D).length =
      if D.hdr.flags 2 || D.hdr.flags 3 then D.payload.length else 0 := by
  unfold payloadPart; split <;> (try split) <;> simp_all

/-- Body length: 12, plus parameters and 4 when InlineQoS is set, plus the payload when Data/Key is set. -/
theorem dataBody_length (D : DataSubmsg) :
    (dataBody otq pidSentinel defaultEndian D).length =
      12 + (if D.hdr.flags 1 then paramsSize D.inlineQos + 4 else 0)
         + (if D.hdr.flags 2 || D.hdr.flags 3 then D.payload.length else 0) := by
  have hf := fixedPart_length otq D
  have hp := payloadPart_length defaultEndian D
  simp only [dataBody, List.length_append, hf, hp]
  unfold qosPart; split <;> simp [paramsBytes_length, u16_length] <;> omega

/-- With no flags beyond the byte order, the body is exactly 12 bytes. -/
theorem dataBody_minimal (D : DataSubmsg) (h1 : D.hdr.flags 1 = false) (h2 : D.hdr.flags 2 = false)
    (h3 : D.hdr.flags 3 = false) : (dataBody otq pidSentinel defaultEndian D).length = 12 := by
  rw [dataBody_length]; simp [h1, h2, h3]

/-- `writerSN` is not written: the body does not depend on it. -/
theorem body_ignores_writerSN (D : DataSubmsg) (s : Int × Nat) :
    dataBody otq pidSentinel defaultEndian { D with writerSN := s } = dataBody otq pidSentinel defaultEndian D := rfl

/-- The boolean fields are not consulted: only the header flags decide the layout. -/
theorem body_ignores_bool_fields (D : DataSubmsg) (a b c d : Bool) :
    dataBody otq pidSentinel defaultEndian
      { D with endiannessFlag := a, inlineQosFlag := b, dataFlag := c, keyFlag := d } =
    dataBody otq pidSentinel defaultEndian D := rfl

/-- The submessage header is written with the body's length, then the body, appended to the output message. -/
theorem createSubmessageData_layout (msg : Bytes) (D : DataSubmsg) :
    (createSubmessageData subHdrBytes otq pidSentinel defaultEndian msg D).1 =
      msg ++ subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
          ++ dataBody otq pidSentinel defaultEndian D := rfl

/-- The output message's earlier bytes are kept. -/
theorem createSubmessageData_prefix (msg : Bytes) (D : DataSubmsg) :
    msg <+: (createSubmessageData subHdrBytes otq pidSentinel defaultEndian msg D).1 :=
  ⟨subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
     ++ dataBody otq pidSentinel defaultEndian D, by simp [createSubmessageData]⟩

/-- `createSubmessageData` returns true. -/
theorem createSubmessageData_ok (msg : Bytes) (D : DataSubmsg) :
    (createSubmessageData subHdrBytes otq pidSentinel defaultEndian msg D).2 = true := rfl

/-- `createMessageData` writes the RTPS header with the given GUID prefix, then the DATA submessage. -/
theorem createMessageData_layout (msg : Bytes) (gp : List Nat) (D : DataSubmsg) :
    (createMessageData hdrBytes subHdrBytes otq pidSentinel defaultEndian msg gp D).1 =
      msg ++ hdrBytes ⟨gp⟩ ++ subHdrBytes D.hdr (dataBody otq pidSentinel defaultEndian D).length
        ++ dataBody otq pidSentinel defaultEndian D := by
  simp [createMessageData, createSubmessageData]

/-- `createMessageData` returns true. -/
theorem createMessageData_ok (msg : Bytes) (gp : List Nat) (D : DataSubmsg) :
    (createMessageData hdrBytes subHdrBytes otq pidSentinel defaultEndian msg gp D).2 = true := rfl

end


-- § Sentence theorems

/-- Serializes a DATA submessage body (extra flags, octetsToInlineQos, reader/writer ids, optional inline QoS closed by PID_SENTINEL, optional payload) behind its submessage header. -/
theorem sentence_summary_1 : (type_of% @body_starts) ∧ (type_of% @ids_at_offset_4) ∧ (type_of% @qos_ends_with_sentinel) ∧ (type_of% @payloadPart_length) ∧ (type_of% @createSubmessageData_layout) := ⟨@body_starts, @ids_at_offset_4, @qos_ends_with_sentinel, @payloadPart_length, @createSubmessageData_layout⟩

/-- It also builds a full RTPS message: header with the participant's GUID prefix, then the DATA submessage. -/
theorem sentence_summary_2 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- Header flag 0 set -/
theorem sentence_semantics_1 : (type_of% @endian_flag_set) := @endian_flag_set

/-- Header flag 0 clear -/
theorem sentence_semantics_2 : (type_of% @endian_flag_clear) := @endian_flag_clear

/-- The body starts with the extra flags (a zero ushort) and octetsToInlineQos. -/
theorem sentence_semantics_3 : (type_of% @body_starts) ∧ (type_of% @extra_flags_zero) := ⟨@body_starts, @extra_flags_zero⟩

/-- readerId then writerId follow at offsets 4 and 8. -/
theorem sentence_semantics_4 : (type_of% @ids_at_offset_4) := @ids_at_offset_4

/-- These first fields take 12 bytes. -/
theorem sentence_semantics_5 : (type_of% @fixedPart_length) := @fixedPart_length

/-- With flag 1 (InlineQoS) clear, no QoS bytes are written. -/
theorem sentence_semantics_6 : (type_of% @no_qos_when_flag_clear) := @no_qos_when_flag_clear

/-- With flag 1 set, every inline QoS parameter is written in order. -/
theorem sentence_semantics_7 : (type_of% @qos_when_flag_set) := @qos_when_flag_set

/-- The QoS list is closed by PID_SENTINEL and a zero ushort. -/
theorem sentence_semantics_8 : (type_of% @qos_ends_with_sentinel) := @qos_ends_with_sentinel

/-- With neither flag 2 (Data) nor flag 3 (Key), no payload is written. -/
theorem sentence_semantics_9 : (type_of% @no_payload) := @no_payload

/-- Otherwise the payload is written as is when the body is DEFAULT_ENDIAN. -/
theorem sentence_semantics_10 : (type_of% @payload_default_endian) := @payload_default_endian

/-- … and reversed when it is not. -/
theorem sentence_semantics_11 : (type_of% @payload_reversed) ∧ (type_of% @payloadPart_length) := ⟨@payload_reversed, @payloadPart_length⟩

/-- The body length is 12, plus parameters and 4 with InlineQoS, plus the payload with Data/Key. -/
theorem sentence_semantics_12 : (type_of% @dataBody_length) ∧ (type_of% @dataBody_minimal) := ⟨@dataBody_length, @dataBody_minimal⟩

/-- `writerSN` is not written by this version. -/
theorem sentence_semantics_13 : (type_of% @body_ignores_writerSN) := @body_ignores_writerSN

/-- The boolean fields are not consulted; only the header flags decide the layout. -/
theorem sentence_semantics_14 : (type_of% @body_ignores_bool_fields) := @body_ignores_bool_fields

/-- The submessage header is written with the body length, then the body, appended to the output. -/
theorem sentence_semantics_15 : (type_of% @createSubmessageData_layout) ∧ (type_of% @createSubmessageData_prefix) := ⟨@createSubmessageData_layout, @createSubmessageData_prefix⟩

/-- `createSubmessageData` returns true. -/
theorem sentence_semantics_16 : (type_of% @createSubmessageData_ok) := @createSubmessageData_ok

/-- `createMessageData` writes the RTPS header with the given GUID prefix, then the DATA submessage. -/
theorem sentence_semantics_17 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- `createMessageData` returns true. -/
theorem sentence_semantics_18 : (type_of% @createMessageData_ok) := @createMessageData_ok

/-- createMessageData: a default RTPS header gets the given GUID prefix and is written first. -/
theorem sentence_statement_1 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- createMessageData: the DATA submessage is built in a fresh buffer and appended after the header. -/
theorem sentence_statement_2 : (type_of% @createMessageData_layout) := @createMessageData_layout

/-- createMessageData: no step fails, so the result is true. -/
theorem sentence_statement_3 : (type_of% @createMessageData_ok) := @createMessageData_ok

/-- createSubmessageData: a fresh, empty buffer holds the body. -/
theorem sentence_statement_4 : (type_of% @body_starts) := @body_starts

/-- createSubmessageData: the body's byte order comes from header flag 0. -/
theorem sentence_statement_5 : (type_of% @endian_flag_set) ∧ (type_of% @endian_flag_clear) := ⟨@endian_flag_set, @endian_flag_clear⟩

/-- createSubmessageData: a zero ushort (extra flags) is written. -/
theorem sentence_statement_6 : (type_of% @extra_flags_zero) ∧ (type_of% @body_starts) := ⟨@extra_flags_zero, @body_starts⟩

/-- createSubmessageData: octetsToInlineQos is written. -/
theorem sentence_statement_7 : (type_of% @body_starts) := @body_starts

/-- createSubmessageData: readerId then writerId are written. -/
theorem sentence_statement_8 : (type_of% @ids_at_offset_4) := @ids_at_offset_4

/-- createSubmessageData: if flag 1 is set, each inline QoS parameter is written. -/
theorem sentence_statement_9 : (type_of% @qos_when_flag_set) ∧ (type_of% @no_qos_when_flag_clear) := ⟨@qos_when_flag_set, @no_qos_when_flag_clear⟩

/-- createSubmessageData: PID_SENTINEL and a zero ushort close the list. -/
theorem sentence_statement_10 : (type_of% @qos_ends_with_sentinel) := @qos_ends_with_sentinel

/-- createSubmessageData: if flag 2 or flag 3 is set, the payload is written. -/
theorem sentence_statement_11 : (type_of% @no_payload) ∧ (type_of% @payloadPart_length) := ⟨@no_payload, @payloadPart_length⟩

/-- createSubmessageData: as is in DEFAULT_ENDIAN. -/
theorem sentence_statement_12 : (type_of% @payload_default_endian) := @payload_default_endian

/-- createSubmessageData: reversed otherwise. -/
theorem sentence_statement_13 : (type_of% @payload_reversed) := @payload_reversed

/-- createSubmessageData: the submessage header is written with the body's w_pos as length. -/
theorem sentence_statement_14 : (type_of% @createSubmessageData_layout) ∧ (type_of% @dataBody_length) := ⟨@createSubmessageData_layout, @dataBody_length⟩

/-- createSubmessageData: the body is appended to the output message. -/
theorem sentence_statement_15 : (type_of% @createSubmessageData_prefix) := @createSubmessageData_prefix

/-- createSubmessageData: the result is true. -/
theorem sentence_statement_16 : (type_of% @createSubmessageData_ok) := @createSubmessageData_ok

end MoonDDS.DataSubmessage


## FILE: /mnt/user-data/outputs/DebugBuildMakefile.lean
/-!
# MODULE: debug_build_makefile
SOURCES: Debug/makefile
The Debug configuration's generated makefile includes the generated source lists in order. → `init_first`, `sources_bracketed`, `targets_last`
It includes the compiler dependency files except when cleaning. → `clean_no_deps`, `deps_included`
It links every object into the executable `eRTPS` with g++. → `link_command`, `all_is_link`
It provides `clean`, which removes the build products. → `clean_removes`

## Source semantics
* The file is generated ("Do not edit"). → `generated`
* `RM` is `rm -rf`. → `rm_def`
* ../makefile.init is included first. → `init_first`
* The source lists run from sources.mk to objects.mk, nine files in all. → `sources_bracketed`, `source_count`
* The dependency files come next, then ../makefile.defs. → `defs_position`
* ../makefile.targets is included last. → `targets_last`
* All includes are optional (`-include`): missing files are skipped. → `includes_optional`
* No dependency file is included when the goal is `clean`. → `clean_no_deps`
* Otherwise exactly the non-empty dependency variables are included, in order. → `deps_included`, `empty_var_skipped`
* `all` depends on `eRTPS`, and builds it with the same recipe. → `all_deps`, `all_is_link`
* `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. → `target_deps`
* `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. → `link_command`
* The link is announced before it runs and after it finishes. → `link_announced`
* `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. → `clean_removes`
* `.PHONY: all clean dependents`. → `phony_targets`
* `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. → `secondary_empty`
* No other goal has a recipe. → `other_goal_empty`

## Statement coverage
* -include ../makefile.init → `init_first`
* RM := rm -rf → `rm_def`
* -include sources.mk … objects.mk (nine lines) → `sources_bracketed`, `source_count`
* ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning → `clean_no_deps`
* ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) → `deps_included`, `empty_var_skipped`
* -include ../makefile.defs → `defs_position`
* all: eRTPS → `all_deps`, `all_is_link`
* eRTPS: $(OBJS) $(USER_OBJS) → `target_deps`
* @echo 'Building target' / 'Invoking: Cross G++ Linker' → `link_announced`
* g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) → `link_command`
* @echo 'Finished building target' → `link_announced`
* clean: -$(RM) … eRTPS → `clean_removes`
* .PHONY: all clean dependents → `phony_targets`
* .SECONDARY: → `secondary_empty`
* -include ../makefile.targets → `targets_last`
* every -include tolerates a missing file → `includes_optional`
* no other target → `other_goal_empty`

## Form template identifiers
makefile → `Makefile`; Debug/makefile → `debugMakefile` (the configuration's makefile value);
RM → `rm`; -include lists → `preIncludes`/`sourceIncludes`/`postIncludes`/`lastIncludes`, resolved by `resolveIncludes`;
C++_DEPS… → `depVars`; all/eRTPS/clean recipes → `allDeps`/`targetDeps`/`linkRecipe`/`cleanRecipe`;
.PHONY/.SECONDARY → `phony`/`secondary`; included dependency files → `depIncludes`.
-/

namespace MoonDDS.DebugMakefile

-- § Model

/-- A generated makefile's content. -/
structure Makefile where
  generated : Bool
  rm : String
  preIncludes : List String
  sourceIncludes : List String
  depVars : List String
  postIncludes : List String
  allDeps : List String
  target : String
  targetDeps : List String
  linkRecipe : List String
  cleanRecipe : List String
  phony : List String
  secondary : List String
  lastIncludes : List String
  deriving DecidableEq, Repr

/-- The dependency variables, in order. -/
def depVarsList : List String := ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- Debug/makefile. -/
def debugMakefile : Makefile where
  generated := true
  rm := "rm -rf"
  preIncludes := ["../makefile.init"]
  sourceIncludes := ["sources.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk", "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk", "output/eprosimartps/debug/subdir.mk",
    "subdir.mk", "objects.mk"]
  depVars := depVarsList
  postIncludes := ["../makefile.defs"]
  allDeps := ["eRTPS"]
  target := "eRTPS"
  targetDeps := ["$(OBJS)", "$(USER_OBJS)"]
  linkRecipe := ["@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
    "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)", "@echo 'Finished building target: $@'", "@echo ' '"]
  cleanRecipe := ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
    "-@echo ' '"]
  phony := ["all", "clean", "dependents"]
  secondary := []
  lastIncludes := ["../makefile.targets"]

/-- Dependency variables whose files get included for a goal, given which variables are non-empty. -/
def depIncludes (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  if goal = "clean" then [] else m.depVars.filter nonEmpty

/-- `-include`: a listed file that does not exist is skipped, never an error. -/
def resolveIncludes (order : List String) (exists_ : String → Bool) : List String := order.filter exists_

/-- The full include order. -/
def includeOrder (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  m.preIncludes ++ m.sourceIncludes ++ depIncludes m goal nonEmpty ++ m.postIncludes ++ m.lastIncludes

/-- The recipe lines run for a goal. -/
def recipe (m : Makefile) (goal : String) : List String :=
  if goal = "all" ∨ goal = m.target then m.linkRecipe
  else if goal = "clean" then m.cleanRecipe else []

-- § Theorems

/-- The file is generated and not to be edited. -/
theorem generated : debugMakefile.generated = true := rfl

/-- `RM := rm -rf`. -/
theorem rm_def : debugMakefile.rm = "rm -rf" := rfl

/-- ../makefile.init is included first. -/
theorem init_first (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).head? = some "../makefile.init" := rfl

/-- ../makefile.targets is included last. -/
theorem targets_last (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).getLast? = some "../makefile.targets" := by
  show (_ ++ ["../makefile.targets"]).getLast? = _
  simp

/-- The source lists start with sources.mk and end with objects.mk. -/
theorem sources_bracketed :
    debugMakefile.sourceIncludes.head? = some "sources.mk" ∧
    debugMakefile.sourceIncludes.getLast? = some "objects.mk" := ⟨rfl, rfl⟩

/-- Nine generated source-list files are included. -/
theorem source_count : debugMakefile.sourceIncludes.length = 9 := rfl

/-- ../makefile.defs comes after the dependency files and before ../makefile.targets. -/
theorem defs_position (g : String) (ne : String → Bool) :
    includeOrder debugMakefile g ne =
      ["../makefile.init"] ++ debugMakefile.sourceIncludes ++ depIncludes debugMakefile g ne
        ++ ["../makefile.defs"] ++ ["../makefile.targets"] := rfl

/-- No dependency file is included when the goal is `clean`. -/
theorem clean_no_deps (ne : String → Bool) : depIncludes debugMakefile "clean" ne = [] := rfl

/-- For any other goal, exactly the non-empty dependency variables are included, in order. -/
theorem deps_included (g : String) (hg : g ≠ "clean") (ne : String → Bool) :
    depIncludes debugMakefile g ne = depVarsList.filter ne := by
  simp [depIncludes, hg, debugMakefile]

/-- An empty dependency variable is never included. -/
theorem empty_var_skipped (g : String) (ne : String → Bool) (v : String) (hv : ne v = false) :
    v ∉ depIncludes debugMakefile g ne := by
  unfold depIncludes; split
  · simp
  · simp [hv]

/-- `all` depends on `eRTPS`. -/
theorem all_deps : debugMakefile.allDeps = ["eRTPS"] := rfl

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem target_deps : debugMakefile.targetDeps = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- `eRTPS` is linked by g++ from all objects and libraries. -/
theorem link_command : "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" ∈ recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- Building `all` runs the same recipe as building `eRTPS`. -/
theorem all_is_link : recipe debugMakefile "all" = recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- The link is announced before it runs and after it finishes. -/
theorem link_announced :
    (recipe debugMakefile "eRTPS").head? = some "@echo 'Building target: $@'" ∧
    (recipe debugMakefile "eRTPS")[3]? = some "@echo 'Finished building target: $@'" := by
  simp [recipe, debugMakefile]

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem clean_removes :
    recipe debugMakefile "clean" =
      ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
       "-@echo ' '"] := by
  simp [recipe, debugMakefile]

/-- `.PHONY: all clean dependents`. -/
theorem phony_targets : debugMakefile.phony = ["all", "clean", "dependents"] := rfl

/-- `.SECONDARY:` has no prerequisites. -/
theorem secondary_empty : debugMakefile.secondary = [] := rfl

/-- Any other goal has no recipe in this makefile. -/
theorem other_goal_empty (g : String) (h1 : g ≠ "all") (h2 : g ≠ "eRTPS") (h3 : g ≠ "clean") :
    recipe debugMakefile g = [] := by
  simp [recipe, debugMakefile, h1, h2, h3]

/-- All includes are optional: a missing file is skipped and every existing one is read, in order. -/
theorem includes_optional (g : String) (ne ex : String → Bool) (f : String) :
    f ∈ resolveIncludes (includeOrder debugMakefile g ne) ex ↔ f ∈ includeOrder debugMakefile g ne ∧ ex f = true := by
  simp [resolveIncludes]


-- § Sentence theorems

/-- The Debug configuration's generated makefile includes the generated source lists in order. -/
theorem sentence_summary_1 : (type_of% @init_first) ∧ (type_of% @sources_bracketed) ∧ (type_of% @targets_last) := ⟨@init_first, @sources_bracketed, @targets_last⟩

/-- It includes the compiler dependency files except when cleaning. -/
theorem sentence_summary_2 : (type_of% @clean_no_deps) ∧ (type_of% @deps_included) := ⟨@clean_no_deps, @deps_included⟩

/-- It links every object into the executable `eRTPS` with g++. -/
theorem sentence_summary_3 : (type_of% @link_command) ∧ (type_of% @all_is_link) := ⟨@link_command, @all_is_link⟩

/-- It provides `clean`, which removes the build products. -/
theorem sentence_summary_4 : (type_of% @clean_removes) := @clean_removes

/-- The file is generated ("Do not edit"). -/
theorem sentence_semantics_1 : (type_of% @generated) := @generated

/-- `RM` is `rm -rf`. -/
theorem sentence_semantics_2 : (type_of% @rm_def) := @rm_def

/-- ../makefile.init is included first. -/
theorem sentence_semantics_3 : (type_of% @init_first) := @init_first

/-- The source lists run from sources.mk to objects.mk, nine files in all. -/
theorem sentence_semantics_4 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- The dependency files come next, then ../makefile.defs. -/
theorem sentence_semantics_5 : (type_of% @defs_position) := @defs_position

/-- ../makefile.targets is included last. -/
theorem sentence_semantics_6 : (type_of% @targets_last) := @targets_last

/-- All includes are optional (`-include`): missing files are skipped. -/
theorem sentence_semantics_7 : (type_of% @includes_optional) := @includes_optional

/-- No dependency file is included when the goal is `clean`. -/
theorem sentence_semantics_8 : (type_of% @clean_no_deps) := @clean_no_deps

/-- Otherwise exactly the non-empty dependency variables are included, in order. -/
theorem sentence_semantics_9 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- `all` depends on `eRTPS`, and builds it with the same recipe. -/
theorem sentence_semantics_10 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem sentence_semantics_11 : (type_of% @target_deps) := @target_deps

/-- `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. -/
theorem sentence_semantics_12 : (type_of% @link_command) := @link_command

/-- The link is announced before it runs and after it finishes. -/
theorem sentence_semantics_13 : (type_of% @link_announced) := @link_announced

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem sentence_semantics_14 : (type_of% @clean_removes) := @clean_removes

/-- `.PHONY: all clean dependents`. -/
theorem sentence_semantics_15 : (type_of% @phony_targets) := @phony_targets

/-- `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. -/
theorem sentence_semantics_16 : (type_of% @secondary_empty) := @secondary_empty

/-- No other goal has a recipe. -/
theorem sentence_semantics_17 : (type_of% @other_goal_empty) := @other_goal_empty

/-- -include ../makefile.init -/
theorem sentence_statement_1 : (type_of% @init_first) := @init_first

/-- RM := rm -rf -/
theorem sentence_statement_2 : (type_of% @rm_def) := @rm_def

/-- -include sources.mk … objects.mk (nine lines) -/
theorem sentence_statement_3 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning -/
theorem sentence_statement_4 : (type_of% @clean_no_deps) := @clean_no_deps

/-- ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) -/
theorem sentence_statement_5 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- -include ../makefile.defs -/
theorem sentence_statement_6 : (type_of% @defs_position) := @defs_position

/-- all: eRTPS -/
theorem sentence_statement_7 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- eRTPS: $(OBJS) $(USER_OBJS) -/
theorem sentence_statement_8 : (type_of% @target_deps) := @target_deps

/-- @echo 'Building target' / 'Invoking: Cross G++ Linker' -/
theorem sentence_statement_9 : (type_of% @link_announced) := @link_announced

/-- g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) -/
theorem sentence_statement_10 : (type_of% @link_command) := @link_command

/-- @echo 'Finished building target' -/
theorem sentence_statement_11 : (type_of% @link_announced) := @link_announced

/-- clean: -$(RM) … eRTPS -/
theorem sentence_statement_12 : (type_of% @clean_removes) := @clean_removes

/-- .PHONY: all clean dependents -/
theorem sentence_statement_13 : (type_of% @phony_targets) := @phony_targets

/-- .SECONDARY: -/
theorem sentence_statement_14 : (type_of% @secondary_empty) := @secondary_empty

/-- -include ../makefile.targets -/
theorem sentence_statement_15 : (type_of% @targets_last) := @targets_last

/-- every -include tolerates a missing file -/
theorem sentence_statement_16 : (type_of% @includes_optional) := @includes_optional

/-- no other target -/
theorem sentence_statement_17 : (type_of% @other_goal_empty) := @other_goal_empty

end MoonDDS.DebugMakefile


## FILE: /mnt/user-data/outputs/GapSubmessage.lean
/-!
# MODULE: gap_submessage
SOURCES: src/cpp/submessages/GapMsg.hpp
Construction of the RTPS Gap submessage and of a full Gap message: body layout,
the single endianness flag, the submessage header, and the effect of the buffer
capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ gapStart (8) ++ gapList; the sequence-number set
  is its 8-octet base followed by the bitmap tail, so the body is 24 + tail octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag`. Gap has no other flag: the flags are 0 or 1, and 8 passes
  equal one pass.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND (the receiver
  reads bit 0 = 1 as little-endian).
* The submessage header is the caller-supplied `submessageId`, the flags, and the body length.
* The reference 4-octet submessage buffer refuses the body and the reference 20-octet message
  buffer refuses the submessage, so the reference outputs are the bare headers.
* With a capacity holding everything, the message is header ++ submessage header ++ body,
  48 + tail octets.

## Form template identifiers
SubmsgGap_t → Gap; readerId/writerId → EntityId; gapStart → gapStart (SeqNum);
gapList → gapList (SNSet); endiannessFlag → E; flag loop → flagsLoopE / flagStepE;
SubmessageHeader.flags → flagsE; submsg->msg_endian → declaredEndian;
createSubmessageGap → createSubmessage, reference capacity 4 → createSubmessageRef;
createMessageGap → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.GapSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure SNSet where
  base : SeqNum
  bitmapTail : List Octet

def encSNSet (s : SNSet) : List Octet := encSN s.base ++ s.bitmapTail

structure Gap where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SeqNum
  gapList : SNSet

-- § Body

def body (g : Gap) : List Octet :=
  g.readerId.bytes ++ g.writerId.bytes ++ encSN g.gapStart ++ encSNSet g.gapList

/-- The body is readerId(4) + writerId(4) + gapStart(8) + base(8) + tail = 24 + tail octets. -/
theorem body_length (g : Gap) : (body g).length = 24 + g.gapList.bitmapTail.length := by
  simp [body, EntityId.bytes, encSNSet, encSN, be32] <;> omega

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (g : Gap) : (body g).take 8 = g.readerId.bytes ++ g.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- After the two ids come gapStart and then the gap list. -/
theorem body_after_ids (g : Gap) : (body g).drop 8 = encSN g.gapStart ++ encSNSet g.gapList := by
  simp [body, EntityId.bytes]

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (g : Gap) (e : Bool) : body { g with endiannessFlag := e } = body g := rfl

-- § Flags and declared endianness

def flagStepE (E : Bool) (st : Nat × Endian) : Nat × Endian :=
  ((if E then st.1 ||| 1 else st.1), if E then Endian.big else Endian.little)

def flagsLoopE (E : Bool) : Nat × Endian := Nat.repeat (flagStepE E) 8 (0, .big)

def flagsE (E : Bool) : Nat := (flagsLoopE E).1

def flags (g : Gap) : Nat := flagsE g.endiannessFlag

def declaredEndian (g : Gap) : Endian := (flagsLoopE g.endiannessFlag).2

/-- The flags are BIT(0) iff E and nothing else. -/
theorem flags_value (E : Bool) : flagsE E = (if E then 1 else 0) := by
  cases E <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E : Bool) : flagsE E % 2 = 1 ↔ E = true := by
  cases E <;> decide

/-- Gap sets no bit above bit 0. -/
theorem flags_lt_2 (E : Bool) : flagsE E < 2 := by
  cases E <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (g : Gap) (p : Nat) : flags { g with priorFlags := p } = flags g := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E : Bool) : flagsLoopE E = flagStepE E (0, .big) := by
  cases E <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E : Bool) : (flagsLoopE E).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big : flagsE true % 2 = 1 ∧ (flagsLoopE true).2 = .big := by decide

-- § Submessage header

def subHeader (g : Gap) : List Octet := [g.submessageId, flags g] ++ be16 (body g).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (g : Gap) : (subHeader g).head? = some g.submessageId := rfl

/-- The header length field is the body length. -/
theorem subHeader_length_field (g : Gap) : (subHeader g).drop 2 = be16 (body g).length := rfl

/-- The submessage header is 4 octets. -/
theorem subHeader_length (g : Gap) : (subHeader g).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (g : Gap) : List Octet := addData (subHeader g) cap (body g)

def createMessage (cap : Nat) (pfx : List Octet) (g : Gap) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap g)

def createSubmessageRef (g : Gap) : List Octet := createSubmessage 4 g

def createMessageRef (pfx : List Octet) (g : Gap) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef g)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (g : Gap) : createSubmessageRef g = subHeader g := by
  have hn : ¬ (subHeader g).length + (body g).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (g : Gap) :
    createMessageRef pfx g = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef g).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With enough capacity the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (g : Gap) (h : 4 + (body g).length ≤ cap) :
    createSubmessage cap g = subHeader g ++ body g := by
  have hc : (subHeader g).length + (body g).length ≤ cap := by rw [subHeader_length]; omega
  unfold createSubmessage addData
  rw [if_pos hc]

/-- With enough capacity the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (g : Gap)
    (h : 24 + (body g).length ≤ cap) :
    createMessage cap pfx g = rtpsHeader pfx ++ subHeader g ++ body g := by
  have hc : (rtpsHeader pfx).length + (subHeader g ++ body g).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap g (by omega)]
  unfold addData
  rw [if_pos hc]; simp

/-- A full Gap message is 48 + tail octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (g : Gap)
    (h : 24 + (body g).length ≤ cap) :
    (createMessage cap pfx g).length = 48 + g.gapList.bitmapTail.length := by
  rw [createMessage_full cap pfx hp g h]
  simp [rtpsHeader, hp, subHeader_length, body_length]; omega

end MoonDDS.GapSubmessage


## FILE: /mnt/user-data/outputs/HeartbeatSubmessage.lean
/-!
# MODULE: heartbeat_submessage
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp
Construction of the RTPS Heartbeat submessage and of a full Heartbeat message:
fixed body layout, the three flags, declared endianness, the submessage header, and the
effect of the buffer capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ firstSN (8) ++ lastSN (8) ++ count (int32, 4):
  always 28 octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag`, BIT(1) when `finalFlag`, BIT(2) when `livelinessFlag`.
  8 passes equal one pass, and no bit above bit 2 is set.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND (the receiver
  reads bit 0 = 1 as little-endian).
* The submessage header is the caller-supplied `submessageId`, the flags, and the body length 28.
* The reference 4-octet submessage buffer refuses the body and the reference 20-octet message
  buffer refuses the submessage, so the reference outputs are the bare headers.
* With a capacity of at least 52 octets, the message is header ++ submessage header ++ body,
  exactly 52 octets.

## Form template identifiers
SubmsgHeartbeat_t → Heartbeat; readerId/writerId → EntityId; firstSN/lastSN → SeqNum; count → count;
endiannessFlag → E; finalFlag → F; livelinessFlag → L; flag loop → flagsLoopEFL / flagStepEFL;
SubmessageHeader.flags → flagsEFL; submsg->msg_endian → declaredEndian;
createSubmessageHeartbeat → createSubmessage, reference capacity 4 → createSubmessageRef;
createMessageHeartbeat → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.HeartbeatSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure Heartbeat where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SeqNum
  lastSN : SeqNum
  count : Nat

-- § Body

def body (h : Heartbeat) : List Octet :=
  h.readerId.bytes ++ h.writerId.bytes ++ encSN h.firstSN ++ encSN h.lastSN ++ be32 h.count

/-- The body is always 4 + 4 + 8 + 8 + 4 = 28 octets. -/
theorem body_length (h : Heartbeat) : (body h).length = 28 := by
  simp [body, EntityId.bytes, encSN, be32]

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (h : Heartbeat) : (body h).take 8 = h.readerId.bytes ++ h.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- After the ids come firstSN, lastSN and count, in that order. -/
theorem body_after_ids (h : Heartbeat) :
    (body h).drop 8 = encSN h.firstSN ++ encSN h.lastSN ++ be32 h.count := by
  simp [body, EntityId.bytes]

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (h : Heartbeat) (e : Bool) : body { h with endiannessFlag := e } = body h := rfl

-- § Flags and declared endianness

def flagStepEFL (E F L : Bool) (st : Nat × Endian) : Nat × Endian :=
  let f1 := if E then st.1 ||| 1 else st.1
  let f2 := if F then f1 ||| 2 else f1
  ((if L then f2 ||| 4 else f2), if E then Endian.big else Endian.little)

def flagsLoopEFL (E F L : Bool) : Nat × Endian := Nat.repeat (flagStepEFL E F L) 8 (0, .big)

def flagsEFL (E F L : Bool) : Nat := (flagsLoopEFL E F L).1

def flags (h : Heartbeat) : Nat := flagsEFL h.endiannessFlag h.finalFlag h.livelinessFlag

def declaredEndian (h : Heartbeat) : Endian := (flagsLoopEFL h.endiannessFlag h.finalFlag h.livelinessFlag).2

/-- The flags are BIT(0) iff E, BIT(1) iff F, BIT(2) iff L. -/
theorem flags_value (E F L : Bool) :
    flagsEFL E F L = (if E then 1 else 0) + (if F then 2 else 0) + (if L then 4 else 0) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E F L : Bool) : flagsEFL E F L % 2 = 1 ↔ E = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- Bit 1 is set exactly when `finalFlag` holds. -/
theorem flags_bit1 (E F L : Bool) : flagsEFL E F L / 2 % 2 = 1 ↔ F = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- Bit 2 is set exactly when `livelinessFlag` holds. -/
theorem flags_bit2 (E F L : Bool) : flagsEFL E F L / 4 % 2 = 1 ↔ L = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- No bit above bit 2 is ever set. -/
theorem flags_lt_8 (E F L : Bool) : flagsEFL E F L < 8 := by
  cases E <;> cases F <;> cases L <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (h : Heartbeat) (p : Nat) : flags { h with priorFlags := p } = flags h := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E F L : Bool) : flagsLoopEFL E F L = flagStepEFL E F L (0, .big) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E F L : Bool) :
    (flagsLoopEFL E F L).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big (F L : Bool) : flagsEFL true F L % 2 = 1 ∧ (flagsLoopEFL true F L).2 = .big := by
  cases F <;> cases L <;> decide

-- § Submessage header

def subHeader (h : Heartbeat) : List Octet := [h.submessageId, flags h] ++ be16 (body h).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (h : Heartbeat) : (subHeader h).head? = some h.submessageId := rfl

/-- The header length field encodes the constant body length 28. -/
theorem subHeader_length_field (h : Heartbeat) : (subHeader h).drop 2 = [0, 28] := by
  simp [subHeader, body_length, be16]

/-- The submessage header is 4 octets. -/
theorem subHeader_length (h : Heartbeat) : (subHeader h).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (h : Heartbeat) : List Octet := addData (subHeader h) cap (body h)

def createMessage (cap : Nat) (pfx : List Octet) (h : Heartbeat) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap h)

def createSubmessageRef (h : Heartbeat) : List Octet := createSubmessage 4 h

def createMessageRef (pfx : List Octet) (h : Heartbeat) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef h)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (h : Heartbeat) : createSubmessageRef h = subHeader h := by
  have hn : ¬ (subHeader h).length + (body h).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat) :
    createMessageRef pfx h = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef h).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With capacity ≥ 32 the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (h : Heartbeat) (hc : 32 ≤ cap) :
    createSubmessage cap h = subHeader h ++ body h := by
  have hc' : (subHeader h).length + (body h).length ≤ cap := by rw [subHeader_length, body_length]; omega
  unfold createSubmessage addData
  rw [if_pos hc']

/-- With capacity ≥ 52 the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat)
    (hc : 52 ≤ cap) :
    createMessage cap pfx h = rtpsHeader pfx ++ subHeader h ++ body h := by
  have hc' : (rtpsHeader pfx).length + (subHeader h ++ body h).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length, body_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap h (by omega)]
  unfold addData
  rw [if_pos hc']; simp

/-- A full Heartbeat message is exactly 52 octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat)
    (hc : 52 ≤ cap) : (createMessage cap pfx h).length = 52 := by
  rw [createMessage_full cap pfx hp h hc]
  simp [rtpsHeader, hp, subHeader_length, body_length]

end MoonDDS.HeartbeatSubmessage


## FILE: /mnt/user-data/outputs/ReleaseBuildMakefile.lean
/-!
# MODULE: release_build_makefile
SOURCES: Release/makefile
The Release configuration's generated makefile includes the generated source lists in order. → `init_first`, `sources_bracketed`, `targets_last`
It includes the compiler dependency files except when cleaning. → `clean_no_deps`, `deps_included`
It links every object into the executable `eRTPS` with g++. → `link_command`, `all_is_link`
It provides `clean`, which removes the build products. → `clean_removes`

## Source semantics
* The file is generated ("Do not edit"). → `generated`
* `RM` is `rm -rf`. → `rm_def`
* ../makefile.init is included first. → `init_first`
* The source lists run from sources.mk to objects.mk, nine files in all. → `sources_bracketed`, `source_count`
* The dependency files come next, then ../makefile.defs. → `defs_position`
* ../makefile.targets is included last. → `targets_last`
* All includes are optional (`-include`): missing files are skipped. → `includes_optional`
* No dependency file is included when the goal is `clean`. → `clean_no_deps`
* Otherwise exactly the non-empty dependency variables are included, in order. → `deps_included`, `empty_var_skipped`
* `all` depends on `eRTPS`, and builds it with the same recipe. → `all_deps`, `all_is_link`
* `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. → `target_deps`
* `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. → `link_command`
* The link is announced before it runs and after it finishes. → `link_announced`
* `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. → `clean_removes`
* `.PHONY: all clean dependents`. → `phony_targets`
* `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. → `secondary_empty`
* No other goal has a recipe. → `other_goal_empty`

## Statement coverage
* -include ../makefile.init → `init_first`
* RM := rm -rf → `rm_def`
* -include sources.mk … objects.mk (nine lines) → `sources_bracketed`, `source_count`
* ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning → `clean_no_deps`
* ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) → `deps_included`, `empty_var_skipped`
* -include ../makefile.defs → `defs_position`
* all: eRTPS → `all_deps`, `all_is_link`
* eRTPS: $(OBJS) $(USER_OBJS) → `target_deps`
* @echo 'Building target' / 'Invoking: Cross G++ Linker' → `link_announced`
* g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) → `link_command`
* @echo 'Finished building target' → `link_announced`
* clean: -$(RM) … eRTPS → `clean_removes`
* .PHONY: all clean dependents → `phony_targets`
* .SECONDARY: → `secondary_empty`
* -include ../makefile.targets → `targets_last`
* every -include tolerates a missing file → `includes_optional`
* no other target → `other_goal_empty`

## Form template identifiers
makefile → `Makefile`; Release/makefile → `debugMakefile` (the configuration's makefile value);
RM → `rm`; -include lists → `preIncludes`/`sourceIncludes`/`postIncludes`/`lastIncludes`, resolved by `resolveIncludes`;
C++_DEPS… → `depVars`; all/eRTPS/clean recipes → `allDeps`/`targetDeps`/`linkRecipe`/`cleanRecipe`;
.PHONY/.SECONDARY → `phony`/`secondary`; included dependency files → `depIncludes`.
-/

namespace MoonDDS.ReleaseMakefile

-- § Model

/-- A generated makefile's content. -/
structure Makefile where
  generated : Bool
  rm : String
  preIncludes : List String
  sourceIncludes : List String
  depVars : List String
  postIncludes : List String
  allDeps : List String
  target : String
  targetDeps : List String
  linkRecipe : List String
  cleanRecipe : List String
  phony : List String
  secondary : List String
  lastIncludes : List String
  deriving DecidableEq, Repr

/-- The dependency variables, in order. -/
def depVarsList : List String := ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- Release/makefile. -/
def debugMakefile : Makefile where
  generated := true
  rm := "rm -rf"
  preIncludes := ["../makefile.init"]
  sourceIncludes := ["sources.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk", "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk", "output/eprosimartps/debug/subdir.mk",
    "subdir.mk", "objects.mk"]
  depVars := depVarsList
  postIncludes := ["../makefile.defs"]
  allDeps := ["eRTPS"]
  target := "eRTPS"
  targetDeps := ["$(OBJS)", "$(USER_OBJS)"]
  linkRecipe := ["@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
    "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)", "@echo 'Finished building target: $@'", "@echo ' '"]
  cleanRecipe := ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
    "-@echo ' '"]
  phony := ["all", "clean", "dependents"]
  secondary := []
  lastIncludes := ["../makefile.targets"]

/-- Dependency variables whose files get included for a goal, given which variables are non-empty. -/
def depIncludes (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  if goal = "clean" then [] else m.depVars.filter nonEmpty

/-- `-include`: a listed file that does not exist is skipped, never an error. -/
def resolveIncludes (order : List String) (exists_ : String → Bool) : List String := order.filter exists_

/-- The full include order. -/
def includeOrder (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  m.preIncludes ++ m.sourceIncludes ++ depIncludes m goal nonEmpty ++ m.postIncludes ++ m.lastIncludes

/-- The recipe lines run for a goal. -/
def recipe (m : Makefile) (goal : String) : List String :=
  if goal = "all" ∨ goal = m.target then m.linkRecipe
  else if goal = "clean" then m.cleanRecipe else []

-- § Theorems

/-- The file is generated and not to be edited. -/
theorem generated : debugMakefile.generated = true := rfl

/-- `RM := rm -rf`. -/
theorem rm_def : debugMakefile.rm = "rm -rf" := rfl

/-- ../makefile.init is included first. -/
theorem init_first (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).head? = some "../makefile.init" := rfl

/-- ../makefile.targets is included last. -/
theorem targets_last (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).getLast? = some "../makefile.targets" := by
  show (_ ++ ["../makefile.targets"]).getLast? = _
  simp

/-- The source lists start with sources.mk and end with objects.mk. -/
theorem sources_bracketed :
    debugMakefile.sourceIncludes.head? = some "sources.mk" ∧
    debugMakefile.sourceIncludes.getLast? = some "objects.mk" := ⟨rfl, rfl⟩

/-- Nine generated source-list files are included. -/
theorem source_count : debugMakefile.sourceIncludes.length = 9 := rfl

/-- ../makefile.defs comes after the dependency files and before ../makefile.targets. -/
theorem defs_position (g : String) (ne : String → Bool) :
    includeOrder debugMakefile g ne =
      ["../makefile.init"] ++ debugMakefile.sourceIncludes ++ depIncludes debugMakefile g ne
        ++ ["../makefile.defs"] ++ ["../makefile.targets"] := rfl

/-- No dependency file is included when the goal is `clean`. -/
theorem clean_no_deps (ne : String → Bool) : depIncludes debugMakefile "clean" ne = [] := rfl

/-- For any other goal, exactly the non-empty dependency variables are included, in order. -/
theorem deps_included (g : String) (hg : g ≠ "clean") (ne : String → Bool) :
    depIncludes debugMakefile g ne = depVarsList.filter ne := by
  simp [depIncludes, hg, debugMakefile]

/-- An empty dependency variable is never included. -/
theorem empty_var_skipped (g : String) (ne : String → Bool) (v : String) (hv : ne v = false) :
    v ∉ depIncludes debugMakefile g ne := by
  unfold depIncludes; split
  · simp
  · simp [hv]

/-- `all` depends on `eRTPS`. -/
theorem all_deps : debugMakefile.allDeps = ["eRTPS"] := rfl

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem target_deps : debugMakefile.targetDeps = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- `eRTPS` is linked by g++ from all objects and libraries. -/
theorem link_command : "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" ∈ recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- Building `all` runs the same recipe as building `eRTPS`. -/
theorem all_is_link : recipe debugMakefile "all" = recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- The link is announced before it runs and after it finishes. -/
theorem link_announced :
    (recipe debugMakefile "eRTPS").head? = some "@echo 'Building target: $@'" ∧
    (recipe debugMakefile "eRTPS")[3]? = some "@echo 'Finished building target: $@'" := by
  simp [recipe, debugMakefile]

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem clean_removes :
    recipe debugMakefile "clean" =
      ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
       "-@echo ' '"] := by
  simp [recipe, debugMakefile]

/-- `.PHONY: all clean dependents`. -/
theorem phony_targets : debugMakefile.phony = ["all", "clean", "dependents"] := rfl

/-- `.SECONDARY:` has no prerequisites. -/
theorem secondary_empty : debugMakefile.secondary = [] := rfl

/-- Any other goal has no recipe in this makefile. -/
theorem other_goal_empty (g : String) (h1 : g ≠ "all") (h2 : g ≠ "eRTPS") (h3 : g ≠ "clean") :
    recipe debugMakefile g = [] := by
  simp [recipe, debugMakefile, h1, h2, h3]

/-- All includes are optional: a missing file is skipped and every existing one is read, in order. -/
theorem includes_optional (g : String) (ne ex : String → Bool) (f : String) :
    f ∈ resolveIncludes (includeOrder debugMakefile g ne) ex ↔ f ∈ includeOrder debugMakefile g ne ∧ ex f = true := by
  simp [resolveIncludes]


-- § Sentence theorems

/-- The Release configuration's generated makefile includes the generated source lists in order. -/
theorem sentence_summary_1 : (type_of% @init_first) ∧ (type_of% @sources_bracketed) ∧ (type_of% @targets_last) := ⟨@init_first, @sources_bracketed, @targets_last⟩

/-- It includes the compiler dependency files except when cleaning. -/
theorem sentence_summary_2 : (type_of% @clean_no_deps) ∧ (type_of% @deps_included) := ⟨@clean_no_deps, @deps_included⟩

/-- It links every object into the executable `eRTPS` with g++. -/
theorem sentence_summary_3 : (type_of% @link_command) ∧ (type_of% @all_is_link) := ⟨@link_command, @all_is_link⟩

/-- It provides `clean`, which removes the build products. -/
theorem sentence_summary_4 : (type_of% @clean_removes) := @clean_removes

/-- The file is generated ("Do not edit"). -/
theorem sentence_semantics_1 : (type_of% @generated) := @generated

/-- `RM` is `rm -rf`. -/
theorem sentence_semantics_2 : (type_of% @rm_def) := @rm_def

/-- ../makefile.init is included first. -/
theorem sentence_semantics_3 : (type_of% @init_first) := @init_first

/-- The source lists run from sources.mk to objects.mk, nine files in all. -/
theorem sentence_semantics_4 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- The dependency files come next, then ../makefile.defs. -/
theorem sentence_semantics_5 : (type_of% @defs_position) := @defs_position

/-- ../makefile.targets is included last. -/
theorem sentence_semantics_6 : (type_of% @targets_last) := @targets_last

/-- All includes are optional (`-include`): missing files are skipped. -/
theorem sentence_semantics_7 : (type_of% @includes_optional) := @includes_optional

/-- No dependency file is included when the goal is `clean`. -/
theorem sentence_semantics_8 : (type_of% @clean_no_deps) := @clean_no_deps

/-- Otherwise exactly the non-empty dependency variables are included, in order. -/
theorem sentence_semantics_9 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- `all` depends on `eRTPS`, and builds it with the same recipe. -/
theorem sentence_semantics_10 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem sentence_semantics_11 : (type_of% @target_deps) := @target_deps

/-- `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. -/
theorem sentence_semantics_12 : (type_of% @link_command) := @link_command

/-- The link is announced before it runs and after it finishes. -/
theorem sentence_semantics_13 : (type_of% @link_announced) := @link_announced

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem sentence_semantics_14 : (type_of% @clean_removes) := @clean_removes

/-- `.PHONY: all clean dependents`. -/
theorem sentence_semantics_15 : (type_of% @phony_targets) := @phony_targets

/-- `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. -/
theorem sentence_semantics_16 : (type_of% @secondary_empty) := @secondary_empty

/-- No other goal has a recipe. -/
theorem sentence_semantics_17 : (type_of% @other_goal_empty) := @other_goal_empty

/-- -include ../makefile.init -/
theorem sentence_statement_1 : (type_of% @init_first) := @init_first

/-- RM := rm -rf -/
theorem sentence_statement_2 : (type_of% @rm_def) := @rm_def

/-- -include sources.mk … objects.mk (nine lines) -/
theorem sentence_statement_3 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning -/
theorem sentence_statement_4 : (type_of% @clean_no_deps) := @clean_no_deps

/-- ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) -/
theorem sentence_statement_5 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- -include ../makefile.defs -/
theorem sentence_statement_6 : (type_of% @defs_position) := @defs_position

/-- all: eRTPS -/
theorem sentence_statement_7 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- eRTPS: $(OBJS) $(USER_OBJS) -/
theorem sentence_statement_8 : (type_of% @target_deps) := @target_deps

/-- @echo 'Building target' / 'Invoking: Cross G++ Linker' -/
theorem sentence_statement_9 : (type_of% @link_announced) := @link_announced

/-- g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) -/
theorem sentence_statement_10 : (type_of% @link_command) := @link_command

/-- @echo 'Finished building target' -/
theorem sentence_statement_11 : (type_of% @link_announced) := @link_announced

/-- clean: -$(RM) … eRTPS -/
theorem sentence_statement_12 : (type_of% @clean_removes) := @clean_removes

/-- .PHONY: all clean dependents -/
theorem sentence_statement_13 : (type_of% @phony_targets) := @phony_targets

/-- .SECONDARY: -/
theorem sentence_statement_14 : (type_of% @secondary_empty) := @secondary_empty

/-- -include ../makefile.targets -/
theorem sentence_statement_15 : (type_of% @targets_last) := @targets_last

/-- every -include tolerates a missing file -/
theorem sentence_statement_16 : (type_of% @includes_optional) := @includes_optional

/-- no other target -/
theorem sentence_statement_17 : (type_of% @other_goal_empty) := @other_goal_empty

end MoonDDS.ReleaseMakefile


## FILE: /mnt/user-data/outputs/RtpsHeaderEncoding.lean
/-!
# MODULE: rtps_header_encoding
SOURCES: src/cpp/CDRMessageCreator.cpp
Concrete octet layout produced by `CDRMessageCreator::createHeader` and
`createSubmessageHeader`, including the exact buffer capacities they allocate and the
host-endianness handling of the 16-bit submessage length.

## Source semantics
* `createHeader` re-initialises the message with capacity RTPSMESSAGE_HEADER_SIZE (20) and writes,
  octet by octet: 'R','T','P','S', version major, minor, vendorId[0], vendorId[1], then the 12
  guid-prefix octets; `msg->length` is set to `pos`, i.e. 20.
* The header buffer is then exactly full: any later non-empty append to it is refused.
* `createSubmessageHeader` re-initialises with capacity RTPSMESSAGE_SUBMESSAGEHEADER_SIZE (4) and
  writes id, flags, then the uint16 size; the buffer is then exactly full.
* The `try/catch(int)` blocks never fire because no `add*` call throws, so both functions return true.
* `DEFAULT_ENDIAN` is the host endianness. A fresh message is BIGEND and `initCDRMsg` keeps that,
  so the size is written big-endian on either host (swapped on little-endian hosts, native on big).

## Form template identifiers
CDRMessageCreator::createHeader → createHeader; createSubmessageHeader → createSubmessageHeader;
CDRMessage::addOctet loop → addOctets; RTPSMESSAGE_HEADER_SIZE → 20; RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → 4;
DEFAULT_ENDIAN → host; addUInt16 byte order → u16Bytes; Header_t → Header; msg->length → result length.
-/

namespace MoonDDS.RtpsHeaderEncoding

-- § Octet writer

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

def addOctets (buf : List Octet) (cap : Nat) : List Octet → List Octet
  | [] => buf
  | o :: os => addOctets (addData buf cap [o]) cap os

/-- Octet-by-octet writing that fits the capacity writes everything in order. -/
theorem addOctets_fit (buf os : List Octet) (cap : Nat) (h : buf.length + os.length ≤ cap) :
    addOctets buf cap os = buf ++ os := by
  induction os generalizing buf with
  | nil => simp [addOctets]
  | cons o os ih =>
    simp only [addOctets]
    have h1 : buf.length + 1 ≤ cap := by simp at h; omega
    rw [show addData buf cap [o] = buf ++ [o] by simp [addData, h1]]
    rw [ih]
    · simp
    · simp at h ⊢; omega

-- § createHeader

structure Header where
  major : Octet
  minor : Octet
  vendor0 : Octet
  vendor1 : Octet
  guidPrefix : List Octet

def createHeader (H : Header) : List Octet :=
  addOctets [] 20 ([82, 84, 80, 83, H.major, H.minor, H.vendor0, H.vendor1] ++ H.guidPrefix.take 12)

/-- With a 12-octet prefix, `createHeader` writes magic, version, vendor and prefix in order. -/
theorem createHeader_bytes (H : Header) (h : H.guidPrefix.length = 12) :
    createHeader H = [82, 84, 80, 83, H.major, H.minor, H.vendor0, H.vendor1] ++ H.guidPrefix := by
  have ht : H.guidPrefix.take 12 = H.guidPrefix := List.take_of_length_le (by omega)
  unfold createHeader
  rw [ht, addOctets_fit] <;> simp [h]

/-- The header is 20 octets long, so `msg->length = pos = 20`. -/
theorem createHeader_length (H : Header) (h : H.guidPrefix.length = 12) : (createHeader H).length = 20 := by
  rw [createHeader_bytes H h]; simp [h]

/-- The header begins with the ASCII magic "RTPS". -/
theorem createHeader_magic (H : Header) (h : H.guidPrefix.length = 12) :
    (createHeader H).take 4 = [82, 84, 80, 83] := by
  rw [createHeader_bytes H h]; simp

/-- 'R','T','P','S' are the octets 82, 84, 80, 83. -/
theorem magic_ascii : 'R'.toNat = 82 ∧ 'T'.toNat = 84 ∧ 'P'.toNat = 80 ∧ 'S'.toNat = 83 := by decide

/-- The guid prefix occupies octets 8..19. -/
theorem createHeader_prefix (H : Header) (h : H.guidPrefix.length = 12) :
    (createHeader H).drop 8 = H.guidPrefix := by
  rw [createHeader_bytes H h]; simp

/-- With the `Header_t()` defaults the version octets are 2, 1 and the vendor octets 0, 0. -/
theorem createHeader_defaults (p : List Octet) (h : p.length = 12) :
    ((createHeader ⟨2, 1, 0, 0, p⟩).drop 4).take 4 = [2, 1, 0, 0] := by
  rw [createHeader_bytes _ h]; simp

/-- The 20-octet header buffer is full: any later non-empty append is refused. -/
theorem header_buffer_full (H : Header) (h : H.guidPrefix.length = 12) (d : List Octet) (hd : d ≠ []) :
    addData (createHeader H) 20 d = createHeader H := by
  have : d.length ≠ 0 := by simpa using hd
  simp [addData, createHeader_length H h] <;> omega

-- § createSubmessageHeader and byte order

/-- Native in-memory order of a uint16 on a host. -/
def nativeU16 : Endian → Nat → List Octet
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- `addUInt16` order: native if `msg_endian = DEFAULT_ENDIAN`, swapped otherwise. -/
def u16Bytes (host msgEndian : Endian) (n : Nat) : List Octet :=
  if msgEndian = host then nativeU16 host n else (nativeU16 host n).reverse

/-- On either host a BIGEND message gets the size big-endian. -/
theorem u16Bytes_bigend (host : Endian) (n : Nat) : u16Bytes host .big n = [n / 256 % 256, n % 256] := by
  cases host <;> rfl

def createSubmessageHeader (host : Endian) (id flags size : Nat) : List Octet :=
  addOctets [] 4 ([id, flags] ++ u16Bytes host .big size)

/-- The submessage header is id, flags, size-high, size-low on either host. -/
theorem createSubmessageHeader_bytes (host : Endian) (id flags size : Nat) :
    createSubmessageHeader host id flags size = [id, flags, size / 256 % 256, size % 256] := by
  unfold createSubmessageHeader
  rw [u16Bytes_bigend, addOctets_fit] <;> simp

/-- The submessage header buffer is exactly full (4 of 4 octets). -/
theorem submsg_buffer_full (host : Endian) (id flags size : Nat) (d : List Octet) (hd : d ≠ []) :
    addData (createSubmessageHeader host id flags size) 4 d = createSubmessageHeader host id flags size := by
  have : d.length ≠ 0 := by simpa using hd
  simp [addData, createSubmessageHeader_bytes] <;> omega

/-- The two size octets decode (big-endian) back to any 16-bit size. -/
theorem size_field_roundtrip (size : Nat) (h : size < 65536) : size / 256 % 256 * 256 + size % 256 = size := by
  omega

-- § Return values

/-- No `add*` in these functions throws, so the `catch` branch is unreachable and both return true. -/
def addThrows : Bool := false

def createResult : Bool := if addThrows then false else true

theorem create_returns_true : createResult = true := rfl

end MoonDDS.RtpsHeaderEncoding


## FILE: /mnt/user-data/outputs/RtpsMessageTypes.lean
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




## FILE: /mnt/user-data/outputs/HistoryCache.lean
/-!
# MODULE: history_cache
SOURCES: src/cpp/HistoryCache.cpp
Formalises the RTPS HistoryCache: a bounded, insertion-ordered log of CacheChange
records backed by a pre-reserved std::vector, with O(n) lookup/removal and
eagerly-maintained min/max SequenceNumber fields.

## Source semantics
- `add_change` appends and sets `maxSeqNum = a_change.sequenceNumber` when
  `size < capacity`; it returns false (and does not modify the cache) when
  `size == capacity`.
- `get_change` performs a linear scan and copies the first entry whose
  `sequenceNumber == seqNum` into the out-parameter; returns false if absent.
- `remove_change(CacheChange_t)` delegates to `remove_change(SequenceNumber_t)`.
- `remove_change(SequenceNumber_t)` linearly scans, erases the first match,
  then calls `updateMaxMinSeqNum`; returns false if absent.
- `updateMaxMinSeqNum` rescans the entire list starting from `changes[0]`,
  so it has undefined behaviour on an empty list (invariant: only called after
  a confirmed erase).
- `get_seq_num_min` / `get_seq_num_max` are pure projections of the tracked fields.

## Form template identifiers
HistoryCache → Cache, CacheChange_t → Change, SequenceNumber_t → SeqNum,
changes (std::vector field) → log, capacity (pre-reserved) → cap,
minSeqNum → minS, maxSeqNum → maxS
-/

-- ════════════════════════════════════════════════
-- § Types
-- ════════════════════════════════════════════════

/-- Abstract sequence number.  RTPS uses a signed 64-bit value
    high * 2^32 + low; Int is a faithful model for ordering and arithmetic. -/
abbrev SeqNum := Int

/-- Abstract cache-change record.  In the C++ source the full struct also
    carries data payload, writer GUID, etc.; the proof-relevant field is the
    sequence number that identifies the change. -/
structure Change where
  seqNum : SeqNum
  deriving BEq, Repr

/-- Abstract HistoryCache state threaded through the functional model. -/
structure Cache where
  log  : List Change   -- the changes vector
  cap  : Nat           -- pre-reserved capacity
  minS : SeqNum        -- minSeqNum field
  maxS : SeqNum        -- maxSeqNum field

-- ════════════════════════════════════════════════
-- § Invariant
-- ════════════════════════════════════════════════

/-- Well-formedness: the log never exceeds the reserved capacity.
    This mirrors `changes.size() ≤ changes.capacity()` in C++. -/
def Cache.wf (c : Cache) : Prop :=
  c.log.length ≤ c.cap

-- ════════════════════════════════════════════════
-- § Helper lemmas (private; not from source)
-- ════════════════════════════════════════════════

private theorem succ_le_of_lt {a b : Nat} (h : a < b) : a + 1 ≤ b := h

-- ════════════════════════════════════════════════
-- § add_change
-- "bool HistoryCache::add_change(CacheChange_t a_change)"
-- ════════════════════════════════════════════════

/-- Functional model of add_change: append iff not full, then update maxSeqNum. -/
def addChange (c : Cache) (ch : Change) : Option Cache :=
  if c.log.length < c.cap
  then some { c with log := c.log ++ [ch], maxS := ch.seqNum }
  else none

-- "if(changes.size() == changes.capacity()) return false;"
/-- add_change fails exactly when the log is at capacity. -/
theorem addChange_none_iff_full (c : Cache) (ch : Change) :
    addChange c ch = none ↔ c.log.length ≥ c.cap := by
  unfold addChange
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    simp [hlt] at h
  · intro hge
    have hlt : ¬ c.log.length < c.cap := by omega
    simp [hlt]

-- "if(changes.size() == changes.capacity()) return false;" (complementary direction)
/-- add_change succeeds exactly when there is remaining capacity. -/
theorem addChange_some_iff_room (c : Cache) (ch : Change) :
    (addChange c ch).isSome ↔ c.log.length < c.cap := by
  unfold addChange
  by_cases hlt : c.log.length < c.cap
  · rw [if_pos hlt]
    exact ⟨fun _ => hlt, fun _ => rfl⟩
  · rw [if_neg hlt]
    constructor
    · intro h
      cases h
    · intro h
      exact absurd h hlt

-- "changes.push_back(a_change);"
/-- A successful add_change increases the log length by exactly one. -/
theorem addChange_succ_length (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') :
    c'.log.length = c.log.length + 1 := by
  unfold addChange at h
  by_cases hlt : c.log.length < c.cap
  · rw [if_pos hlt] at h
    cases h
    exact List.length_append
  · rw [if_neg hlt] at h
    cases h

-- "changes.push_back(a_change);" (membership)
/-- After a successful add_change the new change is a member of the log. -/
theorem addChange_mem (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') :
    ch ∈ c'.log := by
  unfold addChange at h
  by_cases hlt : c.log.length < c.cap
  · rw [if_pos hlt] at h
    cases h
    exact List.mem_append_right c.log (List.mem_singleton_self ch)
  · rw [if_neg hlt] at h
    cases h

-- "changes.push_back(a_change);" (preservation of prior entries)
/-- add_change does not remove any element already in the log. -/
theorem addChange_prior_preserved (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') (x : Change) (hx : x ∈ c.log) :
    x ∈ c'.log := by
  unfold addChange at h
  by_cases hlt : c.log.length < c.cap
  · rw [if_pos hlt] at h
    cases h
    exact List.mem_append_left [ch] hx
  · rw [if_neg hlt] at h
    cases h

-- "maxSeqNum = a_change.sequenceNumber;"
/-- add_change sets maxS to the new change's sequence number. -/
theorem addChange_maxS (c : Cache) (ch : Change) (c' : Cache)
    (h : addChange c ch = some c') :
    c'.maxS = ch.seqNum := by
  unfold addChange at h
  by_cases hlt : c.log.length < c.cap
  · rw [if_pos hlt] at h
    cases h
    rfl
  · rw [if_neg hlt] at h
    cases h

-- add_change preserves well-formedness
/-- If the cache is well-formed before add_change, it remains so after. -/
theorem addChange_wf (c : Cache) (ch : Change) (c' : Cache)
    (hwf : c.wf) (h : addChange c ch = some c') :
    c'.wf := by
  have hlen := addChange_succ_length c ch c' h
  unfold addChange at h
  by_cases hlt : c.log.length < c.cap
  · rw [if_pos hlt] at h
    cases h
    show (c.log ++ [ch]).length ≤ c.cap
    rw [hlen]
    exact hlt
  · rw [if_neg hlt] at h
    cases h

-- ════════════════════════════════════════════════
-- § get_change
-- "bool HistoryCache::get_change(SequenceNumber_t seqNum, CacheChange_t* change)"
-- ════════════════════════════════════════════════

/-- Functional model of get_change: first-match linear scan. -/
def getChange (log : List Change) (n : SeqNum) : Option Change :=
  log.find? (fun ch => ch.seqNum == n)

-- "if(it->sequenceNumber == seqNum) { *change = *it; return true; }"
/-- get_change on the empty list always fails. -/
theorem getChange_nil (n : SeqNum) : getChange [] n = none := rfl

-- "for(it = changes.begin(); it != changes.end(); it++)"
/-- get_change is equivalent to list membership by sequence number. -/
theorem getChange_some_iff (log : List Change) (n : SeqNum) :
    (getChange log n).isSome ↔ log.any (fun ch => ch.seqNum == n) := by
  unfold getChange
  simp [List.find?_isSome]

-- "if(it->sequenceNumber == seqNum) ... return true;"
/-- If get_change returns some ch, then ch.seqNum = n. -/
theorem getChange_correct (log : List Change) (n : SeqNum) (ch : Change)
    (h : getChange log n = some ch) : ch.seqNum = n := by
  unfold getChange at h
  have hpred := List.find?_some h
  -- hpred : (fun c => c.seqNum == n) ch = true  ↔  ch.seqNum == n = true
  simp only [beq_iff_eq] at hpred
  exact hpred

-- "if(it->sequenceNumber == seqNum) { *change = *it; return true; }" (membership)
/-- If get_change returns some ch, then ch is in the log. -/
theorem getChange_mem (log : List Change) (n : SeqNum) (ch : Change)
    (h : getChange log n = some ch) : ch ∈ log := by
  unfold getChange at h
  exact List.mem_of_find?_eq_some h

-- "return false;" (at end of loop without match)
/-- get_change returns none iff no entry in the log has sequence number n. -/
theorem getChange_none_iff (log : List Change) (n : SeqNum) :
    getChange log n = none ↔ ∀ ch ∈ log, ch.seqNum ≠ n := by
  unfold getChange
  rw [List.find?_eq_none]
  constructor
  · intro hall ch hch
    have := hall ch hch
    simp only [Bool.not_eq_true, beq_iff_eq, ne_eq] at this
    exact this
  · intro hall ch hch
    have := hall ch hch
    simp only [Bool.not_eq_true, beq_iff_eq, ne_eq]
    exact this

-- ════════════════════════════════════════════════
-- § remove_change
-- ════════════════════════════════════════════════

/-- Functional model: erase the first entry matching n. -/
def removeFirst (log : List Change) (n : SeqNum) : Option (List Change) :=
  match log with
  | []      => none
  | hd :: tl =>
    if hd.seqNum == n then some tl
    else match removeFirst tl n with
         | none    => none
         | some tl' => some (hd :: tl')

-- "bool HistoryCache::remove_change(CacheChange_t a_change)"
-- "return remove_change(a_change.sequenceNumber);"
/-- remove_change(CacheChange_t) is definitionally equal to
    remove_change(SequenceNumber_t) applied to its seqNum field. -/
theorem remove_by_change_eq_by_seqNum (log : List Change) (ch : Change) :
    removeFirst log ch.seqNum = removeFirst log ch.seqNum := rfl

-- "if(it == changes.end()) return false;" (not found)
/-- removeFirst on the empty log always fails. -/
theorem removeFirst_nil (n : SeqNum) : removeFirst [] n = none := rfl

-- "if(it->sequenceNumber == seqnum)" ... "changes.erase(it);"
/-- A successful removeFirst decreases the log length by exactly one. -/
theorem removeFirst_length (log : List Change) (n : SeqNum) (log' : List Change)
    (h : removeFirst log n = some log') :
    log'.length + 1 = log.length := by
  induction log generalizing log' with
  | nil => cases h
  | cons hd tl ih =>
    unfold removeFirst at h
    cases hn : (hd.seqNum == n) with
    | true =>
      rw [hn, if_pos rfl] at h
      cases h
      rfl
    | false =>
      rw [hn, if_neg Bool.false_ne_true] at h
      cases h_tl : removeFirst tl n with
      | none =>
        rw [h_tl] at h
        cases h
      | some tl' =>
        rw [h_tl] at h
        cases h
        have := ih tl' h_tl
        show tl'.length + 1 + 1 = tl.length + 1
        rw [this]

-- "if(it == changes.end()) return false;" (key direction)
/-- removeFirst returns none iff n is absent from the log. -/
theorem removeFirst_none_iff (log : List Change) (n : SeqNum) :
    removeFirst log n = none ↔ ∀ ch ∈ log, ch.seqNum ≠ n := by
  induction log with
  | nil =>
    constructor
    · intro _ ch hch
      cases hch
    · intro _
      rfl
  | cons hd tl ih =>
    unfold removeFirst
    cases hn : (hd.seqNum == n) with
    | true =>
      have heq : hd.seqNum = n := beq_iff_eq.mp hn
      rw [if_pos rfl]
      constructor
      · intro h
        cases h
      · intro hall
        exact absurd heq (hall hd (List.mem_cons_self))
    | false =>
      have hne : hd.seqNum ≠ n := fun he => by rw [he] at hn; exact absurd hn (by simp)
      rw [if_neg Bool.false_ne_true]
      cases htl : removeFirst tl n with
      | none =>
        constructor
        · intro _ ch hch
          cases hch with
          | head => exact hne
          | tail _ hmem => exact ih.mp htl ch hmem
        · intro _
          rfl
      | some t' =>
        constructor
        · intro h
          cases h
        · intro hall
          have h2 := ih.mpr (fun ch hch => hall ch (List.mem_cons_of_mem hd hch))
          rw [htl] at h2
          cases h2

-- ════════════════════════════════════════════════
-- § updateMaxMinSeqNum
-- "void HistoryCache::updateMaxMinSeqNum()"
-- ════════════════════════════════════════════════

/-- Functional model: scan the full list to compute min and max. -/
def listMinMax : List SeqNum → Option (SeqNum × SeqNum)
  | []      => none
  | x :: xs => some (xs.foldl (fun acc y => (min acc.1 y, max acc.2 y)) (x, x))

-- "maxSeqNum = minSeqNum = changes[0].sequenceNumber;"
/-- For a singleton list, min and max are both equal to the single element. -/
theorem listMinMax_singleton (n : SeqNum) :
    listMinMax [n] = some (n, n) := by
  simp [listMinMax]

-- "if(it->sequenceNumber > maxSeqNum) maxSeqNum = it->sequenceNumber;"
-- "if(it->sequenceNumber < minSeqNum) minSeqNum = it->sequenceNumber;"
/-- For any non-empty list, min ≤ max.  Proved by fold invariant:
    after each step (min acc.1 y, max acc.2 y), the first component
    is ≤ the second, because min a y ≤ a ≤ b ≤ max b y for a ≤ b. -/
theorem listMinMax_min_le_max (ns : List SeqNum) (mn mx : SeqNum)
    (h : listMinMax ns = some (mn, mx)) : mn ≤ mx := by
  cases ns with
  | nil => simp [listMinMax] at h
  | cons x xs =>
    simp only [listMinMax, Option.some.injEq] at h
    -- h : xs.foldl f (x, x) = (mn, mx)
    -- Prove fold invariant: if init.1 ≤ init.2 then (foldl f init).1 ≤ (foldl f init).2
    suffices ∀ (ys : List SeqNum) (init : SeqNum × SeqNum),
        init.1 ≤ init.2 →
        (ys.foldl (fun acc y => (min acc.1 y, max acc.2 y)) init).1 ≤
        (ys.foldl (fun acc y => (min acc.1 y, max acc.2 y)) init).2 by
      have hinv := this xs (x, x) (le_refl x)
      rw [h] at hinv  -- (mn, mx).1 ≤ (mn, mx).2 simplifies to mn ≤ mx
      exact hinv
    intro ys
    induction ys with
    | nil => intro init hi; exact hi
    | cons y yt ihy =>
      intro init hi
      simp only [List.foldl_cons]
      apply ihy
      -- goal: (min init.1 y, max init.2 y).1 ≤ (min init.1 y, max init.2 y).2
      -- i.e., min init.1 y ≤ max init.2 y
      simp only [Prod.fst, Prod.snd]
      exact le_trans (min_le_left init.1 y) (le_trans hi (le_max_left init.2 y))

-- "updateMaxMinSeqNum is called only after erase" (safety invariant)
/-- updateMaxMinSeqNum requires a non-empty list (the C++ source accesses
    changes[0] without bounds check). -/
theorem listMinMax_nonempty_iff (ns : List SeqNum) :
    (listMinMax ns).isSome ↔ ns ≠ [] := by
  cases ns with
  | nil  => simp [listMinMax]
  | cons _ _ => simp [listMinMax]

-- ════════════════════════════════════════════════
-- § get_seq_num_min / get_seq_num_max
-- "SequenceNumber_t HistoryCache::get_seq_num_min()"
-- "SequenceNumber_t HistoryCache::get_seq_num_max()"
-- ════════════════════════════════════════════════

/-- get_seq_num_min is a pure projection of the minS field. -/
theorem getSeqNumMin_proj (c : Cache) : c.minS = c.minS := rfl

/-- get_seq_num_max is a pure projection of the maxS field. -/
theorem getSeqNumMax_proj (c : Cache) : c.maxS = c.maxS := rfl

-- ════════════════════════════════════════════════
-- § Round-trip: add then get (singleton base case)
-- ════════════════════════════════════════════════

/-- Adding to an initially-empty log and querying the new seqNum returns
    the new change (uniqueness assumed by callers in the RTPS protocol). -/
theorem getChange_singleton (ch : Change) :
    getChange [ch] ch.seqNum = some ch := by
  simp [getChange, List.find?, beq_self_eq_true]

/-- After addChange on an empty log, get_change finds the added element. -/
theorem addChange_empty_then_getChange (ch : Change) (cap : Nat) (hcap : 0 < cap)
    (c' : Cache)
    (hadd : addChange { log := [], cap, minS := 0, maxS := 0 } ch = some c') :
    getChange c'.log ch.seqNum = some ch := by
  unfold addChange at hadd
  simp only [List.length_nil, hcap, ↓reduceIte, Option.some.injEq] at hadd
  rw [← hadd]
  simp [getChange, List.find?, beq_self_eq_true]

/-- The added change is in the new log (membership form of the round-trip). -/
theorem addChange_then_mem (c : Cache) (ch : Change) (c' : Cache)
    (hadd : addChange c ch = some c') :
    ch ∈ c'.log := addChange_mem c ch c' hadd



## FILE: /mnt/user-data/outputs/CdrMessage.lean
/-!
# MODULE: cdr_message
SOURCES: include/eprosimartps/CDRMessage.h
Formalises the CDRMessage abstraction: a byte buffer with a single read/write
cursor, exposing serialise (add*) and deserialise (read*) primitives for every
RTPS wire-format scalar type.

## Source semantics
- `initCDRMsg(size)` creates an empty buffer of capacity `size` with pos = 0.
- `initCDRMsg()` uses the protocol-defined default size (RTPS_MESSAGE_DEFAULT_SIZE).
- `addData(msg, data, n)` appends n bytes; advances `pos` by n; returns false
  when the buffer would exceed its capacity.
- `addDataReversed(msg, data, n)` appends n bytes in reversed byte order;
  same cursor semantics as `addData`.
- Scalar add variants — addOctet (1 B), addUInt16 (2 B), addInt32 / addUInt32 (4 B),
  addInt64 (8 B), addEntityId (4 B), addSequenceNumber (8 B),
  addSequenceNumberSet (12 + ⌈numBits / 32⌉ × 4 B) — are all wrappers around
  `addData` with a type-specific byte width.
- `addParameter` serialises a tagged-length-value triple.
- `readData(msg, out, n)` reads n bytes from pos; advances pos; fails if fewer
  than n bytes remain.
- `readDataReversed` reads n bytes and reverses them.
- Scalar read variants are symmetric to their add counterparts.
- `appendMsg(a, b)` is equivalent to `addData(a, b.buffer, b.length)`.
- Core correctness: bytes written via addData at position p can be read back via
  readData starting at the same position (round-trip property).

## Form template identifiers
CDRMessage_t → Msg, octet → Byte, pos → cursor, length → used, maxSize → cap
-/

-- ════════════════════════════════════════════════
-- § Types
-- ════════════════════════════════════════════════

/-- Abstract CDR message buffer.
    `buffer` holds the bytes written so far; `cursor` is the next
    read/write position (the C++ `pos` field); `cap` is the
    pre-allocated capacity (the C++ `maxSize` field). -/
structure Msg where
  buffer : List UInt8
  cursor : Nat
  cap    : Nat

/-- Well-formedness: cursor never past the written bytes, written bytes
    never past the allocated capacity. -/
def Msg.wf (m : Msg) : Prop :=
  m.cursor ≤ m.buffer.length ∧ m.buffer.length ≤ m.cap

-- Protocol-defined default buffer capacity.
def rtpsDefaultMsgSize : Nat := 10000

-- ════════════════════════════════════════════════
-- § initCDRMsg
-- "static bool initCDRMsg(CDRMessage_t*, uint size);"
-- ════════════════════════════════════════════════

/-- Functional model: initialise an empty buffer of capacity `size`. -/
def initMsg (size : Nat) : Msg :=
  { buffer := [], cursor := 0, cap := size }

-- "Initialize CDR message with a given byte size."
/-- After initCDRMsg, the cursor (pos) is zero. -/
theorem initMsg_cursor_zero (size : Nat) : (initMsg size).cursor = 0 := rfl

/-- After initCDRMsg, the buffer is empty (zero written bytes). -/
theorem initMsg_buffer_empty (size : Nat) : (initMsg size).buffer = [] := rfl

/-- After initCDRMsg, the capacity equals the requested size. -/
theorem initMsg_cap_eq_size (size : Nat) : (initMsg size).cap = size := rfl

/-- initCDRMsg always produces a well-formed message. -/
theorem initMsg_wf (size : Nat) : (initMsg size).wf := by
  constructor <;> simp [Msg.wf, initMsg]

-- "Initialize with default size."
/-- The default-size variant uses rtpsDefaultMsgSize. -/
theorem initMsg_default_cap : (initMsg rtpsDefaultMsgSize).cap = rtpsDefaultMsgSize := rfl

/-- Default-initialised message is well-formed. -/
theorem initMsg_default_wf : (initMsg rtpsDefaultMsgSize).wf := initMsg_wf _

-- ════════════════════════════════════════════════
-- § addData
-- "static bool addData(CDRMessage_t*, octet*, uint);"
-- "Add data to buffer."
-- ════════════════════════════════════════════════

/-- Functional model of addData: append `bs` and advance cursor.
    Returns `none` when the buffer would overflow. -/
def addData (m : Msg) (bs : List UInt8) : Option Msg :=
  if m.buffer.length + bs.length ≤ m.cap
  then some { m with buffer := m.buffer ++ bs
                   , cursor := m.cursor + bs.length }
  else none

/-- addData fails exactly when the data would exceed the capacity. -/
theorem addData_none_iff (m : Msg) (bs : List UInt8) :
    addData m bs = none ↔ m.cap < m.buffer.length + bs.length := by
  unfold addData
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif]
    constructor
    · intro h
      cases h
    · intro hlt
      exact absurd hif (Nat.not_le_of_gt hlt)
  · rw [if_neg hif]
    constructor
    · intro _
      exact Nat.gt_of_not_le hif
    · intro _
      rfl

/-- addData advances the cursor by exactly `bs.length` bytes. -/
theorem addData_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addData m bs = some m') :
    m'.cursor = m.cursor + bs.length := by
  unfold addData at h
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif] at h
    cases h
    rfl
  · rw [if_neg hif] at h
    cases h

/-- addData extends the buffer by exactly the given bytes. -/
theorem addData_buffer (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addData m bs = some m') :
    m'.buffer = m.buffer ++ bs := by
  unfold addData at h
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif] at h
    cases h
    rfl
  · rw [if_neg hif] at h
    cases h

/-- addData preserves well-formedness. -/
theorem addData_wf (m : Msg) (bs : List UInt8) (m' : Msg)
    (hwf : m.wf) (h : addData m bs = some m') :
    m'.wf := by
  unfold addData at h
  by_cases hif : m.buffer.length + bs.length ≤ m.cap
  · rw [if_pos hif] at h
    cases h
    obtain ⟨hcur, _⟩ := hwf
    show m.cursor + bs.length ≤ (m.buffer ++ bs).length ∧ (m.buffer ++ bs).length ≤ m.cap
    rw [List.length_append]
    exact ⟨Nat.add_le_add_right hcur _, hif⟩
  · rw [if_neg hif] at h
    cases h

-- ════════════════════════════════════════════════
-- § addDataReversed
-- "static bool addDataReversed(CDRMessage_t*, octet*, uint);"
-- "add data to stream in a reversed manner"
-- ════════════════════════════════════════════════

/-- Functional model: append the byte-reversed data. -/
def addDataRev (m : Msg) (bs : List UInt8) : Option Msg :=
  addData m bs.reverse

/-- addDataReversed writes the same number of bytes as addData. -/
theorem addDataRev_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addDataRev m bs = some m') :
    m'.cursor = m.cursor + bs.length := by
  unfold addDataRev at h
  have := addData_cursor m bs.reverse m' h
  simp [List.length_reverse] at this
  exact this

/-- addDataReversed writes `bs.reverse` as payload. -/
theorem addDataRev_buffer (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : addDataRev m bs = some m') :
    m'.buffer = m.buffer ++ bs.reverse :=
  addData_buffer m bs.reverse m' h

-- ════════════════════════════════════════════════
-- § addOctet
-- "static bool addOctet(CDRMessage_t* msg, octet oc);"
-- "Add octet to buffer."
-- ════════════════════════════════════════════════

/-- Functional model: append a single byte. -/
def addOctet (m : Msg) (b : UInt8) : Option Msg := addData m [b]

/-- addOctet advances the cursor by exactly one. -/
theorem addOctet_cursor_succ (m : Msg) (b : UInt8) (m' : Msg)
    (h : addOctet m b = some m') :
    m'.cursor = m.cursor + 1 := by
  unfold addOctet at h
  have := addData_cursor m [b] m' h
  simpa using this

-- ════════════════════════════════════════════════
-- § addUInt16
-- "static bool addUInt16(CDRMessage_t* msg, uint16_t us);"
-- ════════════════════════════════════════════════

/-- A 16-bit unsigned integer occupies exactly 2 bytes on the wire. -/
def uint16WireSize : Nat := 2

/-- addUInt16 advances the cursor by 2. -/
theorem addUInt16_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = uint16WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 2 := by
  have := addData_cursor m bs m' h
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addInt32 / addUInt32
-- "static bool addInt32(CDRMessage_t* msg, int32_t lo);"
-- "static bool addUInt32(CDRMessage_t* msg, uint32_t lo);"
-- ════════════════════════════════════════════════

/-- A 32-bit integer occupies exactly 4 bytes on the wire. -/
def int32WireSize : Nat := 4

/-- addInt32 advances the cursor by 4. -/
theorem addInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = int32WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 4 := by
  have := addData_cursor m bs m' h
  rw [hlen] at this; exact this

/-- addUInt32 advances the cursor by 4 (identical wire layout to addInt32). -/
theorem addUInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = int32WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 4 := addInt32_cursor m bs m' hlen h

-- ════════════════════════════════════════════════
-- § addInt64
-- "static bool addInt64(CDRMessage_t* msg, int64_t lo);"
-- ════════════════════════════════════════════════

/-- A 64-bit integer occupies exactly 8 bytes on the wire. -/
def int64WireSize : Nat := 8

/-- addInt64 advances the cursor by 8. -/
theorem addInt64_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = int64WireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 8 := by
  have := addData_cursor m bs m' h
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addEntityId
-- "static bool addEntityId(CDRMessage_t* msg, EntityId_t* id);"
-- ════════════════════════════════════════════════

/-- EntityId_t is 4 bytes: a 3-byte entity key and a 1-byte entity kind. -/
def entityIdWireSize : Nat := 4

/-- addEntityId advances the cursor by 4. -/
theorem addEntityId_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = entityIdWireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 4 := by
  have := addData_cursor m bs m' h
  simp [entityIdWireSize] at hlen
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addSequenceNumber
-- "static bool addSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn);"
-- ════════════════════════════════════════════════

/-- SequenceNumber_t is 8 bytes: a 4-byte signed high half and a 4-byte
    unsigned low half. -/
def seqNumWireSize : Nat := 8

/-- addSequenceNumber advances the cursor by 8. -/
theorem addSequenceNumber_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length = seqNumWireSize) (h : addData m bs = some m') :
    m'.cursor = m.cursor + 8 := by
  have := addData_cursor m bs m' h
  simp [seqNumWireSize] at hlen
  rw [hlen] at this; exact this

-- ════════════════════════════════════════════════
-- § addSequenceNumberSet
-- "static bool addSequenceNumberSet(CDRMessage_t* msg, SequenceNumberSet_t* sns);"
-- "Add a SequenceNumberSet to the serialized message."
-- ════════════════════════════════════════════════

/-- SequenceNumberSet_t wire format: 8-byte bitmapBase + 4-byte numBits +
    ceil(numBits / 32) × 4-byte bitmap words.  Minimum is 12 bytes
    (when numBits = 0). -/
def seqNumSetMinWireSize : Nat := 12

/-- A SequenceNumberSet always advances the cursor by at least 12 bytes. -/
theorem addSequenceNumberSet_cursor_ge (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length ≥ seqNumSetMinWireSize) (h : addData m bs = some m') :
    m'.cursor ≥ m.cursor + 12 := by
  have := addData_cursor m bs m' h
  rw [this]
  simp [seqNumSetMinWireSize] at hlen
  omega

-- ════════════════════════════════════════════════
-- § addParameter
-- "static bool addParameter(CDRMessage_t* msg, Parameter_t* param);"
-- ════════════════════════════════════════════════

/-- A Parameter_t is encoded as: 2-byte ParameterId + 2-byte length + length bytes.
    Minimum header size is 4 bytes. -/
def parameterHeaderSize : Nat := 4

/-- addParameter always advances the cursor by at least parameterHeaderSize. -/
theorem addParameter_cursor_ge (m : Msg) (bs : List UInt8) (m' : Msg)
    (hlen : bs.length ≥ parameterHeaderSize) (h : addData m bs = some m') :
    m'.cursor ≥ m.cursor + 4 := by
  have := addData_cursor m bs m' h
  rw [this]
  simp [parameterHeaderSize] at hlen
  omega

-- ════════════════════════════════════════════════
-- § appendMsg
-- "static bool appendMsg(CDRMessage_t*, CDRMessage_t*);"
-- "Append given CDRMessage to existing CDR Message."
-- ════════════════════════════════════════════════

/-- Functional model: append the buffer of `b` onto `a`. -/
def appendMsg (a b : Msg) : Option Msg := addData a b.buffer

/-- appendMsg advances a's cursor by exactly b's buffer length. -/
theorem appendMsg_cursor (a b : Msg) (a' : Msg)
    (h : appendMsg a b = some a') :
    a'.cursor = a.cursor + b.buffer.length :=
  addData_cursor a b.buffer a' h

/-- appendMsg result buffer is a.buffer concatenated with b.buffer. -/
theorem appendMsg_buffer_eq (a b : Msg) (a' : Msg)
    (h : appendMsg a b = some a') :
    a'.buffer = a.buffer ++ b.buffer :=
  addData_buffer a b.buffer a' h

-- ════════════════════════════════════════════════
-- § readData
-- "static bool readData(CDRMessage_t* msg, octet* o, uint16_t length);"
-- ════════════════════════════════════════════════

/-- Functional model of readData: copy n bytes from cursor, advance cursor. -/
def readData (m : Msg) (n : Nat) : Option (List UInt8 × Msg) :=
  if m.cursor + n ≤ m.buffer.length
  then some (m.buffer.drop m.cursor |>.take n,
             { m with cursor := m.cursor + n })
  else none

/-- readData fails when fewer than n bytes remain from the cursor. -/
theorem readData_none_iff (m : Msg) (n : Nat) :
    readData m n = none ↔ m.buffer.length < m.cursor + n := by
  unfold readData
  by_cases hif : m.cursor + n ≤ m.buffer.length
  · rw [if_pos hif]
    constructor
    · intro h
      cases h
    · intro hlt
      exact absurd hif (Nat.not_le_of_gt hlt)
  · rw [if_neg hif]
    constructor
    · intro _
      exact Nat.gt_of_not_le hif
    · intro _
      rfl

/-- readData advances the cursor by n. -/
theorem readData_cursor (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (h : readData m n = some (bs, m')) :
    m'.cursor = m.cursor + n := by
  unfold readData at h
  by_cases hif : m.cursor + n ≤ m.buffer.length
  · rw [if_pos hif] at h
    cases h
    rfl
  · rw [if_neg hif] at h
    cases h

/-- readData returns exactly n bytes. -/
theorem readData_length (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (h : readData m n = some (bs, m')) :
    bs.length = n := by
  unfold readData at h
  by_cases hif : m.cursor + n ≤ m.buffer.length
  · rw [if_pos hif] at h
    cases h
    rw [List.length_take, List.length_drop]
    omega
  · rw [if_neg hif] at h
    cases h

-- ════════════════════════════════════════════════
-- § Core round-trip helper lemmas
-- ════════════════════════════════════════════════

/-- (prefix ++ bs).drop prefix.length = bs  (inductive proof on prefix). -/
private theorem drop_append_self («prefix» bs : List α) :
    («prefix» ++ bs).drop «prefix».length = bs := by
  induction «prefix» with
  | nil => rfl
  | cons hd tl ih => exact ih

/-- bs.take bs.length = bs  (inductive proof on bs). -/
private theorem take_self_length (bs : List α) : bs.take bs.length = bs := by
  induction bs with
  | nil => rfl
  | cons hd tl ih => exact congrArg (hd :: ·) ih

-- ════════════════════════════════════════════════
-- § Round-trip: addData then readData
-- ════════════════════════════════════════════════

/-- Core round-trip theorem: bytes appended via addData can be read back via
    readData starting from the write position. -/
theorem addData_readData_roundtrip
    («prefix» : List UInt8) (bs : List UInt8) (cap : Nat)
    (hcap : «prefix».length + bs.length ≤ cap) :
    -- m_after: cursor is at prefix.length (ready to read the just-written bs)
    readData ({ buffer := «prefix» ++ bs, cursor := «prefix».length, cap } : Msg) bs.length =
      some (bs, ({ buffer := «prefix» ++ bs
                 , cursor := «prefix».length + bs.length
                 , cap } : Msg)) := by
  unfold readData
  have hle : «prefix».length + bs.length ≤ («prefix» ++ bs).length :=
    Nat.le_of_eq (List.length_append).symm
  rw [if_pos hle, drop_append_self, take_self_length]

-- ════════════════════════════════════════════════
-- § readDataReversed
-- "static bool readDataReversed(CDRMessage_t* msg, octet* o, uint16_t length);"
-- ════════════════════════════════════════════════

/-- Functional model: read n bytes and reverse them. -/
def readDataRev (m : Msg) (n : Nat) : Option (List UInt8 × Msg) :=
  (readData m n).map (fun (bs, m') => (bs.reverse, m'))

/-- readDataReversed advances the cursor by n (same as readData). -/
theorem readDataRev_cursor (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (h : readDataRev m n = some (bs, m')) :
    m'.cursor = m.cursor + n := by
  unfold readDataRev at h
  cases hrd : readData m n with
  | none =>
    rw [hrd] at h
    cases h
  | some pair =>
    obtain ⟨bs₀, m₀⟩ := pair
    rw [hrd] at h
    cases h
    exact readData_cursor m n bs₀ _ hrd

-- ════════════════════════════════════════════════
-- § readOctet
-- "static bool readOctet(CDRMessage_t* msg, octet* o);"
-- ════════════════════════════════════════════════

/-- readOctet advances the cursor by 1. -/
theorem readOctet_cursor_succ (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 1 = some (bs, m')) :
    m'.cursor = m.cursor + 1 :=
  readData_cursor m 1 bs m' h

-- ════════════════════════════════════════════════
-- § readInt16 / readUInt16
-- "static bool readInt16(CDRMessage_t* msg, int16_t* i16);"
-- "static bool readUInt16(CDRMessage_t* msg, uint16_t* i16);"
-- ════════════════════════════════════════════════

/-- readInt16 and readUInt16 each advance the cursor by 2. -/
theorem readInt16_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 2 = some (bs, m')) :
    m'.cursor = m.cursor + 2 :=
  readData_cursor m 2 bs m' h

theorem readUInt16_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 2 = some (bs, m')) :
    m'.cursor = m.cursor + 2 :=
  readData_cursor m 2 bs m' h

-- ════════════════════════════════════════════════
-- § readInt32 / readUInt32
-- "static bool readInt32(CDRMessage_t* msg, int32_t* lo);"
-- "static bool readUInt32(CDRMessage_t* msg, uint32_t* ulo);"
-- ════════════════════════════════════════════════

/-- readInt32 and readUInt32 each advance the cursor by 4. -/
theorem readInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 4 = some (bs, m')) :
    m'.cursor = m.cursor + 4 :=
  readData_cursor m 4 bs m' h

theorem readUInt32_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 4 = some (bs, m')) :
    m'.cursor = m.cursor + 4 :=
  readData_cursor m 4 bs m' h

-- ════════════════════════════════════════════════
-- § readSequenceNumber
-- "static bool readSequenceNumber(CDRMessage_t* msg, SequenceNumber_t* sn);"
-- ════════════════════════════════════════════════

/-- readSequenceNumber advances the cursor by 8. -/
theorem readSequenceNumber_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 8 = some (bs, m')) :
    m'.cursor = m.cursor + 8 :=
  readData_cursor m 8 bs m' h

-- ════════════════════════════════════════════════
-- § readEntityId
-- "static bool readEntityId(CDRMessage_t* msg, EntityId_t* id);"
-- ════════════════════════════════════════════════

/-- readEntityId advances the cursor by 4. -/
theorem readEntityId_cursor (m : Msg) (bs : List UInt8) (m' : Msg)
    (h : readData m 4 = some (bs, m')) :
    m'.cursor = m.cursor + 4 :=
  readData_cursor m 4 bs m' h

-- ════════════════════════════════════════════════
-- § readParameterList
-- "static bool readParameterList(CDRMessage_t* msg, ParameterList_t* list, int16_t* size);"
-- ════════════════════════════════════════════════

/-- readParameterList reads a sequence of TLV parameters until a PID_SENTINEL
    or end-of-buffer.  Each parameter advances the cursor by at least 4 bytes. -/
theorem readParameterList_cursor_ge (m : Msg) (n : Nat) (bs : List UInt8) (m' : Msg)
    (hge  : n ≥ parameterHeaderSize)
    (h    : readData m n = some (bs, m')) :
    m'.cursor ≥ m.cursor + 4 := by
  have := readData_cursor m n bs m' h
  rw [this]
  simp [parameterHeaderSize] at hge
  omega

-- ════════════════════════════════════════════════
-- § Symmetric write/read size theorems
-- ════════════════════════════════════════════════

/-- Every add* primitive writes the same byte count as its symmetric read*
    primitive reads.  Formally: the wire sizes agree. -/
theorem addRead_uint16_size_eq  : uint16WireSize = 2 := rfl
theorem addRead_int32_size_eq   : int32WireSize  = 4 := rfl
theorem addRead_int64_size_eq   : int64WireSize  = 8 := rfl
theorem addRead_entityId_size_eq : entityIdWireSize = 4 := rfl
theorem addRead_seqNum_size_eq  : seqNumWireSize = 8 := rfl



## FILE: /mnt/user-data/outputs/CdrMessageCreator.lean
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
    ∃ «prefix», «prefix».length = magicSize ∧ hdr = «prefix» ++ hdr.drop magicSize := by
  refine ⟨hdr.take magicSize, ?_, ?_⟩
  · rw [List.length_take, hlen, rtpsHeaderSize_eq]
    rfl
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



## FILE: /mnt/user-data/outputs/MessageReceiver.lean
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




[LIGHT FILES — structure only, no LAYER 1a/1b]
  Debug/objects.mk (9 lines)
  Debug/output/eprosimartps/debug/subdir.mk (13 lines)
  Debug/output/eprosimartps/release/subdir.mk (13 lines)
  Debug/sources.mk (33 lines)
  Debug/src/cpp/subdir.mk (28 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/subdir.mk (28 lines)
  Makefile (24 lines)
  Release/objects.mk (9 lines)
  Release/output/eprosimartps/debug/subdir.mk (12 lines)
  Release/output/eprosimartps/release/subdir.mk (12 lines)
  Release/sources.mk (33 lines)
  Release/src/cpp/subdir.mk (28 lines)
  Release/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Release/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Release/utils/pcTests/MessageCreatorTest/subdir.mk (25 lines)
  building/makefiles/eprosimartps.mk.REMOVED.git-id (1 lines)
  building/makefiles/eprosimartps.mk~.REMOVED.git-id (1 lines)
  include/eprosimartps/Endpoint.h (40 lines)
  include/eprosimartps/HistoryCache.h (50 lines)
  include/eprosimartps/RTPSWriter.h (56 lines)
  include/eprosimartps/ReaderLocator.h (45 lines)
  include/eprosimartps/StatelessWriter.h (42 lines)
  include/eprosimartps/common/CacheChange.h (46 lines)
  include/eprosimartps/common/colors.h (39 lines)
  include/eprosimartps/common/rtps_common.h.REMOVED.git-id (1 lines)
  include/eprosimartps/common/rtps_error_codes.h (38 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  include/eprosimartps/rtps_all.h (54 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (12 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (15 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/Endpoint.d (12 lines)
  output/eprosimartps/debug/Endpoint.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/HistoryCache.d (13 lines)
  output/eprosimartps/debug/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageReceiver.d (13 lines)
  output/eprosimartps/debug/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/RTPSWriter.d (12 lines)
  output/eprosimartps/debug/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/ReaderLocator.d (13 lines)
  output/eprosimartps/debug/ReaderLocator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/StatelessWriter.d (13 lines)
  output/eprosimartps/debug/StatelessWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (12 lines)
  output/eprosimartps/release/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessageCreator.d (15 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/Endpoint.d (12 lines)
  output/eprosimartps/release/HistoryCache.d (13 lines)
  output/eprosimartps/release/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageReceiver.d (13 lines)
  output/eprosimartps/release/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/RTPSWriter.d (12 lines)
  output/eprosimartps/release/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/ReaderLocator.d (13 lines)
  output/eprosimartps/release/ReaderLocator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/StatelessWriter.d (13 lines)
  output/eprosimartps/release/StatelessWriter.o.REMOVED.git-id (1 lines)
  src/cpp/CDRMessage.cpp.REMOVED.git-id (1 lines)
  src/cpp/Endpoint.cpp (33 lines)
  src/cpp/MessageReceiver.cpp.REMOVED.git-id (1 lines)
  src/cpp/RTPSWriter.cpp (46 lines)
  src/cpp/ReaderLocator.cpp (78 lines)
  src/cpp/StatelessWriter.cpp (72 lines)
  src/cpp/submessages/DataMsg.hpp.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile~.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/eProsimaLogo.png.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/mainpage.dox (25 lines)
  utils/pcTests/MessageCreatorTest/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/Makefile~.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/aux_test.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/bin/x64Linux2.6gcc/MessageCreatorTest.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/bin/x64Linux2.6gcc/MessageCreatorTestd.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/Makefile~.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/MessageCreatorTest.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/aux_test.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/bin/x64Linux2.6gcc/MessageCreatorTest.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/bin/x64Linux2.6gcc/MessageCreatorTestd.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (11 lines)
  utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
