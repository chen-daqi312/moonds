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