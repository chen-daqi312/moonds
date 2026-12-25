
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




## FILE: /mnt/user-data/outputs/CdrMessageBuffer.lean
/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessage.h
Byte-level model of the CDR message buffer used by the RTPS layer: initialisation,
bounded appends, endianness-aware integer encoding, entity ids, sequence numbers,
sequence-number sets, and the matching cursor-based readers.

## Source semantics
* `initCDRMsg(msg, size)` empties the buffer, sets `pos = length = 0` and `max_size = size`;
  it does NOT touch `msg_endian`. The one-argument form uses `RTPSMESSAGE_MAX_SIZE = 2048`.
* `addData` succeeds iff `pos + n ≤ max_size`; on failure the message is unchanged.
  On success the bytes are appended and `pos` advances by `n`.
* `addOctet` / `addUInt16` ignore the result of `addData` and always report `true`.
* `addUInt16` copies natively when `msg_endian` equals the host endianness, otherwise it
  writes the two bytes swapped with two one-byte `addData` calls, so a near-full buffer can
  receive only the first byte. In both paths the resulting bytes are the `msg_endian` encoding.
* `addDataReversed` appends the bytes in reverse order; `appendMsg(a, b)` is `addData(a, b.buffer)`.
* `addEntityId` uses the strict guard `pos + 4 ≥ max_size → fail`, one byte stricter than
  `addData`, and copies the four id octets verbatim regardless of endianness.
* `addSequenceNumber` writes `high` (int32) then `low` (uint32): 8 bytes.
* `addSequenceNumberSet` writes the 64-bit bitmap base (8 bytes) followed by the bitmap
  tail; the bitmap tail is unfinished in the reference (TODO), so it is kept abstract.
* Readers fail (return `false`) iff fewer bytes than needed remain after `pos`,
  and otherwise decode in `msg_endian` and advance `pos`.

## Form template identifiers
CDRMessage_t → Msg; CDRMessage_t::buffer → Msg.buffer; pos → Msg.pos; max_size → Msg.maxSize;
msg_endian → Msg.endian; Endianness_t{BIGEND,LITTLEEND} → Endian{big,little};
CDRMessage::initCDRMsg → initCDRMsg / initCDRMsgDefault; addData → addData;
addDataReversed → addDataReversed; addOctet → addOctet; appendMsg → appendMsg;
addUInt16 → addUInt16 (host parameter); addUInt32/addInt32 → encU32 / toU32;
addEntityId → addEntityId; EntityId_t → EntityId; SequenceNumber_t → SeqNum;
addSequenceNumber → encSeqNum; SequenceNumberSet_t → SNSet; addSequenceNumberSet → encSNSet;
readOctet → readOctet; readUInt16 → readUInt16; readUInt32 → readUInt32; readInt32 → readInt32;
readData → readData; readDataReversed → readDataReversed; readSequenceNumber → readSeqNum.
-/

namespace MoonDDS.CdrMessageBuffer

-- § Types and constants

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

abbrev Octet := Nat

def RTPSMESSAGE_MAX_SIZE : Nat := 2048

structure Msg where
  buffer : List Octet
  pos : Nat
  maxSize : Nat
  endian : Endian

/-- A freshly constructed `CDRMessage_t`. -/
def Msg.fresh : Msg := { buffer := [], pos := 0, maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buffer := [], pos := 0, maxSize := size }

def initCDRMsgDefault (m : Msg) : Msg := initCDRMsg m RTPSMESSAGE_MAX_SIZE

def addData (m : Msg) (d : List Octet) : Bool × Msg :=
  if m.pos + d.length ≤ m.maxSize then
    (true, { m with buffer := m.buffer ++ d, pos := m.pos + d.length })
  else (false, m)

def addDataReversed (m : Msg) (d : List Octet) : Bool × Msg := addData m d.reverse

def addOctet (m : Msg) (o : Octet) : Bool × Msg := (true, (addData m [o]).2)

def appendMsg (first second : Msg) : Bool × Msg := addData first second.buffer

def encU16 : Endian → Nat → List Octet
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

def encU32 : Endian → Nat → List Octet
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- `addUInt16`: native copy when `msg_endian = host`, else two swapped one-byte writes. -/
def addUInt16 (host : Endian) (m : Msg) (n : Nat) : Bool × Msg :=
  if m.endian = host then (true, (addData m (encU16 m.endian n)).2)
  else
    match encU16 m.endian n with
    | [b0, b1] => (true, (addData (addData m [b0]).2 [b1]).2)
    | _ => (true, m)

/-- Two's-complement bit pattern of an `int32`. -/
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def fromU32 (u : Nat) : Int := if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

structure EntityId where
  key0 : Octet
  key1 : Octet
  key2 : Octet
  kind : Octet

def EntityId.bytes (id : EntityId) : List Octet := [id.key0, id.key1, id.key2, id.kind]

def addEntityId (m : Msg) (id : EntityId) : Bool × Msg :=
  if m.pos + 4 ≥ m.maxSize then (false, m)
  else (true, { m with buffer := m.buffer ++ id.bytes, pos := m.pos + 4 })

structure SeqNum where
  high : Int
  low : Nat

def encSeqNum (e : Endian) (s : SeqNum) : List Octet := encU32 e (toU32 s.high) ++ encU32 e s.low

structure SNSet where
  base : SeqNum
  bitmapTail : List Octet

def encSNSet (e : Endian) (s : SNSet) : List Octet := encSeqNum e s.base ++ s.bitmapTail

def readOctet (buf : List Octet) (pos : Nat) : Option (Octet × Nat) :=
  match buf.drop pos with
  | b :: _ => some (b, pos + 1)
  | [] => none

def decU16 : Endian → Octet → Octet → Nat
  | .big, b0, b1 => b0 * 256 + b1
  | .little, b0, b1 => b1 * 256 + b0

def readUInt16 (buf : List Octet) (pos : Nat) (e : Endian) : Option (Nat × Nat) :=
  match buf.drop pos with
  | b0 :: b1 :: _ => some (decU16 e b0 b1, pos + 2)
  | _ => none

def decU32 : Endian → Octet → Octet → Octet → Octet → Nat
  | .big, b0, b1, b2, b3 => ((b0 * 256 + b1) * 256 + b2) * 256 + b3
  | .little, b0, b1, b2, b3 => ((b3 * 256 + b2) * 256 + b1) * 256 + b0

def readUInt32 (buf : List Octet) (pos : Nat) (e : Endian) : Option (Nat × Nat) :=
  match buf.drop pos with
  | b0 :: b1 :: b2 :: b3 :: _ => some (decU32 e b0 b1 b2 b3, pos + 4)
  | _ => none

def readInt32 (buf : List Octet) (pos : Nat) (e : Endian) : Option (Int × Nat) :=
  (readUInt32 buf pos e).map fun p => (fromU32 p.1, p.2)

def readData (buf : List Octet) (pos len : Nat) : Option (List Octet × Nat) :=
  if pos + len ≤ buf.length then some ((buf.drop pos).take len, pos + len) else none

def readDataReversed (buf : List Octet) (pos len : Nat) : Option (List Octet × Nat) :=
  (readData buf pos len).map fun p => (p.1.reverse, p.2)

-- § Initialisation

/-- `initCDRMsg(msg,size)` empties the buffer, rewinds the cursor and sets the capacity. -/
theorem initCDRMsg_resets (m : Msg) (s : Nat) :
    (initCDRMsg m s).buffer = [] ∧ (initCDRMsg m s).pos = 0 ∧ (initCDRMsg m s).maxSize = s :=
  ⟨rfl, rfl, rfl⟩

/-- `initCDRMsg` does not touch `msg_endian`. -/
theorem initCDRMsg_keeps_endian (m : Msg) (s : Nat) : (initCDRMsg m s).endian = m.endian := rfl

/-- The default initialisation uses `RTPSMESSAGE_MAX_SIZE = 2048`. -/
theorem initCDRMsgDefault_capacity (m : Msg) : (initCDRMsgDefault m).maxSize = 2048 := rfl

/-- A fresh `CDRMessage_t` is big-endian, empty, at position 0. -/
theorem fresh_is_big_empty :
    Msg.fresh.endian = .big ∧ Msg.fresh.buffer = [] ∧ Msg.fresh.pos = 0 := ⟨rfl, rfl, rfl⟩

-- § Bounded append

/-- `addData` succeeds exactly when `pos + n ≤ max_size`. -/
theorem addData_ok_iff (m : Msg) (d : List Octet) :
    (addData m d).1 = true ↔ m.pos + d.length ≤ m.maxSize := by
  unfold addData; split <;> simp_all

/-- On failure `addData` leaves the message unchanged. -/
theorem addData_fail_unchanged (m : Msg) (d : List Octet) (h : ¬ m.pos + d.length ≤ m.maxSize) :
    (addData m d).2 = m := by
  unfold addData; simp [h]

/-- On success `addData` appends the bytes and advances `pos` by their count. -/
theorem addData_ok_appends (m : Msg) (d : List Octet) (h : m.pos + d.length ≤ m.maxSize) :
    (addData m d).2.buffer = m.buffer ++ d ∧ (addData m d).2.pos = m.pos + d.length := by
  unfold addData; simp [h]

/-- `addData` never changes capacity or endianness. -/
theorem addData_keeps_cap_endian (m : Msg) (d : List Octet) :
    (addData m d).2.maxSize = m.maxSize ∧ (addData m d).2.endian = m.endian := by
  unfold addData; split <;> simp

/-- The writer invariant `pos = length` is preserved by `addData`. -/
theorem addData_writer_inv (m : Msg) (d : List Octet) (h : m.pos = m.buffer.length) :
    (addData m d).2.pos = (addData m d).2.buffer.length := by
  unfold addData; split <;> simp [h]

/-- `addData` never pushes `pos` beyond `max_size`. -/
theorem addData_pos_le_cap (m : Msg) (d : List Octet) (h : m.pos ≤ m.maxSize) :
    (addData m d).2.pos ≤ (addData m d).2.maxSize := by
  unfold addData; split <;> simp_all

/-- `addDataReversed` appends the bytes in reverse order. -/
theorem addDataReversed_appends (m : Msg) (d : List Octet) (h : m.pos + d.length ≤ m.maxSize) :
    (addDataReversed m d).2.buffer = m.buffer ++ d.reverse := by
  unfold addDataReversed addData; simp [h]

/-- `appendMsg(a,b)` is exactly `addData(a, b.buffer)`. -/
theorem appendMsg_eq_addData (a b : Msg) : appendMsg a b = addData a b.buffer := rfl

-- § addOctet

/-- `addOctet` always reports success. -/
theorem addOctet_always_true (m : Msg) (o : Octet) : (addOctet m o).1 = true := rfl

/-- ... even when the byte did not fit, in which case nothing was written. -/
theorem addOctet_silent_overflow (m : Msg) (o : Octet) (h : m.maxSize ≤ m.pos) :
    (addOctet m o).2 = m := by
  have hn : ¬ (m.pos + [o].length ≤ m.maxSize) := by simp; omega
  simp only [addOctet, addData, if_neg hn]

-- § Endian encodings

/-- A uint16 encodes to two bytes. -/
theorem encU16_length (e : Endian) (n : Nat) : (encU16 e n).length = 2 := by cases e <;> rfl

/-- A uint32 encodes to four bytes. -/
theorem encU32_length (e : Endian) (n : Nat) : (encU32 e n).length = 4 := by cases e <;> rfl

/-- Little-endian bytes are the big-endian bytes reversed (uint16). -/
theorem encU16_little_reverse (n : Nat) : encU16 .little n = (encU16 .big n).reverse := rfl

/-- Little-endian bytes are the big-endian bytes reversed (uint32). -/
theorem encU32_little_reverse (n : Nat) : encU32 .little n = (encU32 .big n).reverse := rfl

/-- Every encoded byte is an octet. -/
theorem encU32_octets (e : Endian) (n : Nat) : ∀ b ∈ encU32 e n, b < 256 := by
  intro b hb
  cases e <;> simp [encU32] at hb <;> rcases hb with h | h | h | h <;> subst h <;> exact Nat.mod_lt _ (by decide)

/-- `addUInt16` always reports success. -/
theorem addUInt16_always_true (host : Endian) (m : Msg) (n : Nat) : (addUInt16 host m n).1 = true := by
  unfold addUInt16; split
  · rfl
  · split <;> rfl

/-- Two successive one-byte writes with room for both append both bytes. -/
theorem addData_two (m : Msg) (a b : Octet) (h : m.pos + 2 ≤ m.maxSize) :
    (addData (addData m [a]).2 [b]).2.buffer = m.buffer ++ [a, b] := by
  have h1 : m.pos + [a].length ≤ m.maxSize := by simp; omega
  obtain ⟨hb1, hp1⟩ := addData_ok_appends m [a] h1
  have hc := (addData_keeps_cap_endian m [a]).1
  have h2 : (addData m [a]).2.pos + [b].length ≤ (addData m [a]).2.maxSize := by
    rw [hp1, hc]; simp; omega
  rw [(addData_ok_appends _ [b] h2).1, hb1]; simp

/-- When the two bytes fit, both `addUInt16` paths append the `msg_endian` encoding. -/
theorem addUInt16_bytes (host : Endian) (m : Msg) (n : Nat) (h : m.pos + 2 ≤ m.maxSize) :
    (addUInt16 host m n).2.buffer = m.buffer ++ encU16 m.endian n := by
  unfold addUInt16
  split
  · unfold addData; simp [encU16_length, h]
  · cases he : m.endian <;> simp only [encU16] <;> exact addData_two _ _ _ h

/-- On the swapped path a buffer with room for one byte receives only the first byte. -/
theorem addUInt16_partial_write (m : Msg) (n : Nat)
    (hb : m.endian = .big) (h1 : m.pos + 1 = m.maxSize) :
    (addUInt16 .little m n).2.buffer = m.buffer ++ [n / 256 % 256] := by
  have hne : m.endian ≠ Endian.little := by rw [hb]; decide
  unfold addUInt16
  rw [if_neg hne]
  simp only [hb, encU16]
  have h1' : m.pos + [n / 256 % 256].length ≤ m.maxSize := by simp; omega
  obtain ⟨hb1, hp1⟩ := addData_ok_appends m _ h1'
  have hc := (addData_keeps_cap_endian m [n / 256 % 256]).1
  have h2 : ¬ ((addData m [n / 256 % 256]).2.pos + [n % 256].length
      ≤ (addData m [n / 256 % 256]).2.maxSize) := by rw [hp1, hc]; simp; omega
  rw [addData_fail_unchanged _ _ h2, hb1]

-- § Entity ids

/-- `addEntityId` succeeds iff `pos + 4 < max_size` (strict guard). -/
theorem addEntityId_ok_iff (m : Msg) (id : EntityId) :
    (addEntityId m id).1 = true ↔ m.pos + 4 < m.maxSize := by
  unfold addEntityId; by_cases hc : m.pos + 4 ≥ m.maxSize <;> simp [hc] <;> omega

/-- The strict guard rejects an id that `addData` would still accept. -/
theorem addEntityId_stricter_than_addData (m : Msg) (id : EntityId) (h : m.pos + 4 = m.maxSize) :
    (addData m id.bytes).1 = true ∧ (addEntityId m id).1 = false := by
  constructor
  · rw [addData_ok_iff]; simp [EntityId.bytes]; omega
  · unfold addEntityId; rw [if_pos (by omega)]

/-- Entity id octets are copied verbatim, independent of endianness. -/
theorem addEntityId_endian_free (m : Msg) (id : EntityId) (e₁ e₂ : Endian) :
    (addEntityId { m with endian := e₁ } id).2.buffer = (addEntityId { m with endian := e₂ } id).2.buffer := by
  unfold addEntityId; split <;> simp_all

-- § Sequence numbers and sets

/-- A sequence number serialises to 8 bytes. -/
theorem encSeqNum_length (e : Endian) (s : SeqNum) : (encSeqNum e s).length = 8 := by
  simp [encSeqNum, encU32_length]

/-- The high word is written before the low word. -/
theorem encSeqNum_high_first (e : Endian) (s : SeqNum) :
    (encSeqNum e s).take 4 = encU32 e (toU32 s.high) := by
  simp [encSeqNum, encU32_length]

/-- A sequence-number set serialises to the 8-byte base followed by its bitmap tail. -/
theorem encSNSet_length (e : Endian) (s : SNSet) :
    (encSNSet e s).length = 8 + s.bitmapTail.length := by
  simp [encSNSet, encSeqNum_length]

-- § Readers

/-- `readOctet` fails when no byte remains after `pos`. -/
theorem readOctet_none (buf : List Octet) (pos : Nat) (h : buf.length ≤ pos) :
    readOctet buf pos = none := by
  simp [readOctet, List.drop_eq_nil_of_le h]

/-- `readOctet` returns the byte just written and advances by one. -/
theorem readOctet_after_add (bs rest : List Octet) (o : Octet) :
    readOctet (bs ++ o :: rest) bs.length = some (o, bs.length + 1) := by
  simp [readOctet]

/-- `readUInt16` fails when fewer than 2 bytes remain. -/
theorem readUInt16_none (buf : List Octet) (pos : Nat) (e : Endian) (h : buf.length < pos + 2) :
    readUInt16 buf pos e = none := by
  have h2 : (buf.drop pos).length < 2 := by rw [List.length_drop]; omega
  unfold readUInt16
  revert h2
  cases buf.drop pos with
  | nil => intro _; rfl
  | cons a t =>
    cases t with
    | nil => intro _; rfl
    | cons b t => intro h2; exact absurd h2 (by simp)

/-- Reading back an encoded uint16 in the same endianness gives the value. -/
theorem readUInt16_roundtrip (bs rest : List Octet) (e : Endian) (n : Nat) (h : n < 65536) :
    readUInt16 (bs ++ encU16 e n ++ rest) bs.length e = some (n, bs.length + 2) := by
  cases e <;> simp [readUInt16, encU16, decU16] <;> omega

/-- Reading back an encoded uint32 in the same endianness gives the value. -/
theorem readUInt32_roundtrip (bs rest : List Octet) (e : Endian) (n : Nat) (h : n < 4294967296) :
    readUInt32 (bs ++ encU32 e n ++ rest) bs.length e = some (n, bs.length + 4) := by
  cases e <;> simp [readUInt32, encU32, decU32] <;> omega

/-- The int32 bit pattern round-trips for every int32 value. -/
theorem fromU32_toU32 (x : Int) (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    fromU32 (toU32 x) = x := by
  have h0 : 0 ≤ x % 4294967296 := Int.emod_nonneg _ (by decide)
  have hc : ((x % 4294967296).toNat : Int) = x % 4294967296 := Int.toNat_of_nonneg h0
  unfold fromU32 toU32
  split <;> omega

/-- The int32 bit pattern is a uint32. -/
theorem toU32_lt (x : Int) : toU32 x < 4294967296 := by
  have h0 : 0 ≤ x % 4294967296 := Int.emod_nonneg _ (by decide)
  have h1 : x % 4294967296 < 4294967296 := Int.emod_lt_of_pos _ (by decide)
  have hc : ((x % 4294967296).toNat : Int) = x % 4294967296 := Int.toNat_of_nonneg h0
  unfold toU32; omega

/-- Reading back an encoded int32 gives the value. -/
theorem readInt32_roundtrip (bs rest : List Octet) (e : Endian) (x : Int)
    (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    readInt32 (bs ++ encU32 e (toU32 x) ++ rest) bs.length e = some (x, bs.length + 4) := by
  unfold readInt32
  rw [readUInt32_roundtrip _ _ _ _ (toU32_lt x)]
  simp [fromU32_toU32 x h1 h2]

/-- `readData` fails when fewer than `len` bytes remain. -/
theorem readData_none (buf : List Octet) (pos len : Nat) (h : buf.length < pos + len) :
    readData buf pos len = none := by
  unfold readData; simp; omega

/-- `readData` returns exactly the bytes written. -/
theorem readData_roundtrip (bs d rest : List Octet) :
    readData (bs ++ d ++ rest) bs.length d.length = some (d, bs.length + d.length) := by
  unfold readData
  simp

/-- `readDataReversed` undoes `addDataReversed`. -/
theorem readDataReversed_roundtrip (bs d rest : List Octet) :
    readDataReversed (bs ++ d.reverse ++ rest) bs.length d.length = some (d, bs.length + d.length) := by
  have := readData_roundtrip bs d.reverse rest
  simp only [List.length_reverse, List.append_assoc] at this
  simp [readDataReversed, this]

end MoonDDS.CdrMessageBuffer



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



## FILE: /mnt/user-data/outputs/RtpsMessageReceiver.lean
/-!
# MODULE: rtps_message_receiver
SOURCES: include/eprosimartps/MessageReceiver.h
Receiver-side state of an RTPS participant: the per-message interpreter state and its
`reset`, `processMsg` admission and header parsing, the submessage-header reader with
its length guard, and the dispatch of submessage ids to handlers.

## Source semantics
* State: sourceVersion, sourceVendorId, sourceGuidPrefix, destGuidPrefix, unicast and
  multicast reply locator lists, haveTimestamp, timestamp, destVersion.
* `reset()` sets both versions to 2.1, vendor to {0,0}, both prefixes to 12 zero octets,
  haveTimestamp to false, timestamp to TIME_INVALID (-1, 0xffffffff), and each locator list to
  the single default UDPv4 locator with invalid address and port. It ignores the prior state.
* `processMsg` rejects messages shorter than the 20-octet header before resetting, then resets,
  sets destGuidPrefix to the local participant pfx, and records the sender address in the
  first unicast reply locator.
* `readHeader` requires the magic "RTPS" (else the message is rejected as an incorrect
  header) and a major version ≤ destVersion.major (else version unsupported); it then takes
  minor version, 2 vendor octets and the 12-octet guid pfx, which become the source state.
* `readSubmessageHeader` requires 4 remaining octets, reads id and flags, sets endianness from
  flags bit 0 (1 = little, 0 = big), and reads the 16-bit length in that endianness.
* A submessage whose length runs past the end of the message is rejected.
* Ids DATA, GAP, ACKNACK, HEARTBEAT, PAD, INFO_DST, INFO_SRC, INFO_TS, INFO_REPLY, INFO_REPLY_IP4
  go to their handlers; any other id (including the *_FRAG ids) is skipped by its length.
* Each step advances the cursor by at least the 4 header octets, so the loop terminates.

## Form template identifiers
MessageReceiver → State; reset → reset; processMsg → beginMsg; readHeader → readHeader;
readSubmessageHeader → readSubmsgHeader; submessage loop body → step; switch(submessageId) → dispatch;
readSubmessageXxx → Action.handle; default branch → Action.skip; Locator_t → Locator;
ERR_* → Err; PROTOCOLVERSION → (2,1); GUIDPREFIX_UNKNOWN → zeros12; TIME_INVALID → timeInvalid.
-/

namespace MoonDDS.RtpsMessageReceiver

-- § Receiver state and reset

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

structure Locator where
  kind : Nat
  address : List Nat
  port : Nat

def LOCATOR_KIND_UDPv4 : Nat := 1

def defLocator : Locator := { kind := LOCATOR_KIND_UDPv4, address := List.replicate 16 0, port := 0 }

def zeros12 : List Nat := List.replicate 12 0

def timeInvalid : Int × Nat := (-1, 0xffffffff)

structure State where
  sourceVersion : Nat × Nat
  destVersion : Nat × Nat
  sourceVendorId : Nat × Nat
  sourceGuidPrefix : List Nat
  destGuidPrefix : List Nat
  unicastReplyLocatorList : List Locator
  multicastReplyLocatorList : List Locator
  haveTimestamp : Bool
  timestamp : Int × Nat

def reset (_ : State) : State :=
  { sourceVersion := (2, 1), destVersion := (2, 1), sourceVendorId := (0, 0),
    sourceGuidPrefix := zeros12, destGuidPrefix := zeros12,
    unicastReplyLocatorList := [defLocator], multicastReplyLocatorList := [defLocator],
    haveTimestamp := false, timestamp := timeInvalid }

/-- `reset` sets both protocol versions to 2.1 and the vendor id to unknown. -/
theorem reset_versions (s : State) :
    (reset s).sourceVersion = (2, 1) ∧ (reset s).destVersion = (2, 1) ∧ (reset s).sourceVendorId = (0, 0) :=
  ⟨rfl, rfl, rfl⟩

/-- `reset` sets both guid prefixes to 12 zero octets. -/
theorem reset_prefixes (s : State) :
    (reset s).sourceGuidPrefix = zeros12 ∧ (reset s).destGuidPrefix = zeros12 ∧ zeros12.length = 12 :=
  ⟨rfl, rfl, rfl⟩

/-- `reset` clears the timestamp: no timestamp, value TIME_INVALID. -/
theorem reset_timestamp (s : State) :
    (reset s).haveTimestamp = false ∧ (reset s).timestamp = (-1, 0xffffffff) := ⟨rfl, rfl⟩

/-- `reset` leaves exactly one default UDPv4 locator in each reply list. -/
theorem reset_locators (s : State) :
    (reset s).unicastReplyLocatorList = [defLocator] ∧ (reset s).multicastReplyLocatorList = [defLocator] ∧
    defLocator.kind = LOCATOR_KIND_UDPv4 ∧ defLocator.port = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- `reset` ignores the prior state. -/
theorem reset_ignores_prior (s t : State) : reset s = reset t := rfl

/-- `reset` is idempotent. -/
theorem reset_idempotent (s : State) : reset (reset s) = reset s := rfl

-- § Header parsing

inductive Err where
  | tooShort
  | incorrectHeader
  | versionUnsupported
  | submsgHeaderTooShort
  | submsgLengthInvalid
  deriving DecidableEq, Repr

structure Header where
  version : Nat × Nat
  vendorId : Nat × Nat
  guidPrefix : List Nat
  deriving DecidableEq, Repr

def readHeader (destMajor : Nat) (buf : List Nat) : Except Err Header :=
  match buf with
  | r :: t :: p :: s :: maj :: mi :: v0 :: v1 :: rest =>
    if r = 82 ∧ t = 84 ∧ p = 80 ∧ s = 83 then
      if maj ≤ destMajor then .ok ⟨(maj, mi), (v0, v1), rest.take 12⟩
      else .error .versionUnsupported
    else .error .incorrectHeader
  | _ => .error .incorrectHeader

def beginMsg (participant srcAddr : List Nat) (s : State) (buf : List Nat) : Except Err State :=
  if buf.length < 20 then .error .tooShort
  else
    let s1 := { reset s with destGuidPrefix := participant,
                             unicastReplyLocatorList := [{ defLocator with address := srcAddr }] }
    match readHeader s1.destVersion.1 buf with
    | .ok h => .ok { s1 with sourceVersion := h.version, sourceVendorId := h.vendorId,
                             sourceGuidPrefix := h.guidPrefix }
    | .error e => .error e

/-- Messages shorter than the 20-octet header are rejected. -/
theorem beginMsg_too_short (pp sa : List Nat) (s : State) (buf : List Nat) (h : buf.length < 20) :
    beginMsg pp sa s buf = .error .tooShort := by
  simp [beginMsg, h]

/-- A message without the "RTPS" magic is rejected as an incorrect header. -/
theorem readHeader_bad_magic (dm : Nat) (r t p s a b c d : Nat) (rest : List Nat) (h : r ≠ 82) :
    readHeader dm (r :: t :: p :: s :: a :: b :: c :: d :: rest) = .error .incorrectHeader := by
  simp [readHeader, h]

/-- A major version above destVersion.major is rejected as unsupported. -/
theorem readHeader_version_unsupported (dm maj mi v0 v1 : Nat) (rest : List Nat) (h : dm < maj) :
    readHeader dm (82 :: 84 :: 80 :: 83 :: maj :: mi :: v0 :: v1 :: rest) = .error .versionUnsupported := by
  have : ¬ maj ≤ dm := by omega
  simp [readHeader, this]

/-- A well-formed header is parsed into version, vendor id and 12-octet pfx. -/
theorem readHeader_ok (dm maj mi v0 v1 : Nat) (pfx rest : List Nat)
    (hp : pfx.length = 12) (hv : maj ≤ dm) :
    readHeader dm (82 :: 84 :: 80 :: 83 :: maj :: mi :: v0 :: v1 :: (pfx ++ rest))
      = .ok ⟨(maj, mi), (v0, v1), pfx⟩ := by
  have ht : (pfx ++ rest).take 12 = pfx := by rw [← hp]; simp
  simp [readHeader, hv, ht]

/-- After admission the destination pfx is the local participant and the sender address
is the first unicast reply locator; the header becomes the source state. -/
theorem beginMsg_sets_state (pp sa pfx rest : List Nat) (s : State) (mi v0 v1 : Nat)
    (hp : pfx.length = 12) :
    beginMsg pp sa s (82 :: 84 :: 80 :: 83 :: 2 :: mi :: v0 :: v1 :: (pfx ++ rest)) =
      .ok { reset s with destGuidPrefix := pp,
                         unicastReplyLocatorList := [{ defLocator with address := sa }],
                         sourceVersion := (2, mi), sourceVendorId := (v0, v1), sourceGuidPrefix := pfx } := by
  have hl : ¬ (82 :: 84 :: 80 :: 83 :: 2 :: mi :: v0 :: v1 :: (pfx ++ rest)).length < 20 := by
    simp [hp]
  unfold beginMsg
  rw [if_neg hl]
  simp only [reset]
  rw [readHeader_ok 2 2 mi v0 v1 pfx rest hp (Nat.le_refl 2)]

-- § Submessage header and stepping

structure SubHdr where
  id : Nat
  flags : Nat
  length : Nat
  endian : Endian

def endianOfFlags (f : Nat) : Endian := if f % 2 = 1 then .little else .big

def decU16 : Endian → Nat → Nat → Nat
  | .big, b0, b1 => b0 * 256 + b1
  | .little, b0, b1 => b1 * 256 + b0

def readSubmsgHeader (buf : List Nat) (pos : Nat) : Except Err (SubHdr × Nat) :=
  match buf.drop pos with
  | i :: f :: b0 :: b1 :: _ => .ok (⟨i, f, decU16 (endianOfFlags f) b0 b1, endianOfFlags f⟩, pos + 4)
  | _ => .error .submsgHeaderTooShort

/-- One loop iteration: header, body start, next cursor. -/
def step (buf : List Nat) (pos : Nat) : Except Err (SubHdr × Nat × Nat) :=
  match readSubmsgHeader buf pos with
  | .error e => .error e
  | .ok (h, p) => if p + h.length > buf.length then .error .submsgLengthInvalid else .ok (h, p, p + h.length)

/-- Flags bit 0 set means little-endian; clear means big-endian. -/
theorem endian_bit0 (f : Nat) :
    (f % 2 = 1 → endianOfFlags f = .little) ∧ (f % 2 = 0 → endianOfFlags f = .big) := by
  constructor <;> intro h <;> simp [endianOfFlags, h]

/-- The submessage header reader needs 4 remaining octets. -/
theorem readSubmsgHeader_short (buf : List Nat) (pos : Nat) (h : buf.length < pos + 4) :
    readSubmsgHeader buf pos = .error .submsgHeaderTooShort := by
  have h2 : (buf.drop pos).length < 4 := by rw [List.length_drop]; omega
  unfold readSubmsgHeader
  revert h2
  match buf.drop pos with
  | [] => intro _; rfl
  | [_] => intro _; rfl
  | [_, _] => intro _; rfl
  | [_, _, _] => intro _; rfl
  | _ :: _ :: _ :: _ :: t => intro h2; exact absurd h2 (by simp)

/-- The header reader decodes id, flags and the length in the flag's endianness. -/
theorem readSubmsgHeader_ok (bs rest : List Nat) (i f b0 b1 : Nat) :
    readSubmsgHeader (bs ++ i :: f :: b0 :: b1 :: rest) bs.length =
      .ok (⟨i, f, decU16 (endianOfFlags f) b0 b1, endianOfFlags f⟩, bs.length + 4) := by
  simp [readSubmsgHeader]

/-- A submessage whose length runs past the message end is rejected. -/
theorem step_length_invalid (buf : List Nat) (pos : Nat) (h : SubHdr) (p : Nat)
    (hr : readSubmsgHeader buf pos = .ok (h, p)) (hl : p + h.length > buf.length) :
    step buf pos = .error .submsgLengthInvalid := by
  simp [step, hr, hl]

/-- The header reader always consumes exactly 4 octets. -/
theorem readSubmsgHeader_pos (buf : List Nat) (pos : Nat) (h : SubHdr) (p : Nat)
    (hr : readSubmsgHeader buf pos = .ok (h, p)) : p = pos + 4 := by
  unfold readSubmsgHeader at hr
  split at hr
  · simp at hr; obtain ⟨_, h2⟩ := hr; omega
  · simp at hr

/-- Every successful step advances the cursor by at least the 4 header octets. -/
theorem step_progress (buf : List Nat) (pos : Nat) (h : SubHdr) (b n : Nat)
    (hs : step buf pos = .ok (h, b, n)) : pos + 4 ≤ n ∧ n = b + h.length := by
  unfold step at hs
  split at hs
  · simp at hs
  · rename_i h' p heq
    have hp := readSubmsgHeader_pos _ _ _ _ heq
    split at hs
    · simp at hs
    · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs; omega

/-- A successful step never reads past the end of the message. -/
theorem step_in_bounds (buf : List Nat) (pos : Nat) (h : SubHdr) (b n : Nat)
    (hs : step buf pos = .ok (h, b, n)) : n ≤ buf.length := by
  unfold step at hs
  split at hs
  · simp at hs
  · split at hs
    · simp at hs
    · simp at hs; omega

-- § Dispatch

inductive Handler where
  | data | gap | acknack | heartbeat | pad | infoDst | infoSrc | infoTs | infoReply | infoReplyIp4
  deriving DecidableEq, Repr

inductive Action where
  | handle (h : Handler)
  | skip
  deriving DecidableEq, Repr

def dispatch : Nat → Action
  | 0x15 => .handle .data | 0x08 => .handle .gap | 0x06 => .handle .acknack
  | 0x07 => .handle .heartbeat | 0x01 => .handle .pad | 0x0e => .handle .infoDst
  | 0x0c => .handle .infoSrc | 0x09 => .handle .infoTs | 0x0f => .handle .infoReply
  | 0x0d => .handle .infoReplyIp4
  | _ => .skip

/-- The ten handled ids reach their handlers. -/
theorem dispatch_known :
    dispatch 0x15 = .handle .data ∧ dispatch 0x08 = .handle .gap ∧ dispatch 0x06 = .handle .acknack ∧
    dispatch 0x07 = .handle .heartbeat ∧ dispatch 0x01 = .handle .pad ∧
    dispatch 0x0e = .handle .infoDst ∧ dispatch 0x0c = .handle .infoSrc ∧
    dispatch 0x09 = .handle .infoTs ∧ dispatch 0x0f = .handle .infoReply ∧
    dispatch 0x0d = .handle .infoReplyIp4 := by decide

/-- The fragment ids NACK_FRAG, HEARTBEAT_FRAG, DATA_FRAG are skipped. -/
theorem dispatch_frag_skipped : dispatch 0x12 = .skip ∧ dispatch 0x13 = .skip ∧ dispatch 0x16 = .skip := by
  decide

/-- Every id outside the octet range is skipped. -/
theorem dispatch_large_skipped (i : Nat) (h : 0x16 < i) : dispatch i = .skip := by
  unfold dispatch
  split <;> first | rfl | omega

/-- Skipping moves the cursor to the end of the submessage body. -/
def skipTo (b : Nat) (h : SubHdr) : Nat := b + h.length

theorem skip_lands_on_next (buf : List Nat) (pos : Nat) (h : SubHdr) (b n : Nat)
    (hs : step buf pos = .ok (h, b, n)) : skipTo b h = n :=
  ((step_progress buf pos h b n hs).2).symm

end MoonDDS.RtpsMessageReceiver



## FILE: /mnt/user-data/outputs/RtpsMessageCreatorContract.lean
/-!
# MODULE: rtps_message_creator_contract
SOURCES: include/eprosimartps/CDRMessageCreator.h
Interface-level contract of the RTPS message creator: how a full message is the RTPS
header followed by one submessage, how a submessage is its 4-octet header followed by
its body, and which submessage kinds the creator builds.

## Source semantics
* `createHeader(msg, H)` writes the 20-octet RTPS header carrying `H.guidPrefix`.
* `createSubmessageHeader(msg, SubMH, size)` writes id, flags and the 16-bit `size`: 4 octets.
* `createSubmessageX(submsg, X)` writes the submessage header followed by the body, whose
  length is the header's length field.
* `createMessageX(msg, guidprefix, X)` writes `createHeader` with `guidprefix`, then appends
  `createSubmessageX`; it is the same composition for every kind X.
* The kinds with creators are Data (0x15), Heartbeat (0x07), AckNack (0x06) and Gap (0x08).
* Appends are bounded by the buffer capacity: when the capacity holds the whole message the
  result is header ++ submessage header ++ body, of length 24 + body length.

## Form template identifiers
CDRMessageCreator → (namespace); createHeader → rtpsHeader; createSubmessageHeader → submsgHeader;
createSubmessageData/Heartbeat/Acknack/Gap → createSubmessage (kind-generic);
createMessageData/Heartbeat/Acknack/Gap → createMessage (kind-generic);
CDRMessage::appendMsg → addData; RTPSMESSAGE_HEADER_SIZE → HEADER_SIZE;
RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → SUBMSG_HEADER_SIZE; DATA/HEARTBEAT/ACKNACK/GAP → Kind.
-/

namespace MoonDDS.RtpsMessageCreatorContract

-- § Building blocks

abbrev Octet := Nat

def HEADER_SIZE : Nat := 20
def SUBMSG_HEADER_SIZE : Nat := 4

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]

/-- Bounded append: refused (buffer unchanged) when it would exceed the capacity. -/
def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

/-- RTPS header with default version 2.1 and unknown vendor. -/
def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def submsgHeader (id flags size : Nat) : List Octet := [id, flags] ++ be16 size

def createSubmessage (cap id flags : Nat) (body : List Octet) : List Octet :=
  addData (submsgHeader id flags body.length) cap body

def createMessage (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap id flags body)

/-- A fitting append concatenates. -/
theorem addData_fit (buf d : List Octet) (cap : Nat) (h : buf.length + d.length ≤ cap) :
    addData buf cap d = buf ++ d := by simp [addData, h]

/-- A non-fitting append leaves the buffer unchanged. -/
theorem addData_nofit (buf d : List Octet) (cap : Nat) (h : ¬ buf.length + d.length ≤ cap) :
    addData buf cap d = buf := by simp [addData, h]

-- § Header

/-- With a 12-octet prefix the RTPS header is exactly RTPSMESSAGE_HEADER_SIZE octets. -/
theorem rtpsHeader_length (pfx : List Octet) (h : pfx.length = 12) : (rtpsHeader pfx).length = HEADER_SIZE := by
  simp [rtpsHeader, h, HEADER_SIZE]

/-- The header carries the given guid prefix after the first 8 octets. -/
theorem rtpsHeader_carries_prefix (pfx : List Octet) : (rtpsHeader pfx).drop 8 = pfx := by
  simp [rtpsHeader]

-- § Submessage header

/-- The submessage header is RTPSMESSAGE_SUBMESSAGEHEADER_SIZE octets. -/
theorem submsgHeader_length (id flags size : Nat) : (submsgHeader id flags size).length = SUBMSG_HEADER_SIZE := rfl

/-- The submessage header starts with the id, then the flags. -/
theorem submsgHeader_id_flags (id flags size : Nat) : (submsgHeader id flags size).take 2 = [id, flags] := rfl

/-- The length field is the size's high octet then low octet. -/
theorem submsgHeader_bytes (id flags size : Nat) :
    submsgHeader id flags size = [id, flags, size / 256 % 256, size % 256] := rfl

/-- The two length octets decode (big-endian) back to any 16-bit size. -/
theorem be16_roundtrip (size : Nat) (h : size < 65536) : size / 256 % 256 * 256 + size % 256 = size := by
  omega

-- § Submessage and message composition

/-- With enough capacity a submessage is its header followed by its body. -/
theorem createSubmessage_full (cap id flags : Nat) (body : List Octet) (h : 4 + body.length ≤ cap) :
    createSubmessage cap id flags body = submsgHeader id flags body.length ++ body := by
  apply addData_fit; simpa [submsgHeader_length, SUBMSG_HEADER_SIZE] using h

/-- The submessage length field equals the body length. -/
theorem createSubmessage_length_field (cap id flags : Nat) (body : List Octet) (h : 4 + body.length ≤ cap) :
    ((createSubmessage cap id flags body).drop 2).take 2 = be16 body.length := by
  rw [createSubmessage_full _ _ _ _ h]; simp [submsgHeader, be16]

/-- With enough capacity a message is header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet)
    (hp : pfx.length = 12) (h : 24 + body.length ≤ cap) :
    createMessage cap pfx id flags body = rtpsHeader pfx ++ submsgHeader id flags body.length ++ body := by
  unfold createMessage
  rw [createSubmessage_full _ _ _ _ (by omega)]
  rw [addData_fit]
  · simp
  · simp [rtpsHeader, submsgHeader, be16, hp]; omega

/-- A full message has length 24 + body length. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet)
    (hp : pfx.length = 12) (h : 24 + body.length ≤ cap) :
    (createMessage cap pfx id flags body).length = 24 + body.length := by
  rw [createMessage_full _ _ _ _ _ hp h]; simp [rtpsHeader, submsgHeader, be16, hp]; omega

/-- Whatever the capacity, a message always begins with the RTPS header. -/
theorem createMessage_starts_with_header (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet) :
    ∃ rest, createMessage cap pfx id flags body = rtpsHeader pfx ++ rest := by
  unfold createMessage addData
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

/-- The composition is the same for every kind: the body always sits at offset 24. -/
theorem createMessage_body_offset (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet)
    (hp : pfx.length = 12) (h : 24 + body.length ≤ cap) :
    (createMessage cap pfx id flags body).drop 24 = body := by
  rw [createMessage_full _ _ _ _ _ hp h, List.drop_append]
  have hl : (rtpsHeader pfx ++ submsgHeader id flags body.length).length = 24 := by
    simp [rtpsHeader, submsgHeader, be16, hp]
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq hl), hl]; simp

-- § Kinds with creators

inductive Kind where
  | data | heartbeat | acknack | gap
  deriving DecidableEq, Repr

def Kind.id : Kind → Nat
  | .data => 0x15 | .heartbeat => 0x07 | .acknack => 0x06 | .gap => 0x08

/-- The creator kinds carry the RTPS ids 0x15, 0x07, 0x06, 0x08, pairwise distinct. -/
theorem kind_ids (a b : Kind) : (a.id = b.id ↔ a = b) ∧ Kind.data.id = 0x15 ∧ Kind.heartbeat.id = 7 ∧
    Kind.acknack.id = 6 ∧ Kind.gap.id = 8 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  cases a <;> cases b <;> decide

end MoonDDS.RtpsMessageCreatorContract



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
  include/eprosimartps/common/colors.h (39 lines)
  include/eprosimartps/common/rtps_all.h (48 lines)
  include/eprosimartps/common/rtps_common.h.REMOVED.git-id (1 lines)
  include/eprosimartps/common/rtps_error_codes.h (38 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (9 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (12 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageReceiver.d (10 lines)
  output/eprosimartps/debug/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (9 lines)
  output/eprosimartps/release/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessageCreator.d (12 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageReceiver.d (10 lines)
  output/eprosimartps/release/MessageReceiver.o.REMOVED.git-id (1 lines)
  src/cpp/CDRMessage.cpp.REMOVED.git-id (1 lines)
  src/cpp/MessageReceiver.cpp.REMOVED.git-id (1 lines)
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
  utils/pcTests/MessageCreatorTest2/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/Makefile~.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/MessageCreatorTest.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/aux_test.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/bin/x64Linux2.6gcc/MessageCreatorTest.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/bin/x64Linux2.6gcc/MessageCreatorTestd.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest2/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest2/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (11 lines)
  utils/pcTests/MessageCreatorTest2/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
