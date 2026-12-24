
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




## FILE: /mnt/user-data/outputs/RtpsMessageTypes.lean
/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/rtps_messages.h
Data model of an RTPS message as the reference declares it: the message header, the
submessage-kind enumeration with its wire codes, the submessage header, the four
submessage records (DATA, HEARTBEAT, ACKNACK, GAP) and the serialized CDR message buffer.

## Source semantics
* `Header_t` holds a protocol version, a vendor id and a 12-octet GUID prefix; its
  constructor sets the version to the library protocol version and the vendor to
  VENDORID_UNKNOWN (octets 0,0); the GUID prefix keeps its own default.
* `SubmessageKind` assigns fixed one-octet codes: PAD 0x01, ACKNACK 0x06, HEARTBEAT 0x07,
  GAP 0x08, INFO_TS 0x09, INFO_SRC 0x0c, INFO_REPLY_IP4 0x0d, INFO_DST 0x0e, INFO_REPLY 0x0f,
  NACK_FRAG 0x12, HEARTBEAT_FRAG 0x13, DATA 0x15, DATA_FRAG 0x16. Codes are pairwise distinct.
* `SubmessageHeader_t` = (kind, 16-bit length, flags octet).
* DATA carries 4 flags (endianness, inlineQos, data, key), reader/writer ids, a writer
  sequence number, an inline-QoS parameter list and a serialized payload.
  HEARTBEAT carries 3 flags (endianness, final, liveliness), ids, first/last SN and a count.
  ACKNACK carries 2 flags (endianness, final), ids, a reader SN-set state and a count.
  GAP carries 1 flag (endianness), ids, a gap start SN and a gap SN-set.
* `CDRMessage_t` default: pos 0, no buffer, max_size = RTPSMESSAGE_MAX_SIZE, endianness BIGEND.
  pos / max_size / length are uint16 fields (values are stored modulo 65536).
  The destructor frees the buffer only when it is non-null.

## Form template identifiers
Header_t → Header; ProtocolVersion_t → ProtocolVersion; VendorId_t → VendorId;
GuidPrefix_t → GuidPrefix (List of octets); SubmessageKind → SubmessageKind, its value → SubmessageKind.code;
SubmessageHeader_t → SubmessageHeader; SubmsgData_t → SubmsgData; SubmsgHeartbeat_t → SubmsgHeartbeat;
SubmsgAcknack_t → SubmsgAcknack; SubmsgGap_t → SubmsgGap; CDRMessage_t → CdrMessage;
CDRMessage_t() → CdrMessage.default; ~CDRMessage_t → CdrMessage.release;
RTPSMESSAGE_MAX_SIZE → maxSizeDefault (parameter); PROTOCOLVERSION → pv (parameter);
BIGEND/LITTLEEND → Endian.big/Endian.little; uint16 field store → storeU16.
-/

namespace MoonDDS.RtpsMessageTypes

-- § Basic identifiers

/-- Message endianness, `Endianness_t`. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- Protocol version: major and minor octets. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

/-- Vendor id: two octets. -/
structure VendorId where
  v0 : Nat
  v1 : Nat
  deriving DecidableEq, Repr

/-- `VENDORID_UNKNOWN`: both octets zero (RTPS value). -/
def vendorUnknown : VendorId := ⟨0, 0⟩

/-- Sequence number: signed high word (32-bit pattern) and unsigned low word. -/
structure SequenceNumber where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

/-- Inline parameter: id, length, value octets. -/
structure Parameter where
  parameterId : Nat
  length : Nat
  value : List Nat
  deriving DecidableEq, Repr

-- § Header

/-- RTPS message header `Header_t`. -/
structure Header where
  version : ProtocolVersion
  vendorId : VendorId
  guidPrefix : List Nat
  deriving DecidableEq, Repr

/-- `Header_t()`: version from PROTOCOLVERSION, vendor unknown, GUID prefix default-constructed. -/
def Header.default (pv : ProtocolVersion) (gp0 : List Nat) : Header :=
  { version := pv, vendorId := vendorUnknown, guidPrefix := gp0 }

/-- The constructor sets the version to the library protocol version. -/
theorem header_default_version (pv : ProtocolVersion) (gp0 : List Nat) :
    (Header.default pv gp0).version = pv := rfl

/-- The constructor sets the vendor id to VENDORID_UNKNOWN. -/
theorem header_default_vendor (pv : ProtocolVersion) (gp0 : List Nat) :
    (Header.default pv gp0).vendorId = ⟨0, 0⟩ := rfl

/-- The constructor leaves the GUID prefix at its own default value. -/
theorem header_default_guid (pv : ProtocolVersion) (gp0 : List Nat) :
    (Header.default pv gp0).guidPrefix = gp0 := rfl

/-- The destructor does nothing: header values are fully determined by their fields. -/
theorem header_ext (a b : Header) (h1 : a.version = b.version) (h2 : a.vendorId = b.vendorId)
    (h3 : a.guidPrefix = b.guidPrefix) : a = b := by
  cases a; cases b; simp_all

-- § Submessage kinds

/-- The submessage kinds of the reference enumeration. -/
inductive SubmessageKind where
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4
  | infoDst | infoReply | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

/-- Wire code of each submessage kind. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .pad => 0x01
  | .acknack => 0x06
  | .heartbeat => 0x07
  | .gap => 0x08
  | .infoTs => 0x09
  | .infoSrc => 0x0c
  | .infoReplyIp4 => 0x0d
  | .infoDst => 0x0e
  | .infoReply => 0x0f
  | .nackFrag => 0x12
  | .heartbeatFrag => 0x13
  | .data => 0x15
  | .dataFrag => 0x16

/-- PAD = 0x01. -/
theorem code_pad : SubmessageKind.pad.code = 0x01 := rfl
/-- ACKNACK = 0x06. -/
theorem code_acknack : SubmessageKind.acknack.code = 0x06 := rfl
/-- HEARTBEAT = 0x07. -/
theorem code_heartbeat : SubmessageKind.heartbeat.code = 0x07 := rfl
/-- GAP = 0x08. -/
theorem code_gap : SubmessageKind.gap.code = 0x08 := rfl
/-- INFO_TS = 0x09. -/
theorem code_infoTs : SubmessageKind.infoTs.code = 0x09 := rfl
/-- INFO_SRC = 0x0c. -/
theorem code_infoSrc : SubmessageKind.infoSrc.code = 0x0c := rfl
/-- INFO_REPLY_IP4 = 0x0d. -/
theorem code_infoReplyIp4 : SubmessageKind.infoReplyIp4.code = 0x0d := rfl
/-- INFO_DST = 0x0e. -/
theorem code_infoDst : SubmessageKind.infoDst.code = 0x0e := rfl
/-- INFO_REPLY = 0x0f. -/
theorem code_infoReply : SubmessageKind.infoReply.code = 0x0f := rfl
/-- NACK_FRAG = 0x12. -/
theorem code_nackFrag : SubmessageKind.nackFrag.code = 0x12 := rfl
/-- HEARTBEAT_FRAG = 0x13. -/
theorem code_heartbeatFrag : SubmessageKind.heartbeatFrag.code = 0x13 := rfl
/-- DATA = 0x15. -/
theorem code_data : SubmessageKind.data.code = 0x15 := rfl
/-- DATA_FRAG = 0x16. -/
theorem code_dataFrag : SubmessageKind.dataFrag.code = 0x16 := rfl

/-- Every code fits in one octet. -/
theorem code_lt_256 (k : SubmessageKind) : k.code < 256 := by
  cases k <;> decide

/-- Codes are pairwise distinct: the code determines the kind. -/
theorem code_injective (a b : SubmessageKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [SubmessageKind.code] at h)

/-- Decoding a submessage id octet. -/
def SubmessageKind.ofCode : Nat → Option SubmessageKind
  | 0x01 => some .pad
  | 0x06 => some .acknack
  | 0x07 => some .heartbeat
  | 0x08 => some .gap
  | 0x09 => some .infoTs
  | 0x0c => some .infoSrc
  | 0x0d => some .infoReplyIp4
  | 0x0e => some .infoDst
  | 0x0f => some .infoReply
  | 0x12 => some .nackFrag
  | 0x13 => some .heartbeatFrag
  | 0x15 => some .data
  | 0x16 => some .dataFrag
  | _ => none

/-- Decoding inverts encoding. -/
theorem ofCode_code (k : SubmessageKind) : SubmessageKind.ofCode k.code = some k := by
  cases k <;> rfl

/-- Octet 0x00 (and any unlisted octet such as 0x02) is not a submessage kind. -/
theorem ofCode_unknown : SubmessageKind.ofCode 0 = none ∧ SubmessageKind.ofCode 2 = none :=
  ⟨rfl, rfl⟩

-- § Submessage header and submessage records

/-- `SubmessageHeader_t`: kind, 16-bit length, flags octet. -/
structure SubmessageHeader where
  submessageId : SubmessageKind
  submessageLength : Nat
  flags : Nat
  deriving DecidableEq, Repr

/-- `SubmsgData_t`. -/
structure SubmsgData where
  header : SubmessageHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : List Nat
  writerId : List Nat
  writerSN : SequenceNumber
  inlineQos : List Parameter
  serializedPayload : List Nat

/-- `SubmsgHeartbeat_t`. -/
structure SubmsgHeartbeat where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  firstSN : SequenceNumber
  lastSN : SequenceNumber
  count : Nat

/-- `SubmsgAcknack_t` (SN-set kept abstract as its type parameter). -/
structure SubmsgAcknack (SNSet : Type) where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : List Nat
  writerId : List Nat
  readerSNState : SNSet
  count : Nat

/-- `SubmsgGap_t` (SN-set kept abstract as its type parameter). -/
structure SubmsgGap (SNSet : Type) where
  header : SubmessageHeader
  endiannessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  gapStart : SequenceNumber
  gapList : SNSet

/-- The boolean flags carried by each record, in declaration order. -/
def SubmsgData.flagList (d : SubmsgData) : List Bool :=
  [d.endiannessFlag, d.inlineQosFlag, d.dataFlag, d.keyFlag]
/-- Heartbeat flags. -/
def SubmsgHeartbeat.flagList (h : SubmsgHeartbeat) : List Bool :=
  [h.endiannessFlag, h.finalFlag, h.livelinessFlag]
/-- AckNack flags. -/
def SubmsgAcknack.flagList {S : Type} (a : SubmsgAcknack S) : List Bool :=
  [a.endiannessFlag, a.finalFlag]
/-- Gap flags. -/
def SubmsgGap.flagList {S : Type} (g : SubmsgGap S) : List Bool :=
  [g.endiannessFlag]

/-- DATA carries four flags, the first being endianness. -/
theorem data_flags (d : SubmsgData) :
    d.flagList.length = 4 ∧ d.flagList.head? = some d.endiannessFlag := ⟨rfl, rfl⟩
/-- HEARTBEAT carries three flags, the first being endianness. -/
theorem heartbeat_flags (h : SubmsgHeartbeat) :
    h.flagList.length = 3 ∧ h.flagList.head? = some h.endiannessFlag := ⟨rfl, rfl⟩
/-- ACKNACK carries two flags, the first being endianness. -/
theorem acknack_flags {S : Type} (a : SubmsgAcknack S) :
    a.flagList.length = 2 ∧ a.flagList.head? = some a.endiannessFlag := ⟨rfl, rfl⟩
/-- GAP carries only the endianness flag. -/
theorem gap_flags {S : Type} (g : SubmsgGap S) :
    g.flagList = [g.endiannessFlag] := rfl

-- § CDR message buffer

/-- uint16 field store: the value kept is the argument modulo 65536. -/
def storeU16 (n : Nat) : Nat := n % 65536

/-- A uint16 field always holds a value below 65536. -/
theorem storeU16_lt (n : Nat) : storeU16 n < 65536 := Nat.mod_lt _ (by decide)

/-- A uint16 field stores small values exactly. -/
theorem storeU16_of_lt (n : Nat) (h : n < 65536) : storeU16 n = n := Nat.mod_eq_of_lt h

/-- `CDRMessage_t`: buffer (none = NULL), write position, capacity, length, endianness. -/
structure CdrMessage where
  buffer : Option (List Nat)
  pos : Nat
  maxSize : Nat
  length : Nat
  msgEndian : Endian
  deriving DecidableEq, Repr

/-- `CDRMessage_t()`; `length` is left uninitialised by the source and is a parameter here. -/
def CdrMessage.default (maxSizeDefault len0 : Nat) : CdrMessage :=
  { buffer := none, pos := 0, maxSize := storeU16 maxSizeDefault, length := len0,
    msgEndian := .big }

/-- A fresh message starts at position 0. -/
theorem default_pos (m l : Nat) : (CdrMessage.default m l).pos = 0 := rfl
/-- A fresh message has no buffer. -/
theorem default_buffer (m l : Nat) : (CdrMessage.default m l).buffer = none := rfl
/-- A fresh message has capacity RTPSMESSAGE_MAX_SIZE (as stored in a uint16). -/
theorem default_maxSize (m l : Nat) (h : m < 65536) : (CdrMessage.default m l).maxSize = m := by
  simp [CdrMessage.default, storeU16_of_lt m h]
/-- A fresh message is big-endian. -/
theorem default_endian (m l : Nat) : (CdrMessage.default m l).msgEndian = .big := rfl

/-- `~CDRMessage_t`: frees the buffer when it is non-null; otherwise nothing happens. -/
def CdrMessage.release (c : CdrMessage) : CdrMessage :=
  match c.buffer with
  | some _ => { c with buffer := none }
  | none => c

/-- After destruction no buffer remains. -/
theorem release_buffer (c : CdrMessage) : c.release.buffer = none := by
  unfold CdrMessage.release; split <;> simp_all

/-- Destroying a message without buffer changes nothing. -/
theorem release_null (c : CdrMessage) (h : c.buffer = none) : c.release = c := by
  simp [CdrMessage.release, h]

/-- Destruction is idempotent (no double free). -/
theorem release_idem (c : CdrMessage) : c.release.release = c.release :=
  release_null _ (release_buffer c)

/-- Destruction touches only the buffer. -/
theorem release_keeps (c : CdrMessage) :
    c.release.pos = c.pos ∧ c.release.maxSize = c.maxSize ∧ c.release.msgEndian = c.msgEndian := by
  unfold CdrMessage.release; split <;> simp

end MoonDDS.RtpsMessageTypes



## FILE: /mnt/user-data/outputs/CdrMessageWriter.lean
/-!
# MODULE: cdr_message_writer
SOURCES: include/eprosimartps/CDRMessageCreator.h
The serialization primitives of `CDRMessageCreator`: initialising a message buffer, appending
raw / reversed bytes, octets, 16/32/64-bit integers, entity ids, parameters, sequence numbers,
sequence-number sets, whole messages, the RTPS header and a submessage header.

## Source semantics
* Every `add*` appends at the current write position and returns true, or returns false and
  leaves the message unchanged when the bytes would exceed `max_size`.
* `initCDRMsg(msg, size)` empties the message and sets its capacity to `size`;
  `initCDRMsg(msg)` uses the default capacity RTPSMESSAGE_MAX_SIZE.
* `addDataReversed` appends the given bytes in reverse order.
* Multi-octet integers are written in the message endianness; big and little layouts are
  reverses of each other, and decoding in the same endianness returns the value.
* `addEntityId` writes the four entity octets verbatim; `addSequenceNumber` writes high then
  low; `addParameter` writes id, length, then the value octets; `addSequenceNumberSet` writes
  the bitmap base, numBits and the 32-bit bitmap words (RTPS SequenceNumberSet layout).
* `appendMsg` appends the written bytes of the second message to the first.
* `createHeader` writes 'R','T','P','S', version (2 octets), vendor (2 octets), GUID prefix (12):
  20 octets. `createSubmessageHeader` writes id, flags and a 16-bit length: 4 octets.

## Form template identifiers
CDRMessageCreator → (namespace); CDRMessage_t → Msg (buf = written bytes, pos = buf.length);
initCDRMsg → initMsg / initMsgDefault; addData → addData; addDataReversed → addDataReversed;
addOctet → addOctet; addUInt16 → addUInt16; addInt32 → addInt32; addUInt32 → addUInt32;
addInt64 → addInt64; addEntityId → addEntityId; addParameter → addParameter;
addSequenceNumber → addSequenceNumber; addSequenceNumberSet → addSequenceNumberSet;
appendMsg → appendMsg; createHeader → createHeader; createSubmessageHeader → createSubmessageHeader;
RTPSMESSAGE_MAX_SIZE → maxDefault (parameter).
-/

namespace MoonDDS.CdrMessageWriter

-- § Byte encodings

/-- Message endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit encoding in the given endianness. -/
def enc16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 32-bit encoding in the given endianness. -/
def enc32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 64-bit encoding in the given endianness. -/
def enc64 : Endian → Nat → List Nat
  | .big, n => enc32 .big (n / 4294967296 % 4294967296) ++ enc32 .big (n % 4294967296)
  | .little, n => enc32 .little (n % 4294967296) ++ enc32 .little (n / 4294967296 % 4294967296)

/-- 16-bit decoding. -/
def dec16 : Endian → List Nat → Nat
  | .big, [a, b] => a * 256 + b
  | .little, [a, b] => b * 256 + a
  | _, _ => 0

/-- 32-bit decoding. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- Two's-complement 32-bit pattern of a signed value. -/
def toU32 (i : Int) : Nat := (i % 4294967296).toNat

/-- A 16-bit value occupies two octets. -/
theorem enc16_length (e : Endian) (n : Nat) : (enc16 e n).length = 2 := by cases e <;> rfl
/-- A 32-bit value occupies four octets. -/
theorem enc32_length (e : Endian) (n : Nat) : (enc32 e n).length = 4 := by cases e <;> rfl
/-- A 64-bit value occupies eight octets. -/
theorem enc64_length (e : Endian) (n : Nat) : (enc64 e n).length = 8 := by cases e <;> rfl

/-- Little-endian 16-bit layout is the reverse of big-endian. -/
theorem enc16_little_rev (n : Nat) : enc16 .little n = (enc16 .big n).reverse := rfl
/-- Little-endian 32-bit layout is the reverse of big-endian. -/
theorem enc32_little_rev (n : Nat) : enc32 .little n = (enc32 .big n).reverse := rfl
/-- Little-endian 64-bit layout is the reverse of big-endian. -/
theorem enc64_little_rev (n : Nat) : enc64 .little n = (enc64 .big n).reverse := rfl

/-- 16-bit decoding inverts encoding in the same endianness. -/
theorem dec16_enc16 (e : Endian) (n : Nat) (h : n < 65536) : dec16 e (enc16 e n) = n := by
  cases e <;> simp only [enc16, dec16] <;> omega

/-- 32-bit decoding inverts encoding in the same endianness. -/
theorem dec32_enc32 (e : Endian) (n : Nat) (h : n < 4294967296) : dec32 e (enc32 e n) = n := by
  cases e <;> simp only [enc32, dec32] <;> omega

/-- Every encoded octet is below 256. -/
theorem enc32_octets (e : Endian) (n : Nat) : ∀ x ∈ enc32 e n, x < 256 := by
  cases e <;> simp [enc32] <;> omega

/-- A non-negative int32 has the same pattern as the equal uint32. -/
theorem toU32_of_nonneg (i : Int) (h0 : 0 ≤ i) (h : i < 4294967296) : toU32 i = i.toNat := by
  unfold toU32; omega

/-- -1 is written as 0xFFFFFFFF. -/
theorem toU32_neg_one : toU32 (-1) = 4294967295 := by decide

-- § Message and capacity check

/-- A CDR message under construction: written bytes, capacity, endianness, length field. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian
  length : Nat
  deriving DecidableEq, Repr

/-- Current write position = number of bytes written. -/
def Msg.pos (m : Msg) : Nat := m.buf.length

/-- `addData`: append bytes if they fit, otherwise fail. -/
def addData (m : Msg) (bs : List Nat) : Option Msg :=
  if m.pos + bs.length ≤ m.maxSize then some { m with buf := m.buf ++ bs } else none

/-- A successful append places the bytes right after the existing ones. -/
theorem addData_buf {m m' : Msg} {bs : List Nat} (h : addData m bs = some m') :
    m'.buf = m.buf ++ bs := by
  unfold addData at h; split at h
  · cases h; rfl
  · cases h

/-- A successful append advances the position by the number of bytes. -/
theorem addData_pos {m m' : Msg} {bs : List Nat} (h : addData m bs = some m') :
    m'.pos = m.pos + bs.length := by
  simp [Msg.pos, addData_buf h]

/-- An append keeps capacity, endianness and length field. -/
theorem addData_keeps {m m' : Msg} {bs : List Nat} (h : addData m bs = some m') :
    m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.length = m.length := by
  unfold addData at h; split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- An append fails exactly when it would exceed the capacity. -/
theorem addData_none_iff (m : Msg) (bs : List Nat) :
    addData m bs = none ↔ m.maxSize < m.pos + bs.length := by
  unfold addData; split <;> simp <;> omega

/-- An append that fits succeeds. -/
theorem addData_some (m : Msg) (bs : List Nat) (h : m.pos + bs.length ≤ m.maxSize) :
    addData m bs = some { m with buf := m.buf ++ bs } := by
  simp [addData, h]

/-- Written bytes never exceed the capacity after a successful append. -/
theorem addData_within {m m' : Msg} {bs : List Nat} (h : addData m bs = some m') :
    m'.pos ≤ m'.maxSize := by
  have hp := addData_pos h
  have hk := (addData_keeps h).1
  unfold addData at h; split at h
  · omega
  · cases h

-- § initCDRMsg

/-- `initCDRMsg(msg, size)`: empty message of capacity `size`. -/
def initMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `initCDRMsg(msg)`: default capacity. -/
def initMsgDefault (maxDefault : Nat) (m : Msg) : Msg := initMsg m maxDefault

/-- Initialisation resets the position to 0. -/
theorem initMsg_pos (m : Msg) (s : Nat) : (initMsg m s).pos = 0 := rfl
/-- Initialisation sets the capacity to the given size. -/
theorem initMsg_size (m : Msg) (s : Nat) : (initMsg m s).maxSize = s := rfl
/-- Default initialisation uses RTPSMESSAGE_MAX_SIZE. -/
theorem initMsgDefault_size (d : Nat) (m : Msg) : (initMsgDefault d m).maxSize = d := rfl

-- § Raw data

/-- `addDataReversed`: append the bytes in reverse order. -/
def addDataReversed (m : Msg) (bs : List Nat) : Option Msg := addData m bs.reverse

/-- Reversed append writes the reversed bytes. -/
theorem addDataReversed_buf {m m' : Msg} {bs : List Nat} (h : addDataReversed m bs = some m') :
    m'.buf = m.buf ++ bs.reverse := addData_buf h

/-- Reversed append advances the position by the same count as a plain append. -/
theorem addDataReversed_pos {m m' : Msg} {bs : List Nat} (h : addDataReversed m bs = some m') :
    m'.pos = m.pos + bs.length := by
  have := addData_pos h; simpa using this

/-- `addOctet`: one byte. -/
def addOctet (m : Msg) (o : Nat) : Option Msg := addData m [o]

/-- Adding an octet advances by one and writes that octet last. -/
theorem addOctet_spec {m m' : Msg} {o : Nat} (h : addOctet m o = some m') :
    m'.pos = m.pos + 1 ∧ m'.buf = m.buf ++ [o] :=
  ⟨addData_pos h, addData_buf h⟩

-- § Integers

/-- `addUInt16`: two octets in message endianness. -/
def addUInt16 (m : Msg) (n : Nat) : Option Msg := addData m (enc16 m.endian n)
/-- `addInt32`: four octets, two's-complement pattern. -/
def addInt32 (m : Msg) (i : Int) : Option Msg := addData m (enc32 m.endian (toU32 i))
/-- `addUInt32`: four octets. -/
def addUInt32 (m : Msg) (n : Nat) : Option Msg := addData m (enc32 m.endian n)
/-- `addInt64`: eight octets, two's-complement pattern. -/
def addInt64 (m : Msg) (i : Int) : Option Msg :=
  addData m (enc64 m.endian (i % 18446744073709551616).toNat)

/-- addUInt16 advances by two and the value decodes back. -/
theorem addUInt16_spec {m m' : Msg} {n : Nat} (hn : n < 65536) (h : addUInt16 m n = some m') :
    m'.pos = m.pos + 2 ∧ dec16 m.endian (m'.buf.drop m.pos) = n := by
  refine ⟨by simpa [enc16_length] using addData_pos h, ?_⟩
  rw [addData_buf h]; simp [Msg.pos, dec16_enc16 _ _ hn]

/-- addUInt32 advances by four and the value decodes back. -/
theorem addUInt32_spec {m m' : Msg} {n : Nat} (hn : n < 4294967296) (h : addUInt32 m n = some m') :
    m'.pos = m.pos + 4 ∧ dec32 m.endian (m'.buf.drop m.pos) = n := by
  refine ⟨by simpa [enc32_length] using addData_pos h, ?_⟩
  rw [addData_buf h]; simp [Msg.pos, dec32_enc32 _ _ hn]

/-- addInt32 advances by four. -/
theorem addInt32_pos {m m' : Msg} {i : Int} (h : addInt32 m i = some m') : m'.pos = m.pos + 4 := by
  simpa [enc32_length] using addData_pos h

/-- addInt32 of a non-negative value writes the same bytes as addUInt32. -/
theorem addInt32_eq_addUInt32 (m : Msg) (i : Int) (h0 : 0 ≤ i) (h : i < 4294967296) :
    addInt32 m i = addUInt32 m i.toNat := by
  simp [addInt32, addUInt32, toU32_of_nonneg i h0 h]

/-- addInt64 advances by eight. -/
theorem addInt64_pos {m m' : Msg} {i : Int} (h : addInt64 m i = some m') : m'.pos = m.pos + 8 := by
  simpa [enc64_length] using addData_pos h

-- § Protocol elements

/-- `addEntityId`: four entity octets verbatim. -/
def addEntityId (m : Msg) (eid : List Nat) : Option Msg := addData m eid

/-- An entity id is copied verbatim, independent of endianness. -/
theorem addEntityId_spec {m m' : Msg} {eid : List Nat} (hl : eid.length = 4)
    (h : addEntityId m eid = some m') : m'.pos = m.pos + 4 ∧ m'.buf = m.buf ++ eid :=
  ⟨by simpa [hl] using addData_pos h, addData_buf h⟩

/-- `addSequenceNumber`: high word then low word. -/
def addSequenceNumber (m : Msg) (high : Int) (low : Nat) : Option Msg :=
  addData m (enc32 m.endian (toU32 high) ++ enc32 m.endian low)

/-- A sequence number is eight octets, high word first. -/
theorem addSequenceNumber_spec {m m' : Msg} {hi : Int} {lo : Nat}
    (h : addSequenceNumber m hi lo = some m') :
    m'.pos = m.pos + 8 ∧ (m'.buf.drop m.pos).take 4 = enc32 m.endian (toU32 hi) := by
  refine ⟨by simpa [enc32_length] using addData_pos h, ?_⟩
  rw [addData_buf h]
  have h4 := enc32_length m.endian (toU32 hi)
  simp only [Msg.pos, List.drop_left]
  rw [List.take_append_of_le_length (by omega), ← h4, List.take_length]

/-- `addParameter`: id, length, value. -/
def addParameter (m : Msg) (pid : Nat) (value : List Nat) : Option Msg :=
  addData m (enc16 m.endian pid ++ enc16 m.endian value.length ++ value)

/-- A parameter occupies 4 + value-length octets. -/
theorem addParameter_pos {m m' : Msg} {pid : Nat} {v : List Nat}
    (h : addParameter m pid v = some m') : m'.pos = m.pos + 4 + v.length := by
  have := addData_pos h; simp [enc16_length] at this; omega

/-- Sequence-number set: base, number of bits, 32-bit bitmap words. -/
structure SNSet where
  baseHigh : Int
  baseLow : Nat
  numBits : Nat
  bitmap : List Nat

/-- Byte layout of a sequence-number set. -/
def snsetBytes (e : Endian) (s : SNSet) : List Nat :=
  enc32 e (toU32 s.baseHigh) ++ enc32 e s.baseLow ++ enc32 e s.numBits ++
    s.bitmap.flatMap (enc32 e)

/-- `addSequenceNumberSet`. -/
def addSequenceNumberSet (m : Msg) (s : SNSet) : Option Msg := addData m (snsetBytes m.endian s)

/-- An SN-set occupies 12 octets plus 4 per bitmap word. -/
theorem snsetBytes_length (e : Endian) (s : SNSet) :
    (snsetBytes e s).length = 12 + 4 * s.bitmap.length := by
  simp only [snsetBytes, List.length_append, enc32_length]
  have : ∀ l : List Nat, (l.flatMap (enc32 e)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, enc32_length, ih]; omega
  rw [this]

-- § Message composition

/-- `appendMsg`: append the bytes written in the second message. -/
def appendMsg (m1 m2 : Msg) : Option Msg := addData m1 m2.buf

/-- Appending a message concatenates the written bytes. -/
theorem appendMsg_buf {m1 m2 m' : Msg} (h : appendMsg m1 m2 = some m') :
    m'.buf = m1.buf ++ m2.buf := addData_buf h

/-- Appending a message advances by the second message's position. -/
theorem appendMsg_pos {m1 m2 m' : Msg} (h : appendMsg m1 m2 = some m') :
    m'.pos = m1.pos + m2.pos := addData_pos h

/-- The magic 'R','T','P','S'. -/
def magic : List Nat := [82, 84, 80, 83]

/-- Bytes of an RTPS header. -/
def headerBytes (vMajor vMinor ven0 ven1 : Nat) (guid : List Nat) : List Nat :=
  magic ++ [vMajor, vMinor, ven0, ven1] ++ guid

/-- `createHeader`. -/
def createHeader (m : Msg) (vMajor vMinor ven0 ven1 : Nat) (guid : List Nat) : Option Msg :=
  addData m (headerBytes vMajor vMinor ven0 ven1 guid)

/-- A header with a 12-octet GUID prefix is 20 octets. -/
theorem headerBytes_length (a b c d : Nat) (g : List Nat) (hg : g.length = 12) :
    (headerBytes a b c d g).length = 20 := by
  simp [headerBytes, magic, hg]

/-- A header starts with the RTPS magic. -/
theorem headerBytes_magic (a b c d : Nat) (g : List Nat) :
    (headerBytes a b c d g).take 4 = magic := by
  simp [headerBytes, magic]

/-- The GUID prefix occupies octets 8 onwards of the header. -/
theorem headerBytes_guid (a b c d : Nat) (g : List Nat) : (headerBytes a b c d g).drop 8 = g := by
  simp [headerBytes, magic]

/-- `createSubmessageHeader`: id, flags, 16-bit length in message endianness. -/
def createSubmessageHeader (m : Msg) (kind flags len : Nat) : Option Msg :=
  addData m ([kind, flags] ++ enc16 m.endian len)

/-- A submessage header is four octets: id first, flags second. -/
theorem createSubmessageHeader_spec {m m' : Msg} {k f l : Nat}
    (h : createSubmessageHeader m k f l = some m') :
    m'.pos = m.pos + 4 ∧ m'.buf = m.buf ++ [k, f] ++ enc16 m.endian l := by
  refine ⟨by simpa [enc16_length] using addData_pos h, ?_⟩
  rw [addData_buf h]; simp

end MoonDDS.CdrMessageWriter



## FILE: /mnt/user-data/outputs/MessageReceiverState.lean
/-!
# MODULE: message_receiver_state
SOURCES: include/eprosimartps/MessageReceiver.h, src/cpp/MessageReceiver.cpp
The receiving-side interpretation state of `MessageReceiver` (source version, vendor, source
and destination GUID prefixes, reply locator lists, timestamp) and the behaviour of its
constructor, `reset()` and `processMsg()` at this commit.

## Source semantics
* The constructor sets sourceVersion to the protocol version, sourceVendorId to unknown,
  sourceGuidPrefix to unknown (assigned twice), haveTimestamp to false, timestamp to invalid
  and empties both reply-locator lists; destGuidPrefix is not initialised.
* `reset()` evaluates `MessageReceiver();`, which only builds and discards a temporary, so no
  field is restored; it then appends one default locator (kind UDPv4, invalid address,
  invalid port) to each reply-locator list, so the lists grow by one per call.
* `processMsg(prefix, address, data, length)` calls `reset()`, sets destGuidPrefix to the
  participant prefix, copies the 16 address octets into the first unicast reply locator,
  points the message buffer at the data, stores `length` (a `short`) into the uint16
  max_size and sets pos to 0. Nothing is parsed yet: no other field changes.

## Form template identifiers
MessageReceiver → Receiver; MessageReceiver() → Receiver.init; reset → Receiver.reset;
processMsg → Receiver.processMsg; Locator_t → Locator; LOCATOR_KIND_UDPv4 → kindUDPv4;
LOCATOR_PORT_INVALID → portInvalid; LOCATOR_ADDRESS_INVALID → addressInvalid;
CDRMessage_t (receiver copy) → InMsg; sourceVersion/sourceVendorId/sourceGuidPrefix/destGuidPrefix,
unicastReplyLocatorList/multicastReplyLocatorList, haveTimestamp/timestamp → same names in camelCase.
-/

namespace MoonDDS.MessageReceiverState

-- § Locators

/-- A locator: kind, 16 address octets, port. -/
structure Locator where
  kind : Nat
  address : List Nat
  port : Nat
  deriving DecidableEq, Repr

/-- LOCATOR_KIND_UDPv4 (RTPS value 1). -/
def kindUDPv4 : Nat := 1
/-- LOCATOR_PORT_INVALID (RTPS value 0). -/
def portInvalid : Nat := 0
/-- LOCATOR_ADDRESS_INVALID: sixteen zero octets. -/
def addressInvalid : List Nat := List.replicate 16 0

/-- The default reply locator appended by `reset()`. -/
def defLocator : Locator := { kind := kindUDPv4, address := addressInvalid, port := portInvalid }

/-- The default reply locator is a UDPv4 locator. -/
theorem defLocator_kind : defLocator.kind = 1 := rfl
/-- The default reply locator has an invalid (all-zero, 16-octet) address. -/
theorem defLocator_address : defLocator.address = List.replicate 16 0 ∧
    defLocator.address.length = 16 := ⟨rfl, rfl⟩
/-- The default reply locator has an invalid port. -/
theorem defLocator_port : defLocator.port = 0 := rfl

-- § Receiver state

/-- Endianness of the attached message. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- The receiver's view of the incoming message. -/
structure InMsg where
  buf : List Nat
  pos : Nat
  maxSize : Nat
  endian : Endian
  deriving DecidableEq, Repr

/-- The `MessageReceiver` fields. Versions/vendors/prefixes are opaque values of type `α`. -/
structure Receiver (α : Type) where
  msg : InMsg
  sourceVersion : α
  sourceVendorId : α
  sourceGuidPrefix : α
  destGuidPrefix : α
  unicast : List Locator
  multicast : List Locator
  haveTimestamp : Bool
  timestamp : α

/-- Constants the constructor uses: protocol version, unknown vendor, unknown prefix, invalid time. -/
structure Consts (α : Type) where
  protocolVersion : α
  vendorUnknown : α
  guidUnknown : α
  timeInvalid : α

/-- The constructor. `dest0`/`msg0` are the uninitialised destination prefix and default message. -/
def Receiver.init {α : Type} (c : Consts α) (dest0 : α) (msg0 : InMsg) : Receiver α :=
  { msg := msg0, sourceVersion := c.protocolVersion, sourceVendorId := c.vendorUnknown,
    sourceGuidPrefix := c.guidUnknown, destGuidPrefix := dest0, unicast := [], multicast := [],
    haveTimestamp := false, timestamp := c.timeInvalid }

/-- The constructor sets the source version to the protocol version. -/
theorem init_version {α} (c : Consts α) d m : (Receiver.init c d m).sourceVersion = c.protocolVersion := rfl
/-- The constructor sets the source vendor to unknown. -/
theorem init_vendor {α} (c : Consts α) d m : (Receiver.init c d m).sourceVendorId = c.vendorUnknown := rfl
/-- The constructor sets the source GUID prefix to unknown. -/
theorem init_srcGuid {α} (c : Consts α) d m : (Receiver.init c d m).sourceGuidPrefix = c.guidUnknown := rfl
/-- The constructor does not initialise the destination GUID prefix. -/
theorem init_destGuid {α} (c : Consts α) d m : (Receiver.init c d m).destGuidPrefix = d := rfl
/-- The constructor clears the timestamp flag and invalidates the timestamp. -/
theorem init_timestamp {α} (c : Consts α) d m :
    (Receiver.init c d m).haveTimestamp = false ∧ (Receiver.init c d m).timestamp = c.timeInvalid :=
  ⟨rfl, rfl⟩
/-- The constructor empties both reply-locator lists. -/
theorem init_lists {α} (c : Consts α) d m :
    (Receiver.init c d m).unicast = [] ∧ (Receiver.init c d m).multicast = [] := ⟨rfl, rfl⟩

-- § reset()

/-- `reset()`: the temporary constructor restores nothing; a default locator is appended to each list. -/
def Receiver.reset {α : Type} (r : Receiver α) : Receiver α :=
  { r with unicast := r.unicast ++ [defLocator], multicast := r.multicast ++ [defLocator] }

/-- reset() does not restore the source fields, timestamp or message. -/
theorem reset_keeps {α} (r : Receiver α) :
    r.reset.sourceVersion = r.sourceVersion ∧ r.reset.sourceVendorId = r.sourceVendorId ∧
    r.reset.sourceGuidPrefix = r.sourceGuidPrefix ∧ r.reset.destGuidPrefix = r.destGuidPrefix ∧
    r.reset.haveTimestamp = r.haveTimestamp ∧ r.reset.timestamp = r.timestamp ∧
    r.reset.msg = r.msg := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- reset() grows each reply-locator list by exactly one. -/
theorem reset_lengths {α} (r : Receiver α) :
    r.reset.unicast.length = r.unicast.length + 1 ∧
    r.reset.multicast.length = r.multicast.length + 1 := by
  simp [Receiver.reset]

/-- reset() appends the default locator at the end of each list. -/
theorem reset_last {α} (r : Receiver α) :
    r.reset.unicast.getLast? = some defLocator ∧ r.reset.multicast.getLast? = some defLocator := by
  simp [Receiver.reset]

/-- reset() keeps the existing locators as a prefix. -/
theorem reset_prefix {α} (r : Receiver α) :
    r.reset.unicast.take r.unicast.length = r.unicast := by
  simp [Receiver.reset]

/-- Applying reset() n times. -/
def resetN {α : Type} : Nat → Receiver α → Receiver α
  | 0, r => r
  | n + 1, r => resetN n r.reset

/-- n resets add n default locators to each list. -/
theorem reset_iter_length {α} (n : Nat) (r : Receiver α) :
    (resetN n r).unicast.length = r.unicast.length + n := by
  induction n generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [resetN]; rw [ih]; simp [Receiver.reset]; omega

-- § processMsg()

/-- Overwrite the address of the first locator with the first 16 given octets. -/
def setFirstAddress (l : List Locator) (addr : List Nat) : List Locator :=
  match l with
  | [] => []
  | x :: xs => { x with address := addr.take 16 } :: xs

/-- `short` length stored into the uint16 max_size. -/
def shortToU16 (len : Int) : Nat := (len % 65536).toNat

/-- `processMsg(participantguidprefix, address, data, length)`. -/
def Receiver.processMsg {α : Type} (r : Receiver α) (prefix_ : α) (address : List Nat)
    (data : List Nat) (length : Int) : Receiver α :=
  let r1 := r.reset
  { r1 with destGuidPrefix := prefix_, unicast := setFirstAddress r1.unicast address,
            msg := { r1.msg with buf := data, maxSize := shortToU16 length, pos := 0 } }

/-- processMsg sets the destination GUID prefix to the participant's prefix. -/
theorem process_dest {α} (r : Receiver α) p a d l : (r.processMsg p a d l).destGuidPrefix = p := rfl

/-- processMsg attaches the data as the message buffer and rewinds to position 0. -/
theorem process_msg {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).msg.buf = d ∧ (r.processMsg p a d l).msg.pos = 0 := ⟨rfl, rfl⟩

/-- A non-negative `short` length is stored unchanged as max_size. -/
theorem process_maxSize {α} (r : Receiver α) p a d (l : Int) (h0 : 0 ≤ l) (h : l < 32768) :
    (r.processMsg p a d l).msg.maxSize = l.toNat := by
  simp [Receiver.processMsg, shortToU16]; omega

/-- A negative `short` length wraps to a value ≥ 32768 in the uint16 max_size. -/
theorem process_maxSize_neg {α} (r : Receiver α) p a d (l : Int) (h0 : -32768 ≤ l) (h : l < 0) :
    32768 ≤ (r.processMsg p a d l).msg.maxSize := by
  simp [Receiver.processMsg, shortToU16]; omega

/-- processMsg keeps the message endianness. -/
theorem process_endian {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).msg.endian = r.msg.endian := rfl

/-- On a fresh receiver the first unicast reply locator gets the sender address (16 octets). -/
theorem process_first_unicast {α} (r : Receiver α) p a d l (h : r.unicast = []) :
    (r.processMsg p a d l).unicast =
      [{ kind := kindUDPv4, address := a.take 16, port := portInvalid }] := by
  simp [Receiver.processMsg, Receiver.reset, h, setFirstAddress, defLocator]

/-- When locators accumulated from earlier calls, only the first one (index 0) is overwritten. -/
theorem process_overwrites_index0 {α} (r : Receiver α) p a d l (x : Locator) (xs : List Locator)
    (h : r.unicast = x :: xs) :
    (r.processMsg p a d l).unicast = { x with address := a.take 16 } :: (xs ++ [defLocator]) := by
  simp [Receiver.processMsg, Receiver.reset, h, setFirstAddress]

/-- processMsg grows the multicast list by one default locator. -/
theorem process_multicast {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).multicast = r.multicast ++ [defLocator] := rfl

/-- processMsg parses nothing: the source fields and timestamp are left as they were. -/
theorem process_no_parse {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).sourceVersion = r.sourceVersion ∧
    (r.processMsg p a d l).sourceVendorId = r.sourceVendorId ∧
    (r.processMsg p a d l).sourceGuidPrefix = r.sourceGuidPrefix ∧
    (r.processMsg p a d l).haveTimestamp = r.haveTimestamp ∧
    (r.processMsg p a d l).timestamp = r.timestamp := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The unicast list length grows by one per processMsg call. -/
theorem process_unicast_length {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).unicast.length = r.unicast.length + 1 := by
  simp only [Receiver.processMsg, Receiver.reset]
  cases r.unicast <;> simp [setFirstAddress]

end MoonDDS.MessageReceiverState



## FILE: /mnt/user-data/outputs/CdrMessageReader.lean
/-!
# MODULE: cdr_message_reader
SOURCES: src/cpp/MessageReceiver.cpp, include/eprosimartps/MessageReceiver.h
The deserialization primitives of `MessageReceiver`: header magic check, entity id, raw and
reversed data, 16/32-bit integers, sequence numbers, octets and the inline parameter list.

## Source semantics
* Bounded reads fail (return false, position unchanged) when `pos + n >= max_size`; with the
  non-strict comparison the final n bytes of a message can never be read.
* `readData` copies n bytes from pos without a bound check and without advancing;
  `readDataReversed` copies them in reverse order.
* `readInt32`/`readUInt32`/`readInt16` copy in order when the message endianness equals the
  host endianness (DEFAULT_ENDIAN) and reversed otherwise: the value obtained is the bytes
  decoded in the message endianness, whatever the host; they advance by 4/4/2.
* `readEntityId` copies four octets verbatim and advances by 4.
* `readSequenceNumber` checks 8 bytes, then reads high (int32) and low (uint32): advance 8.
* `readOctet` reads one octet and advances by 1.
* `readParameterList` repeatedly reads an id; on PID_SENTINEL (0x0001) it skips the
  sentinel's 2-octet length and stops; otherwise reads a length, copies that many value
  octets, appends the parameter in order and skips the value.
* `extractHeader` checks the absolute octets 0..3 against 'R','T','P','S' and returns false on
  mismatch; otherwise returns true without filling the header.

## Form template identifiers
CDRMessage_t → RMsg; DEFAULT_ENDIAN → host (parameter); readData → readData;
readDataReversed → readDataReversed; readInt32 → readInt32; readUInt32 → readUInt32;
readInt16 → readInt16; readEntityId → readEntityId; readSequenceNumber → readSequenceNumber;
readOctet → readOctet; readParameterList → readParamList (with loop fuel);
Parameter_t → Param; PID_SENTINEL → pidSentinel; extractHeader → extractHeader.
-/

namespace MoonDDS.CdrMessageReader

-- § Encodings

/-- Endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit decoding in an endianness. -/
def dec16 : Endian → List Nat → Nat
  | .big, [a, b] => a * 256 + b
  | .little, [a, b] => b * 256 + a
  | _, _ => 0

/-- 32-bit decoding in an endianness. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- Decoding reversed bytes in one endianness equals decoding the bytes in the other. -/
theorem dec32_rev (a b c d : Nat) :
    dec32 .big [d, c, b, a] = dec32 .little [a, b, c, d] ∧
    dec32 .little [d, c, b, a] = dec32 .big [a, b, c, d] := by
  simp [dec32]

-- § Message view

/-- Incoming message: bytes, read position, max_size, endianness. -/
structure RMsg where
  buf : List Nat
  pos : Nat
  maxSize : Nat
  endian : Endian
  deriving DecidableEq, Repr

/-- Octet at an absolute index (0 past the end of the given bytes). -/
def byteAt (m : RMsg) (i : Nat) : Nat := m.buf.getD i 0

/-- `readData`: n octets from pos, no bound check, no advance. -/
def readData (m : RMsg) (n : Nat) : List Nat := (List.range n).map (fun i => byteAt m (m.pos + i))

/-- `readDataReversed`: the same octets in reverse order. -/
def readDataReversed (m : RMsg) (n : Nat) : List Nat := (readData m n).reverse

/-- readData always yields exactly n octets. -/
theorem readData_length (m : RMsg) (n : Nat) : (readData m n).length = n := by simp [readData]

/-- readData copies the octets starting at the current position in order. -/
theorem readData_four (m : RMsg) :
    readData m 4 = [byteAt m m.pos, byteAt m (m.pos + 1), byteAt m (m.pos + 2), byteAt m (m.pos + 3)] := by
  simp [readData, List.range_succ]

/-- readDataReversed copies the octets in reverse order. -/
theorem readDataReversed_four (m : RMsg) :
    readDataReversed m 4 =
      [byteAt m (m.pos + 3), byteAt m (m.pos + 2), byteAt m (m.pos + 1), byteAt m m.pos] := by
  simp [readDataReversed, readData_four]

/-- readData does not depend on max_size: it performs no bound check. -/
theorem readData_unbounded (m : RMsg) (n k : Nat) : readData { m with maxSize := k } n = readData m n := rfl

-- § Fixed-width reads

/-- `readOctet`. -/
def readOctet (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 1 ≥ m.maxSize then none else some (byteAt m m.pos, { m with pos := m.pos + 1 })

/-- `readEntityId`: four octets verbatim. -/
def readEntityId (m : RMsg) : Option (List Nat × RMsg) :=
  if m.pos + 4 ≥ m.maxSize then none else some (readData m 4, { m with pos := m.pos + 4 })

/-- `readInt32` with host endianness `host`. -/
def readInt32 (host : Endian) (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 4 ≥ m.maxSize then none
  else
    let raw := if m.endian = host then readData m 4 else readDataReversed m 4
    some (dec32 host raw, { m with pos := m.pos + 4 })

/-- `readUInt32` (same bytes as readInt32; value is the 32-bit pattern). -/
def readUInt32 (host : Endian) (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 4 ≥ m.maxSize then none
  else
    let raw := if m.endian = host then readData m 4 else readDataReversed m 4
    some (dec32 host raw, { m with pos := m.pos + 4 })

/-- `readInt16`. -/
def readInt16 (host : Endian) (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 2 ≥ m.maxSize then none
  else
    let raw := if m.endian = host then [byteAt m m.pos, byteAt m (m.pos + 1)]
               else [byteAt m (m.pos + 1), byteAt m m.pos]
    some (dec16 host raw, { m with pos := m.pos + 2 })

/-- readOctet reads the octet at pos and advances by one. -/
theorem readOctet_spec (m : RMsg) (h : m.pos + 1 < m.maxSize) :
    readOctet m = some (byteAt m m.pos, { m with pos := m.pos + 1 }) := by
  simp [readOctet]; omega

/-- The last octet of a message is never readable (non-strict bound). -/
theorem readOctet_last (m : RMsg) (h : m.pos + 1 = m.maxSize) : readOctet m = none := by
  simp [readOctet]; omega

/-- readEntityId copies four octets verbatim, independent of endianness. -/
theorem readEntityId_spec (m : RMsg) (h : m.pos + 4 < m.maxSize) :
    readEntityId m = some (readData m 4, { m with pos := m.pos + 4 }) := by
  simp [readEntityId]; omega

/-- readInt32 yields the bytes decoded in the message endianness, for any host endianness. -/
theorem readInt32_spec (host : Endian) (m : RMsg) :
    readInt32 host m = if m.pos + 4 ≥ m.maxSize then none
      else some (dec32 m.endian (readData m 4), { m with pos := m.pos + 4 }) := by
  unfold readInt32
  split
  · rfl
  · rw [readData_four, readDataReversed_four]
    cases host <;> cases he : m.endian <;> simp [dec32]

/-- A bounded 32-bit read fails exactly when pos + 4 ≥ max_size. -/
theorem readInt32_fail (host : Endian) (m : RMsg) : readInt32 host m = none ↔ m.pos + 4 ≥ m.maxSize := by
  rw [readInt32_spec]; split <;> simp_all

/-- When exactly four octets remain they cannot be read. -/
theorem readInt32_tail (host : Endian) (m : RMsg) (h : m.pos + 4 = m.maxSize) : readInt32 host m = none :=
  (readInt32_fail host m).2 (by omega)

/-- readUInt32 and readInt32 read the same bit pattern. -/
theorem readUInt32_eq (host : Endian) (m : RMsg) : readUInt32 host m = readInt32 host m := rfl

/-- readInt16 yields the two bytes decoded in the message endianness, for any host. -/
theorem readInt16_spec (host : Endian) (m : RMsg) :
    readInt16 host m = if m.pos + 2 ≥ m.maxSize then none
      else some (dec16 m.endian [byteAt m m.pos, byteAt m (m.pos + 1)], { m with pos := m.pos + 2 }) := by
  unfold readInt16
  split
  · rfl
  · cases host <;> cases he : m.endian <;> simp [dec16]

/-- `readSequenceNumber`: bound check on 8, then high and low. -/
def readSequenceNumber (host : Endian) (m : RMsg) : Option ((Nat × Nat) × RMsg) :=
  if m.pos + 8 ≥ m.maxSize then none
  else
    match readInt32 host m with
    | none => none
    | some (hi, m1) =>
      match readUInt32 host m1 with
      | none => none
      | some (lo, m2) => some ((hi, lo), m2)

/-- readSequenceNumber reads high then low in message endianness and advances by eight. -/
theorem readSequenceNumber_spec (host : Endian) (m : RMsg) (h : m.pos + 8 < m.maxSize) :
    readSequenceNumber host m =
      some ((dec32 m.endian (readData m 4), dec32 m.endian (readData { m with pos := m.pos + 4 } 4)),
            { m with pos := m.pos + 8 }) := by
  have h1 : ¬ (m.pos + 8 ≥ m.maxSize) := by omega
  have h2 : ¬ (m.pos + 4 ≥ m.maxSize) := by omega
  have h3 : ¬ (m.pos + 4 + 4 ≥ m.maxSize) := by omega
  simp only [readSequenceNumber, h1, ite_false, readUInt32_eq, readInt32_spec, h2]

/-- readSequenceNumber fails exactly when fewer than nine octets lie before max_size. -/
theorem readSequenceNumber_fail (host : Endian) (m : RMsg) (h : m.pos + 8 ≥ m.maxSize) :
    readSequenceNumber host m = none := by
  simp [readSequenceNumber, h]

-- § Parameter list

/-- An inline parameter. -/
structure Param where
  parameterId : Nat
  length : Nat
  value : List Nat
  deriving DecidableEq, Repr

/-- PID_SENTINEL (RTPS value 0x0001). -/
def pidSentinel : Nat := 1

/-- `readParameterList`, with `fuel` bounding the loop. A failed bounded read aborts (none). -/
def readParamList (host : Endian) : Nat → RMsg → List Param → Option (List Param × RMsg)
  | 0, _, _ => none
  | fuel + 1, m, acc =>
    match readInt16 host m with
    | none => none
    | some (pid, m1) =>
      if pid = pidSentinel then some (acc, { m1 with pos := m1.pos + 2 })
      else
        match readInt16 host m1 with
        | none => none
        | some (len, m2) =>
          readParamList host fuel { m2 with pos := m2.pos + len }
            (acc ++ [{ parameterId := pid, length := len, value := readData m2 len }])

/-- A sentinel id ends the list and skips its 2-octet length field. -/
theorem paramList_sentinel (host : Endian) (fuel : Nat) (m m1 : RMsg) (acc : List Param)
    (h : readInt16 host m = some (pidSentinel, m1)) :
    readParamList host (fuel + 1) m acc = some (acc, { m1 with pos := m1.pos + 2 }) := by
  simp [readParamList, h]

/-- A non-sentinel id reads a length, records the value octets and skips them. -/
theorem paramList_step (host : Endian) (fuel : Nat) (m m1 m2 : RMsg) (acc : List Param) (pid len : Nat)
    (h1 : readInt16 host m = some (pid, m1)) (hp : pid ≠ pidSentinel)
    (h3 : readInt16 host m1 = some (len, m2)) :
    readParamList host (fuel + 1) m acc =
      readParamList host fuel { m2 with pos := m2.pos + len }
        (acc ++ [{ parameterId := pid, length := len, value := readData m2 len }]) := by
  simp [readParamList, h1, hp, h3]

/-- Each recorded parameter value has exactly the announced length. -/
theorem param_value_length (m2 : RMsg) (pid len : Nat) :
    ({ parameterId := pid, length := len, value := readData m2 len } : Param).value.length = len :=
  readData_length m2 len

/-- A failed id read aborts the list. -/
theorem paramList_fail (host : Endian) (fuel : Nat) (m : RMsg) (acc : List Param)
    (h : readInt16 host m = none) : readParamList host (fuel + 1) m acc = none := by
  simp [readParamList, h]

/-- Parameters are kept in reading order: the result extends what was already read. -/
theorem paramList_prefix (host : Endian) (fuel : Nat) :
    ∀ (m : RMsg) (acc l : List Param) (m' : RMsg),
      readParamList host fuel m acc = some (l, m') → ∃ rest, l = acc ++ rest := by
  induction fuel with
  | zero => intro m acc l m' h; simp [readParamList] at h
  | succ f ih =>
    intro m acc l m' h
    simp only [readParamList] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨[], by simp⟩
      · split at h
        · cases h
        · obtain ⟨rest, hr⟩ := ih _ _ _ _ h
          exact ⟨_, by rw [hr, List.append_assoc]⟩

-- § Header magic

/-- `extractHeader`: compares absolute octets 0..3 with 'R','T','P','S'; no field is parsed. -/
def extractHeader (m : RMsg) : Bool :=
  byteAt m 0 == 82 && byteAt m 1 == 84 && byteAt m 2 == 80 && byteAt m 3 == 83

/-- extractHeader succeeds exactly when the message starts with "RTPS". -/
theorem extractHeader_iff (m : RMsg) :
    extractHeader m = true ↔
      byteAt m 0 = 82 ∧ byteAt m 1 = 84 ∧ byteAt m 2 = 80 ∧ byteAt m 3 = 83 := by
  simp [extractHeader, Bool.and_eq_true, and_assoc]

/-- extractHeader uses absolute offsets: the read position is irrelevant. -/
theorem extractHeader_pos (m : RMsg) (p : Nat) : extractHeader { m with pos := p } = extractHeader m := rfl

/-- A message beginning with "RTPS" passes, whatever follows. -/
theorem extractHeader_magic (rest : List Nat) (p k : Nat) (e : Endian) :
    extractHeader { buf := [82, 84, 80, 83] ++ rest, pos := p, maxSize := k, endian := e } = true := rfl

end MoonDDS.CdrMessageReader



## FILE: /mnt/user-data/outputs/HeartbeatSubmessage.lean
/-!
# MODULE: heartbeat_submessage
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp, include/eprosimartps/CDRMessageCreator.h
Construction of an RTPS HEARTBEAT submessage (`createSubmessageHeartbeat`) and of a complete
RTPS message holding one heartbeat (`createMessageHeartbeat`).

## Source semantics
* The submessage body is serialized into a fresh temporary message before any flag is
  looked at: readerId (4), writerId (4), firstSN (8), lastSN (8), count (4) = 28 octets, in
  the temporary's initial endianness; the flags therefore never change the body bytes.
* The flags octet is reset to 0 and then, in a loop executed 8 times, bit 0 is set when
  endiannessFlag holds, bit 1 when finalFlag holds and bit 2 when livelinessFlag holds; the
  temporary's endianness becomes BIGEND when endiannessFlag holds, LITTLEEND otherwise.
  The loop is idempotent: one pass gives the same result as eight.
* The computed flags are stored back into the caller's submessage header.
* Then a submessage header (id taken from the caller's header as given, flags, body length)
  is written to the output, followed by the body; the output length is set to its position.
  The function always returns true (the `catch(int)` path is unreachable).
* `createMessageHeartbeat` writes a default RTPS header (protocol version, vendor unknown)
  carrying the given GUID prefix, builds the submessage in a fresh (big-endian) temporary,
  appends it and sets the length to the position.

## Form template identifiers
SubmsgHeartbeat_t → Heartbeat; SubmessageHeader.flags → Heartbeat.flags;
SubmessageHeader.submessageId → Heartbeat.submessageId; the `for(i=7..0)` loop → flagLoop / flagStep;
createSubmessageHeartbeat → createSubmessage; createMessageHeartbeat → createMessage;
CDRMessage_t output → Out; initial temporary endianness → e0; BIT(k) → 2^k.
-/

namespace MoonDDS.HeartbeatSubmessage

-- § Encodings

/-- Endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit encoding. -/
def enc16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 32-bit encoding. -/
def enc32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 32-bit decoding. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- A 32-bit field is four octets. -/
theorem enc32_length (e : Endian) (n : Nat) : (enc32 e n).length = 4 := by cases e <;> rfl
/-- A 16-bit field is two octets. -/
theorem enc16_length (e : Endian) (n : Nat) : (enc16 e n).length = 2 := by cases e <;> rfl

/-- Sequence number (high, low as 32-bit patterns). -/
structure SeqNum where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

/-- Sequence number bytes: high then low. -/
def snBytes (e : Endian) (s : SeqNum) : List Nat := enc32 e s.high ++ enc32 e s.low

/-- A sequence number is eight octets. -/
theorem snBytes_length (e : Endian) (s : SeqNum) : (snBytes e s).length = 8 := by
  simp [snBytes, enc32_length]

-- § Heartbeat record and flags

/-- `SubmsgHeartbeat_t` (header id/flags inlined). -/
structure Heartbeat where
  submessageId : Nat
  flags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  firstSN : SeqNum
  lastSN : SeqNum
  count : Nat

/-- One pass of the flag loop: (flags, temporary endianness) ↦ updated pair. -/
def flagStep (h : Heartbeat) (st : Nat × Endian) : Nat × Endian :=
  let p : Nat × Endian := if h.endiannessFlag then (st.1 ||| 1, .big) else (st.1, .little)
  let f := if h.finalFlag then p.1 ||| 2 else p.1
  let f := if h.livelinessFlag then f ||| 4 else f
  (f, p.2)

/-- The loop run k times. -/
def flagLoop (h : Heartbeat) : Nat → Nat × Endian → Nat × Endian
  | 0, st => st
  | k + 1, st => flagLoop h k (flagStep h st)

/-- Expected flags octet. -/
def flagValue (h : Heartbeat) : Nat :=
  (if h.endiannessFlag then 1 else 0) + (if h.finalFlag then 2 else 0) +
    (if h.livelinessFlag then 4 else 0)

/-- Expected temporary endianness. -/
def endianOf (h : Heartbeat) : Endian := if h.endiannessFlag then .big else .little

/-- One pass from zero flags yields the expected flags and endianness. -/
theorem flagStep_zero (h : Heartbeat) (e : Endian) : flagStep h (0, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases h.livelinessFlag <;> cases e <;> decide

/-- A further pass changes nothing. -/
theorem flagStep_fix (h : Heartbeat) (e : Endian) :
    flagStep h (flagValue h, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases h.livelinessFlag <;> cases e <;> decide

/-- Once reached, the expected state is stable under the loop. -/
theorem flagLoop_fix (h : Heartbeat) (k : Nat) :
    flagLoop h k (flagValue h, endianOf h) = (flagValue h, endianOf h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [flagLoop, flagStep_fix, ih]

/-- Any positive number of passes from zero gives the expected state (loop idempotence). -/
theorem flagLoop_pos (h : Heartbeat) (k : Nat) (e : Endian) :
    flagLoop h (k + 1) (0, e) = (flagValue h, endianOf h) := by
  simp only [flagLoop, flagStep_zero, flagLoop_fix]

/-- The eight-pass loop of the source gives the expected state. -/
theorem flagLoop_eight (h : Heartbeat) (e : Endian) :
    flagLoop h 8 (0, e) = (flagValue h, endianOf h) := flagLoop_pos h 7 e

/-- Bit 0 of the flags is set exactly when endiannessFlag holds. -/
theorem bit0_iff (h : Heartbeat) : flagValue h % 2 = 1 ↔ h.endiannessFlag = true := by
  unfold flagValue
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases h.livelinessFlag <;> decide

/-- Bit 1 of the flags is set exactly when finalFlag holds. -/
theorem bit1_iff (h : Heartbeat) : flagValue h / 2 % 2 = 1 ↔ h.finalFlag = true := by
  unfold flagValue
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases h.livelinessFlag <;> decide

/-- Bit 2 of the flags is set exactly when livelinessFlag holds. -/
theorem bit2_iff (h : Heartbeat) : flagValue h / 4 % 2 = 1 ↔ h.livelinessFlag = true := by
  unfold flagValue
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases h.livelinessFlag <;> decide

/-- No other flag bit is ever set. -/
theorem flags_lt_8 (h : Heartbeat) : flagValue h < 8 := by
  unfold flagValue
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases h.livelinessFlag <;> decide

/-- The temporary becomes big-endian exactly when endiannessFlag holds. -/
theorem endian_big_iff (h : Heartbeat) : endianOf h = .big ↔ h.endiannessFlag = true := by
  unfold endianOf; cases h.endiannessFlag <;> decide

-- § Body

/-- Body bytes, serialized in the temporary's initial endianness `e0`. -/
def body (e0 : Endian) (h : Heartbeat) : List Nat :=
  h.readerId ++ h.writerId ++ snBytes e0 h.firstSN ++ snBytes e0 h.lastSN ++ enc32 e0 h.count

/-- The body does not depend on any flag nor on the previous flags octet. -/
theorem body_flag_independent (e0 : Endian) (h : Heartbeat) (a b c : Bool) (x : Nat) :
    body e0 { h with endiannessFlag := a, finalFlag := b, livelinessFlag := c, flags := x } =
      body e0 h := rfl

/-- With 4-octet entity ids the body is 28 octets. -/
theorem body_length (e0 : Endian) (h : Heartbeat) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) : (body e0 h).length = 28 := by
  simp [body, snBytes_length, enc32_length, hr, hw]

/-- The body begins with the reader id followed by the writer id. -/
theorem body_ids (e0 : Endian) (h : Heartbeat) (hr : h.readerId.length = 4) :
    (body e0 h).take 4 = h.readerId := by
  simp [body, List.append_assoc, hr]

/-- The count is the last four octets and decodes back. -/
theorem body_count (e0 : Endian) (h : Heartbeat) (hc : h.count < 4294967296) :
    dec32 e0 ((body e0 h).drop ((body e0 h).length - 4)) = h.count := by
  show dec32 e0 ((h.readerId ++ h.writerId ++ snBytes e0 h.firstSN ++ snBytes e0 h.lastSN ++
      enc32 e0 h.count).drop ((h.readerId ++ h.writerId ++ snBytes e0 h.firstSN ++
      snBytes e0 h.lastSN ++ enc32 e0 h.count).length - 4)) = h.count
  rw [List.length_append, enc32_length, Nat.add_sub_cancel, List.drop_left]
  cases e0 <;> simp only [enc32, dec32] <;> omega

-- § Submessage and message

/-- Output message: written bytes, endianness, length field. -/
structure Out where
  buf : List Nat
  endian : Endian
  length : Nat

/-- `createSubmessageHeartbeat`: (result, output, updated record, temporary endianness). -/
def createSubmessage (out : Out) (e0 : Endian) (h : Heartbeat) : Bool × Out × Heartbeat × Endian :=
  let st := flagLoop h 8 (0, e0)
  let h' := { h with flags := st.1 }
  let b := body e0 h
  let buf := out.buf ++ [h'.submessageId, h'.flags] ++ enc16 out.endian b.length ++ b
  (true, { out with buf := buf, length := buf.length }, h', st.2)

/-- createSubmessageHeartbeat always returns true. -/
theorem createSubmessage_ok (o : Out) (e0 : Endian) (h : Heartbeat) :
    (createSubmessage o e0 h).1 = true := rfl

/-- The computed flags are stored back into the caller's record; nothing else changes there. -/
theorem createSubmessage_record (o : Out) (e0 : Endian) (h : Heartbeat) :
    (createSubmessage o e0 h).2.2.1 = { h with flags := flagValue h } := by
  simp [createSubmessage, flagLoop_eight]

/-- The temporary ends big-endian iff endiannessFlag (after the body was written). -/
theorem createSubmessage_endian (o : Out) (e0 : Endian) (h : Heartbeat) :
    (createSubmessage o e0 h).2.2.2 = endianOf h := by
  simp [createSubmessage, flagLoop_eight]

/-- Output layout: previous bytes, id, flags, body length, body. -/
theorem createSubmessage_bytes (o : Out) (e0 : Endian) (h : Heartbeat) :
    (createSubmessage o e0 h).2.1.buf =
      o.buf ++ [h.submessageId, flagValue h] ++ enc16 o.endian (body e0 h).length ++ body e0 h := by
  simp [createSubmessage, flagLoop_eight]

/-- The submessage id is copied from the caller's header, not forced to HEARTBEAT. -/
theorem createSubmessage_id (o : Out) (e0 : Endian) (h : Heartbeat) :
    (createSubmessage o e0 h).2.1.buf.getD o.buf.length 0 = h.submessageId := by
  rw [createSubmessage_bytes]; simp [List.getD_eq_getElem?_getD, List.append_assoc]

/-- The output length field equals the output position. -/
theorem createSubmessage_length (o : Out) (e0 : Endian) (h : Heartbeat) :
    (createSubmessage o e0 h).2.1.length = (createSubmessage o e0 h).2.1.buf.length := rfl

/-- The submessage adds 32 octets (4 header + 28 body). -/
theorem createSubmessage_size (o : Out) (e0 : Endian) (h : Heartbeat) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (createSubmessage o e0 h).2.1.buf.length = o.buf.length + 32 := by
  rw [createSubmessage_bytes]; simp [body_length e0 h hr hw, enc16_length]

/-- RTPS header bytes with vendor unknown (0,0). -/
def headerBytes (vMajor vMinor : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, vMajor, vMinor, 0, 0] ++ guid

/-- `createMessageHeartbeat`: header, then the submessage built in a fresh big-endian temporary. -/
def createMessage (vMajor vMinor : Nat) (guid : List Nat) (e0 : Endian) (out : Out) (h : Heartbeat) :
    Bool × Out × Heartbeat :=
  let r := createSubmessage { buf := [], endian := .big, length := 0 } e0 h
  let buf := out.buf ++ headerBytes vMajor vMinor guid ++ r.2.1.buf
  (true, { out with buf := buf, length := buf.length }, r.2.2.1)

/-- createMessageHeartbeat always returns true. -/
theorem createMessage_ok a b g e0 o h : (createMessage a b g e0 o h).1 = true := rfl

/-- The message is the header followed by the submessage (big-endian length field). -/
theorem createMessage_bytes a b g e0 (o : Out) h :
    (createMessage a b g e0 o h).2.1.buf =
      o.buf ++ headerBytes a b g ++ ([h.submessageId, flagValue h] ++
        enc16 .big (body e0 h).length ++ body e0 h) := by
  simp [createMessage, createSubmessage, flagLoop_eight]

/-- On an empty output the message starts with "RTPS" and is 52 octets long. -/
theorem createMessage_shape a b (g : List Nat) e0 (h : Heartbeat) (hg : g.length = 12)
    (hr : h.readerId.length = 4) (hw : h.writerId.length = 4) :
    let r := (createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1
    r.buf.take 4 = [82, 84, 80, 83] ∧ r.buf.length = 52 ∧ r.length = 52 := by
  simp [createMessage, createSubmessage, headerBytes, body_length e0 h hr hw, enc16_length, hg]

/-- The GUID prefix is carried in octets 8..19 of the header. -/
theorem createMessage_guid a b (g : List Nat) e0 (h : Heartbeat) (hg : g.length = 12) :
    (((createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1.buf.drop 8).take 12) = g := by
  simp [createMessage, headerBytes, hg]

/-- The record returned by createMessageHeartbeat carries the computed flags. -/
theorem createMessage_record a b g e0 o (h : Heartbeat) :
    (createMessage a b g e0 o h).2.2 = { h with flags := flagValue h } := by
  simp [createMessage, createSubmessage, flagLoop_eight]

end MoonDDS.HeartbeatSubmessage



## FILE: /mnt/user-data/outputs/AckNackSubmessage.lean
/-!
# MODULE: acknack_submessage
SOURCES: src/cpp/submessages/AckNackMsg.hpp, include/eprosimartps/CDRMessageCreator.h
Construction of an RTPS ACKNACK submessage (`createSubmessageAcknack`) and of a complete RTPS
message holding one acknack (`createMessageAcknack`).

## Source semantics
* The body is serialized into a fresh temporary before any flag is looked at: readerId (4),
  writerId (4), readerSNState (SN-set: base 8, numBits 4, 4 per bitmap word), count (4), in the
  temporary's initial endianness; the flags never change the body bytes.
* The flags octet is reset to 0 and then, in a loop executed 8 times, bit 0 is set when
  endiannessFlag holds and bit 1 when finalFlag holds; the temporary's endianness becomes
  BIGEND when endiannessFlag holds, LITTLEEND otherwise. One pass equals eight passes.
* The computed flags are stored back into the caller's submessage header.
* A submessage header (id as given by the caller, flags, body length) and the body are
  written to the output, whose length is set to its position; the result is always true.
* `createMessageAcknack` writes a default RTPS header (protocol version, vendor unknown) with
  the GUID prefix, builds the submessage in a fresh big-endian temporary, appends it and sets
  the length to the position.

## Form template identifiers
SubmsgAcknack_t → AckNack; SequenceNumberSet_t → SNSet; readerSNState → readerSNState;
the `for(i=7..0)` loop → flagLoop / flagStep; createSubmessageAcknack → createSubmessage;
createMessageAcknack → createMessage; CDRMessage_t output → Out; initial temporary endianness → e0.
-/

namespace MoonDDS.AckNackSubmessage

-- § Encodings

/-- Endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit encoding. -/
def enc16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 32-bit encoding. -/
def enc32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 32-bit decoding. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- A 32-bit field is four octets. -/
theorem enc32_length (e : Endian) (n : Nat) : (enc32 e n).length = 4 := by cases e <;> rfl
/-- A 16-bit field is two octets. -/
theorem enc16_length (e : Endian) (n : Nat) : (enc16 e n).length = 2 := by cases e <;> rfl

/-- Sequence number (high, low as 32-bit patterns). -/
structure SeqNum where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

/-- Sequence number bytes: high then low. -/
def snBytes (e : Endian) (s : SeqNum) : List Nat := enc32 e s.high ++ enc32 e s.low

/-- A sequence number is eight octets. -/
theorem snBytes_length (e : Endian) (s : SeqNum) : (snBytes e s).length = 8 := by
  simp [snBytes, enc32_length]

/-- Sequence-number set: bitmap base, number of bits, 32-bit bitmap words (RTPS layout). -/
structure SNSet where
  base : SeqNum
  numBits : Nat
  bitmap : List Nat

/-- Bytes of a sequence-number set. -/
def snsetBytes (e : Endian) (s : SNSet) : List Nat :=
  snBytes e s.base ++ enc32 e s.numBits ++ s.bitmap.flatMap (enc32 e)

/-- An SN-set occupies 12 octets plus 4 per bitmap word. -/
theorem snsetBytes_length (e : Endian) (s : SNSet) :
    (snsetBytes e s).length = 12 + 4 * s.bitmap.length := by
  simp only [snsetBytes, List.length_append, snBytes_length, enc32_length]
  have : ∀ l : List Nat, (l.flatMap (enc32 e)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, enc32_length, ih]; omega
  rw [this]

-- § AckNack record and flags

/-- `SubmsgAcknack_t` (header id/flags inlined). -/
structure AckNack where
  submessageId : Nat
  flags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : List Nat
  writerId : List Nat
  readerSNState : SNSet
  count : Nat

/-- One pass of the flag loop. -/
def flagStep (h : AckNack) (st : Nat × Endian) : Nat × Endian :=
  let p : Nat × Endian := if h.endiannessFlag then (st.1 ||| 1, .big) else (st.1, .little)
  let f := if h.finalFlag then p.1 ||| 2 else p.1
  (f, p.2)

/-- The loop run k times. -/
def flagLoop (h : AckNack) : Nat → Nat × Endian → Nat × Endian
  | 0, st => st
  | k + 1, st => flagLoop h k (flagStep h st)

/-- Expected flags octet. -/
def flagValue (h : AckNack) : Nat :=
  (if h.endiannessFlag then 1 else 0) + (if h.finalFlag then 2 else 0)

/-- Expected temporary endianness. -/
def endianOf (h : AckNack) : Endian := if h.endiannessFlag then .big else .little

/-- One pass from zero flags yields the expected flags and endianness. -/
theorem flagStep_zero (h : AckNack) (e : Endian) : flagStep h (0, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases e <;> decide

/-- A further pass changes nothing. -/
theorem flagStep_fix (h : AckNack) (e : Endian) :
    flagStep h (flagValue h, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases h.finalFlag <;> cases e <;> decide

/-- Once reached, the expected state is stable under the loop. -/
theorem flagLoop_fix (h : AckNack) (k : Nat) :
    flagLoop h k (flagValue h, endianOf h) = (flagValue h, endianOf h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [flagLoop, flagStep_fix, ih]

/-- Any positive number of passes from zero gives the expected state (loop idempotence). -/
theorem flagLoop_pos (h : AckNack) (k : Nat) (e : Endian) :
    flagLoop h (k + 1) (0, e) = (flagValue h, endianOf h) := by
  simp only [flagLoop, flagStep_zero, flagLoop_fix]

/-- The eight-pass loop of the source gives the expected state. -/
theorem flagLoop_eight (h : AckNack) (e : Endian) :
    flagLoop h 8 (0, e) = (flagValue h, endianOf h) := flagLoop_pos h 7 e

/-- Bit 0 of the flags is set exactly when endiannessFlag holds. -/
theorem bit0_iff (h : AckNack) : flagValue h % 2 = 1 ↔ h.endiannessFlag = true := by
  unfold flagValue; cases h.endiannessFlag <;> cases h.finalFlag <;> decide

/-- Bit 1 of the flags is set exactly when finalFlag holds. -/
theorem bit1_iff (h : AckNack) : flagValue h / 2 % 2 = 1 ↔ h.finalFlag = true := by
  unfold flagValue; cases h.endiannessFlag <;> cases h.finalFlag <;> decide

/-- No other flag bit is ever set (in particular no liveliness bit). -/
theorem flags_lt_4 (h : AckNack) : flagValue h < 4 := by
  unfold flagValue; cases h.endiannessFlag <;> cases h.finalFlag <;> decide

/-- The temporary becomes big-endian exactly when endiannessFlag holds. -/
theorem endian_big_iff (h : AckNack) : endianOf h = .big ↔ h.endiannessFlag = true := by
  unfold endianOf; cases h.endiannessFlag <;> decide

-- § Body

/-- Body bytes, serialized in the temporary's initial endianness `e0`. -/
def body (e0 : Endian) (h : AckNack) : List Nat :=
  h.readerId ++ h.writerId ++ snsetBytes e0 h.readerSNState ++ enc32 e0 h.count

/-- The body does not depend on any flag nor on the previous flags octet. -/
theorem body_flag_independent (e0 : Endian) (h : AckNack) (a b : Bool) (x : Nat) :
    body e0 { h with endiannessFlag := a, finalFlag := b, flags := x } = body e0 h := rfl

/-- With 4-octet entity ids the body is 24 octets plus 4 per bitmap word. -/
theorem body_length (e0 : Endian) (h : AckNack) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (body e0 h).length = 24 + 4 * h.readerSNState.bitmap.length := by
  simp [body, snsetBytes_length, enc32_length, hr, hw]; omega

/-- The body begins with the reader id. -/
theorem body_ids (e0 : Endian) (h : AckNack) (hr : h.readerId.length = 4) :
    (body e0 h).take 4 = h.readerId := by
  simp [body, List.append_assoc, hr]

/-- The count is the last four octets and decodes back. -/
theorem body_count (e0 : Endian) (h : AckNack) (hc : h.count < 4294967296) :
    dec32 e0 ((body e0 h).drop ((body e0 h).length - 4)) = h.count := by
  show dec32 e0 ((h.readerId ++ h.writerId ++ snsetBytes e0 h.readerSNState ++
      enc32 e0 h.count).drop ((h.readerId ++ h.writerId ++ snsetBytes e0 h.readerSNState ++
      enc32 e0 h.count).length - 4)) = h.count
  rw [List.length_append, enc32_length, Nat.add_sub_cancel, List.drop_left]
  cases e0 <;> simp only [enc32, dec32] <;> omega

-- § Submessage and message

/-- Output message: written bytes, endianness, length field. -/
structure Out where
  buf : List Nat
  endian : Endian
  length : Nat

/-- `createSubmessageAcknack`: (result, output, updated record, temporary endianness). -/
def createSubmessage (out : Out) (e0 : Endian) (h : AckNack) : Bool × Out × AckNack × Endian :=
  let st := flagLoop h 8 (0, e0)
  let h' := { h with flags := st.1 }
  let b := body e0 h
  let buf := out.buf ++ [h'.submessageId, h'.flags] ++ enc16 out.endian b.length ++ b
  (true, { out with buf := buf, length := buf.length }, h', st.2)

/-- createSubmessageAcknack always returns true. -/
theorem createSubmessage_ok (o : Out) (e0 : Endian) (h : AckNack) :
    (createSubmessage o e0 h).1 = true := rfl

/-- The computed flags are stored back into the caller's record; nothing else changes there. -/
theorem createSubmessage_record (o : Out) (e0 : Endian) (h : AckNack) :
    (createSubmessage o e0 h).2.2.1 = { h with flags := flagValue h } := by
  simp [createSubmessage, flagLoop_eight]

/-- The temporary ends big-endian iff endiannessFlag (after the body was written). -/
theorem createSubmessage_endian (o : Out) (e0 : Endian) (h : AckNack) :
    (createSubmessage o e0 h).2.2.2 = endianOf h := by
  simp [createSubmessage, flagLoop_eight]

/-- Output layout: previous bytes, id, flags, body length, body. -/
theorem createSubmessage_bytes (o : Out) (e0 : Endian) (h : AckNack) :
    (createSubmessage o e0 h).2.1.buf =
      o.buf ++ [h.submessageId, flagValue h] ++ enc16 o.endian (body e0 h).length ++ body e0 h := by
  simp [createSubmessage, flagLoop_eight]

/-- The submessage id is copied from the caller's header, not forced to ACKNACK. -/
theorem createSubmessage_id (o : Out) (e0 : Endian) (h : AckNack) :
    (createSubmessage o e0 h).2.1.buf.getD o.buf.length 0 = h.submessageId := by
  rw [createSubmessage_bytes]; simp [List.getD_eq_getElem?_getD, List.append_assoc]

/-- The output length field equals the output position. -/
theorem createSubmessage_length (o : Out) (e0 : Endian) (h : AckNack) :
    (createSubmessage o e0 h).2.1.length = (createSubmessage o e0 h).2.1.buf.length := rfl

/-- The submessage adds 4 header octets plus the body. -/
theorem createSubmessage_size (o : Out) (e0 : Endian) (h : AckNack) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (createSubmessage o e0 h).2.1.buf.length = o.buf.length + 28 + 4 * h.readerSNState.bitmap.length := by
  rw [createSubmessage_bytes]; simp [body_length e0 h hr hw, enc16_length]; omega

/-- RTPS header bytes with vendor unknown (0,0). -/
def headerBytes (vMajor vMinor : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, vMajor, vMinor, 0, 0] ++ guid

/-- `createMessageAcknack`: header, then the submessage built in a fresh big-endian temporary. -/
def createMessage (vMajor vMinor : Nat) (guid : List Nat) (e0 : Endian) (out : Out) (h : AckNack) :
    Bool × Out × AckNack :=
  let r := createSubmessage { buf := [], endian := .big, length := 0 } e0 h
  let buf := out.buf ++ headerBytes vMajor vMinor guid ++ r.2.1.buf
  (true, { out with buf := buf, length := buf.length }, r.2.2.1)

/-- createMessageAcknack always returns true. -/
theorem createMessage_ok a b g e0 o h : (createMessage a b g e0 o h).1 = true := rfl

/-- The message is the header followed by the submessage (big-endian length field). -/
theorem createMessage_bytes a b g e0 (o : Out) h :
    (createMessage a b g e0 o h).2.1.buf =
      o.buf ++ headerBytes a b g ++ ([h.submessageId, flagValue h] ++
        enc16 .big (body e0 h).length ++ body e0 h) := by
  simp [createMessage, createSubmessage, flagLoop_eight]

/-- On an empty output the message starts with "RTPS" and is 48 + 4·words octets long. -/
theorem createMessage_shape a b (g : List Nat) e0 (h : AckNack) (hg : g.length = 12)
    (hr : h.readerId.length = 4) (hw : h.writerId.length = 4) :
    let r := (createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1
    r.buf.take 4 = [82, 84, 80, 83] ∧ r.buf.length = 48 + 4 * h.readerSNState.bitmap.length ∧
      r.length = r.buf.length := by
  simp [createMessage, createSubmessage, headerBytes, body_length e0 h hr hw, enc16_length, hg]
  omega

/-- The GUID prefix is carried in octets 8..19 of the header. -/
theorem createMessage_guid a b (g : List Nat) e0 (h : AckNack) (hg : g.length = 12) :
    (((createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1.buf.drop 8).take 12) = g := by
  simp [createMessage, headerBytes, hg]

/-- The record returned by createMessageAcknack carries the computed flags. -/
theorem createMessage_record a b g e0 o (h : AckNack) :
    (createMessage a b g e0 o h).2.2 = { h with flags := flagValue h } := by
  simp [createMessage, createSubmessage, flagLoop_eight]

end MoonDDS.AckNackSubmessage



## FILE: /mnt/user-data/outputs/GapSubmessage.lean
/-!
# MODULE: gap_submessage
SOURCES: src/cpp/submessages/GapMsg.hpp, include/eprosimartps/CDRMessageCreator.h
Construction of an RTPS GAP submessage (`createSubmessageGap`) and of a complete RTPS message
holding one gap (`createMessageGap`).

## Source semantics
* The body is serialized into a fresh temporary before any flag is looked at: readerId (4),
  writerId (4), gapStart (8), gapList (SN-set: base 8, numBits 4, 4 per bitmap word), in the
  temporary's initial endianness; there is no count field, and the flag never changes the body.
* The flags octet is reset to 0 and then, in a loop executed 8 times, bit 0 is set when
  endiannessFlag holds; the temporary's endianness becomes BIGEND when endiannessFlag holds,
  LITTLEEND otherwise. One pass equals eight passes. No other flag bit exists.
* The computed flags are stored back into the caller's submessage header.
* A submessage header (id as given by the caller, flags, body length) and the body are
  written to the output, whose length is set to its position; the result is always true.
* `createMessageGap` writes a default RTPS header (protocol version, vendor unknown) with the
  GUID prefix, builds the submessage in a fresh big-endian temporary, appends it and sets the
  length to the position.

## Form template identifiers
SubmsgGap_t → Gap; SequenceNumberSet_t → SNSet; gapStart → gapStart; gapList → gapList;
the `for(i=7..0)` loop → flagLoop / flagStep; createSubmessageGap → createSubmessage;
createMessageGap → createMessage; CDRMessage_t output → Out; initial temporary endianness → e0.
-/

namespace MoonDDS.GapSubmessage

-- § Encodings

/-- Endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit encoding. -/
def enc16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 32-bit encoding. -/
def enc32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 32-bit decoding. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- A 32-bit field is four octets. -/
theorem enc32_length (e : Endian) (n : Nat) : (enc32 e n).length = 4 := by cases e <;> rfl
/-- A 16-bit field is two octets. -/
theorem enc16_length (e : Endian) (n : Nat) : (enc16 e n).length = 2 := by cases e <;> rfl

/-- Sequence number (high, low as 32-bit patterns). -/
structure SeqNum where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

/-- Sequence number bytes: high then low. -/
def snBytes (e : Endian) (s : SeqNum) : List Nat := enc32 e s.high ++ enc32 e s.low

/-- A sequence number is eight octets. -/
theorem snBytes_length (e : Endian) (s : SeqNum) : (snBytes e s).length = 8 := by
  simp [snBytes, enc32_length]

/-- Sequence-number set: bitmap base, number of bits, 32-bit bitmap words (RTPS layout). -/
structure SNSet where
  base : SeqNum
  numBits : Nat
  bitmap : List Nat

/-- Bytes of a sequence-number set. -/
def snsetBytes (e : Endian) (s : SNSet) : List Nat :=
  snBytes e s.base ++ enc32 e s.numBits ++ s.bitmap.flatMap (enc32 e)

/-- An SN-set occupies 12 octets plus 4 per bitmap word. -/
theorem snsetBytes_length (e : Endian) (s : SNSet) :
    (snsetBytes e s).length = 12 + 4 * s.bitmap.length := by
  simp only [snsetBytes, List.length_append, snBytes_length, enc32_length]
  have : ∀ l : List Nat, (l.flatMap (enc32 e)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, enc32_length, ih]; omega
  rw [this]

-- § Gap record and flags

/-- `SubmsgGap_t` (header id/flags inlined). -/
structure Gap where
  submessageId : Nat
  flags : Nat
  endiannessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  gapStart : SeqNum
  gapList : SNSet

/-- One pass of the flag loop. -/
def flagStep (h : Gap) (st : Nat × Endian) : Nat × Endian :=
  if h.endiannessFlag then (st.1 ||| 1, .big) else (st.1, .little)

/-- The loop run k times. -/
def flagLoop (h : Gap) : Nat → Nat × Endian → Nat × Endian
  | 0, st => st
  | k + 1, st => flagLoop h k (flagStep h st)

/-- Expected flags octet. -/
def flagValue (h : Gap) : Nat := if h.endiannessFlag then 1 else 0

/-- Expected temporary endianness. -/
def endianOf (h : Gap) : Endian := if h.endiannessFlag then .big else .little

/-- One pass from zero flags yields the expected flags and endianness. -/
theorem flagStep_zero (h : Gap) (e : Endian) : flagStep h (0, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases e <;> decide

/-- A further pass changes nothing. -/
theorem flagStep_fix (h : Gap) (e : Endian) :
    flagStep h (flagValue h, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases e <;> decide

/-- Once reached, the expected state is stable under the loop. -/
theorem flagLoop_fix (h : Gap) (k : Nat) :
    flagLoop h k (flagValue h, endianOf h) = (flagValue h, endianOf h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [flagLoop, flagStep_fix, ih]

/-- Any positive number of passes from zero gives the expected state (loop idempotence). -/
theorem flagLoop_pos (h : Gap) (k : Nat) (e : Endian) :
    flagLoop h (k + 1) (0, e) = (flagValue h, endianOf h) := by
  simp only [flagLoop, flagStep_zero, flagLoop_fix]

/-- The eight-pass loop of the source gives the expected state. -/
theorem flagLoop_eight (h : Gap) (e : Endian) :
    flagLoop h 8 (0, e) = (flagValue h, endianOf h) := flagLoop_pos h 7 e

/-- Bit 0 of the flags is set exactly when endiannessFlag holds. -/
theorem bit0_iff (h : Gap) : flagValue h % 2 = 1 ↔ h.endiannessFlag = true := by
  unfold flagValue; cases h.endiannessFlag <;> decide

/-- No other flag bit is ever set. -/
theorem flags_lt_2 (h : Gap) : flagValue h < 2 := by
  unfold flagValue; cases h.endiannessFlag <;> decide

/-- The temporary becomes big-endian exactly when endiannessFlag holds. -/
theorem endian_big_iff (h : Gap) : endianOf h = .big ↔ h.endiannessFlag = true := by
  unfold endianOf; cases h.endiannessFlag <;> decide

-- § Body

/-- Body bytes, serialized in the temporary's initial endianness `e0`. -/
def body (e0 : Endian) (h : Gap) : List Nat :=
  h.readerId ++ h.writerId ++ snBytes e0 h.gapStart ++ snsetBytes e0 h.gapList

/-- The body does not depend on the flag nor on the previous flags octet. -/
theorem body_flag_independent (e0 : Endian) (h : Gap) (a : Bool) (x : Nat) :
    body e0 { h with endiannessFlag := a, flags := x } = body e0 h := rfl

/-- With 4-octet entity ids the body is 28 octets plus 4 per bitmap word. -/
theorem body_length (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (body e0 h).length = 28 + 4 * h.gapList.bitmap.length := by
  simp [body, snsetBytes_length, snBytes_length, hr, hw]; omega

/-- The body begins with the reader id. -/
theorem body_ids (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4) :
    (body e0 h).take 4 = h.readerId := by
  simp [body, List.append_assoc, hr]

/-- The gap start follows the two entity ids (octets 8..15) and decodes back. -/
theorem body_gapStart (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    ((body e0 h).drop 8).take 8 = snBytes e0 h.gapStart := by
  have h8 : (h.readerId ++ h.writerId).length = 8 := by simp [hr, hw]
  show ((h.readerId ++ h.writerId ++ snBytes e0 h.gapStart ++ snsetBytes e0 h.gapList).drop 8).take 8 = _
  rw [List.append_assoc (h.readerId ++ h.writerId), ← h8, List.drop_left, h8,
    List.take_append_of_le_length (by simp [snBytes_length])]
  rw [← snBytes_length e0 h.gapStart, List.take_length]

-- § Submessage and message

/-- Output message: written bytes, endianness, length field. -/
structure Out where
  buf : List Nat
  endian : Endian
  length : Nat

/-- `createSubmessageGap`: (result, output, updated record, temporary endianness). -/
def createSubmessage (out : Out) (e0 : Endian) (h : Gap) : Bool × Out × Gap × Endian :=
  let st := flagLoop h 8 (0, e0)
  let h' := { h with flags := st.1 }
  let b := body e0 h
  let buf := out.buf ++ [h'.submessageId, h'.flags] ++ enc16 out.endian b.length ++ b
  (true, { out with buf := buf, length := buf.length }, h', st.2)

/-- createSubmessageGap always returns true. -/
theorem createSubmessage_ok (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).1 = true := rfl

/-- The computed flags are stored back into the caller's record; nothing else changes there. -/
theorem createSubmessage_record (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.2.1 = { h with flags := flagValue h } := by
  simp [createSubmessage, flagLoop_eight]

/-- The temporary ends big-endian iff endiannessFlag (after the body was written). -/
theorem createSubmessage_endian (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.2.2 = endianOf h := by
  simp [createSubmessage, flagLoop_eight]

/-- Output layout: previous bytes, id, flags, body length, body. -/
theorem createSubmessage_bytes (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.1.buf =
      o.buf ++ [h.submessageId, flagValue h] ++ enc16 o.endian (body e0 h).length ++ body e0 h := by
  simp [createSubmessage, flagLoop_eight]

/-- The submessage id is copied from the caller's header, not forced to GAP. -/
theorem createSubmessage_id (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.1.buf.getD o.buf.length 0 = h.submessageId := by
  rw [createSubmessage_bytes]; simp [List.getD_eq_getElem?_getD, List.append_assoc]

/-- The output length field equals the output position. -/
theorem createSubmessage_length (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.1.length = (createSubmessage o e0 h).2.1.buf.length := rfl

/-- The submessage adds 4 header octets plus the body. -/
theorem createSubmessage_size (o : Out) (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (createSubmessage o e0 h).2.1.buf.length = o.buf.length + 32 + 4 * h.gapList.bitmap.length := by
  rw [createSubmessage_bytes]; simp [body_length e0 h hr hw, enc16_length]; omega

/-- RTPS header bytes with vendor unknown (0,0). -/
def headerBytes (vMajor vMinor : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, vMajor, vMinor, 0, 0] ++ guid

/-- `createMessageGap`: header, then the submessage built in a fresh big-endian temporary. -/
def createMessage (vMajor vMinor : Nat) (guid : List Nat) (e0 : Endian) (out : Out) (h : Gap) :
    Bool × Out × Gap :=
  let r := createSubmessage { buf := [], endian := .big, length := 0 } e0 h
  let buf := out.buf ++ headerBytes vMajor vMinor guid ++ r.2.1.buf
  (true, { out with buf := buf, length := buf.length }, r.2.2.1)

/-- createMessageGap always returns true. -/
theorem createMessage_ok a b g e0 o h : (createMessage a b g e0 o h).1 = true := rfl

/-- The message is the header followed by the submessage (big-endian length field). -/
theorem createMessage_bytes a b g e0 (o : Out) h :
    (createMessage a b g e0 o h).2.1.buf =
      o.buf ++ headerBytes a b g ++ ([h.submessageId, flagValue h] ++
        enc16 .big (body e0 h).length ++ body e0 h) := by
  simp [createMessage, createSubmessage, flagLoop_eight]

/-- On an empty output the message starts with "RTPS" and is 52 + 4·words octets long. -/
theorem createMessage_shape a b (g : List Nat) e0 (h : Gap) (hg : g.length = 12)
    (hr : h.readerId.length = 4) (hw : h.writerId.length = 4) :
    let r := (createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1
    r.buf.take 4 = [82, 84, 80, 83] ∧ r.buf.length = 52 + 4 * h.gapList.bitmap.length ∧
      r.length = r.buf.length := by
  simp [createMessage, createSubmessage, headerBytes, body_length e0 h hr hw, enc16_length, hg]
  omega

/-- The GUID prefix is carried in octets 8..19 of the header. -/
theorem createMessage_guid a b (g : List Nat) e0 (h : Gap) (hg : g.length = 12) :
    (((createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1.buf.drop 8).take 12) = g := by
  simp [createMessage, headerBytes, hg]

/-- The record returned by createMessageGap carries the computed flags. -/
theorem createMessage_record a b g e0 o (h : Gap) :
    (createMessage a b g e0 o h).2.2 = { h with flags := flagValue h } := by
  simp [createMessage, createSubmessage, flagLoop_eight]

end MoonDDS.GapSubmessage




[LIGHT FILES — structure only, no LAYER 1a/1b]
  Debug/objects.mk (9 lines)
  Debug/output/eprosimartps/debug/subdir.mk (12 lines)
  Debug/output/eprosimartps/release/subdir.mk (12 lines)
  Debug/sources.mk (33 lines)
  Debug/src/cpp/subdir.mk (28 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/subdir.mk (25 lines)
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
  include/eprosimartps/colors.h (39 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  include/eprosimartps/rtps_all.h (47 lines)
  include/eprosimartps/rtps_common.h.REMOVED.git-id (1 lines)
  include/eprosimartps/rtps_error_codes.h (31 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (3 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (8 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageReceiver.d (6 lines)
  output/eprosimartps/debug/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (3 lines)
  output/eprosimartps/release/CDRMessageCreator.d (8 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageReceiver.d (6 lines)
  output/eprosimartps/release/MessageReceiver.o.REMOVED.git-id (1 lines)
  src/cpp/CDRMessageCreator.cpp.REMOVED.git-id (1 lines)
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
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (11 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (11 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
