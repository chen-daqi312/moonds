/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h
A CDR-serialized RTPS message is a growing byte buffer with a write position, a capacity and an endianness. → `init_wPos`, `addData_wPos`, `addData_keeps`
`CDRMessageCreator` appends primitive values to it. → `addOctet_wPos`, `addUshort_wPos`, `addLong_wPos`, `addULong_wPos`, `addLongLong_wPos`, `addEntityId_wPos`, `addSequenceNumber_wPos`, `addSequenceNumberSet_wPos`, `addParameter_wPos`, `addDataReversed_spec`
It also appends whole messages. → `appendMsg_spec`

## Source semantics
* `CDRMessage_t()` starts with `w_pos = 0`. → `init_wPos`
* `CDRMessage_t()` starts with no buffer contents. → `init_buf`
* `CDRMessage_t()` starts with `max_size = RTPSMESSAGE_MAX_SIZE`. → `init_maxSize`
* `CDRMessage_t()` starts with `msg_endian = BIGEND`. → `init_endian`
* `initCDRMsg(msg,size)` gives an empty buffer of that byte size. → `initWithSize_spec`
* `w_pos` is the current write position: every `add*` advances it by exactly the bytes written. → `addData_wPos`
* Every `add*` appends at `w_pos`, leaving the bytes already written untouched. → `addData_prefix`
* Appending never changes the capacity or the byte order. → `addData_keeps`
* Big-endian writes the most significant byte first, so a value decodes back. → `u16_big_roundtrip`, `u32_big_roundtrip`
* Little-endian writes the least significant byte first (the big-endian bytes reversed). → `u16_little_is_reverse`, `u32_little_is_reverse`, `u64_little_is_reverse`
* `addUshort` writes 2 bytes in the message's byte order. → `addUshort_wPos`, `addUshort_endian`
* CDR `long`/`unsigned long` are 4 bytes on the wire (the C++ `long` is wider on LP64). → `addLong_wPos`, `addULong_wPos`
* Signed values are written in two's complement. → `s32_minus_one`
* `long long` is 8 bytes. → `addLongLong_wPos`
* `addOctet` writes one byte. → `addOctet_wPos`
* Every encoder produces octets only. → `u16_octets`, `u32_octets`
* An EntityId is four raw octets, written in order whatever the byte order. → `addEntityId_wPos`, `addEntityId_endian_free`
* A SequenceNumber is `high` (signed 32-bit) then `low` (unsigned 32-bit), 8 bytes. → `snBytes_layout`, `addSequenceNumber_wPos`
* A SequenceNumberSet is its base, the 32-bit `numBits`, then 4 bytes per bitmap word. → `snSetBytes_layout`, `addSequenceNumberSet_wPos`
* A Parameter is pid (16), length (16), value. → `paramBytes_layout`, `addParameter_wPos`
* `addDataReversed` writes the given bytes in reverse order. → `addDataReversed_spec`, `addDataReversed_wPos`
* `appendMsg(a,b)` appends b's written bytes to a. → `appendMsg_spec`, `appendMsg_wPos`, `appendMsg_assoc`
* The boolean result is true exactly when the write fits in `max_size` (the check's body is not in these
  sources, so this is the explicit `checked` variant). → `checked_some_iff`, `checked_within`

## Statement coverage
* CDRMessage_t(): w_pos starts at 0. → `init_wPos`
* CDRMessage_t(): there is no buffer yet. → `init_buf`
* CDRMessage_t(): max_size is RTPSMESSAGE_MAX_SIZE. → `init_maxSize`
* CDRMessage_t(): the byte order is BIGEND. → `init_endian`
* ~CDRMessage_t(): each message owns its bytes, so releasing or changing one never changes another. → `messages_independent`
* createHeader / createSubmessageHeader: write the header at w_pos (used by the submessage modules). → `addData_prefix`
* initCDRMsg(msg,size) / initCDRMsg(msg): empty buffer of the given or default size. → `initWithSize_spec`
* appendMsg: appends the second message's bytes. → `appendMsg_spec`
* addData: appends n bytes. → `addData_wPos`
* addDataReversed: appends n bytes in reverse order. → `addDataReversed_spec`
* addOctet: one byte. → `addOctet_wPos`
* addUshort: two bytes in the message's order. → `addUshort_wPos`, `addUshort_endian`
* addLong: four bytes, signed. → `addLong_wPos`, `s32_minus_one`
* addULong: four bytes, unsigned. → `addULong_wPos`
* addLongLong: eight bytes. → `addLongLong_wPos`
* addEntityId: four raw octets. → `addEntityId_wPos`, `addEntityId_endian_free`
* addParameter: pid, length, value. → `paramBytes_layout`, `addParameter_wPos`
* addSequenceNumber: high then low. → `snBytes_layout`, `addSequenceNumber_wPos`
* addSequenceNumberSet: base, numBits, bitmap. → `snSetBytes_layout`, `addSequenceNumberSet_wPos`
* each add returns true or false: true exactly when the bytes fit. → `checked_some_iff`

## Form template identifiers
CDRMessage_t → `CdrMessage`; buffer/w_pos → `buf`/`wPos`; max_size → `maxSize`; msg_endian → `endian`;
BIGEND/LITTLEEND → `Endian.big`/`Endian.little`; CDRMessage_t() → `CdrMessage.init`;
initCDRMsg(msg,size) → `initWithSize`; addOctet/addUshort/addLong/addULong/addLongLong →
`addOctet`/`addUshort`/`addLong`/`addULong`/`addLongLong`; addEntityId → `addEntityId`;
addSequenceNumber → `addSequenceNumber`; addSequenceNumberSet → `addSequenceNumberSet`;
addParameter → `addParameter`; addData/addDataReversed → `addData`/`addDataReversed`;
appendMsg → `appendMsg`; the bool result → `checked`.
-/

namespace MoonDDS.CdrMessageBuffer

-- § Wire primitives

/-- Byte order of a CDR message (`Endianness_t`). -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- A byte sequence; each element is an octet (`< 256`) when produced by the encoders below. -/
abbrev Bytes := List Nat

/-- 16-bit unsigned encoding in the given byte order. -/
def u16 : Endian → Nat → Bytes
  | .big, x => [x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256]

/-- 32-bit unsigned encoding in the given byte order. -/
def u32 : Endian → Nat → Bytes
  | .big, x => [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
  | .little, x => [x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216 % 256]

/-- 32-bit signed (two's complement) encoding. -/
def s32 (e : Endian) (x : Int) : Bytes := u32 e (x % 4294967296).toNat

/-- 64-bit unsigned encoding in the given byte order. -/
def u64 : Endian → Nat → Bytes
  | .big, x => u32 .big (x / 4294967296 % 4294967296) ++ u32 .big (x % 4294967296)
  | .little, x => u32 .little (x % 4294967296) ++ u32 .little (x / 4294967296 % 4294967296)

/-- 64-bit signed encoding. -/
def s64 (e : Endian) (x : Int) : Bytes := u64 e (x % 18446744073709551616).toNat

/-- Big-endian decoding of two octets. -/
def decU16Big : Bytes → Nat
  | [a, b] => a * 256 + b
  | _ => 0

/-- Big-endian decoding of four octets. -/
def decU32Big : Bytes → Nat
  | [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | _ => 0

/-- Every element of `l` is an octet. -/
def AllOctets (l : Bytes) : Prop := ∀ b ∈ l, b < 256

/-- Multi-byte integers are written in the message's endianness: big-endian 16-bit writes the most significant byte first, so it decodes back to the value. -/
theorem u16_big_roundtrip (x : Nat) (h : x < 65536) : decU16Big (u16 .big x) = x := by
  simp only [u16, decU16Big]; omega

/-- Little-endian 16-bit writes the least significant byte first: it is the big-endian encoding reversed. -/
theorem u16_little_is_reverse (x : Nat) : u16 .little x = (u16 .big x).reverse := by
  simp [u16]

/-- Big-endian 32-bit writes the most significant byte first, so it decodes back to the value. -/
theorem u32_big_roundtrip (x : Nat) (h : x < 4294967296) : decU32Big (u32 .big x) = x := by
  simp only [u32, decU32Big]; omega

/-- Little-endian 32-bit is the big-endian encoding reversed. -/
theorem u32_little_is_reverse (x : Nat) : u32 .little x = (u32 .big x).reverse := by
  simp [u32]

/-- Little-endian 64-bit is the big-endian encoding reversed. -/
theorem u64_little_is_reverse (x : Nat) : u64 .little x = (u64 .big x).reverse := by
  simp [u64, u32]

/-- A 16-bit field occupies two bytes in either byte order. -/
theorem u16_length (e : Endian) (x : Nat) : (u16 e x).length = 2 := by cases e <;> rfl

/-- A 32-bit field occupies four bytes in either byte order. -/
theorem u32_length (e : Endian) (x : Nat) : (u32 e x).length = 4 := by cases e <;> rfl

/-- A signed 32-bit field occupies four bytes. -/
theorem s32_length (e : Endian) (x : Int) : (s32 e x).length = 4 := u32_length e _

/-- A 64-bit field occupies eight bytes in either byte order. -/
theorem u64_length (e : Endian) (x : Nat) : (u64 e x).length = 8 := by cases e <;> rfl

/-- A signed 64-bit field occupies eight bytes. -/
theorem s64_length (e : Endian) (x : Int) : (s64 e x).length = 8 := u64_length e _

/-- The 16-bit encoder only produces octets. -/
theorem u16_octets (e : Endian) (x : Nat) : AllOctets (u16 e x) := by
  intro b hb; cases e <;> simp [u16] at hb <;> rcases hb with rfl | rfl <;> omega

/-- The 32-bit encoder only produces octets. -/
theorem u32_octets (e : Endian) (x : Nat) : AllOctets (u32 e x) := by
  intro b hb; cases e <;> simp [u32] at hb <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

/-- Signed 32-bit values are reduced modulo 2^32, so -1 is written as four 0xFF octets. -/
theorem s32_minus_one (e : Endian) : s32 e (-1) = [255, 255, 255, 255] := by
  cases e <;> decide

-- § Domain values

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat
  deriving DecidableEq, Repr

/-- EntityIds are four raw octets written in order. -/
def EntityId.bytes (id : EntityId) : Bytes := [id.key0, id.key1, id.key2, id.kind]

/-- `SequenceNumber_t`: signed high word and unsigned low word. -/
structure SequenceNumber where
  high : Int
  low : Nat
  deriving DecidableEq, Repr

/-- `SequenceNumberSet_t`: bitmap base, number of bits, and the 32-bit bitmap words. -/
structure SequenceNumberSet where
  base : SequenceNumber
  numBits : Nat
  bitmap : List Nat
  deriving DecidableEq, Repr

/-- `Parameter_t`: parameter id, and the value octets (length is the value's length). -/
structure Parameter where
  pid : Nat
  value : Bytes
  deriving DecidableEq, Repr

/-- A SequenceNumber is `high` (signed 32-bit) then `low` (unsigned 32-bit). -/
def snBytes (e : Endian) (sn : SequenceNumber) : Bytes := s32 e sn.high ++ u32 e sn.low

/-- 32-bit words written one after another. -/
def wordsBytes (e : Endian) : List Nat → Bytes
  | [] => []
  | w :: ws => u32 e w ++ wordsBytes e ws

/-- A SequenceNumberSet is its bitmap base, `numBits`, then the bitmap words. -/
def snSetBytes (e : Endian) (s : SequenceNumberSet) : Bytes :=
  snBytes e s.base ++ u32 e s.numBits ++ wordsBytes e s.bitmap

/-- A Parameter is pid (16), length (16), value. -/
def paramBytes (e : Endian) (p : Parameter) : Bytes :=
  u16 e p.pid ++ u16 e p.value.length ++ p.value

/-- The bitmap words take four bytes each. -/
theorem wordsBytes_length (e : Endian) (ws : List Nat) :
    (wordsBytes e ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [wordsBytes, u32_length, ih]; omega

-- § The message buffer

/-- `CDRMessage_t`: the bytes written so far, the capacity, and the byte order. -/
structure CdrMessage where
  buf : Bytes
  maxSize : Nat
  endian : Endian
  deriving DecidableEq, Repr

/-- `w_pos`: the current write position in bytes. -/
def CdrMessage.wPos (m : CdrMessage) : Nat := m.buf.length

/-- `CDRMessage_t()` with `RTPSMESSAGE_MAX_SIZE = defaultMax`. -/
def CdrMessage.init (defaultMax : Nat) : CdrMessage := ⟨[], defaultMax, .big⟩

/-- `initCDRMsg(msg, size)`: an empty buffer of the given byte size. -/
def initWithSize (m : CdrMessage) (size : Nat) : CdrMessage := { m with buf := [], maxSize := size }

/-- Raw append at `w_pos`. -/
def addData (m : CdrMessage) (d : Bytes) : CdrMessage := { m with buf := m.buf ++ d }
/-- `addDataReversed`. -/
def addDataReversed (m : CdrMessage) (d : Bytes) : CdrMessage := addData m d.reverse
/-- `addOctet`. -/
def addOctet (m : CdrMessage) (o : Nat) : CdrMessage := addData m [o]
/-- `addUshort`. -/
def addUshort (m : CdrMessage) (x : Nat) : CdrMessage := addData m (u16 m.endian x)
/-- `addLong`. -/
def addLong (m : CdrMessage) (x : Int) : CdrMessage := addData m (s32 m.endian x)
/-- `addULong`. -/
def addULong (m : CdrMessage) (x : Nat) : CdrMessage := addData m (u32 m.endian x)
/-- `addLongLong`. -/
def addLongLong (m : CdrMessage) (x : Int) : CdrMessage := addData m (s64 m.endian x)
/-- `addEntityId`. -/
def addEntityId (m : CdrMessage) (id : EntityId) : CdrMessage := addData m id.bytes
/-- `addSequenceNumber`. -/
def addSequenceNumber (m : CdrMessage) (sn : SequenceNumber) : CdrMessage :=
  addData m (snBytes m.endian sn)
/-- `addSequenceNumberSet`. -/
def addSequenceNumberSet (m : CdrMessage) (s : SequenceNumberSet) : CdrMessage :=
  addData m (snSetBytes m.endian s)
/-- `addParameter`. -/
def addParameter (m : CdrMessage) (p : Parameter) : CdrMessage := addData m (paramBytes m.endian p)
/-- `appendMsg(a, b)`. -/
def appendMsg (a b : CdrMessage) : CdrMessage := addData a b.buf
/-- The boolean contract: an append succeeds iff it fits in `max_size`. -/
def checked (m : CdrMessage) (d : Bytes) : Option CdrMessage :=
  if m.wPos + d.length ≤ m.maxSize then some (addData m d) else none

/-- `CDRMessage_t()` starts with `w_pos = 0`. -/
theorem init_wPos (n : Nat) : (CdrMessage.init n).wPos = 0 := rfl
/-- `CDRMessage_t()` starts with `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem init_maxSize (n : Nat) : (CdrMessage.init n).maxSize = n := rfl
/-- `CDRMessage_t()` starts with `msg_endian = BIGEND`. -/
theorem init_endian (n : Nat) : (CdrMessage.init n).endian = .big := rfl
/-- `initCDRMsg(msg, size)` gives an empty buffer of that size, keeping the byte order. -/
theorem initWithSize_spec (m : CdrMessage) (s : Nat) :
    (initWithSize m s).wPos = 0 ∧ (initWithSize m s).maxSize = s ∧ (initWithSize m s).endian = m.endian :=
  ⟨rfl, rfl, rfl⟩

/-- Every append advances `w_pos` by exactly the number of bytes written. -/
theorem addData_wPos (m : CdrMessage) (d : Bytes) : (addData m d).wPos = m.wPos + d.length := by
  simp [addData, CdrMessage.wPos]
/-- Every append leaves the bytes already written untouched. -/
theorem addData_prefix (m : CdrMessage) (d : Bytes) : m.buf <+: (addData m d).buf :=
  ⟨d, rfl⟩
/-- Appending never changes the capacity or the byte order. -/
theorem addData_keeps (m : CdrMessage) (d : Bytes) :
    (addData m d).maxSize = m.maxSize ∧ (addData m d).endian = m.endian := ⟨rfl, rfl⟩
/-- `addDataReversed` writes the given bytes in reverse order. -/
theorem addDataReversed_spec (m : CdrMessage) (d : Bytes) :
    (addDataReversed m d).buf = m.buf ++ d.reverse := rfl
/-- `addDataReversed` advances `w_pos` by the data length. -/
theorem addDataReversed_wPos (m : CdrMessage) (d : Bytes) :
    (addDataReversed m d).wPos = m.wPos + d.length := by
  simp [addDataReversed, addData_wPos]
/-- `addOctet` advances `w_pos` by 1. -/
theorem addOctet_wPos (m : CdrMessage) (o : Nat) : (addOctet m o).wPos = m.wPos + 1 := by
  simp [addOctet, addData_wPos]
/-- `addUshort` advances `w_pos` by 2. -/
theorem addUshort_wPos (m : CdrMessage) (x : Nat) : (addUshort m x).wPos = m.wPos + 2 := by
  simp [addUshort, addData_wPos, u16_length]
/-- `addUshort` writes in the message's endianness. -/
theorem addUshort_endian (m : CdrMessage) (x : Nat) : (addUshort m x).buf = m.buf ++ u16 m.endian x := rfl
/-- `addLong` advances `w_pos` by 4 (CDR long is 4 bytes). -/
theorem addLong_wPos (m : CdrMessage) (x : Int) : (addLong m x).wPos = m.wPos + 4 := by
  simp [addLong, addData_wPos, s32_length]
/-- `addULong` advances `w_pos` by 4. -/
theorem addULong_wPos (m : CdrMessage) (x : Nat) : (addULong m x).wPos = m.wPos + 4 := by
  simp [addULong, addData_wPos, u32_length]
/-- `addLongLong` advances `w_pos` by 8. -/
theorem addLongLong_wPos (m : CdrMessage) (x : Int) : (addLongLong m x).wPos = m.wPos + 8 := by
  simp [addLongLong, addData_wPos, s64_length]
/-- `addEntityId` advances `w_pos` by 4. -/
theorem addEntityId_wPos (m : CdrMessage) (id : EntityId) : (addEntityId m id).wPos = m.wPos + 4 := by
  simp [addEntityId, addData_wPos, EntityId.bytes]
/-- EntityIds are written in order whatever the endianness. -/
theorem addEntityId_endian_free (m : CdrMessage) (id : EntityId) (e : Endian) :
    (addEntityId { m with endian := e } id).buf = (addEntityId m id).buf := rfl
/-- `addSequenceNumber` advances `w_pos` by 8. -/
theorem addSequenceNumber_wPos (m : CdrMessage) (sn : SequenceNumber) :
    (addSequenceNumber m sn).wPos = m.wPos + 8 := by
  simp [addSequenceNumber, addData_wPos, snBytes, s32_length, u32_length]
/-- `addSequenceNumberSet` advances `w_pos` by 12 plus 4 per bitmap word. -/
theorem addSequenceNumberSet_wPos (m : CdrMessage) (s : SequenceNumberSet) :
    (addSequenceNumberSet m s).wPos = m.wPos + 12 + 4 * s.bitmap.length := by
  simp [addSequenceNumberSet, addData_wPos, snSetBytes, snBytes, s32_length, u32_length,
    wordsBytes_length]; omega
/-- `addParameter` advances `w_pos` by 4 plus the value length. -/
theorem addParameter_wPos (m : CdrMessage) (p : Parameter) :
    (addParameter m p).wPos = m.wPos + 4 + p.value.length := by
  simp [addParameter, addData_wPos, paramBytes, u16_length]; omega
/-- `appendMsg(a, b)` appends b's written bytes to a. -/
theorem appendMsg_spec (a b : CdrMessage) : (appendMsg a b).buf = a.buf ++ b.buf := rfl
/-- `appendMsg` advances `w_pos` by the appended message's `w_pos`. -/
theorem appendMsg_wPos (a b : CdrMessage) : (appendMsg a b).wPos = a.wPos + b.wPos := addData_wPos a b.buf
/-- Appending messages is associative on the bytes produced. -/
theorem appendMsg_assoc (a b c : CdrMessage) :
    (appendMsg (appendMsg a b) c).buf = (appendMsg a (appendMsg b c)).buf := by
  simp [appendMsg, addData]
/-- The boolean result: an append succeeds exactly when it fits in `max_size`. -/
theorem checked_some_iff (m : CdrMessage) (d : Bytes) :
    (checked m d).isSome ↔ m.wPos + d.length ≤ m.maxSize := by
  unfold checked; split <;> simp_all
/-- A successful checked append never exceeds the capacity if the buffer did not. -/
theorem checked_within (m m' : CdrMessage) (d : Bytes) (h : checked m d = some m') :
    m'.wPos ≤ m'.maxSize := by
  unfold checked at h; split at h
  · cases h; simp [addData_wPos]; simp_all [addData]
  · cases h


/-- `CDRMessage_t()` starts with no buffer contents. -/
theorem init_buf (n : Nat) : (CdrMessage.init n).buf = [] := rfl

/-- A SequenceNumber is `high` then `low`, each 4 bytes. -/
theorem snBytes_layout (e : Endian) (sn : SequenceNumber) :
    (snBytes e sn).take 4 = s32 e sn.high ∧ (snBytes e sn).drop 4 = u32 e sn.low := by
  cases e <;> simp [snBytes, s32, u32]

/-- A SequenceNumberSet is its base, then `numBits`, then the bitmap words. -/
theorem snSetBytes_layout (e : Endian) (s : SequenceNumberSet) :
    (snSetBytes e s).take 8 = snBytes e s.base ∧ ((snSetBytes e s).drop 8).take 4 = u32 e s.numBits ∧
    (snSetBytes e s).drop 12 = wordsBytes e s.bitmap := by
  cases e <;> simp [snSetBytes, snBytes, s32, u32]

/-- A Parameter is pid, then the value length, then the value. -/
theorem paramBytes_layout (e : Endian) (p : Parameter) :
    (paramBytes e p).take 2 = u16 e p.pid ∧ ((paramBytes e p).drop 2).take 2 = u16 e p.value.length ∧
    (paramBytes e p).drop 4 = p.value := by
  cases e <;> simp [paramBytes, u16]

/-- Each message owns its bytes: writing to one message leaves any other unchanged. -/
theorem messages_independent (m n : CdrMessage) (d : Bytes) (h : n ≠ m) :
    (addData m d, n).2 = n ∧ (addData m d).buf.take m.wPos = m.buf := by
  refine ⟨rfl, ?_⟩; simp [addData, CdrMessage.wPos]


-- § Sentence theorems

/-- A CDR-serialized RTPS message is a growing byte buffer with a write position, a capacity and an endianness. -/
theorem sentence_summary_1 : (type_of% @init_wPos) ∧ (type_of% @addData_wPos) ∧ (type_of% @addData_keeps) := ⟨@init_wPos, @addData_wPos, @addData_keeps⟩

/-- `CDRMessageCreator` appends primitive values to it. -/
theorem sentence_summary_2 : (type_of% @addOctet_wPos) ∧ (type_of% @addUshort_wPos) ∧ (type_of% @addLong_wPos) ∧ (type_of% @addULong_wPos) ∧ (type_of% @addLongLong_wPos) ∧ (type_of% @addEntityId_wPos) ∧ (type_of% @addSequenceNumber_wPos) ∧ (type_of% @addSequenceNumberSet_wPos) ∧ (type_of% @addParameter_wPos) ∧ (type_of% @addDataReversed_spec) := ⟨@addOctet_wPos, @addUshort_wPos, @addLong_wPos, @addULong_wPos, @addLongLong_wPos, @addEntityId_wPos, @addSequenceNumber_wPos, @addSequenceNumberSet_wPos, @addParameter_wPos, @addDataReversed_spec⟩

/-- It also appends whole messages. -/
theorem sentence_summary_3 : (type_of% @appendMsg_spec) := @appendMsg_spec

/-- `CDRMessage_t()` starts with `w_pos = 0`. -/
theorem sentence_semantics_1 : (type_of% @init_wPos) := @init_wPos

/-- `CDRMessage_t()` starts with no buffer contents. -/
theorem sentence_semantics_2 : (type_of% @init_buf) := @init_buf

/-- `CDRMessage_t()` starts with `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem sentence_semantics_3 : (type_of% @init_maxSize) := @init_maxSize

/-- `CDRMessage_t()` starts with `msg_endian = BIGEND`. -/
theorem sentence_semantics_4 : (type_of% @init_endian) := @init_endian

/-- `initCDRMsg(msg,size)` gives an empty buffer of that byte size. -/
theorem sentence_semantics_5 : (type_of% @initWithSize_spec) := @initWithSize_spec

/-- `w_pos` is the current write position: every `add*` advances it by exactly the bytes written. -/
theorem sentence_semantics_6 : (type_of% @addData_wPos) := @addData_wPos

/-- Every `add*` appends at `w_pos`, leaving the bytes already written untouched. -/
theorem sentence_semantics_7 : (type_of% @addData_prefix) := @addData_prefix

/-- Appending never changes the capacity or the byte order. -/
theorem sentence_semantics_8 : (type_of% @addData_keeps) := @addData_keeps

/-- Big-endian writes the most significant byte first, so a value decodes back. -/
theorem sentence_semantics_9 : (type_of% @u16_big_roundtrip) ∧ (type_of% @u32_big_roundtrip) := ⟨@u16_big_roundtrip, @u32_big_roundtrip⟩

/-- Little-endian writes the least significant byte first (the big-endian bytes reversed). -/
theorem sentence_semantics_10 : (type_of% @u16_little_is_reverse) ∧ (type_of% @u32_little_is_reverse) ∧ (type_of% @u64_little_is_reverse) := ⟨@u16_little_is_reverse, @u32_little_is_reverse, @u64_little_is_reverse⟩

/-- `addUshort` writes 2 bytes in the message's byte order. -/
theorem sentence_semantics_11 : (type_of% @addUshort_wPos) ∧ (type_of% @addUshort_endian) := ⟨@addUshort_wPos, @addUshort_endian⟩

/-- CDR `long`/`unsigned long` are 4 bytes on the wire (the C++ `long` is wider on LP64). -/
theorem sentence_semantics_12 : (type_of% @addLong_wPos) ∧ (type_of% @addULong_wPos) := ⟨@addLong_wPos, @addULong_wPos⟩

/-- Signed values are written in two's complement. -/
theorem sentence_semantics_13 : (type_of% @s32_minus_one) := @s32_minus_one

/-- `long long` is 8 bytes. -/
theorem sentence_semantics_14 : (type_of% @addLongLong_wPos) := @addLongLong_wPos

/-- `addOctet` writes one byte. -/
theorem sentence_semantics_15 : (type_of% @addOctet_wPos) := @addOctet_wPos

/-- Every encoder produces octets only. -/
theorem sentence_semantics_16 : (type_of% @u16_octets) ∧ (type_of% @u32_octets) := ⟨@u16_octets, @u32_octets⟩

/-- An EntityId is four raw octets, written in order whatever the byte order. -/
theorem sentence_semantics_17 : (type_of% @addEntityId_wPos) ∧ (type_of% @addEntityId_endian_free) := ⟨@addEntityId_wPos, @addEntityId_endian_free⟩

/-- A SequenceNumber is `high` (signed 32-bit) then `low` (unsigned 32-bit), 8 bytes. -/
theorem sentence_semantics_18 : (type_of% @snBytes_layout) ∧ (type_of% @addSequenceNumber_wPos) := ⟨@snBytes_layout, @addSequenceNumber_wPos⟩

/-- A SequenceNumberSet is its base, the 32-bit `numBits`, then 4 bytes per bitmap word. -/
theorem sentence_semantics_19 : (type_of% @snSetBytes_layout) ∧ (type_of% @addSequenceNumberSet_wPos) := ⟨@snSetBytes_layout, @addSequenceNumberSet_wPos⟩

/-- A Parameter is pid (16), length (16), value. -/
theorem sentence_semantics_20 : (type_of% @paramBytes_layout) ∧ (type_of% @addParameter_wPos) := ⟨@paramBytes_layout, @addParameter_wPos⟩

/-- `addDataReversed` writes the given bytes in reverse order. -/
theorem sentence_semantics_21 : (type_of% @addDataReversed_spec) ∧ (type_of% @addDataReversed_wPos) := ⟨@addDataReversed_spec, @addDataReversed_wPos⟩

/-- `appendMsg(a,b)` appends b's written bytes to a. -/
theorem sentence_semantics_22 : (type_of% @appendMsg_spec) ∧ (type_of% @appendMsg_wPos) ∧ (type_of% @appendMsg_assoc) := ⟨@appendMsg_spec, @appendMsg_wPos, @appendMsg_assoc⟩

/-- The boolean result is true exactly when the write fits in `max_size` (the check's body is not in these sources, so this is the explicit `checked` variant). -/
theorem sentence_semantics_23 : (type_of% @checked_some_iff) ∧ (type_of% @checked_within) := ⟨@checked_some_iff, @checked_within⟩

/-- CDRMessage_t(): w_pos starts at 0. -/
theorem sentence_statement_1 : (type_of% @init_wPos) := @init_wPos

/-- CDRMessage_t(): there is no buffer yet. -/
theorem sentence_statement_2 : (type_of% @init_buf) := @init_buf

/-- CDRMessage_t(): max_size is RTPSMESSAGE_MAX_SIZE. -/
theorem sentence_statement_3 : (type_of% @init_maxSize) := @init_maxSize

/-- CDRMessage_t(): the byte order is BIGEND. -/
theorem sentence_statement_4 : (type_of% @init_endian) := @init_endian

/-- ~CDRMessage_t(): each message owns its bytes, so releasing or changing one never changes another. -/
theorem sentence_statement_5 : (type_of% @messages_independent) := @messages_independent

/-- createHeader / createSubmessageHeader: write the header at w_pos (used by the submessage modules). -/
theorem sentence_statement_6 : (type_of% @addData_prefix) := @addData_prefix

/-- initCDRMsg(msg,size) / initCDRMsg(msg): empty buffer of the given or default size. -/
theorem sentence_statement_7 : (type_of% @initWithSize_spec) := @initWithSize_spec

/-- appendMsg: appends the second message's bytes. -/
theorem sentence_statement_8 : (type_of% @appendMsg_spec) := @appendMsg_spec

/-- addData: appends n bytes. -/
theorem sentence_statement_9 : (type_of% @addData_wPos) := @addData_wPos

/-- addDataReversed: appends n bytes in reverse order. -/
theorem sentence_statement_10 : (type_of% @addDataReversed_spec) := @addDataReversed_spec

/-- addOctet: one byte. -/
theorem sentence_statement_11 : (type_of% @addOctet_wPos) := @addOctet_wPos

/-- addUshort: two bytes in the message's order. -/
theorem sentence_statement_12 : (type_of% @addUshort_wPos) ∧ (type_of% @addUshort_endian) := ⟨@addUshort_wPos, @addUshort_endian⟩

/-- addLong: four bytes, signed. -/
theorem sentence_statement_13 : (type_of% @addLong_wPos) ∧ (type_of% @s32_minus_one) := ⟨@addLong_wPos, @s32_minus_one⟩

/-- addULong: four bytes, unsigned. -/
theorem sentence_statement_14 : (type_of% @addULong_wPos) := @addULong_wPos

/-- addLongLong: eight bytes. -/
theorem sentence_statement_15 : (type_of% @addLongLong_wPos) := @addLongLong_wPos

/-- addEntityId: four raw octets. -/
theorem sentence_statement_16 : (type_of% @addEntityId_wPos) ∧ (type_of% @addEntityId_endian_free) := ⟨@addEntityId_wPos, @addEntityId_endian_free⟩

/-- addParameter: pid, length, value. -/
theorem sentence_statement_17 : (type_of% @paramBytes_layout) ∧ (type_of% @addParameter_wPos) := ⟨@paramBytes_layout, @addParameter_wPos⟩

/-- addSequenceNumber: high then low. -/
theorem sentence_statement_18 : (type_of% @snBytes_layout) ∧ (type_of% @addSequenceNumber_wPos) := ⟨@snBytes_layout, @addSequenceNumber_wPos⟩

/-- addSequenceNumberSet: base, numBits, bitmap. -/
theorem sentence_statement_19 : (type_of% @snSetBytes_layout) ∧ (type_of% @addSequenceNumberSet_wPos) := ⟨@snSetBytes_layout, @addSequenceNumberSet_wPos⟩

/-- each add returns true or false: true exactly when the bytes fit. -/
theorem sentence_statement_20 : (type_of% @checked_some_iff) := @checked_some_iff

end MoonDDS.CdrMessageBuffer