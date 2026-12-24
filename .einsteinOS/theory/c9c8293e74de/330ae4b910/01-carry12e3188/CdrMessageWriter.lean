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