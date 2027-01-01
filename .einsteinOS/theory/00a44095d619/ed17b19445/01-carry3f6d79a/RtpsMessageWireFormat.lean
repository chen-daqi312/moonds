/-!
# MODULE: rtps_message_wire_format
SOURCES: include/eprosimartps/common/rtps_messages.h, include/eprosimartps/CDRMessage.h, include/eprosimartps/CDRMessageCreator.h
Byte-level contract of an RTPS message as moonds must produce and parse it: the bounded
CDR byte buffer with a read cursor, the primitive add/read operations, the submessage id
table, and the sizes of the message header, submessage header and the DATA / HEARTBEAT /
ACKNACK / GAP submessages built by the message creator.

## Source semantics
* A CDR message is a byte buffer with a write length, a read position, a maximum size and an
  endianness; a fresh message is empty, positioned at 0 and big-endian.
* Every `add*` operation appends bytes at the end and fails, leaving nothing changed, when the
  result would exceed the maximum size; it never moves the read position.
* Every `read*` operation takes bytes at the read position, advances it by exactly the number
  of bytes taken, and fails when fewer bytes remain.
* `addDataReversed` / `readDataReversed` are the byte-order-swapped variants; a little-endian
  integer is the reverse of its big-endian encoding.
* Submessage ids are the RTPS 2.x octet constants (PAD 0x01 … DATA_FRAG 0x16); they are pairwise
  distinct, fit in one octet, and any other octet is an unknown submessage.
* The RTPS header is 20 bytes: "RTPS", protocol version (2), vendor id (2), GUID prefix (12);
  a default header carries the unknown vendor id 0.0.
* A submessage header is 4 bytes: id, flags, 16-bit length; flag bit 0 is the endianness flag.
* A sequence number travels as a signed high word and an unsigned low word.
* The source copy constructor of the message struct copies the metadata but not the bytes
  (it allocates a fresh, uninitialised buffer); moonds' copy must copy the bytes too.

## Form template identifiers
CDRMessage_t → CdrMsg; CDRMessage::initCDRMsg → CdrMsg.init; addData / addDataReversed /
addOctet / addUInt16 / addUInt32 / appendMsg → CdrMsg.addData / addDataReversed / addOctet /
addUInt16 / addUInt32 / appendMsg; readData / readDataReversed / readUInt16 / readUInt32 →
CdrMsg.readData / readDataReversed / readUInt16 / readUInt32; Endianness_t → Endian;
submessage #defines → SubmsgKind; Header_t → headerBytes; SubmessageHeader_t → submsgHeaderBytes;
SequenceNumber_t → snSplit / snJoin; SequenceNumberSet_t → snSetSize;
CDRMessageCreator::createSubmessageData / Heartbeat / Acknack / Gap → dataBodySize /
heartbeatBodySize / acknackBodySize / gapBodySize; createMessageData → messageDataSize.
-/

namespace MoonDDS.RtpsWire

-- § Submessage kinds

/-- The RTPS submessage kinds named in `rtps_messages.h`. -/
inductive SubmsgKind
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4 | infoDst | infoReply
  | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

/-- The octet id of each submessage kind. -/
def SubmsgKind.id : SubmsgKind → Nat
  | .pad => 0x01 | .acknack => 0x06 | .heartbeat => 0x07 | .gap => 0x08 | .infoTs => 0x09
  | .infoSrc => 0x0c | .infoReplyIp4 => 0x0d | .infoDst => 0x0e | .infoReply => 0x0f
  | .nackFrag => 0x12 | .heartbeatFrag => 0x13 | .data => 0x15 | .dataFrag => 0x16

/-- All submessage kinds. -/
def SubmsgKind.all : List SubmsgKind :=
  [.pad, .acknack, .heartbeat, .gap, .infoTs, .infoSrc, .infoReplyIp4, .infoDst, .infoReply,
   .nackFrag, .heartbeatFrag, .data, .dataFrag]

/-- Decoding an octet to a submessage kind; `none` means an unknown submessage. -/
def SubmsgKind.ofId (n : Nat) : Option SubmsgKind := SubmsgKind.all.find? (·.id == n)

/-- Distinct submessage kinds have distinct ids. -/
theorem SubmsgKind.id_injective : ∀ a b : SubmsgKind, a.id = b.id → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- Every submessage id fits in a single octet. -/
theorem SubmsgKind.id_lt_256 : ∀ k : SubmsgKind, k.id < 256 := by
  intro k; cases k <;> decide

/-- Decoding the id of a kind gives back that kind. -/
theorem SubmsgKind.ofId_id : ∀ k : SubmsgKind, SubmsgKind.ofId k.id = some k := by
  intro k; cases k <;> rfl

/-- The id table lists every kind exactly once. -/
theorem SubmsgKind.all_nodup_ids : (SubmsgKind.all.map SubmsgKind.id).Nodup := by decide

/-- An octet not in the table (for example 0x02) decodes as unknown. -/
theorem SubmsgKind.ofId_unknown : SubmsgKind.ofId 0x02 = none ∧ SubmsgKind.ofId 0x00 = none := by
  decide

/-- The concrete constants of the source table. -/
theorem SubmsgKind.constants :
    SubmsgKind.pad.id = 1 ∧ SubmsgKind.acknack.id = 6 ∧ SubmsgKind.heartbeat.id = 7 ∧
    SubmsgKind.gap.id = 8 ∧ SubmsgKind.infoTs.id = 9 ∧ SubmsgKind.infoSrc.id = 12 ∧
    SubmsgKind.infoReplyIp4.id = 13 ∧ SubmsgKind.infoDst.id = 14 ∧ SubmsgKind.infoReply.id = 15 ∧
    SubmsgKind.nackFrag.id = 18 ∧ SubmsgKind.heartbeatFrag.id = 19 ∧ SubmsgKind.data.id = 21 ∧
    SubmsgKind.dataFrag.id = 22 := by decide

-- § Integer encodings

/-- Byte order of a CDR message. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- 16-bit encoding in the given byte order. -/
def encU16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 16-bit decoding in the given byte order. -/
def decU16 : Endian → List Nat → Option Nat
  | .big, [a, b] => some (a * 256 + b)
  | .little, [a, b] => some (b * 256 + a)
  | _, _ => none

/-- 32-bit encoding in the given byte order. -/
def encU32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 32-bit decoding in the given byte order. -/
def decU32 : Endian → List Nat → Option Nat
  | .big, [a, b, c, d] => some (a * 16777216 + b * 65536 + c * 256 + d)
  | .little, [a, b, c, d] => some (d * 16777216 + c * 65536 + b * 256 + a)
  | _, _ => none

/-- Decoding a 16-bit encoding gives back the value, in either byte order. -/
theorem decU16_encU16 (e : Endian) (n : Nat) (h : n < 65536) : decU16 e (encU16 e n) = some n := by
  cases e <;> simp [encU16, decU16] <;> omega

/-- Decoding a 32-bit encoding gives back the value, in either byte order. -/
theorem decU32_encU32 (e : Endian) (n : Nat) (h : n < 4294967296) :
    decU32 e (encU32 e n) = some n := by
  cases e <;> simp [encU32, decU32] <;> omega

/-- A little-endian 16-bit value is the reversed big-endian encoding (the "Reversed" ops). -/
theorem encU16_little_eq_reverse (n : Nat) : encU16 .little n = (encU16 .big n).reverse := rfl

/-- A little-endian 32-bit value is the reversed big-endian encoding. -/
theorem encU32_little_eq_reverse (n : Nat) : encU32 .little n = (encU32 .big n).reverse := rfl

/-- Every encoded byte is an octet. -/
theorem encU32_bytes (e : Endian) (n : Nat) : ∀ b ∈ encU32 e n, b < 256 := by
  cases e <;> simp [encU32] <;> omega

/-- Encodings have fixed width: 2 and 4 bytes. -/
theorem enc_widths (e : Endian) (n : Nat) : (encU16 e n).length = 2 ∧ (encU32 e n).length = 4 := by
  cases e <;> simp [encU16, encU32]

-- § CDR message buffer

/-- A serialized CDR message: bytes written so far, read cursor, capacity and byte order. -/
structure CdrMsg where
  buffer : List Nat
  pos : Nat
  maxSize : Nat
  endian : Endian

/-- `initCDRMsg`: empty, at position 0, big-endian. -/
def CdrMsg.init (maxSize : Nat) : CdrMsg := ⟨[], 0, maxSize, .big⟩

/-- `addData`: append bytes if they fit, otherwise fail. -/
def CdrMsg.addData (m : CdrMsg) (d : List Nat) : Option CdrMsg :=
  if m.buffer.length + d.length ≤ m.maxSize then some { m with buffer := m.buffer ++ d } else none

/-- `addDataReversed`: append bytes in reversed order. -/
def CdrMsg.addDataReversed (m : CdrMsg) (d : List Nat) : Option CdrMsg := m.addData d.reverse

/-- `addOctet`. -/
def CdrMsg.addOctet (m : CdrMsg) (o : Nat) : Option CdrMsg := m.addData [o]

/-- `addUInt16` in the message byte order. -/
def CdrMsg.addUInt16 (m : CdrMsg) (n : Nat) : Option CdrMsg := m.addData (encU16 m.endian n)

/-- `addUInt32` in the message byte order. -/
def CdrMsg.addUInt32 (m : CdrMsg) (n : Nat) : Option CdrMsg := m.addData (encU32 m.endian n)

/-- `appendMsg`: join the bytes of a second message onto the first. -/
def CdrMsg.appendMsg (m₁ m₂ : CdrMsg) : Option CdrMsg := m₁.addData m₂.buffer

/-- `readData`: take `n` bytes at the cursor and advance it, failing if fewer remain. -/
def CdrMsg.readData (m : CdrMsg) (n : Nat) : Option (List Nat × CdrMsg) :=
  if m.pos + n ≤ m.buffer.length then some ((m.buffer.drop m.pos).take n, { m with pos := m.pos + n })
  else none

/-- `readDataReversed`. -/
def CdrMsg.readDataReversed (m : CdrMsg) (n : Nat) : Option (List Nat × CdrMsg) :=
  (m.readData n).map fun p => (p.1.reverse, p.2)

/-- `readUInt16`. -/
def CdrMsg.readUInt16 (m : CdrMsg) : Option (Nat × CdrMsg) :=
  match m.readData 2 with
  | some (d, m') => (decU16 m.endian d).map fun v => (v, m')
  | none => none

/-- `readUInt32`. -/
def CdrMsg.readUInt32 (m : CdrMsg) : Option (Nat × CdrMsg) :=
  match m.readData 4 with
  | some (d, m') => (decU32 m.endian d).map fun v => (v, m')
  | none => none

/-- A fresh message is empty, positioned at 0 and big-endian. -/
theorem CdrMsg.init_spec (s : Nat) :
    (CdrMsg.init s).buffer = [] ∧ (CdrMsg.init s).pos = 0 ∧ (CdrMsg.init s).endian = .big ∧
    (CdrMsg.init s).maxSize = s := ⟨rfl, rfl, rfl, rfl⟩

/-- `addData` succeeds exactly when the bytes fit within the maximum size. -/
theorem CdrMsg.addData_isSome (m : CdrMsg) (d : List Nat) :
    (m.addData d).isSome = true ↔ m.buffer.length + d.length ≤ m.maxSize := by
  unfold CdrMsg.addData; split <;> simp_all

/-- A successful `addData` appends exactly the given bytes at the end. -/
theorem CdrMsg.addData_buffer {m m' : CdrMsg} {d : List Nat} (h : m.addData d = some m') :
    m'.buffer = m.buffer ++ d := by
  unfold CdrMsg.addData at h; split at h <;> simp_all; cases h; rfl

/-- A successful `addData` keeps the cursor, capacity and byte order. -/
theorem CdrMsg.addData_keeps {m m' : CdrMsg} {d : List Nat} (h : m.addData d = some m') :
    m'.pos = m.pos ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian := by
  unfold CdrMsg.addData at h; split at h <;> simp_all; cases h; simp

/-- After any successful `addData` the message never exceeds its maximum size. -/
theorem CdrMsg.addData_bounded {m m' : CdrMsg} {d : List Nat} (h : m.addData d = some m') :
    m'.buffer.length ≤ m'.maxSize := by
  unfold CdrMsg.addData at h; split at h <;> simp_all; cases h; simp; omega

/-- A failing `addData` happens only on overflow. -/
theorem CdrMsg.addData_none {m : CdrMsg} {d : List Nat} (h : m.addData d = none) :
    m.maxSize < m.buffer.length + d.length := by
  unfold CdrMsg.addData at h; split at h <;> simp_all

/-- `appendMsg` grows the first message by exactly the length of the second. -/
theorem CdrMsg.appendMsg_length {m₁ m₂ m : CdrMsg} (h : m₁.appendMsg m₂ = some m) :
    m.buffer.length = m₁.buffer.length + m₂.buffer.length := by
  simp [CdrMsg.addData_buffer h]

/-- `readData` fails exactly when fewer than `n` bytes remain after the cursor. -/
theorem CdrMsg.readData_none_iff (m : CdrMsg) (n : Nat) :
    m.readData n = none ↔ m.buffer.length < m.pos + n := by
  unfold CdrMsg.readData; split <;> simp_all <;> omega

/-- A successful `readData n` advances the cursor by exactly `n` and returns `n` bytes. -/
theorem CdrMsg.readData_advance {m m' : CdrMsg} {n : Nat} {d : List Nat}
    (h : m.readData n = some (d, m')) : m'.pos = m.pos + n ∧ d.length = n ∧ m'.buffer = m.buffer := by
  unfold CdrMsg.readData at h; split at h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h; simp; omega

/-- Bytes appended at the end are read back unchanged when the cursor is at the end. -/
theorem CdrMsg.write_read {m m' : CdrMsg} {d : List Nat} (hp : m.pos = m.buffer.length)
    (h : m.addData d = some m') : (m'.readData d.length).map Prod.fst = some d := by
  have hb := CdrMsg.addData_buffer h
  have hk := CdrMsg.addData_keeps h
  unfold CdrMsg.readData
  simp [hb, hk.1, hp]

/-- Reversed bytes appended at the end are read back unchanged by `readDataReversed`. -/
theorem CdrMsg.write_read_reversed {m m' : CdrMsg} {d : List Nat} (hp : m.pos = m.buffer.length)
    (h : m.addDataReversed d = some m') : (m'.readDataReversed d.length).map Prod.fst = some d := by
  have h' : m.addData d.reverse = some m' := h
  have := CdrMsg.write_read hp h'
  rw [List.length_reverse] at this
  unfold CdrMsg.readDataReversed
  cases hr : m'.readData d.length with
  | none => simp [hr] at this
  | some p => simp [hr] at this ⊢; simp [this]

/-- A 16-bit value appended at the end is read back by `readUInt16`. -/
theorem CdrMsg.write_read_u16 {m m' : CdrMsg} {n : Nat} (hp : m.pos = m.buffer.length)
    (hn : n < 65536) (h : m.addUInt16 n = some m') : (m'.readUInt16).map Prod.fst = some n := by
  have hr := CdrMsg.write_read hp h
  have hk := CdrMsg.addData_keeps h
  unfold CdrMsg.readUInt16
  cases hd : m'.readData 2 with
  | none =>
    have hl := (enc_widths m.endian n).1
    rw [hl] at hr; simp [hd] at hr
  | some p =>
    have hl := (enc_widths m.endian n).1
    rw [hl, hd] at hr; simp at hr
    simp [hr, hk.2.2, decU16_encU16 _ _ hn]

/-- A 32-bit value appended at the end is read back by `readUInt32`. -/
theorem CdrMsg.write_read_u32 {m m' : CdrMsg} {n : Nat} (hp : m.pos = m.buffer.length)
    (hn : n < 4294967296) (h : m.addUInt32 n = some m') : (m'.readUInt32).map Prod.fst = some n := by
  have hr := CdrMsg.write_read hp h
  have hk := CdrMsg.addData_keeps h
  unfold CdrMsg.readUInt32
  cases hd : m'.readData 4 with
  | none =>
    have hl := (enc_widths m.endian n).2
    rw [hl] at hr; simp [hd] at hr
  | some p =>
    have hl := (enc_widths m.endian n).2
    rw [hl, hd] at hr; simp at hr
    simp [hr, hk.2.2, decU32_encU32 _ _ hn]

/-- `addOctet` grows the message by exactly one byte. -/
theorem CdrMsg.addOctet_length {m m' : CdrMsg} {o : Nat} (h : m.addOctet o = some m') :
    m'.buffer.length = m.buffer.length + 1 := by
  simp [CdrMsg.addData_buffer h]

-- § Copying a message

/-- Metadata plus, possibly, the bytes; `none` bytes model an uninitialised buffer. -/
structure CdrCopy where
  bytes : Option (List Nat)
  pos : Nat
  maxSize : Nat
  endian : Endian

/-- What the source copy constructor does: metadata copied, fresh uninitialised buffer. -/
def sourceCopy (m : CdrMsg) : CdrCopy := ⟨none, m.pos, m.maxSize, m.endian⟩

/-- The copy moonds performs: metadata and bytes. -/
def portCopy (m : CdrMsg) : CdrCopy := ⟨some m.buffer, m.pos, m.maxSize, m.endian⟩

/-- The source copy keeps the metadata but does not carry the bytes. -/
theorem sourceCopy_loses_bytes (m : CdrMsg) :
    (sourceCopy m).pos = m.pos ∧ (sourceCopy m).maxSize = m.maxSize ∧
    (sourceCopy m).endian = m.endian ∧ (sourceCopy m).bytes = none := ⟨rfl, rfl, rfl, rfl⟩

/-- moonds' copy agrees with the source on metadata and also preserves the bytes. -/
theorem portCopy_spec (m : CdrMsg) :
    (portCopy m).pos = (sourceCopy m).pos ∧ (portCopy m).maxSize = (sourceCopy m).maxSize ∧
    (portCopy m).endian = (sourceCopy m).endian ∧ (portCopy m).bytes = some m.buffer :=
  ⟨rfl, rfl, rfl, rfl⟩

-- § Headers

/-- The magic "RTPS" in ASCII. -/
def rtpsMagic : List Nat := [82, 84, 80, 83]

/-- The unknown vendor id 0.0 that a default header carries. -/
def vendorUnknown : List Nat := [0, 0]

/-- Header bytes: magic, version (2), vendor (2), GUID prefix. -/
def headerBytes (verMajor verMinor : Nat) (vendor gprefix : List Nat) : List Nat :=
  rtpsMagic ++ [verMajor, verMinor] ++ vendor ++ gprefix

/-- With a 2-byte vendor and a 12-byte prefix the header is 20 bytes long. -/
theorem headerBytes_length (a b : Nat) (v p : List Nat) (hv : v.length = 2) (hp : p.length = 12) :
    (headerBytes a b v p).length = 20 := by
  simp [headerBytes, rtpsMagic, hv, hp]

/-- A header starts with the RTPS magic. -/
theorem headerBytes_magic (a b : Nat) (v p : List Nat) : (headerBytes a b v p).take 4 = rtpsMagic := by
  simp [headerBytes, rtpsMagic]

/-- The default vendor is the 2-byte unknown vendor 0.0. -/
theorem vendorUnknown_spec : vendorUnknown.length = 2 ∧ vendorUnknown = [0, 0] := ⟨rfl, rfl⟩

/-- Submessage header bytes: id, flags, 16-bit length in the given order. -/
def submsgHeaderBytes (e : Endian) (id flags len : Nat) : List Nat := [id, flags] ++ encU16 e len

/-- A submessage header is always 4 bytes. -/
theorem submsgHeaderBytes_length (e : Endian) (i f l : Nat) : (submsgHeaderBytes e i f l).length = 4 := by
  cases e <;> simp [submsgHeaderBytes, encU16]

/-- The length field of a submessage header decodes back to the length. -/
theorem submsgHeader_length_roundtrip (e : Endian) (i f l : Nat) (h : l < 65536) :
    decU16 e ((submsgHeaderBytes e i f l).drop 2) = some l := by
  simp [submsgHeaderBytes, decU16_encU16 e l h]

/-- The endianness flag (bit 0): set means little-endian. -/
def endianOfFlags (flags : Nat) : Endian := if flags % 2 = 1 then .little else .big

/-- DATA flags: E (bit 0), Q inline QoS (bit 1), D data (bit 2), K key (bit 3). -/
def dataFlags (e q d k : Bool) : Nat :=
  (if e then 1 else 0) + (if q then 2 else 0) + (if d then 4 else 0) + (if k then 8 else 0)

/-- Reading back each DATA flag bit. -/
def dataFlagsDecode (f : Nat) : Bool × Bool × Bool × Bool :=
  (f % 2 == 1, f / 2 % 2 == 1, f / 4 % 2 == 1, f / 8 % 2 == 1)

/-- The four DATA flags round-trip through the flag octet. -/
theorem dataFlags_roundtrip : ∀ e q d k : Bool, dataFlagsDecode (dataFlags e q d k) = (e, q, d, k) := by
  decide

/-- The flag octet always fits in one byte, and bit 0 determines the byte order. -/
theorem dataFlags_endian : ∀ e q d k : Bool,
    dataFlags e q d k < 256 ∧ endianOfFlags (dataFlags e q d k) = (if e then .little else .big) := by
  decide

-- § Sequence numbers

/-- Split a 64-bit sequence number into high and low 32-bit words. -/
def snSplit (sn : Nat) : Nat × Nat := (sn / 4294967296, sn % 4294967296)

/-- Join the high and low words. -/
def snJoin (hi lo : Nat) : Nat := hi * 4294967296 + lo

/-- Splitting then joining gives back the sequence number. -/
theorem snJoin_snSplit (sn : Nat) : snJoin (snSplit sn).1 (snSplit sn).2 = sn := by
  simp [snJoin, snSplit]; omega

/-- Below 2^63 the high word stays a non-negative signed 32-bit value. -/
theorem snSplit_high_signed (sn : Nat) (h : sn < 2 ^ 63) : (snSplit sn).1 < 2 ^ 31 := by
  simp [snSplit]; omega

/-- On the wire a sequence number takes 8 bytes (high word then low word). -/
theorem snWire_length (e : Endian) (sn : Nat) :
    (encU32 e (snSplit sn).1 ++ encU32 e (snSplit sn).2).length = 8 := by
  simp [(enc_widths e _).2]

/-- Serialized size of a sequence number set: base (8), numBits (4), bitmap words. -/
def snSetSize (numBits : Nat) : Nat := 8 + 4 + 4 * ((numBits + 31) / 32)

/-- A set with at most 256 bits takes at most 44 bytes and at least 12. -/
theorem snSetSize_bounds (n : Nat) (h : n ≤ 256) : 12 ≤ snSetSize n ∧ snSetSize n ≤ 44 := by
  simp [snSetSize]; omega

/-- The bitmap words exactly cover the bits. -/
theorem snSet_words_cover (n : Nat) : n ≤ 32 * ((n + 31) / 32) ∧ 32 * ((n + 31) / 32) < n + 32 := by
  omega

-- § Submessages built by the message creator

/-- DATA body without inline QoS: extraFlags 2, octetsToInlineQos 2, readerId 4, writerId 4,
writerSN 8, then the serialized payload. -/
def dataBodySize (payload : Nat) : Nat := 2 + 2 + 4 + 4 + 8 + payload

/-- octetsToInlineQos counts the readerId, writerId and writerSN that follow it. -/
def octetsToInlineQos : Nat := 4 + 4 + 8

/-- octetsToInlineQos is 16. -/
theorem octetsToInlineQos_eq : octetsToInlineQos = 16 := rfl

/-- The DATA body is 20 bytes plus the payload. -/
theorem dataBodySize_eq (p : Nat) : dataBodySize p = 20 + p := by simp [dataBodySize]

/-- HEARTBEAT body: readerId, writerId, firstSN, lastSN, count. -/
def heartbeatBodySize : Nat := 4 + 4 + 8 + 8 + 4

/-- The HEARTBEAT body is 28 bytes. -/
theorem heartbeatBodySize_eq : heartbeatBodySize = 28 := rfl

/-- ACKNACK body: readerId, writerId, reader SN state set, count. -/
def acknackBodySize (numBits : Nat) : Nat := 4 + 4 + snSetSize numBits + 4

/-- GAP body: readerId, writerId, gapStart, gap list set. -/
def gapBodySize (numBits : Nat) : Nat := 4 + 4 + 8 + snSetSize numBits

/-- ACKNACK is 24 to 56 bytes and GAP 28 to 60 bytes for sets of at most 256 bits. -/
theorem acknack_gap_bounds (n : Nat) (h : n ≤ 256) :
    24 ≤ acknackBodySize n ∧ acknackBodySize n ≤ 56 ∧ 28 ≤ gapBodySize n ∧ gapBodySize n ≤ 60 := by
  have := snSetSize_bounds n h
  simp [acknackBodySize, gapBodySize]; omega

/-- A full DATA message: RTPS header, submessage header, DATA body. -/
def messageDataSize (payload : Nat) : Nat := 20 + 4 + dataBodySize payload

/-- A DATA message is 44 bytes plus the payload. -/
theorem messageDataSize_eq (p : Nat) : messageDataSize p = 44 + p := by
  simp [messageDataSize, dataBodySize]; omega

/-- A DATA message fits a buffer exactly when the payload is at most capacity − 44. -/
theorem messageData_fits (p cap : Nat) : messageDataSize p ≤ cap ↔ p + 44 ≤ cap := by
  rw [messageDataSize_eq]; omega

/-- A heartbeat is well-formed when firstSN ≤ lastSN + 1 (lastSN = firstSN − 1 means empty). -/
def heartbeatWellFormed (first last : Nat) : Prop := 1 ≤ first ∧ first ≤ last + 1

/-- The writer's available range [first, last] has last + 1 − first changes. -/
theorem heartbeat_count (first last : Nat) (h : heartbeatWellFormed first last) :
    (last + 1 - first) + first = last + 1 := by
  unfold heartbeatWellFormed at h; omega

end MoonDDS.RtpsWire