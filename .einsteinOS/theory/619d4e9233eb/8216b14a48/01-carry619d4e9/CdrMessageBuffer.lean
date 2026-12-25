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