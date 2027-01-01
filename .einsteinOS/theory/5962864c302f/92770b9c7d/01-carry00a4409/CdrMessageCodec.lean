/-!
# MODULE: cdr_message_codec
SOURCES: include/eprosimartps/CDRMessage.h
Byte-level model of the static CDRMessage helpers: initialise a message buffer, append data
(optionally reversed, depending on endianness), and read it back.

## Source semantics
* A message is a bounded byte buffer with a write length, a read position and an endianness flag.
* Every `add*` either appends exactly the encoded bytes (and returns true) or fails without effect
  (buffer would exceed `max_size`).
* Multi-byte integers are written through `addData` (big endian) or `addDataReversed` (little endian).
* `read*` consume bytes from `pos` and fail at end of message.

## Form template identifiers
CDRMessage_t -> Msg ; octet -> Nat (0..255) ; addData/addDataReversed -> addData/addDataReversed ;
addUInt16/addUInt32/addInt32/addInt64 -> addUInt16/addUInt32/addInt32/addInt64 ;
addSequenceNumber -> addSequenceNumber ; readData/readOctet -> readData/readOctet ;
initCDRMsg -> initCDRMsg ; appendMsg -> appendMsg
-/

namespace CdrMessageCodec

-- § message model
/-- Abstract `CDRMessage_t`: payload bytes, read position, capacity, endianness. -/
structure Msg where
  bytes : List Nat
  pos : Nat
  maxSize : Nat
  bigEndian : Bool

/-- Number of bytes written (`CDRMessage_t::length`). -/
def Msg.length (m : Msg) : Nat := m.bytes.length

/-- `initCDRMsg(msg, size)`: empty message with the given capacity. -/
def initCDRMsg (size : Nat) : Msg := { bytes := [], pos := 0, maxSize := size, bigEndian := true }

/-- `initCDRMsg(msg)`: same thing with the default size. -/
def initCDRMsgDefault (dflt : Nat) : Msg := initCDRMsg dflt

/-- `addData`: append bytes if they fit, otherwise fail. -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.length + d.length ≤ m.maxSize then some { m with bytes := m.bytes ++ d } else none

/-- `addDataReversed`: append the bytes in reverse order. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `addOctet`. -/
def addOctet (m : Msg) (o : Nat) : Option Msg := addData m [o]

/-- `appendMsg`: join two messages. -/
def appendMsg (a b : Msg) : Option Msg := addData a b.bytes

/-- Big-endian encodings. -/
def be16 (x : Nat) : List Nat := [x / 256 % 256, x % 256]
def be32 (x : Nat) : List Nat := [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
def be64 (x : Nat) : List Nat :=
  [x / 72057594037927936 % 256, x / 281474976710656 % 256, x / 1099511627776 % 256,
   x / 4294967296 % 256, x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]

/-- Endianness switch used by the typed writers (`addData` vs `addDataReversed`). -/
def enc (big : Bool) (bs : List Nat) : List Nat := if big then bs else bs.reverse

def addUInt16 (m : Msg) (x : Nat) : Option Msg := addData m (enc m.bigEndian (be16 x))
def addUInt32 (m : Msg) (x : Nat) : Option Msg := addData m (enc m.bigEndian (be32 x))
def addInt32 (m : Msg) (x : Int) : Option Msg :=
  addData m (enc m.bigEndian (be32 (Int.toNat (x % 4294967296))))
def addInt64 (m : Msg) (x : Int) : Option Msg :=
  addData m (enc m.bigEndian (be64 (Int.toNat (x % 18446744073709551616))))
/-- `addSequenceNumber`: high (int32) then low (uint32). -/
def addSequenceNumber (m : Msg) (hi : Int) (lo : Nat) : Option Msg :=
  (addInt32 m hi).bind (fun m1 => addUInt32 m1 lo)

/-- `readData`: take `n` bytes at `pos`, advance `pos`. -/
def readData (m : Msg) (n : Nat) : Option (List Nat × Msg) :=
  if m.pos + n ≤ m.length then some ((m.bytes.drop m.pos).take n, { m with pos := m.pos + n }) else none

/-- `readDataReversed`. -/
def readDataReversed (m : Msg) (n : Nat) : Option (List Nat × Msg) :=
  (readData m n).map (fun r => (r.1.reverse, r.2))

/-- `readOctet`. -/
def readOctet (m : Msg) : Option (Nat × Msg) :=
  match readData m 1 with
  | some ([b], m') => some (b, m')
  | _ => none

def decodeBE16 : List Nat → Nat
  | [a, b] => a * 256 + b
  | _ => 0

def decodeBE32 : List Nat → Nat
  | [a, b, c, d] => ((a * 256 + b) * 256 + c) * 256 + d
  | _ => 0

-- § initialisation
/-- A freshly initialised message has no bytes. -/
theorem init_length (n : Nat) : (initCDRMsg n).length = 0 := rfl

/-- A freshly initialised message has read position zero. -/
theorem init_pos (n : Nat) : (initCDRMsg n).pos = 0 := rfl

/-- The requested size becomes the capacity. -/
theorem init_maxSize (n : Nat) : (initCDRMsg n).maxSize = n := rfl

/-- Initialisation with the default size is initialisation with that size. -/
theorem init_default_eq (d : Nat) : initCDRMsgDefault d = initCDRMsg d := rfl

-- § addData
/-- A successful `addData` grows the message by exactly the data length. -/
theorem addData_length (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.length = m.length + d.length := by
  unfold addData at h
  split at h
  · cases h
    simp [Msg.length]
  · cases h

/-- A successful `addData` appends the data after the old bytes. -/
theorem addData_bytes (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.bytes = m.bytes ++ d := by
  unfold addData at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful `addData` keeps the capacity. -/
theorem addData_maxSize (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.maxSize = m.maxSize := by
  unfold addData at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful `addData` never exceeds the capacity. -/
theorem addData_fits (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.length ≤ m'.maxSize := by
  have h1 := addData_length m m' d h
  have h2 := addData_maxSize m m' d h
  unfold addData at h
  split at h
  · rename_i hc
    omega
  · cases h

/-- `addData` fails when the data does not fit. -/
theorem addData_overflow (m : Msg) (d : List Nat) (h : ¬ (m.length + d.length ≤ m.maxSize)) :
    addData m d = none := by
  unfold addData
  rw [if_neg h]

/-- `addData` of the empty list always succeeds when the message is within capacity. -/
theorem addData_nil (m : Msg) (h : m.length ≤ m.maxSize) : addData m [] = some m := by
  have hc : m.length + ([] : List Nat).length ≤ m.maxSize := by simpa using h
  unfold addData
  rw [if_pos hc]
  simp

/-- `addDataReversed` appends the reversed data. -/
theorem addDataReversed_bytes (m m' : Msg) (d : List Nat)
    (h : addDataReversed m d = some m') : m'.bytes = m.bytes ++ d.reverse :=
  addData_bytes m m' d.reverse h

/-- Reversing twice is the plain `addData`. -/
theorem addDataReversed_involutive (m : Msg) (d : List Nat) :
    addDataReversed m d.reverse = addData m d := by
  simp [addDataReversed]

/-- `addOctet` grows the message by one byte. -/
theorem addOctet_length (m m' : Msg) (o : Nat) (h : addOctet m o = some m') :
    m'.length = m.length + 1 := by
  have := addData_length m m' [o] h
  simpa using this

/-- `appendMsg` appends the bytes of the second message. -/
theorem appendMsg_bytes (a b m : Msg) (h : appendMsg a b = some m) :
    m.bytes = a.bytes ++ b.bytes :=
  addData_bytes a m b.bytes h

/-- `appendMsg` adds the two lengths. -/
theorem appendMsg_length (a b m : Msg) (h : appendMsg a b = some m) :
    m.length = a.length + b.length := by
  have := addData_length a m b.bytes h
  simpa [Msg.length] using this

-- § typed writers
theorem enc_length (big : Bool) (bs : List Nat) : (enc big bs).length = bs.length := by
  unfold enc
  split <;> simp

theorem be16_length (x : Nat) : (be16 x).length = 2 := by simp [be16]
theorem be32_length (x : Nat) : (be32 x).length = 4 := by simp [be32]
theorem be64_length (x : Nat) : (be64 x).length = 8 := by simp [be64]

/-- `addUInt16` writes two bytes. -/
theorem addUInt16_length (m m' : Msg) (x : Nat) (h : addUInt16 m x = some m') :
    m'.length = m.length + 2 := by
  have := addData_length m m' _ h
  simpa [enc_length, be16_length] using this

/-- `addUInt32` writes four bytes. -/
theorem addUInt32_length (m m' : Msg) (x : Nat) (h : addUInt32 m x = some m') :
    m'.length = m.length + 4 := by
  have := addData_length m m' _ h
  simpa [enc_length, be32_length] using this

/-- `addInt32` writes four bytes. -/
theorem addInt32_length (m m' : Msg) (x : Int) (h : addInt32 m x = some m') :
    m'.length = m.length + 4 := by
  have := addData_length m m' _ h
  simpa [enc_length, be32_length] using this

/-- `addInt64` writes eight bytes. -/
theorem addInt64_length (m m' : Msg) (x : Int) (h : addInt64 m x = some m') :
    m'.length = m.length + 8 := by
  have := addData_length m m' _ h
  simpa [enc_length, be64_length] using this

/-- In big-endian mode `addUInt16` writes the big-endian bytes. -/
theorem addUInt16_big (m m' : Msg) (x : Nat) (hb : m.bigEndian = true)
    (h : addUInt16 m x = some m') : m'.bytes = m.bytes ++ be16 x := by
  have := addData_bytes m m' _ h
  simpa [enc, hb] using this

/-- In little-endian mode `addUInt16` writes the reversed bytes. -/
theorem addUInt16_little (m m' : Msg) (x : Nat) (hb : m.bigEndian = false)
    (h : addUInt16 m x = some m') : m'.bytes = m.bytes ++ (be16 x).reverse := by
  have := addData_bytes m m' _ h
  simpa [enc, hb] using this

/-- In big-endian mode `addUInt32` writes the big-endian bytes. -/
theorem addUInt32_big (m m' : Msg) (x : Nat) (hb : m.bigEndian = true)
    (h : addUInt32 m x = some m') : m'.bytes = m.bytes ++ be32 x := by
  have := addData_bytes m m' _ h
  simpa [enc, hb] using this

/-- `addSequenceNumber` writes eight bytes (int32 high + uint32 low). -/
theorem addSequenceNumber_length (m m' : Msg) (hi : Int) (lo : Nat)
    (h : addSequenceNumber m hi lo = some m') : m'.length = m.length + 8 := by
  unfold addSequenceNumber at h
  cases h1 : addInt32 m hi with
  | none =>
    rw [h1] at h
    simp at h
  | some m1 =>
    rw [h1] at h
    have e1 := addInt32_length m m1 hi h1
    have e2 := addUInt32_length m1 m' lo h
    omega

-- § round trips
/-- 16-bit big-endian encoding round-trips. -/
theorem be16_roundtrip (x : Nat) (hx : x < 65536) : decodeBE16 (be16 x) = x := by
  simp only [be16, decodeBE16]
  omega

/-- 32-bit big-endian encoding round-trips. -/
theorem be32_roundtrip (x : Nat) (hx : x < 4294967296) : decodeBE32 (be32 x) = x := by
  simp only [be32, decodeBE32]
  omega

-- § reading
/-- A successful `readData` advances the position by `n`. -/
theorem readData_pos (m m' : Msg) (n : Nat) (d : List Nat)
    (h : readData m n = some (d, m')) : m'.pos = m.pos + n := by
  unfold readData at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful `readData` returns exactly `n` bytes. -/
theorem readData_length (m m' : Msg) (n : Nat) (d : List Nat)
    (h : readData m n = some (d, m')) : d.length = n := by
  unfold readData at h
  split at h
  · rename_i hc
    cases h
    simp only [List.length_take, List.length_drop]
    simp only [Msg.length] at hc
    omega
  · cases h

/-- Reading past the end fails. -/
theorem readData_eof (m : Msg) (n : Nat) (h : m.length < m.pos + n) : readData m n = none := by
  have hn : ¬ (m.pos + n ≤ m.length) := by omega
  unfold readData
  rw [if_neg hn]

/-- `readOctet` at end of message fails. -/
theorem readOctet_eof (m : Msg) (h : m.length < m.pos + 1) : readOctet m = none := by
  have := readData_eof m 1 h
  simp [readOctet, this]

/-- What `addData` wrote can be read back at the old length. -/
theorem add_read_roundtrip (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    (readData { m' with pos := m.length } d.length).map Prod.fst = some d := by
  have hb := addData_bytes m m' d h
  have hl := addData_length m m' d h
  have hc : ({ m' with pos := m.length } : Msg).pos + d.length
      ≤ ({ m' with pos := m.length } : Msg).length := by
    show m.length + d.length ≤ m'.length
    omega
  unfold readData
  rw [if_pos hc]
  show some (List.take d.length (List.drop m.length m'.bytes)) = some d
  rw [hb]
  simp [Msg.length]

/-- Reversed reading returns the reversed chunk. -/
theorem readDataReversed_data (m m' : Msg) (n : Nat) (d : List Nat)
    (h : readDataReversed m n = some (d, m')) :
    ∃ d0, readData m n = some (d0, m') ∧ d = d0.reverse := by
  unfold readDataReversed at h
  cases h1 : readData m n with
  | none =>
    rw [h1] at h
    simp at h
  | some r =>
    rw [h1] at h
    refine ⟨r.1, ?_, ?_⟩
    · have hr : r = (r.1, m') := by
        have h' : ((r.1.reverse, r.2) : List Nat × Msg) = (d, m') := by
          simpa [Option.map] using h
        injection h' with _ h3
        exact Prod.ext rfl h3
      rw [hr]
    · have h' : ((r.1.reverse, r.2) : List Nat × Msg) = (d, m') := by
        simpa [Option.map] using h
      injection h' with h2 _
      exact h2.symm

end CdrMessageCodec