/-!
# MODULE: cdr_sequence_numbers
SOURCES: src/cpp/CDRMessageCreator.cpp
Serialization of SequenceNumber_t (addSequenceNumber) and SequenceNumberSet_t
(addSequenceNumberSet).

## Source semantics
14. A SequenceNumber is written as `high` (signed 32-bit, two's-complement) followed by
    `low` (unsigned 32-bit), 8 bytes in total.
15. A SequenceNumberSet is written only as its base, converted to 64 bits as
    `high * 2^32 + low`; the bitmap is not serialised, and the encoding takes 8 bytes.

## Form template identifiers
SequenceNumber_t → SequenceNumber (high : Int, low : Nat);
SequenceNumber_t::to64long → SequenceNumber.to64;
addSequenceNumber → addSequenceNumber; addSequenceNumberSet → addSequenceNumberSet;
SequenceNumberSet_t → SequenceNumberSet (base : SequenceNumber, bitmap : List Bool).
-/

namespace MoonDDS.CdrSequenceNumbers

-- § Re-declarations (standalone)

inductive Endianness where
  | big
  | little
  deriving DecidableEq

def Endianness.swap : Endianness → Endianness
  | .big => .little
  | .little => .big

theorem Endianness.eq_swap_of_ne {a b : Endianness} (h : a ≠ b) : a = b.swap := by
  cases a <;> cases b <;> simp_all [Endianness.swap]

structure Host where
  native : Endianness
  dflt   : Endianness

def Host.consistent (h : Host) : Prop := h.native = h.dflt

def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => (v % 256).toUInt8 :: leBytes n (v / 256)

def beBytes (n v : Nat) : List UInt8 := (leBytes n v).reverse

def encode : Endianness → Nat → Nat → List UInt8
  | .little, n, v => leBytes n v
  | .big, n, v => beBytes n v

theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

theorem encode_length (e : Endianness) (n v : Nat) : (encode e n v).length = n := by
  cases e <;> simp [encode, beBytes, leBytes_length]

theorem encode_swap (e : Endianness) (n v : Nat) :
    encode e.swap n v = (encode e n v).reverse := by
  cases e <;> simp [encode, Endianness.swap, beBytes]

def twos (n : Nat) (v : Int) : Nat := (v % ((2 : Int) ^ (8 * n))).toNat

structure Msg where
  buffer  : List UInt8
  maxSize : Nat
  endian  : Endianness

def Msg.wPos (m : Msg) : Nat := m.buffer.length

def addData (m : Msg) (data : List UInt8) : Option Msg :=
  if m.buffer.length + data.length ≤ m.maxSize then
    some { m with buffer := m.buffer ++ data }
  else none

theorem addData_ok (m : Msg) (d : List UInt8) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; simp_all [Msg.wPos]

theorem addData_wPos {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

theorem addData_endian {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.endian = m.endian := by
  unfold addData at h; split at h <;> simp at h; subst h; rfl

theorem addData_bind_addData (m : Msg) (a b : List UInt8) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData
  by_cases h1 : m.buffer.length + a.length ≤ m.maxSize
  · by_cases h2 : m.buffer.length + a.length + b.length ≤ m.maxSize
    · simp [h1, List.append_assoc, Nat.add_assoc]
    · simp [h1, h2]; omega
  · have h3 : ¬ (m.buffer.length + (a ++ b).length ≤ m.maxSize) := by simp; omega
    simp [h1]; simp at h3; omega

theorem addData_eq_none_iff (m : Msg) (d : List UInt8) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData Msg.wPos; split <;> simp <;> omega

def addDataReversed (m : Msg) (data : List UInt8) : Option Msg := addData m data.reverse

def addFixed (h : Host) (m : Msg) (n v : Nat) : Option Msg :=
  let o := encode h.native n v
  if m.endian = h.dflt then addData m o else addDataReversed m o

theorem addFixed_wire (h : Host) (hc : h.consistent) (m : Msg) (n v : Nat) :
    addFixed h m n v = addData m (encode m.endian n v) := by
  unfold addFixed Host.consistent at *
  split
  · rename_i he; rw [he, ← hc]
  · rename_i he; rw [← hc] at he; rw [Endianness.eq_swap_of_ne he, encode_swap]; rfl

theorem addFixed_endian {h : Host} {m m' : Msg} {n v : Nat}
    (hok : addFixed h m n v = some m') : m'.endian = m.endian := by
  unfold addFixed at hok; split at hok <;> exact addData_endian hok

def addULong (h : Host) (m : Msg) (v : Nat) : Option Msg := addFixed h m 4 v
def addLong  (h : Host) (m : Msg) (v : Int) : Option Msg := addFixed h m 4 (twos 4 v)
def addLongLong (h : Host) (m : Msg) (v : Int) : Option Msg := addFixed h m 8 (twos 8 v)

theorem addLong_wire (h : Host) (hc : h.consistent) (m : Msg) (v : Int) :
    addLong h m v = addData m (encode m.endian 4 (twos 4 v)) :=
  addFixed_wire h hc m 4 _

-- § SequenceNumber_t

/-- `SequenceNumber_t`: a 64-bit sequence number split as (high : signed 32-bit, low : unsigned 32-bit). -/
structure SequenceNumber where
  high : Int
  low  : Nat

/-- `SequenceNumber_t::to64long`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- Semantics 15 (helper): `to64` unfolds to its definition. -/
theorem sequenceNumber_to64_def (sn : SequenceNumber) :
    sn.to64 = sn.high * 2 ^ 32 + sn.low := rfl

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def addSequenceNumber (h : Host) (m : Msg) (sn : SequenceNumber) : Option Msg :=
  (addLong h m sn.high).bind (fun m' => addULong h m' sn.low)

/-- Semantics 14: wire image is high-bytes ++ low-bytes in message byte order. -/
theorem addSequenceNumber_wire (h : Host) (hc : h.consistent) (m : Msg) (sn : SequenceNumber) :
    addSequenceNumber h m sn =
      addData m (encode m.endian 4 (twos 4 sn.high) ++ encode m.endian 4 sn.low) := by
  unfold addSequenceNumber addULong
  rw [addLong_wire h hc, ← addData_bind_addData]
  cases hm : addData m (encode m.endian 4 (twos 4 sn.high)) with
  | none => rfl
  | some m' =>
    simp only [Option.bind_some]
    rw [addFixed_wire h hc, addData_endian hm]

/-- Semantics 14: `high` is serialised first (signed 32-bit two's complement). -/
theorem addSequenceNumber_high_first (h : Host) (hc : h.consistent) (m : Msg)
    (sn : SequenceNumber) :
    addSequenceNumber h m sn =
      (addData m (encode m.endian 4 (twos 4 sn.high))).bind
        (fun m' => addData m' (encode m.endian 4 sn.low)) := by
  rw [addSequenceNumber_wire h hc, ← addData_bind_addData]

/-- Semantics 14: `addSequenceNumber` occupies exactly 8 bytes on success. -/
theorem addSequenceNumber_wPos (h : Host) (hc : h.consistent) {m m' : Msg} (sn : SequenceNumber)
    (hok : addSequenceNumber h m sn = some m') : m'.wPos = m.wPos + 8 := by
  rw [addSequenceNumber_wire h hc] at hok
  rw [addData_wPos hok]; simp [encode_length]

/-- Semantics 14: `addSequenceNumber` fails iff 8 bytes would overflow the buffer. -/
theorem addSequenceNumber_eq_none_iff (h : Host) (hc : h.consistent) (m : Msg)
    (sn : SequenceNumber) :
    addSequenceNumber h m sn = none ↔ m.wPos + 8 > m.maxSize := by
  rw [addSequenceNumber_wire h hc, addData_eq_none_iff]
  simp only [List.length_append, encode_length]

-- § SequenceNumberSet_t

/-- `SequenceNumberSet_t`: a base SequenceNumber and a bitmap. -/
structure SequenceNumberSet where
  base   : SequenceNumber
  bitmap : List Bool

/-- Semantics 15: `addSequenceNumberSet` serialises only the 64-bit base; bitmap is ignored. -/
def addSequenceNumberSet (h : Host) (m : Msg) (s : SequenceNumberSet) : Option Msg :=
  addLongLong h m s.base.to64

/-- Semantics 15: wire image is the 8-byte message-endian encoding of `high * 2^32 + low`. -/
theorem addSequenceNumberSet_wire (h : Host) (hc : h.consistent) (m : Msg)
    (s : SequenceNumberSet) :
    addSequenceNumberSet h m s =
      addData m (encode m.endian 8 (twos 8 (s.base.high * 2 ^ 32 + s.base.low))) :=
  addFixed_wire h hc m 8 _

/-- Semantics 15: the bitmap is completely ignored by the serialiser. -/
theorem addSequenceNumberSet_bitmap_ignored (h : Host) (m : Msg) (b : SequenceNumber)
    (x y : List Bool) :
    addSequenceNumberSet h m ⟨b, x⟩ = addSequenceNumberSet h m ⟨b, y⟩ := rfl

/-- Semantics 15: a successful `addSequenceNumberSet` occupies exactly 8 bytes. -/
theorem addSequenceNumberSet_size (h : Host) (hc : h.consistent) {m m' : Msg}
    (s : SequenceNumberSet) (hs : addSequenceNumberSet h m s = some m') :
    m'.wPos = m.wPos + 8 := by
  rw [addSequenceNumberSet_wire h hc] at hs
  rw [addData_wPos hs, encode_length]

/-- Semantics 15: two SequenceNumberSets with the same base have the same wire image. -/
theorem addSequenceNumberSet_base_eq (h : Host) (m : Msg) (b : SequenceNumber)
    (xs ys : List Bool) :
    addSequenceNumberSet h m ⟨b, xs⟩ = addSequenceNumberSet h m ⟨b, ys⟩ := rfl

/-- Semantics 15: the serialised 64-bit value equals `to64` of the base. -/
theorem addSequenceNumberSet_to64 (h : Host) (hc : h.consistent) (m : Msg)
    (s : SequenceNumberSet) :
    addSequenceNumberSet h m s = addData m (encode m.endian 8 (twos 8 s.base.to64)) :=
  addFixed_wire h hc m 8 _

/-- Semantics 15: `addSequenceNumberSet` fails iff 8 bytes would overflow. -/
theorem addSequenceNumberSet_eq_none_iff (h : Host) (hc : h.consistent) (m : Msg)
    (s : SequenceNumberSet) :
    addSequenceNumberSet h m s = none ↔ m.wPos + 8 > m.maxSize := by
  rw [addSequenceNumberSet_wire h hc, addData_eq_none_iff]
  simp only [encode_length]

end MoonDDS.CdrSequenceNumbers
