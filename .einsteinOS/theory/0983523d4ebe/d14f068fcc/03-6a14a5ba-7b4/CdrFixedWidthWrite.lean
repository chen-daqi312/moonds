/-!
# MODULE: cdr_fixed_width_write
SOURCES: src/cpp/CDRMessageCreator.cpp
Single-octet appends, octet sequences, and the endianness-aware fixed-width integer writers
(addUshort, addLong, addULong, addLongLong). Proves that octet-by-octet appends equal a
single block append and that the unsigned-short writer behaves like the generic 2-byte writer.

## Source semantics
7. Appending octets one by one is the same as appending them in a single block.
8. A fixed-width integer is copied as-is when the message endianness equals DEFAULT_ENDIAN and
   byte-reversed otherwise; when DEFAULT_ENDIAN matches the host's real byte order the wire
   bytes are exactly the integer's encoding in the message endianness.
10. The unsigned-short encoder, whose non-default branch writes the high-address octet then the
    low-address octet (addData(&o[1],1) then addData(o,1)), behaves exactly like the generic
    2-byte encoder.

## Form template identifiers
addOctet → addOctet; addOctets → addOctets (fold over List UInt8);
addFixed h m n v → generic encoder (host bytes if endian=dflt, reversed otherwise);
addUshort → addUshort; addLong → addLong; addULong → addULong; addLongLong → addLongLong.
-/

namespace MoonDDS.CdrFixedWidthWrite

-- § Re-declarations (standalone compilation, same definitions as other modules)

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
  dflt : Endianness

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

theorem addData_eq_none_iff (m : Msg) (d : List UInt8) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData Msg.wPos; split <;> simp <;> omega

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

theorem addData_bind (m : Msg) (a : List UInt8) (f : Msg → Option Msg) :
    (addData m a).bind f =
      if m.wPos + a.length ≤ m.maxSize then f { m with buffer := m.buffer ++ a } else none := by
  unfold addData Msg.wPos; split <;> rfl

def addDataReversed (m : Msg) (data : List UInt8) : Option Msg := addData m data.reverse

-- § Octet appends

/-- `addOctet`: write one byte. -/
def addOctet (m : Msg) (o : UInt8) : Option Msg := addData m [o]

/-- A sequence of `addOctet` calls, stopping on the first failure. -/
def addOctets (m : Msg) : List UInt8 → Option Msg
  | [] => some m
  | o :: os => (addOctet m o).bind (fun m' => addOctets m' os)

/-- Semantics 7: octet-by-octet appends equal a single block append. -/
theorem addOctets_eq_addData (os : List UInt8) :
    ∀ m : Msg, m.wPos ≤ m.maxSize → addOctets m os = addData m os := by
  induction os with
  | nil =>
    intro m h
    simp [addOctets, addData_ok m [] (by simpa using h)]
  | cons o os ih =>
    intro m h
    simp only [addOctets, addOctet]
    rw [addData_bind]
    split
    · rename_i h1
      rw [ih _ (by simp [Msg.wPos] at h1 ⊢; omega)]
      unfold addData
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.singleton_append]
      rw [show m.buffer.length + (0 + 1) + os.length = m.buffer.length + (os.length + 1) by omega]
    · rename_i h1
      symm; rw [addData_eq_none_iff]; simp [Msg.wPos] at h1 ⊢; omega

/-- Semantics 7: `addOctets` with a single-element list equals `addOctet`. -/
theorem addOctets_singleton (m : Msg) (o : UInt8) (h : m.wPos ≤ m.maxSize) :
    addOctets m [o] = addOctet m o := by
  rw [addOctets_eq_addData _ m h]; rfl

-- § Fixed-width integers

/-- Generic encoder: host bytes copied as-is in DEFAULT_ENDIAN, reversed otherwise. -/
def addFixed (h : Host) (m : Msg) (n v : Nat) : Option Msg :=
  let o := encode h.native n v
  if m.endian = h.dflt then addData m o else addDataReversed m o

/-- `addULong` (4 bytes, unsigned). -/
def addULong (h : Host) (m : Msg) (v : Nat) : Option Msg := addFixed h m 4 v

/-- `addLong` (4 bytes, two's complement). -/
def addLong (h : Host) (m : Msg) (v : Int) : Option Msg := addFixed h m 4 (twos 4 v)

/-- `addLongLong` (8 bytes, two's complement). -/
def addLongLong (h : Host) (m : Msg) (v : Int) : Option Msg := addFixed h m 8 (twos 8 v)

/-- Semantics 8: with a consistent host the wire bytes are the message-endian encoding. -/
theorem addFixed_wire (h : Host) (hc : h.consistent) (m : Msg) (n v : Nat) :
    addFixed h m n v = addData m (encode m.endian n v) := by
  unfold addFixed Host.consistent at *
  split
  · rename_i he; rw [he, ← hc]
  · rename_i he
    rw [← hc] at he
    rw [Endianness.eq_swap_of_ne he, encode_swap]; rfl

/-- Semantics 8: in DEFAULT_ENDIAN the host bytes are copied unchanged. -/
theorem addFixed_default (h : Host) (m : Msg) (n v : Nat) (he : m.endian = h.dflt) :
    addFixed h m n v = addData m (encode h.native n v) := by
  simp [addFixed, he]

/-- Semantics 8: outside DEFAULT_ENDIAN the host bytes are reversed. -/
theorem addFixed_nondefault (h : Host) (m : Msg) (n v : Nat) (he : m.endian ≠ h.dflt) :
    addFixed h m n v = addData m (encode h.native n v).reverse := by
  simp [addFixed, he, addDataReversed]

/-- Semantics 8: `addFixed` preserves the message's declared byte order. -/
theorem addFixed_endian {h : Host} {m m' : Msg} {n v : Nat}
    (hok : addFixed h m n v = some m') : m'.endian = m.endian := by
  unfold addFixed at hok
  split at hok
  · exact addData_endian hok
  · exact addData_endian hok

/-- Semantics 8: a consistent host's `addLong` writes the message-endian 4-byte image. -/
theorem addLong_wire (h : Host) (hc : h.consistent) (m : Msg) (v : Int) :
    addLong h m v = addData m (encode m.endian 4 (twos 4 v)) :=
  addFixed_wire h hc m 4 _

/-- Semantics 8: a consistent host's `addLongLong` writes the message-endian 8-byte image. -/
theorem addLongLong_wire (h : Host) (hc : h.consistent) (m : Msg) (v : Int) :
    addLongLong h m v = addData m (encode m.endian 8 (twos 8 v)) :=
  addFixed_wire h hc m 8 _

-- § addUshort

/-- `addUshort`: the non-default branch writes byte[1] then byte[0] of the host encoding. -/
def addUshort (h : Host) (m : Msg) (u : Nat) : Option Msg :=
  let o := encode h.native 2 u
  if m.endian = h.dflt then addData m o
  else (addData m [o.getD 1 0]).bind (fun m' => addData m' [o.getD 0 0])

/-- Semantics 10: `addUshort` behaves exactly like the generic 2-byte encoder. -/
theorem addUshort_eq_addFixed (h : Host) (m : Msg) (u : Nat) :
    addUshort h m u = addFixed h m 2 u := by
  unfold addUshort addFixed
  split
  · rfl
  · rw [addData_bind_addData]
    cases h.native <;> simp [encode, beBytes, leBytes, addDataReversed]

/-- Semantics 10 + 8: with a consistent host, `addUshort` writes the message-endian 2 bytes. -/
theorem addUshort_wire (h : Host) (hc : h.consistent) (m : Msg) (u : Nat) :
    addUshort h m u = addData m (encode m.endian 2 u) := by
  rw [addUshort_eq_addFixed, addFixed_wire h hc]

/-- Semantics 10: `addUshort` preserves the declared byte order. -/
theorem addUshort_endian {h : Host} {m m' : Msg} {u : Nat}
    (hok : addUshort h m u = some m') : m'.endian = m.endian := by
  rw [addUshort_eq_addFixed] at hok; exact addFixed_endian hok

end MoonDDS.CdrFixedWidthWrite
