/-!
# MODULE: cdr_integer_encoding
SOURCES: include/eprosimartps/CDRMessageCreator.h
The typed writers of `CDRMessageCreator` (`addOctet`, `addUshort`, `addLong`,
`addULong`, `addLongLong`): how an integer becomes octets in the message's own byte
order, and that the octets read back to the value.

## Source semantics
Each sentence is followed by the theorem(s) proving it.
1. An integer of width k is written as k octets of its value modulo 256^k.
   [bytesBE_length, bytesBE_octets, decode_bytesBE]
2. Multi-octet integers are written in the message's own byte order (`msg_endian`).
   [addUshort_buf, addULong_buf, addLong_buf, addLongLong_buf]
3. Little endian is big endian with the octets reversed. [encode_little]
4. The width does not depend on the byte order and every element is an octet.
   [encode_length, encode_octets]
5. `addOctet` writes one octet; `addUshort` two; `addLong` and `addULong` four (CDR
   long); `addLongLong` eight.
   [addOctet_buf, addOctet_wPos, addUshort_wPos, addULong_wPos, addLong_wPos, addLongLong_wPos]
6. Signed values are written in two's complement, which is the identity on
   non-negative values in range, maps −1 to all ones and always fits the width.
   [twos_of_nonneg, twos_neg_one_32, twos_lt]
7. A written value reads back in the same byte order.
   [decode_encode, addUshort_roundtrip, addULong_roundtrip, addLong_roundtrip,
   addLongLong_roundtrip]

## Form template identifiers
* `msg_endian` → `CdrMsg.endian`; big/little encoding → `bytesBE` / `encode`; decoding → `decode`
* two's complement → `twos`
* `addOctet`, `addUshort`, `addLong`, `addULong`, `addLongLong` → same names, returning `(ok, msg')`
-/

namespace Moonds.Rtps.CdrEncoding

-- § buffer model (same contract as cdr_message_buffer)

/-- Byte order (`Endianness_t`). -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written octets, capacity, byte order. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness
  deriving Repr

/-- `w_pos`. -/
def CdrMsg.wPos (m : CdrMsg) : Nat := m.buf.length

/-- `addData`: append if it fits. -/
def addData (m : CdrMsg) (d : List Nat) : Bool × CdrMsg :=
  if m.wPos + d.length ≤ m.maxSize then (true, { m with buf := m.buf ++ d }) else (false, m)

/-- On success the bytes are appended. -/
theorem addData_buf (m : CdrMsg) (d : List Nat) (h : m.wPos + d.length ≤ m.maxSize) :
    (addData m d).2.buf = m.buf ++ d := by
  simp [addData, h]

/-- On success `w_pos` advances by the number of bytes. -/
theorem addData_wPos (m : CdrMsg) (d : List Nat) (h : m.wPos + d.length ≤ m.maxSize) :
    (addData m d).2.wPos = m.wPos + d.length := by
  simp only [CdrMsg.wPos]; rw [addData_buf m d h, List.length_append]

-- § integer encodings

/-- Big-endian, `k` octets of `n mod 256^k`. -/
def bytesBE (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => bytesBE (n / 256) k ++ [n % 256]

/-- Read back a big-endian octet list. -/
def decodeBE (l : List Nat) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

/-- Encoding in a given byte order: little endian is big endian reversed. -/
def encode (e : Endianness) (n k : Nat) : List Nat :=
  match e with
  | .big => bytesBE n k
  | .little => (bytesBE n k).reverse

/-- A `k`-octet encoding has exactly `k` octets. -/
theorem bytesBE_length (n k : Nat) : (bytesBE n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bytesBE, ih]

/-- Every produced element is an octet. -/
theorem bytesBE_octets (n k : Nat) : ∀ b ∈ bytesBE n k, b < 256 := by
  induction k generalizing n with
  | zero => intro b h; simp [bytesBE] at h
  | succ k ih =>
    intro b h
    simp only [bytesBE, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact ih _ b h
    · subst h; exact Nat.mod_lt _ (by decide)

/-- Big-endian decoding inverts encoding modulo the width. -/
theorem decode_bytesBE (n k : Nat) : decodeBE (bytesBE n k) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [bytesBE, decodeBE, Nat.mod_one]
  | succ k ih =>
    have h1 : decodeBE (bytesBE (n / 256) k ++ [n % 256])
        = decodeBE (bytesBE (n / 256) k) * 256 + n % 256 := by
      simp [decodeBE, List.foldl_append]
    rw [bytesBE, h1, ih, Nat.pow_succ', Nat.mod_mul]
    rw [Nat.mul_comm]; omega

/-- Encoded length does not depend on byte order. -/
theorem encode_length (e : Endianness) (n k : Nat) : (encode e n k).length = k := by
  cases e <;> simp [encode, bytesBE_length]

/-- Little endian is exactly the reverse of big endian. -/
theorem encode_little (n k : Nat) : encode .little n k = (encode .big n k).reverse := rfl

/-- In either byte order the encoding consists of octets. -/
theorem encode_octets (e : Endianness) (n k : Nat) : ∀ b ∈ encode e n k, b < 256 := by
  cases e
  · exact bytesBE_octets n k
  · intro b h; simp [encode] at h; exact bytesBE_octets n k b h

/-- Decoding in the message's own order recovers the value mod the width. -/
def decode (e : Endianness) (l : List Nat) : Nat :=
  match e with
  | .big => decodeBE l
  | .little => decodeBE l.reverse

/-- Round trip in both byte orders. -/
theorem decode_encode (e : Endianness) (n k : Nat) : decode e (encode e n k) = n % 256 ^ k := by
  cases e <;> simp [decode, encode, decode_bytesBE]

-- § typed adds

/-- `addOctet`: one octet (taken mod 256). -/
def addOctet (m : CdrMsg) (o : Nat) : Bool × CdrMsg := addData m [o % 256]

/-- `addUshort`: 2 octets in the message's byte order. -/
def addUshort (m : CdrMsg) (u : Nat) : Bool × CdrMsg := addData m (encode m.endian u 2)

/-- `addULong`: 4 octets in the message's byte order. -/
def addULong (m : CdrMsg) (u : Nat) : Bool × CdrMsg := addData m (encode m.endian u 4)

/-- Two's-complement image of a signed value on `bits` bits. -/
def twos (i : Int) (bits : Nat) : Nat := (i % (2 ^ bits : Nat)).toNat

/-- `addLong`: CDR long, 4 octets two's complement. -/
def addLong (m : CdrMsg) (i : Int) : Bool × CdrMsg := addData m (encode m.endian (twos i 32) 4)

/-- `addLongLong`: 8 octets two's complement. -/
def addLongLong (m : CdrMsg) (i : Int) : Bool × CdrMsg :=
  addData m (encode m.endian (twos i 64) 8)

/-- An octet occupies one byte. -/
theorem addOctet_wPos (m : CdrMsg) (o : Nat) (h : m.wPos + 1 ≤ m.maxSize) :
    (addOctet m o).2.wPos = m.wPos + 1 := addData_wPos m _ h

/-- An unsigned short occupies two bytes. -/
theorem addUshort_wPos (m : CdrMsg) (u : Nat) (h : m.wPos + 2 ≤ m.maxSize) :
    (addUshort m u).2.wPos = m.wPos + 2 := by
  unfold addUshort
  rw [addData_wPos _ _ (by rw [encode_length]; exact h), encode_length]

/-- An unsigned long occupies four bytes. -/
theorem addULong_wPos (m : CdrMsg) (u : Nat) (h : m.wPos + 4 ≤ m.maxSize) :
    (addULong m u).2.wPos = m.wPos + 4 := by
  unfold addULong
  rw [addData_wPos _ _ (by rw [encode_length]; exact h), encode_length]

/-- A long occupies four bytes. -/
theorem addLong_wPos (m : CdrMsg) (i : Int) (h : m.wPos + 4 ≤ m.maxSize) :
    (addLong m i).2.wPos = m.wPos + 4 := by
  unfold addLong
  rw [addData_wPos _ _ (by rw [encode_length]; exact h), encode_length]

/-- A long long occupies eight bytes. -/
theorem addLongLong_wPos (m : CdrMsg) (i : Int) (h : m.wPos + 8 ≤ m.maxSize) :
    (addLongLong m i).2.wPos = m.wPos + 8 := by
  unfold addLongLong
  rw [addData_wPos _ _ (by rw [encode_length]; exact h), encode_length]

/-- A written unsigned short reads back from the last two bytes. -/
theorem addUshort_roundtrip (m : CdrMsg) (u : Nat) (hu : u < 65536)
    (h : m.wPos + 2 ≤ m.maxSize) :
    (addUshort m u).2.buf = m.buf ++ encode m.endian u 2 ∧
      decode m.endian (encode m.endian u 2) = u := by
  refine ⟨addData_buf _ _ (by rw [encode_length]; exact h), ?_⟩
  rw [decode_encode]; exact Nat.mod_eq_of_lt (by simpa using hu)

/-- A written unsigned long reads back. -/
theorem addULong_roundtrip (e : Endianness) (u : Nat) (hu : u < 2 ^ 32) :
    decode e (encode e u 4) = u := by
  rw [decode_encode]; exact Nat.mod_eq_of_lt (by simpa using hu)

/-- Two's complement of a negative long: -1 is all ones. -/
theorem twos_neg_one_32 : twos (-1) 32 = 2 ^ 32 - 1 := by decide

/-- Two's complement is the identity on non-negative values in range. -/
theorem twos_of_nonneg (n bits : Nat) (h : n < 2 ^ bits) : twos (n : Int) bits = n := by
  unfold twos
  have : ((n : Int) % ((2 ^ bits : Nat) : Int)) = n :=
    Int.emod_eq_of_lt (Int.ofNat_nonneg n) (Int.ofNat_lt.mpr h)
  rw [this]; rfl

/-- Two's complement always fits in the width. -/
theorem twos_lt (i : Int) (bits : Nat) : twos i bits < 2 ^ bits := by
  unfold twos
  have hpos : (0 : Int) < ((2 ^ bits : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.pos_pow_of_pos _ (by decide))
  have h0 := Int.emod_nonneg i (Int.ne_of_gt hpos)
  have h1 := Int.emod_lt_of_pos i hpos
  omega

-- § placement and read-back of every typed writer

/-- `addOctet` appends the octet (taken mod 256). -/
theorem addOctet_buf (m : CdrMsg) (o : Nat) (h : m.wPos + 1 ≤ m.maxSize) :
    (addOctet m o).2.buf = m.buf ++ [o % 256] := addData_buf m _ h

/-- `addUshort` appends 2 octets in the message's byte order. -/
theorem addUshort_buf (m : CdrMsg) (u : Nat) (h : m.wPos + 2 ≤ m.maxSize) :
    (addUshort m u).2.buf = m.buf ++ encode m.endian u 2 :=
  addData_buf _ _ (by rw [encode_length]; exact h)

/-- `addULong` appends 4 octets in the message's byte order. -/
theorem addULong_buf (m : CdrMsg) (u : Nat) (h : m.wPos + 4 ≤ m.maxSize) :
    (addULong m u).2.buf = m.buf ++ encode m.endian u 4 :=
  addData_buf _ _ (by rw [encode_length]; exact h)

/-- `addLong` appends the 4-octet two's complement in the message's byte order. -/
theorem addLong_buf (m : CdrMsg) (i : Int) (h : m.wPos + 4 ≤ m.maxSize) :
    (addLong m i).2.buf = m.buf ++ encode m.endian (twos i 32) 4 :=
  addData_buf _ _ (by rw [encode_length]; exact h)

/-- `addLongLong` appends the 8-octet two's complement in the message's byte order. -/
theorem addLongLong_buf (m : CdrMsg) (i : Int) (h : m.wPos + 8 ≤ m.maxSize) :
    (addLongLong m i).2.buf = m.buf ++ encode m.endian (twos i 64) 8 :=
  addData_buf _ _ (by rw [encode_length]; exact h)

/-- A long reads back as its two's complement. -/
theorem addLong_roundtrip (e : Endianness) (i : Int) :
    decode e (encode e (twos i 32) 4) = twos i 32 := by
  rw [decode_encode]; exact Nat.mod_eq_of_lt (by simpa using twos_lt i 32)

/-- A long long reads back as its two's complement. -/
theorem addLongLong_roundtrip (e : Endianness) (i : Int) :
    decode e (encode e (twos i 64) 8) = twos i 64 := by
  rw [decode_encode]; exact Nat.mod_eq_of_lt (by simpa using twos_lt i 64)

end Moonds.Rtps.CdrEncoding
