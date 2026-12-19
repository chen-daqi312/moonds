/-!
# MODULE: cdr_endianness_encoding
SOURCES: src/cpp/CDRMessageCreator.cpp
Byte-order selection (DEFAULT_ENDIAN macro logic) and integer byte-image functions
(little-endian, big-endian, two's complement) used by all serialization modules.

## Source semantics
1. DEFAULT_ENDIAN is little-endian when `__LITTLE_ENDIAN__` is defined, big-endian when only
   `__BIG_ENDIAN__` is defined, and little-endian when neither macro is defined.
8. Encoding in the opposite byte order is the byte reversal.
9. When DEFAULT_ENDIAN does not match the host byte order, the encoding differs from the
   declared order (witness: value 1, big vs. little, 4 bytes).
11. A signed `long` is sent as its 32-bit two's-complement image; on an LP64 little-endian host
    the 4 bytes taken from the 8-byte object are its low 32 bits.

## Form template identifiers
Endianness_t/LITTLEEND/BIGEND → Endianness.little/big;
DEFAULT_ENDIAN → Host.dflt; host byte order → Host.native;
leBytes / beBytes / encode → byte-image helpers; twos n v → two's-complement image.
-/

namespace MoonDDS.CdrEndiannessEncoding

-- § Endianness

/-- Byte order of a CDR message or of the host. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- The opposite byte order. -/
def Endianness.swap : Endianness → Endianness
  | .big => .little
  | .little => .big

/-- `Endianness.swap` is an involution. -/
theorem Endianness.swap_swap (e : Endianness) : e.swap.swap = e := by
  cases e <;> rfl

/-- DEFAULT_ENDIAN as chosen by the preprocessor macros. -/
def defaultEndian (littleMacro bigMacro : Bool) : Endianness :=
  if littleMacro then .little else if bigMacro then .big else .little

/-- Semantics 1 (a): `__LITTLE_ENDIAN__` defined → DEFAULT_ENDIAN = LITTLEEND. -/
theorem defaultEndian_littleMacro (b : Bool) : defaultEndian true b = .little := rfl

/-- Semantics 1 (b): only `__BIG_ENDIAN__` defined → DEFAULT_ENDIAN = BIGEND. -/
theorem defaultEndian_bigMacro : defaultEndian false true = .big := rfl

/-- Semantics 1 (c): neither macro defined → DEFAULT_ENDIAN falls back to LITTLEEND. -/
theorem defaultEndian_fallback : defaultEndian false false = .little := rfl

/-- Any byte order that is not `e` must be `e.swap` (only two values exist). -/
theorem Endianness.eq_swap_of_ne {a b : Endianness} (h : a ≠ b) : a = b.swap := by
  cases a <;> cases b <;> simp_all [Endianness.swap]

-- § Host configuration

/-- Runtime host: its true memory byte order and the DEFAULT_ENDIAN macro choice. -/
structure Host where
  native : Endianness
  dflt : Endianness

/-- The assumption the source code relies on: DEFAULT_ENDIAN equals the real byte order. -/
def Host.consistent (h : Host) : Prop := h.native = h.dflt

-- § Little-endian byte images

/-- Little-endian image of `v` on `n` bytes (least significant byte first). -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => (v % 256).toUInt8 :: leBytes n (v / 256)

/-- Big-endian image: the little-endian image reversed. -/
def beBytes (n v : Nat) : List UInt8 := (leBytes n v).reverse

/-- Image of `v` on `n` bytes in byte order `e`. -/
def encode : Endianness → Nat → Nat → List UInt8
  | .little, n, v => leBytes n v
  | .big, n, v => beBytes n v

/-- A little-endian image of an `n`-byte integer has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- An encoded `n`-byte integer has exactly `n` bytes in either byte order. -/
theorem encode_length (e : Endianness) (n v : Nat) : (encode e n v).length = n := by
  cases e <;> simp [encode, beBytes, leBytes_length]

/-- Semantics 8: encoding in the opposite byte order is the byte reversal of the original. -/
theorem encode_swap (e : Endianness) (n v : Nat) :
    encode e.swap n v = (encode e n v).reverse := by
  cases e <;> simp [encode, Endianness.swap, beBytes]

/-- Semantics 11 (helper): 2^(8*(n+1)) = 2^(8*n) × 256. -/
private theorem pow_step (n : Nat) : (2 : Nat) ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  have h : 8 * (n + 1) = 8 * n + 8 := by omega
  rw [h, Nat.pow_add]

/-- Semantics 11 (helper): two UInt8 octets are equal iff their underlying Nat values are. -/
private theorem uint8_byte_eq (v w : Nat)
    (h : (v % 256 : Nat).toUInt8 = (w % 256 : Nat).toUInt8) : v % 256 = w % 256 := by
  have hv : ((v % 256 : Nat).toUInt8).toNat = v % 256 % 256 := UInt8.toNat_ofNat
  have hw : ((w % 256 : Nat).toUInt8).toNat = w % 256 % 256 := UInt8.toNat_ofNat
  have heq : v % 256 % 256 = w % 256 % 256 := by
    rw [← hv, ← hw]; exact congrArg UInt8.toNat h
  omega

/-- Semantics 11 (helper): `v / 256 < k` follows from `v < k * 256`. -/
private theorem div_lt256 {v k : Nat} (hv : v < k * 256) : v / 256 < k := by
  apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm]; exact hv

/-- Semantics 11: `leBytes` is injective within its range 0..(2^(8*n)-1). -/
theorem leBytes_inj (n v w : Nat) (hv : v < 2 ^ (8 * n)) (hw : w < 2 ^ (8 * n))
    (h : leBytes n v = leBytes n w) : v = w := by
  induction n generalizing v w with
  | zero => simp_all
  | succ n ih =>
    simp only [leBytes, List.cons.injEq] at h
    obtain ⟨hbyte, hrest⟩ := h
    have heq : v % 256 = w % 256 := uint8_byte_eq v w hbyte
    have hpow := pow_step n
    have hvp : v < 2 ^ (8 * n) * 256 := hpow ▸ hv
    have hwp : w < 2 ^ (8 * n) * 256 := hpow ▸ hw
    have hv' : v / 256 < 2 ^ (8 * n) := div_lt256 hvp
    have hw' : w / 256 < 2 ^ (8 * n) := div_lt256 hwp
    have hdiv := ih (v := v / 256) (w := w / 256) hv' hw' hrest
    omega

/-- Semantics 11: the first `n` bytes of a wider little-endian image are the `n`-byte image.
On an LP64 little-endian host, taking 4 bytes from an 8-byte `long` yields its low 32 bits. -/
theorem leBytes_take (n k v : Nat) : (leBytes (n + k) v).take n = leBytes n v := by
  induction n generalizing v with
  | zero => simp [leBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    simp [leBytes, ih]

/-- Semantics 11: concrete LP64 case — first 4 of 8 bytes equal the 4-byte image. -/
theorem lp64_long_low_bytes (v : Nat) : (leBytes 8 v).take 4 = leBytes 4 v :=
  leBytes_take 4 4 v

-- § Two's complement

/-- Two's-complement image of a signed value on `n` bytes. -/
def twos (n : Nat) (v : Int) : Nat := (v % ((2 : Int) ^ (8 * n))).toNat

/-- Semantics 11: a non-negative in-range value is its own two's-complement image. -/
theorem twos_of_nonneg (n : Nat) (v : Int) (h0 : 0 ≤ v) (h1 : v < (2 : Int) ^ (8 * n)) :
    twos n v = v.toNat := by
  simp [twos, Int.emod_eq_of_lt h0 h1]

/-- Semantics 11: `-1` encodes as `0xFFFFFFFF` on 4 bytes. -/
theorem twos_neg_one_u32 : twos 4 (-1) = 4294967295 := by decide

/-- Semantics 11: `0` encodes as 0 on any number of bytes. -/
theorem twos_zero (n : Nat) : twos n 0 = 0 := by simp [twos]

/-- Semantics 9: big-endian and little-endian encodings of 1 on 4 bytes are distinct. -/
theorem encode_orders_differ : encode .big 4 1 ≠ encode .little 4 1 := by decide

end MoonDDS.CdrEndiannessEncoding
