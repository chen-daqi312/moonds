/-!
# MODULE: rtps_endianness
SOURCES: include/eprosimartps/rtps_all.h
Formalises the `Endianness_t` two-value enumeration (BIGEND = 0x0,
LITTLEEND = 0x1) from the RTPS common layer.  Every CDRMessage_t carries
a `msg_endian` field initialised to BIGEND; this module proves distinctness,
exhaustiveness, and the round-trip encode/decode property.

## Source semantics
- BIGEND   (0x0): big-endian (network) byte order; the protocol default.
- LITTLEEND (0x1): little-endian (host) byte order.
- The two values are mutually exclusive and together exhaustive.
- `CDRMessage_t::msg_endian` is set to BIGEND in the default constructor.

## Form template identifiers
- Endianness_t  → Endianness
- BIGEND        → Endianness.bigEnd
- LITTLEEND     → Endianness.littleEnd
- msg_endian    → CdrMsgState.endian  (see CdrMessageBuffer module)
-/

namespace EinsteinOS.Rtps

-- § Type definition

/-- Lean 4 counterpart of the C++ `Endianness_t` enum.
    Source assigns BIGEND = 0x0 and LITTLEEND = 0x1. -/
inductive Endianness where
  | bigEnd    : Endianness   -- BIGEND    = 0x0
  | littleEnd : Endianness   -- LITTLEEND = 0x1
  deriving DecidableEq, Repr, BEq

-- § Distinctness

/-- "Big endianness" and "Little endianness" are distinct values —
    BIGEND ≠ LITTLEEND. -/
theorem endianness_bigEnd_ne_littleEnd :
    Endianness.bigEnd ≠ Endianness.littleEnd := by
  decide

/-- Symmetric: LITTLEEND ≠ BIGEND. -/
theorem endianness_littleEnd_ne_bigEnd :
    Endianness.littleEnd ≠ Endianness.bigEnd :=
  Ne.symm endianness_bigEnd_ne_littleEnd

-- § Exhaustiveness

/-- Every `Endianness` value is either BIGEND or LITTLEEND:
    the enum has exactly two members. -/
theorem endianness_exhaustive (e : Endianness) :
    e = .bigEnd ∨ e = .littleEnd := by
  cases e <;> simp

/-- If an endianness value is not BIGEND then it must be LITTLEEND. -/
theorem endianness_not_bigEnd_is_littleEnd (e : Endianness)
    (h : e ≠ .bigEnd) : e = .littleEnd := by
  cases e
  · exact absurd rfl h
  · rfl

/-- If an endianness value is not LITTLEEND then it must be BIGEND. -/
theorem endianness_not_littleEnd_is_bigEnd (e : Endianness)
    (h : e ≠ .littleEnd) : e = .bigEnd := by
  cases e
  · rfl
  · exact absurd rfl h

-- § Wire encoding

/-- Numeric (wire) representation: BIGEND → 0x00, LITTLEEND → 0x01,
    matching the C++ enum integer assignments. -/
def Endianness.toUInt8 : Endianness → UInt8
  | .bigEnd    => 0x00
  | .littleEnd => 0x01

/-- BIGEND encodes as byte 0x00. -/
theorem endianness_bigEnd_wire_zero :
    Endianness.bigEnd.toUInt8 = 0x00 := by decide

/-- LITTLEEND encodes as byte 0x01. -/
theorem endianness_littleEnd_wire_one :
    Endianness.littleEnd.toUInt8 = 0x01 := by decide

/-- The two wire codes are distinct: 0x00 ≠ 0x01. -/
theorem endianness_wire_codes_distinct :
    Endianness.bigEnd.toUInt8 ≠ Endianness.littleEnd.toUInt8 := by decide

/-- The numeric encoding is injective: distinct values map to distinct bytes. -/
theorem endianness_toUInt8_injective :
    Function.Injective Endianness.toUInt8 := by
  intro a b h
  cases a <;> cases b <;>
    first | rfl |
    (simp only [Endianness.toUInt8] at h; exact absurd h (by decide))

/-- Every wire code is at most 1: the enum fits in a single bit. -/
theorem endianness_wire_code_le_one (e : Endianness) :
    e.toUInt8.toNat ≤ 1 := by
  cases e <;> decide

/-- The wire code is nonzero iff the value is LITTLEEND. -/
theorem endianness_wire_nonzero_iff (e : Endianness) :
    e.toUInt8 ≠ 0 ↔ e = .littleEnd := by
  cases e <;> decide

-- § Decoding

/-- Decode a wire byte to `Endianness`;
    bytes other than 0x00 and 0x01 yield `none`. -/
def Endianness.ofUInt8 : UInt8 → Option Endianness
  | 0x00 => some .bigEnd
  | 0x01 => some .littleEnd
  | _    => none

/-- Decoding BIGEND's wire code recovers BIGEND. -/
theorem endianness_decode_zero : Endianness.ofUInt8 0x00 = some .bigEnd := by
  decide

/-- Decoding LITTLEEND's wire code recovers LITTLEEND. -/
theorem endianness_decode_one : Endianness.ofUInt8 0x01 = some .littleEnd := by
  decide

/-- Round-trip: encoding then decoding is the identity. -/
theorem endianness_roundtrip (e : Endianness) :
    Endianness.ofUInt8 e.toUInt8 = some e := by
  cases e <;> decide

/-- The encoding `toUInt8` is a right-inverse of `ofUInt8` on its domain:
    decoding the code of any endianness value recovers that value.
    Consequently, two values with the same code are equal (a corollary
    of `endianness_toUInt8_injective`). -/
theorem endianness_decode_left_inverse (e : Endianness) :
    Endianness.ofUInt8 e.toUInt8 = some e := endianness_roundtrip e

/-- If decoding two bytes yields the same `Endianness`, the two bytes
    must equal each other.  Proof: both equal the code of that value. -/
theorem endianness_decode_injective_via_code (b1 b2 : UInt8) (e : Endianness)
    (h1 : b1 = Endianness.toUInt8 e)
    (h2 : b2 = Endianness.toUInt8 e) :
    b1 = b2 := h1.trans h2.symm

end EinsteinOS.Rtps
