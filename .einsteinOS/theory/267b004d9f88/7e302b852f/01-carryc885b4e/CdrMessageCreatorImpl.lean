/-!
# MODULE: cdr_message_creator_impl
SOURCES: src/cpp/CDRMessageCreator.cpp
Byte-level construction of the RTPS header ("RTPS", version, vendor, guid prefix) and of the
submessage header (id, flags, 16-bit length), the default-endianness selection, and the Data
submessage flag byte (from the retained commented-out Data builder).

## Source semantics
* `createHeader` writes 'R','T','P','S', version major/minor, two vendor octets, then twelve guid
  prefix octets (20 bytes) and finally sets `length = pos`.
* `createSubmessageHeader` writes submessageId, flags, then the 16-bit length (4 bytes) and sets
  `length = pos`.
* `DEFAULT_ENDIAN` is LITTLEEND when `__LITTLE_ENDIAN__` is defined, BIGEND when `__BIG_ENDIAN__`
  is defined, and undefined otherwise.
* The Data flag octet has bit0 = endianness, bit1 = inline QoS, bit2 = data, bit3 = key, and bits
  4..7 cleared.
* The `.cpp` ends by including the four submessage implementations
  (DataMsg, HeartbeatMsg, AckNackMsg, GapMsg).

## Form template identifiers
createHeader -> build_rtps_header; createSubmessageHeader -> build_submessage_header;
DEFAULT_ENDIAN -> platform_endianness; addUInt16 -> put_u16.
-/

namespace EinsteinOS.CdrMessageCreatorImpl

-- § 16-bit encoding
/-- Big-endian: high byte first; little-endian: low byte first. -/
def encodeU16 (big : Bool) (n : Nat) : List Nat :=
  if big then [n / 256, n % 256] else [n % 256, n / 256]

def decodeU16 (big : Bool) : List Nat → Nat
  | [a, b] => if big then a * 256 + b else b * 256 + a
  | _ => 0

/-- A 16-bit value occupies exactly two octets. -/
theorem encodeU16_length (big : Bool) (n : Nat) : (encodeU16 big n).length = 2 := by
  unfold encodeU16
  split <;> rfl

/-- Decoding what was encoded returns the value (for any endianness). -/
theorem encodeU16_roundtrip (big : Bool) (n : Nat) (h : n < 65536) :
    decodeU16 big (encodeU16 big n) = n := by
  cases big <;> simp [encodeU16, decodeU16] <;> omega

/-- Both octets of an encoded 16-bit value are bytes. -/
theorem encodeU16_bytes (big : Bool) (n : Nat) (h : n < 65536) :
    ∀ b ∈ encodeU16 big n, b < 256 := by
  intro b hb
  cases big <;> simp [encodeU16] at hb <;> omega

-- § header
/-- Bytes written by `createHeader`. -/
def headerBytes (major minor v0 v1 : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, major, minor, v0, v1] ++ guid

/-- The header begins with the ASCII magic "RTPS". -/
theorem header_magic (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g).take 4 = [82, 84, 80, 83] := by
  first | rfl | simp [headerBytes]

/-- Octet 4 is the major version. -/
theorem header_major (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[4]? = some ma := by
  first | rfl | simp [headerBytes]

/-- Octet 5 is the minor version. -/
theorem header_minor (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[5]? = some mi := by
  first | rfl | simp [headerBytes]

/-- Octets 6 and 7 are the vendor id. -/
theorem header_vendor (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[6]? = some v0 ∧ (headerBytes ma mi v0 v1 g)[7]? = some v1 := by
  first | exact ⟨rfl, rfl⟩ | simp [headerBytes]

/-- Everything after the first eight octets is the guid prefix. -/
theorem header_guid_suffix (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g).drop 8 = g := by
  first | rfl | simp [headerBytes]

/-- With a 12-octet guid prefix the header is 20 octets. -/
theorem header_length (ma mi v0 v1 : Nat) (g : List Nat) (hg : g.length = 12) :
    (headerBytes ma mi v0 v1 g).length = 20 := by
  simp [headerBytes, hg]

-- § submessage header
/-- Bytes written by `createSubmessageHeader`: id, flags, 16-bit length. -/
def subHeaderBytes (sid flags len : Nat) (big : Bool) : List Nat :=
  [sid, flags] ++ encodeU16 big len

/-- The submessage header is four octets. -/
theorem subHeader_length (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).length = 4 := by
  simp [subHeaderBytes, encodeU16_length]

/-- The first two octets are submessageId then flags. -/
theorem subHeader_id_flags (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).take 2 = [sid, fl] := by
  first | rfl | simp [subHeaderBytes]

/-- The trailing two octets are the encoded length. -/
theorem subHeader_length_field (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).drop 2 = encodeU16 big len := by
  first | rfl | simp [subHeaderBytes]

/-- A length that fits in 16 bits survives the round trip through the header. -/
theorem subHeader_length_roundtrip (sid fl len : Nat) (big : Bool) (h : len < 65536) :
    decodeU16 big ((subHeaderBytes sid fl len big).drop 2) = len := by
  rw [subHeader_length_field]
  exact encodeU16_roundtrip big len h

-- § `msg->length = msg->pos`
structure Built where
  bytes : List Nat
  pos : Nat
  length : Nat

/-- Finishing a builder sets position and length to the number of bytes written. -/
def finish (bs : List Nat) : Built := ⟨bs, bs.length, bs.length⟩

/-- After a builder finishes, `length = pos`. -/
theorem finish_length_eq_pos (bs : List Nat) : (finish bs).length = (finish bs).pos := rfl

/-- After a builder finishes, `pos` is the byte count. -/
theorem finish_pos (bs : List Nat) : (finish bs).pos = bs.length := rfl

/-- A finished header message is 20 octets long. -/
theorem finish_header_length (ma mi v0 v1 : Nat) (g : List Nat) (hg : g.length = 12) :
    (finish (headerBytes ma mi v0 v1 g)).length = 20 := by
  show (headerBytes ma mi v0 v1 g).length = 20
  exact header_length ma mi v0 v1 g hg

-- § default endianness
inductive Endian where
  | little | big
  deriving DecidableEq

/-- `DEFAULT_ENDIAN` under the two preprocessor macros (none ⇒ undefined). -/
def defaultEndian (littleDefined bigDefined : Bool) : Option Endian :=
  if littleDefined then some .little else if bigDefined then some .big else none

/-- `__LITTLE_ENDIAN__` defined ⇒ LITTLEEND. -/
theorem default_endian_little (b : Bool) : defaultEndian true b = some .little := rfl

/-- Only `__BIG_ENDIAN__` defined ⇒ BIGEND. -/
theorem default_endian_big : defaultEndian false true = some .big := rfl

/-- Neither macro defined ⇒ the constant does not exist. -/
theorem default_endian_undefined : defaultEndian false false = none := rfl

-- § Data flag octet
/-- bit0 endianness, bit1 inlineQos, bit2 data, bit3 key. -/
def dataFlags (e q d k : Bool) : Nat :=
  e.toNat + 2 * q.toNat + 4 * d.toNat + 8 * k.toNat

/-- Bits 4..7 are always clear. -/
theorem dataFlags_high_bits_clear (e q d k : Bool) : dataFlags e q d k < 16 := by
  cases e <;> cases q <;> cases d <;> cases k <;> decide

/-- Only endianness set ⇒ 0x01. -/
theorem dataFlags_endian_only : dataFlags true false false false = 1 := rfl

/-- The stateless writer's flags (endianness + data) encode to 0x05. -/
theorem dataFlags_endian_data : dataFlags true false true false = 5 := rfl

/-- Key flag alone is bit 3. -/
theorem dataFlags_key_only : dataFlags false false false true = 8 := rfl

-- § trailing includes
def trailingIncludes : List String :=
  [ "submessages/DataMsg.hpp", "submessages/HeartbeatMsg.hpp",
    "submessages/AckNackMsg.hpp", "submessages/GapMsg.hpp" ]

/-- The four submessage implementations are included after the namespaces, in this order. -/
theorem trailing_includes_four : trailingIncludes.length = 4 := rfl

/-- Data first, Gap last. -/
theorem trailing_includes_bounds :
    trailingIncludes.head? = some "submessages/DataMsg.hpp" ∧
      trailingIncludes.getLast? = some "submessages/GapMsg.hpp" := by decide

end EinsteinOS.CdrMessageCreatorImpl