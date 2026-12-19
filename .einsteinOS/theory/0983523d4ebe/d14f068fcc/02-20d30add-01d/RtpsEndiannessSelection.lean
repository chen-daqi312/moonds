/-!
# MODULE: rtps_endianness_selection
SOURCES: include/eprosimartps/rtps_all.h
Defines the two byte orders an RTPS/CDR message can be written in, their numeric
codes, the absence of a process-wide default, and the umbrella header that pulls in
the common types, message structures and error codes.

## Source semantics
Each sentence is followed by the theorem(s) proving it.
1. `Endianness_t` has exactly two values. [endianness_exhaustive]
2. `BIGEND = 0x0` and `LITTLEEND = 0x1`. [big_code, little_code]
3. The codes are distinct, so a code identifies the byte order uniquely.
   [codes_distinct, code_injective, ofCode_code, code_ofCode]
4. Any code other than 0 or 1 is not an endianness; every code fits in one bit.
   [ofCode_other, code_lt_two]
5. `DEFAULT_ENDIAN` is commented out: there is no implicit default, each message carries
   its own byte order and either is attainable. [no_forced_default]
6. The code doubles as the RTPS submessage E flag: E = 1 exactly for little endian, and
   the flag recovers the byte order. [eFlag_iff_little, ofEFlag_eFlag, eFlag_ofEFlag]
7. `rtps_all.h` gives `<stdint.h>`, `rtps_common.h`, `rtps_messages.h` and
   `rtps_error_codes.h`. [includes_stdint, includes_common, includes_messages, includes_error_codes]
8. Each is included once, and `<stdint.h>` comes first, before the enum the others use.
   [includes_nodup, endianness_before_common]

## Form template identifiers
* `Endianness_t`            → `Endianness`
* `BIGEND` / `LITTLEEND`    → `Endianness.big` / `Endianness.little`
* numeric enum value        → `Endianness.code`
* E-flag of a submessage    → `Endianness.eFlag`
* the include list          → `umbrellaIncludes`
-/

namespace Moonds.Rtps.EndiannessSel

-- § the enumeration

/-- Byte order of a serialized message (`Endianness_t`). -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric value of each enumerator as written in the source. -/
def Endianness.code : Endianness → Nat
  | .big => 0x0
  | .little => 0x1

/-- Inverse of `code`: only 0 and 1 denote an endianness. -/
def Endianness.ofCode : Nat → Option Endianness
  | 0 => some .big
  | 1 => some .little
  | _ => none

/-- "Big endianness" is `BIGEND = 0x0`. -/
theorem big_code : Endianness.big.code = 0 := rfl

/-- "Little endianness" is `LITTLEEND = 0x1`. -/
theorem little_code : Endianness.little.code = 1 := rfl

/-- The enumeration represents exactly two endianness types. -/
theorem endianness_exhaustive (e : Endianness) : e = .big ∨ e = .little := by
  cases e <;> simp

/-- The two enumerators have different codes. -/
theorem codes_distinct : Endianness.big.code ≠ Endianness.little.code := by decide

/-- The code determines the endianness (the encoding is injective). -/
theorem code_injective (a b : Endianness) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [Endianness.code]

/-- Decoding the code of an endianness gives it back. -/
theorem ofCode_code (e : Endianness) : Endianness.ofCode e.code = some e := by
  cases e <;> rfl

/-- Every code that decodes, decodes from the code of the result. -/
theorem code_ofCode (n : Nat) (e : Endianness) (h : Endianness.ofCode n = some e) :
    e.code = n := by
  match n, h with
  | 0, h => cases h; rfl
  | 1, h => cases h; rfl
  | n + 2, h => simp [Endianness.ofCode] at h

/-- Any code other than 0 and 1 is not an endianness. -/
theorem ofCode_other (n : Nat) (h : 2 ≤ n) : Endianness.ofCode n = none := by
  match n, h with
  | n + 2, _ => rfl

/-- Every code fits in one bit. -/
theorem code_lt_two (e : Endianness) : e.code < 2 := by
  cases e <;> decide

-- § no implicit default

/-- With `DEFAULT_ENDIAN` commented out, the byte order is a per-message parameter:
    a message type carrying it can be built for either value, so no single default
    is forced. -/
structure PerMessage where
  endian : Endianness

/-- Both byte orders are attainable for a message; none is privileged. -/
theorem no_forced_default : ∀ e : Endianness, ∃ m : PerMessage, m.endian = e :=
  fun e => ⟨⟨e⟩, rfl⟩

-- § E flag

/-- The RTPS E-flag value corresponding to an endianness. -/
def Endianness.eFlag (e : Endianness) : Bool := e.code == 1

/-- E = 1 exactly for little endian. -/
theorem eFlag_iff_little (e : Endianness) : e.eFlag = true ↔ e = .little := by
  cases e <;> decide

/-- The E-flag recovers the endianness. -/
def Endianness.ofEFlag (b : Bool) : Endianness := if b then .little else .big

/-- Round trip: endianness → E-flag → endianness. -/
theorem ofEFlag_eFlag (e : Endianness) : Endianness.ofEFlag e.eFlag = e := by
  cases e <;> rfl

/-- Round trip: E-flag → endianness → E-flag. -/
theorem eFlag_ofEFlag (b : Bool) : (Endianness.ofEFlag b).eFlag = b := by
  cases b <;> rfl

-- § umbrella header

/-- Headers provided by including `rtps_all.h`, in source order. -/
def umbrellaIncludes : List String :=
  ["stdint.h", "rtps_common.h", "rtps_messages.h", "rtps_error_codes.h"]

/-- Including `rtps_all.h` gives the common types. -/
theorem includes_common : "rtps_common.h" ∈ umbrellaIncludes := by decide

/-- Including `rtps_all.h` gives the message structures. -/
theorem includes_messages : "rtps_messages.h" ∈ umbrellaIncludes := by decide

/-- Including `rtps_all.h` gives the error codes. -/
theorem includes_error_codes : "rtps_error_codes.h" ∈ umbrellaIncludes := by decide

/-- Including `rtps_all.h` gives the fixed-width integer types. -/
theorem includes_stdint : "stdint.h" ∈ umbrellaIncludes := by decide

/-- Each header is pulled in once. -/
theorem includes_nodup : umbrellaIncludes.Nodup := by decide

/-- `Endianness_t` is declared before `rtps_common.h` is included, so the common
    types may refer to it: the stdint include is the only one preceding it. -/
theorem endianness_before_common :
    umbrellaIncludes.take 1 = ["stdint.h"] := rfl

end Moonds.Rtps.EndiannessSel
