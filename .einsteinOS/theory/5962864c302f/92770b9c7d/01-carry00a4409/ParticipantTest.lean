/-!
# MODULE: participant_test
SOURCES: utils/pcTests/ParticipantTest/ParticipantTest.cpp
The participant smoke test: the compound-assignment checks in `checkParticipant`, and the scenario in
`main` (one stateless writer with history 2, one stateless reader, two reader locators on 127.0.0.1 with
ports 14244 and 14243, one 16-byte change added to the writer cache).

## Source semantics
* `checkParticipant` computes `result` for the protocol version (major == 2 and minor == 1) and for the
  vendor id (both bytes 0x2A); because of `a &= b &= c` chaining, the printed vendor result is the AND of
  both vendor bytes. Whatever the checks say, it returns true.
* `main` creates the writer with `historySize = 2`, so the first insertion is accepted.
* The two reader locators differ in port, hence are different locators and are both registered.
* The payload is four `int`s, i.e. 4 * sizeof(int) bytes.
* `DEFAULT_ENDIAN` is defined only if one of `__LITTLE_ENDIAN__` / `__BIG_ENDIAN__` is defined.

## Form template identifiers
checkParticipant -> checkParticipant ; result_print -> printed result ; Participant -> P ;
Locator_t -> Loc ; reader_locator_add -> addLoc ; StatelessWriter history -> capacity ;
DEFAULT_ENDIAN -> defaultEndian
-/

namespace ParticipantTest

-- § checkParticipant
structure P where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat

/-- The printed protocol-version result. -/
def versionResult (p : P) : Bool := p.major == 2 && p.minor == 1

/-- The printed vendor-id result (after the `&=` chain). -/
def vendorResult (p : P) : Bool := p.vendor0 == 0x2A && p.vendor1 == 0x2A

/-- The hidden accumulator `hres`. -/
def hres (p : P) : Bool := versionResult p && vendorResult p

/-- `checkParticipant`'s return value. -/
def checkParticipant (_p : P) : Bool := true

/-- The version result is the AND of major and minor checks. -/
theorem version_result_def (p : P) : versionResult p = (p.major == 2 && p.minor == 1) := rfl

/-- The vendor result is the AND of both vendor bytes. -/
theorem vendor_result_def (p : P) : vendorResult p = (p.vendor0 == 0x2A && p.vendor1 == 0x2A) := rfl

/-- A participant 2.1 with vendor 0x2A 0x2A passes both checks. -/
theorem good_participant_passes : versionResult ⟨2, 1, 0x2A, 0x2A⟩ = true ∧
    vendorResult ⟨2, 1, 0x2A, 0x2A⟩ = true := by
  decide

/-- A wrong minor version fails the version check. -/
theorem wrong_minor_fails (ma v0 v1 : Nat) : versionResult ⟨ma, 0, v0, v1⟩ = false := by
  simp [versionResult]

/-- A wrong first vendor byte fails the vendor check. -/
theorem wrong_vendor0_fails (ma mi v1 : Nat) : vendorResult ⟨ma, mi, 0, v1⟩ = false := by
  simp [vendorResult]

/-- The accumulator is true only if both checks pass. -/
theorem hres_iff (p : P) : hres p = true ↔ versionResult p = true ∧ vendorResult p = true := by
  simp [hres]

/-- `checkParticipant` always returns true, whatever the checks say. -/
theorem checkParticipant_always_true (p : P) : checkParticipant p = true := rfl

/-- In particular it returns true for a participant failing both checks. -/
theorem checkParticipant_true_on_bad : checkParticipant ⟨1, 0, 0, 0⟩ = true := rfl

-- § the scenario of main
structure Loc where
  kind : Nat
  port : Nat
  ip : Nat × Nat × Nat × Nat
  deriving DecidableEq, BEq

/-- Locator registration as in `reader_locator_add` (duplicates rejected). -/
def addLoc (l : List Loc) (a : Loc) : Bool × List Loc :=
  if l.contains a then (false, l) else (true, l ++ [a])

def loc14244 : Loc := ⟨1, 14244, (127, 0, 0, 1)⟩
def loc14243 : Loc := ⟨1, 14243, (127, 0, 0, 1)⟩

/-- The two locators of the test are different. -/
theorem locators_differ : loc14244 ≠ loc14243 := by decide

/-- The first locator is accepted. -/
theorem first_locator_accepted : (addLoc [] loc14244).1 = true := by decide

/-- The second locator is accepted after the first. -/
theorem second_locator_accepted : (addLoc (addLoc [] loc14244).2 loc14243).1 = true := by decide

/-- Both locators end up registered. -/
theorem both_registered : (addLoc (addLoc [] loc14244).2 loc14243).2.length = 2 := by decide

/-- Adding the first locator a second time would be rejected. -/
theorem duplicate_rejected : (addLoc [loc14244] loc14244).1 = false := by decide

/-- Bounded history: insertion is accepted iff the cache is not yet full. -/
def accepts (count capacity : Nat) : Bool := count != capacity

/-- The writer of the test has capacity 2 and is empty: the first change is accepted. -/
theorem first_change_accepted : accepts 0 2 = true := by decide

/-- A second change would also be accepted. -/
theorem second_change_accepted : accepts 1 2 = true := by decide

/-- A third change would be rejected. -/
theorem third_change_rejected : accepts 2 2 = false := by decide

/-- The payload is four ints of 4 bytes: 16 bytes. -/
theorem payload_bytes : 4 * 4 = 16 := rfl

/-- The test payload numbers are 1,2,3,4 and there are four of them. -/
theorem payload_numbers : ([1, 2, 3, 4] : List Nat).length = 4 := rfl

-- § endianness macro
/-- `DEFAULT_ENDIAN` exists only if one of the two macros is defined; little wins if both are. -/
def defaultEndian (littleDefined bigDefined : Bool) : Option Bool :=
  if littleDefined then some false else if bigDefined then some true else none

/-- With the little-endian macro the default is little endian. -/
theorem endian_little (b : Bool) : defaultEndian true b = some false := by
  simp [defaultEndian]

/-- With only the big-endian macro the default is big endian. -/
theorem endian_big : defaultEndian false true = some true := by
  simp [defaultEndian]

/-- With neither macro the constant is not defined. -/
theorem endian_undefined : defaultEndian false false = none := by
  simp [defaultEndian]

end ParticipantTest