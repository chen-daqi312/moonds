/-!
# MODULE: participant_test_checks
SOURCES: utils/pcTests/ParticipantTest/ParticipantTest.cpp
The smoke test builds a participant, checks its protocol version and vendor id, and
creates three stateless writers (one with default locators, two sharing one UDPv4 locator).

## Source semantics
[S1] The protocol-version check passes exactly when the version is 2.1.
[S2] The vendor-id check passes exactly when both vendor-id bytes are 0x2A.
[S3] `checkParticipant` returns true whatever the checks find, so the test cannot fail on them (the port's test must return the accumulated result instead).
[S4] The accumulated result (hres) is true exactly when both checks pass.
[S5] The writer parameters are history size 2, push mode on, and all four periods 1 s with fraction 0.
[S6] The shared locator is UDPv4 (kind 1), port 2222, address 192.168.1.74 stored in the last four of the 16 address bytes, the first twelve zero.
[S7] The default endianness is chosen from the platform macro; with neither macro defined there is no choice (the file does not compile), so the port must derive it from the compiler.
[S8] The second and third writers share one locator list, so they need one listen thread between them.

## Form template identifiers
checkParticipant → checkParticipant; hres → hres; result_print → (output only, not modelled);
WriterParams_t → Params; Duration_t → Duration; Locator_t → Locator; set_IP4_address → setIP4;
LOCATOR_KIND_UDPv4 → kindUDPv4; DEFAULT_ENDIAN → defaultEndian.
-/

namespace ParticipantTestChecks

structure PState where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat

def versionOk (p : PState) : Bool := p.major == 2 && p.minor == 1
def vendorOk (p : PState) : Bool := p.vendor0 == 0x2A && p.vendor1 == 0x2A

/-- The source's accumulated result. -/
def hres (p : PState) : Bool := versionOk p && vendorOk p

/-- The source's return value: the literal `true`. -/
def checkParticipant (_p : PState) : Bool := true

-- § checks

/-- [S1] The version check passes iff the version is 2.1. -/
theorem versionOk_iff (p : PState) : versionOk p = true ↔ p.major = 2 ∧ p.minor = 1 := by
  simp [versionOk]

/-- [S2] The vendor check passes iff both bytes are 0x2A. -/
theorem vendorOk_iff (p : PState) : vendorOk p = true ↔ p.vendor0 = 0x2A ∧ p.vendor1 = 0x2A := by
  simp [vendorOk]

/-- [S3] `checkParticipant` returns true even when every check fails. -/
theorem checkParticipant_always (p : PState) : checkParticipant p = true := rfl

/-- [S3] Concretely, a wrong version and vendor still "pass". -/
theorem checkParticipant_ignores_failure :
    hres ⟨1, 0, 0, 0⟩ = false ∧ checkParticipant ⟨1, 0, 0, 0⟩ = true := ⟨rfl, rfl⟩

/-- [S4] hres is true iff both checks pass. -/
theorem hres_iff (p : PState) :
    hres p = true ↔ (p.major = 2 ∧ p.minor = 1) ∧ (p.vendor0 = 0x2A ∧ p.vendor1 = 0x2A) := by
  simp [hres, versionOk, vendorOk, and_assoc]

-- § fixtures

structure Duration where
  seconds : Nat
  fraction : Nat
  deriving DecidableEq

structure Params where
  historySize : Nat
  pushMode : Bool
  resend : Duration
  heartbeat : Duration
  nackResponse : Duration
  nackSuppression : Duration

def oneSec : Duration := ⟨1, 0⟩
def testParams : Params := ⟨2, true, oneSec, oneSec, oneSec, oneSec⟩

/-- [S5] The writer parameters used by the test. -/
theorem testParams_spec :
    testParams.historySize = 2 ∧ testParams.pushMode = true ∧
    testParams.resend = ⟨1, 0⟩ ∧ testParams.heartbeat = ⟨1, 0⟩ ∧
    testParams.nackResponse = ⟨1, 0⟩ ∧ testParams.nackSuppression = ⟨1, 0⟩ := by decide

structure Locator where
  kind : Nat
  port : Nat
  address : List Nat
  deriving DecidableEq

def kindUDPv4 : Nat := 1

def setIP4 (l : Locator) (a b c d : Nat) : Locator :=
  { l with address := List.replicate 12 0 ++ [a, b, c, d] }

def testLocator : Locator := setIP4 ⟨kindUDPv4, 2222, List.replicate 16 0⟩ 192 168 1 74

/-- [S6] The test locator: kind 1, port 2222, 16 bytes, twelve zeros then 192.168.1.74. -/
theorem testLocator_spec :
    testLocator.kind = 1 ∧ testLocator.port = 2222 ∧ testLocator.address.length = 16 ∧
    testLocator.address.take 12 = List.replicate 12 0 ∧
    testLocator.address.drop 12 = [192, 168, 1, 74] := by decide

/-- [S6] `setIP4` always yields a 16-byte address ending in the four given bytes. -/
theorem setIP4_spec (l : Locator) (a b c d : Nat) :
    (setIP4 l a b c d).address.length = 16 ∧ (setIP4 l a b c d).address.drop 12 = [a, b, c, d] := by
  simp [setIP4]

-- § endianness

inductive Endianness | little | big
  deriving DecidableEq

/-- The source's preprocessor choice; `none` means `DEFAULT_ENDIAN` is left undefined. -/
def defaultEndian (littleMacro bigMacro : Bool) : Option Endianness :=
  if littleMacro then some .little else if bigMacro then some .big else none

/-- [S7] The choice follows the macros, and is missing when neither is defined. -/
theorem defaultEndian_spec :
    defaultEndian true false = some .little ∧ defaultEndian false true = some .big ∧
    defaultEndian false false = none := ⟨rfl, rfl, rfl⟩

/-- [S7] A choice exists iff at least one macro is defined. -/
theorem defaultEndian_defined (l b : Bool) : (defaultEndian l b).isSome = (l || b) := by
  cases l <;> cases b <;> rfl

-- § shared listen thread

def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ distinct xs then distinct xs else x :: distinct xs

/-- [S8] The locator ports of writers 2 and 3 need one listen thread between them. -/
theorem writers_share_thread : (distinct [testLocator.port, testLocator.port]).length = 1 := by
  decide

end ParticipantTestChecks