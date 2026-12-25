/-!
# MODULE: rtps_message_receiver
SOURCES: include/eprosimartps/MessageReceiver.h
Receiver-side state of an RTPS participant: the per-message interpreter state and its
`reset`, `processMsg` admission and header parsing, the submessage-header reader with
its length guard, and the dispatch of submessage ids to handlers.

## Source semantics
* State: sourceVersion, sourceVendorId, sourceGuidPrefix, destGuidPrefix, unicast and
  multicast reply locator lists, haveTimestamp, timestamp, destVersion.
* `reset()` sets both versions to 2.1, vendor to {0,0}, both prefixes to 12 zero octets,
  haveTimestamp to false, timestamp to TIME_INVALID (-1, 0xffffffff), and each locator list to
  the single default UDPv4 locator with invalid address and port. It ignores the prior state.
* `processMsg` rejects messages shorter than the 20-octet header before resetting, then resets,
  sets destGuidPrefix to the local participant pfx, and records the sender address in the
  first unicast reply locator.
* `readHeader` requires the magic "RTPS" (else the message is rejected as an incorrect
  header) and a major version ≤ destVersion.major (else version unsupported); it then takes
  minor version, 2 vendor octets and the 12-octet guid pfx, which become the source state.
* `readSubmessageHeader` requires 4 remaining octets, reads id and flags, sets endianness from
  flags bit 0 (1 = little, 0 = big), and reads the 16-bit length in that endianness.
* A submessage whose length runs past the end of the message is rejected.
* Ids DATA, GAP, ACKNACK, HEARTBEAT, PAD, INFO_DST, INFO_SRC, INFO_TS, INFO_REPLY, INFO_REPLY_IP4
  go to their handlers; any other id (including the *_FRAG ids) is skipped by its length.
* Each step advances the cursor by at least the 4 header octets, so the loop terminates.

## Form template identifiers
MessageReceiver → State; reset → reset; processMsg → beginMsg; readHeader → readHeader;
readSubmessageHeader → readSubmsgHeader; submessage loop body → step; switch(submessageId) → dispatch;
readSubmessageXxx → Action.handle; default branch → Action.skip; Locator_t → Locator;
ERR_* → Err; PROTOCOLVERSION → (2,1); GUIDPREFIX_UNKNOWN → zeros12; TIME_INVALID → timeInvalid.
-/

namespace MoonDDS.RtpsMessageReceiver

-- § Receiver state and reset

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

structure Locator where
  kind : Nat
  address : List Nat
  port : Nat

def LOCATOR_KIND_UDPv4 : Nat := 1

def defLocator : Locator := { kind := LOCATOR_KIND_UDPv4, address := List.replicate 16 0, port := 0 }

def zeros12 : List Nat := List.replicate 12 0

def timeInvalid : Int × Nat := (-1, 0xffffffff)

structure State where
  sourceVersion : Nat × Nat
  destVersion : Nat × Nat
  sourceVendorId : Nat × Nat
  sourceGuidPrefix : List Nat
  destGuidPrefix : List Nat
  unicastReplyLocatorList : List Locator
  multicastReplyLocatorList : List Locator
  haveTimestamp : Bool
  timestamp : Int × Nat

def reset (_ : State) : State :=
  { sourceVersion := (2, 1), destVersion := (2, 1), sourceVendorId := (0, 0),
    sourceGuidPrefix := zeros12, destGuidPrefix := zeros12,
    unicastReplyLocatorList := [defLocator], multicastReplyLocatorList := [defLocator],
    haveTimestamp := false, timestamp := timeInvalid }

/-- `reset` sets both protocol versions to 2.1 and the vendor id to unknown. -/
theorem reset_versions (s : State) :
    (reset s).sourceVersion = (2, 1) ∧ (reset s).destVersion = (2, 1) ∧ (reset s).sourceVendorId = (0, 0) :=
  ⟨rfl, rfl, rfl⟩

/-- `reset` sets both guid prefixes to 12 zero octets. -/
theorem reset_prefixes (s : State) :
    (reset s).sourceGuidPrefix = zeros12 ∧ (reset s).destGuidPrefix = zeros12 ∧ zeros12.length = 12 :=
  ⟨rfl, rfl, rfl⟩

/-- `reset` clears the timestamp: no timestamp, value TIME_INVALID. -/
theorem reset_timestamp (s : State) :
    (reset s).haveTimestamp = false ∧ (reset s).timestamp = (-1, 0xffffffff) := ⟨rfl, rfl⟩

/-- `reset` leaves exactly one default UDPv4 locator in each reply list. -/
theorem reset_locators (s : State) :
    (reset s).unicastReplyLocatorList = [defLocator] ∧ (reset s).multicastReplyLocatorList = [defLocator] ∧
    defLocator.kind = LOCATOR_KIND_UDPv4 ∧ defLocator.port = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- `reset` ignores the prior state. -/
theorem reset_ignores_prior (s t : State) : reset s = reset t := rfl

/-- `reset` is idempotent. -/
theorem reset_idempotent (s : State) : reset (reset s) = reset s := rfl

-- § Header parsing

inductive Err where
  | tooShort
  | incorrectHeader
  | versionUnsupported
  | submsgHeaderTooShort
  | submsgLengthInvalid
  deriving DecidableEq, Repr

structure Header where
  version : Nat × Nat
  vendorId : Nat × Nat
  guidPrefix : List Nat
  deriving DecidableEq, Repr

def readHeader (destMajor : Nat) (buf : List Nat) : Except Err Header :=
  match buf with
  | r :: t :: p :: s :: maj :: mi :: v0 :: v1 :: rest =>
    if r = 82 ∧ t = 84 ∧ p = 80 ∧ s = 83 then
      if maj ≤ destMajor then .ok ⟨(maj, mi), (v0, v1), rest.take 12⟩
      else .error .versionUnsupported
    else .error .incorrectHeader
  | _ => .error .incorrectHeader

def beginMsg (participant srcAddr : List Nat) (s : State) (buf : List Nat) : Except Err State :=
  if buf.length < 20 then .error .tooShort
  else
    let s1 := { reset s with destGuidPrefix := participant,
                             unicastReplyLocatorList := [{ defLocator with address := srcAddr }] }
    match readHeader s1.destVersion.1 buf with
    | .ok h => .ok { s1 with sourceVersion := h.version, sourceVendorId := h.vendorId,
                             sourceGuidPrefix := h.guidPrefix }
    | .error e => .error e

/-- Messages shorter than the 20-octet header are rejected. -/
theorem beginMsg_too_short (pp sa : List Nat) (s : State) (buf : List Nat) (h : buf.length < 20) :
    beginMsg pp sa s buf = .error .tooShort := by
  simp [beginMsg, h]

/-- A message without the "RTPS" magic is rejected as an incorrect header. -/
theorem readHeader_bad_magic (dm : Nat) (r t p s a b c d : Nat) (rest : List Nat) (h : r ≠ 82) :
    readHeader dm (r :: t :: p :: s :: a :: b :: c :: d :: rest) = .error .incorrectHeader := by
  simp [readHeader, h]

/-- A major version above destVersion.major is rejected as unsupported. -/
theorem readHeader_version_unsupported (dm maj mi v0 v1 : Nat) (rest : List Nat) (h : dm < maj) :
    readHeader dm (82 :: 84 :: 80 :: 83 :: maj :: mi :: v0 :: v1 :: rest) = .error .versionUnsupported := by
  have : ¬ maj ≤ dm := by omega
  simp [readHeader, this]

/-- A well-formed header is parsed into version, vendor id and 12-octet pfx. -/
theorem readHeader_ok (dm maj mi v0 v1 : Nat) (pfx rest : List Nat)
    (hp : pfx.length = 12) (hv : maj ≤ dm) :
    readHeader dm (82 :: 84 :: 80 :: 83 :: maj :: mi :: v0 :: v1 :: (pfx ++ rest))
      = .ok ⟨(maj, mi), (v0, v1), pfx⟩ := by
  have ht : (pfx ++ rest).take 12 = pfx := by rw [← hp]; simp
  simp [readHeader, hv, ht]

/-- After admission the destination pfx is the local participant and the sender address
is the first unicast reply locator; the header becomes the source state. -/
theorem beginMsg_sets_state (pp sa pfx rest : List Nat) (s : State) (mi v0 v1 : Nat)
    (hp : pfx.length = 12) :
    beginMsg pp sa s (82 :: 84 :: 80 :: 83 :: 2 :: mi :: v0 :: v1 :: (pfx ++ rest)) =
      .ok { reset s with destGuidPrefix := pp,
                         unicastReplyLocatorList := [{ defLocator with address := sa }],
                         sourceVersion := (2, mi), sourceVendorId := (v0, v1), sourceGuidPrefix := pfx } := by
  have hl : ¬ (82 :: 84 :: 80 :: 83 :: 2 :: mi :: v0 :: v1 :: (pfx ++ rest)).length < 20 := by
    simp [hp]
  unfold beginMsg
  rw [if_neg hl]
  simp only [reset]
  rw [readHeader_ok 2 2 mi v0 v1 pfx rest hp (Nat.le_refl 2)]

-- § Submessage header and stepping

structure SubHdr where
  id : Nat
  flags : Nat
  length : Nat
  endian : Endian

def endianOfFlags (f : Nat) : Endian := if f % 2 = 1 then .little else .big

def decU16 : Endian → Nat → Nat → Nat
  | .big, b0, b1 => b0 * 256 + b1
  | .little, b0, b1 => b1 * 256 + b0

def readSubmsgHeader (buf : List Nat) (pos : Nat) : Except Err (SubHdr × Nat) :=
  match buf.drop pos with
  | i :: f :: b0 :: b1 :: _ => .ok (⟨i, f, decU16 (endianOfFlags f) b0 b1, endianOfFlags f⟩, pos + 4)
  | _ => .error .submsgHeaderTooShort

/-- One loop iteration: header, body start, next cursor. -/
def step (buf : List Nat) (pos : Nat) : Except Err (SubHdr × Nat × Nat) :=
  match readSubmsgHeader buf pos with
  | .error e => .error e
  | .ok (h, p) => if p + h.length > buf.length then .error .submsgLengthInvalid else .ok (h, p, p + h.length)

/-- Flags bit 0 set means little-endian; clear means big-endian. -/
theorem endian_bit0 (f : Nat) :
    (f % 2 = 1 → endianOfFlags f = .little) ∧ (f % 2 = 0 → endianOfFlags f = .big) := by
  constructor <;> intro h <;> simp [endianOfFlags, h]

/-- The submessage header reader needs 4 remaining octets. -/
theorem readSubmsgHeader_short (buf : List Nat) (pos : Nat) (h : buf.length < pos + 4) :
    readSubmsgHeader buf pos = .error .submsgHeaderTooShort := by
  have h2 : (buf.drop pos).length < 4 := by rw [List.length_drop]; omega
  unfold readSubmsgHeader
  revert h2
  match buf.drop pos with
  | [] => intro _; rfl
  | [_] => intro _; rfl
  | [_, _] => intro _; rfl
  | [_, _, _] => intro _; rfl
  | _ :: _ :: _ :: _ :: t => intro h2; exact absurd h2 (by simp)

/-- The header reader decodes id, flags and the length in the flag's endianness. -/
theorem readSubmsgHeader_ok (bs rest : List Nat) (i f b0 b1 : Nat) :
    readSubmsgHeader (bs ++ i :: f :: b0 :: b1 :: rest) bs.length =
      .ok (⟨i, f, decU16 (endianOfFlags f) b0 b1, endianOfFlags f⟩, bs.length + 4) := by
  simp [readSubmsgHeader]

/-- A submessage whose length runs past the message end is rejected. -/
theorem step_length_invalid (buf : List Nat) (pos : Nat) (h : SubHdr) (p : Nat)
    (hr : readSubmsgHeader buf pos = .ok (h, p)) (hl : p + h.length > buf.length) :
    step buf pos = .error .submsgLengthInvalid := by
  simp [step, hr, hl]

/-- The header reader always consumes exactly 4 octets. -/
theorem readSubmsgHeader_pos (buf : List Nat) (pos : Nat) (h : SubHdr) (p : Nat)
    (hr : readSubmsgHeader buf pos = .ok (h, p)) : p = pos + 4 := by
  unfold readSubmsgHeader at hr
  split at hr
  · simp at hr; obtain ⟨_, h2⟩ := hr; omega
  · simp at hr

/-- Every successful step advances the cursor by at least the 4 header octets. -/
theorem step_progress (buf : List Nat) (pos : Nat) (h : SubHdr) (b n : Nat)
    (hs : step buf pos = .ok (h, b, n)) : pos + 4 ≤ n ∧ n = b + h.length := by
  unfold step at hs
  split at hs
  · simp at hs
  · rename_i h' p heq
    have hp := readSubmsgHeader_pos _ _ _ _ heq
    split at hs
    · simp at hs
    · simp at hs; obtain ⟨rfl, rfl, rfl⟩ := hs; omega

/-- A successful step never reads past the end of the message. -/
theorem step_in_bounds (buf : List Nat) (pos : Nat) (h : SubHdr) (b n : Nat)
    (hs : step buf pos = .ok (h, b, n)) : n ≤ buf.length := by
  unfold step at hs
  split at hs
  · simp at hs
  · split at hs
    · simp at hs
    · simp at hs; omega

-- § Dispatch

inductive Handler where
  | data | gap | acknack | heartbeat | pad | infoDst | infoSrc | infoTs | infoReply | infoReplyIp4
  deriving DecidableEq, Repr

inductive Action where
  | handle (h : Handler)
  | skip
  deriving DecidableEq, Repr

def dispatch : Nat → Action
  | 0x15 => .handle .data | 0x08 => .handle .gap | 0x06 => .handle .acknack
  | 0x07 => .handle .heartbeat | 0x01 => .handle .pad | 0x0e => .handle .infoDst
  | 0x0c => .handle .infoSrc | 0x09 => .handle .infoTs | 0x0f => .handle .infoReply
  | 0x0d => .handle .infoReplyIp4
  | _ => .skip

/-- The ten handled ids reach their handlers. -/
theorem dispatch_known :
    dispatch 0x15 = .handle .data ∧ dispatch 0x08 = .handle .gap ∧ dispatch 0x06 = .handle .acknack ∧
    dispatch 0x07 = .handle .heartbeat ∧ dispatch 0x01 = .handle .pad ∧
    dispatch 0x0e = .handle .infoDst ∧ dispatch 0x0c = .handle .infoSrc ∧
    dispatch 0x09 = .handle .infoTs ∧ dispatch 0x0f = .handle .infoReply ∧
    dispatch 0x0d = .handle .infoReplyIp4 := by decide

/-- The fragment ids NACK_FRAG, HEARTBEAT_FRAG, DATA_FRAG are skipped. -/
theorem dispatch_frag_skipped : dispatch 0x12 = .skip ∧ dispatch 0x13 = .skip ∧ dispatch 0x16 = .skip := by
  decide

/-- Every id outside the octet range is skipped. -/
theorem dispatch_large_skipped (i : Nat) (h : 0x16 < i) : dispatch i = .skip := by
  unfold dispatch
  split <;> first | rfl | omega

/-- Skipping moves the cursor to the end of the submessage body. -/
def skipTo (b : Nat) (h : SubHdr) : Nat := b + h.length

theorem skip_lands_on_next (buf : List Nat) (pos : Nat) (h : SubHdr) (b n : Nat)
    (hs : step buf pos = .ok (h, b, n)) : skipTo b h = n :=
  ((step_progress buf pos h b n hs).2).symm

end MoonDDS.RtpsMessageReceiver