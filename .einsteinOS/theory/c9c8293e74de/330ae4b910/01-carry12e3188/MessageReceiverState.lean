/-!
# MODULE: message_receiver_state
SOURCES: include/eprosimartps/MessageReceiver.h, src/cpp/MessageReceiver.cpp
The receiving-side interpretation state of `MessageReceiver` (source version, vendor, source
and destination GUID prefixes, reply locator lists, timestamp) and the behaviour of its
constructor, `reset()` and `processMsg()` at this commit.

## Source semantics
* The constructor sets sourceVersion to the protocol version, sourceVendorId to unknown,
  sourceGuidPrefix to unknown (assigned twice), haveTimestamp to false, timestamp to invalid
  and empties both reply-locator lists; destGuidPrefix is not initialised.
* `reset()` evaluates `MessageReceiver();`, which only builds and discards a temporary, so no
  field is restored; it then appends one default locator (kind UDPv4, invalid address,
  invalid port) to each reply-locator list, so the lists grow by one per call.
* `processMsg(prefix, address, data, length)` calls `reset()`, sets destGuidPrefix to the
  participant prefix, copies the 16 address octets into the first unicast reply locator,
  points the message buffer at the data, stores `length` (a `short`) into the uint16
  max_size and sets pos to 0. Nothing is parsed yet: no other field changes.

## Form template identifiers
MessageReceiver → Receiver; MessageReceiver() → Receiver.init; reset → Receiver.reset;
processMsg → Receiver.processMsg; Locator_t → Locator; LOCATOR_KIND_UDPv4 → kindUDPv4;
LOCATOR_PORT_INVALID → portInvalid; LOCATOR_ADDRESS_INVALID → addressInvalid;
CDRMessage_t (receiver copy) → InMsg; sourceVersion/sourceVendorId/sourceGuidPrefix/destGuidPrefix,
unicastReplyLocatorList/multicastReplyLocatorList, haveTimestamp/timestamp → same names in camelCase.
-/

namespace MoonDDS.MessageReceiverState

-- § Locators

/-- A locator: kind, 16 address octets, port. -/
structure Locator where
  kind : Nat
  address : List Nat
  port : Nat
  deriving DecidableEq, Repr

/-- LOCATOR_KIND_UDPv4 (RTPS value 1). -/
def kindUDPv4 : Nat := 1
/-- LOCATOR_PORT_INVALID (RTPS value 0). -/
def portInvalid : Nat := 0
/-- LOCATOR_ADDRESS_INVALID: sixteen zero octets. -/
def addressInvalid : List Nat := List.replicate 16 0

/-- The default reply locator appended by `reset()`. -/
def defLocator : Locator := { kind := kindUDPv4, address := addressInvalid, port := portInvalid }

/-- The default reply locator is a UDPv4 locator. -/
theorem defLocator_kind : defLocator.kind = 1 := rfl
/-- The default reply locator has an invalid (all-zero, 16-octet) address. -/
theorem defLocator_address : defLocator.address = List.replicate 16 0 ∧
    defLocator.address.length = 16 := ⟨rfl, rfl⟩
/-- The default reply locator has an invalid port. -/
theorem defLocator_port : defLocator.port = 0 := rfl

-- § Receiver state

/-- Endianness of the attached message. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- The receiver's view of the incoming message. -/
structure InMsg where
  buf : List Nat
  pos : Nat
  maxSize : Nat
  endian : Endian
  deriving DecidableEq, Repr

/-- The `MessageReceiver` fields. Versions/vendors/prefixes are opaque values of type `α`. -/
structure Receiver (α : Type) where
  msg : InMsg
  sourceVersion : α
  sourceVendorId : α
  sourceGuidPrefix : α
  destGuidPrefix : α
  unicast : List Locator
  multicast : List Locator
  haveTimestamp : Bool
  timestamp : α

/-- Constants the constructor uses: protocol version, unknown vendor, unknown prefix, invalid time. -/
structure Consts (α : Type) where
  protocolVersion : α
  vendorUnknown : α
  guidUnknown : α
  timeInvalid : α

/-- The constructor. `dest0`/`msg0` are the uninitialised destination prefix and default message. -/
def Receiver.init {α : Type} (c : Consts α) (dest0 : α) (msg0 : InMsg) : Receiver α :=
  { msg := msg0, sourceVersion := c.protocolVersion, sourceVendorId := c.vendorUnknown,
    sourceGuidPrefix := c.guidUnknown, destGuidPrefix := dest0, unicast := [], multicast := [],
    haveTimestamp := false, timestamp := c.timeInvalid }

/-- The constructor sets the source version to the protocol version. -/
theorem init_version {α} (c : Consts α) d m : (Receiver.init c d m).sourceVersion = c.protocolVersion := rfl
/-- The constructor sets the source vendor to unknown. -/
theorem init_vendor {α} (c : Consts α) d m : (Receiver.init c d m).sourceVendorId = c.vendorUnknown := rfl
/-- The constructor sets the source GUID prefix to unknown. -/
theorem init_srcGuid {α} (c : Consts α) d m : (Receiver.init c d m).sourceGuidPrefix = c.guidUnknown := rfl
/-- The constructor does not initialise the destination GUID prefix. -/
theorem init_destGuid {α} (c : Consts α) d m : (Receiver.init c d m).destGuidPrefix = d := rfl
/-- The constructor clears the timestamp flag and invalidates the timestamp. -/
theorem init_timestamp {α} (c : Consts α) d m :
    (Receiver.init c d m).haveTimestamp = false ∧ (Receiver.init c d m).timestamp = c.timeInvalid :=
  ⟨rfl, rfl⟩
/-- The constructor empties both reply-locator lists. -/
theorem init_lists {α} (c : Consts α) d m :
    (Receiver.init c d m).unicast = [] ∧ (Receiver.init c d m).multicast = [] := ⟨rfl, rfl⟩

-- § reset()

/-- `reset()`: the temporary constructor restores nothing; a default locator is appended to each list. -/
def Receiver.reset {α : Type} (r : Receiver α) : Receiver α :=
  { r with unicast := r.unicast ++ [defLocator], multicast := r.multicast ++ [defLocator] }

/-- reset() does not restore the source fields, timestamp or message. -/
theorem reset_keeps {α} (r : Receiver α) :
    r.reset.sourceVersion = r.sourceVersion ∧ r.reset.sourceVendorId = r.sourceVendorId ∧
    r.reset.sourceGuidPrefix = r.sourceGuidPrefix ∧ r.reset.destGuidPrefix = r.destGuidPrefix ∧
    r.reset.haveTimestamp = r.haveTimestamp ∧ r.reset.timestamp = r.timestamp ∧
    r.reset.msg = r.msg := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- reset() grows each reply-locator list by exactly one. -/
theorem reset_lengths {α} (r : Receiver α) :
    r.reset.unicast.length = r.unicast.length + 1 ∧
    r.reset.multicast.length = r.multicast.length + 1 := by
  simp [Receiver.reset]

/-- reset() appends the default locator at the end of each list. -/
theorem reset_last {α} (r : Receiver α) :
    r.reset.unicast.getLast? = some defLocator ∧ r.reset.multicast.getLast? = some defLocator := by
  simp [Receiver.reset]

/-- reset() keeps the existing locators as a prefix. -/
theorem reset_prefix {α} (r : Receiver α) :
    r.reset.unicast.take r.unicast.length = r.unicast := by
  simp [Receiver.reset]

/-- Applying reset() n times. -/
def resetN {α : Type} : Nat → Receiver α → Receiver α
  | 0, r => r
  | n + 1, r => resetN n r.reset

/-- n resets add n default locators to each list. -/
theorem reset_iter_length {α} (n : Nat) (r : Receiver α) :
    (resetN n r).unicast.length = r.unicast.length + n := by
  induction n generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [resetN]; rw [ih]; simp [Receiver.reset]; omega

-- § processMsg()

/-- Overwrite the address of the first locator with the first 16 given octets. -/
def setFirstAddress (l : List Locator) (addr : List Nat) : List Locator :=
  match l with
  | [] => []
  | x :: xs => { x with address := addr.take 16 } :: xs

/-- `short` length stored into the uint16 max_size. -/
def shortToU16 (len : Int) : Nat := (len % 65536).toNat

/-- `processMsg(participantguidprefix, address, data, length)`. -/
def Receiver.processMsg {α : Type} (r : Receiver α) (prefix_ : α) (address : List Nat)
    (data : List Nat) (length : Int) : Receiver α :=
  let r1 := r.reset
  { r1 with destGuidPrefix := prefix_, unicast := setFirstAddress r1.unicast address,
            msg := { r1.msg with buf := data, maxSize := shortToU16 length, pos := 0 } }

/-- processMsg sets the destination GUID prefix to the participant's prefix. -/
theorem process_dest {α} (r : Receiver α) p a d l : (r.processMsg p a d l).destGuidPrefix = p := rfl

/-- processMsg attaches the data as the message buffer and rewinds to position 0. -/
theorem process_msg {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).msg.buf = d ∧ (r.processMsg p a d l).msg.pos = 0 := ⟨rfl, rfl⟩

/-- A non-negative `short` length is stored unchanged as max_size. -/
theorem process_maxSize {α} (r : Receiver α) p a d (l : Int) (h0 : 0 ≤ l) (h : l < 32768) :
    (r.processMsg p a d l).msg.maxSize = l.toNat := by
  simp [Receiver.processMsg, shortToU16]; omega

/-- A negative `short` length wraps to a value ≥ 32768 in the uint16 max_size. -/
theorem process_maxSize_neg {α} (r : Receiver α) p a d (l : Int) (h0 : -32768 ≤ l) (h : l < 0) :
    32768 ≤ (r.processMsg p a d l).msg.maxSize := by
  simp [Receiver.processMsg, shortToU16]; omega

/-- processMsg keeps the message endianness. -/
theorem process_endian {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).msg.endian = r.msg.endian := rfl

/-- On a fresh receiver the first unicast reply locator gets the sender address (16 octets). -/
theorem process_first_unicast {α} (r : Receiver α) p a d l (h : r.unicast = []) :
    (r.processMsg p a d l).unicast =
      [{ kind := kindUDPv4, address := a.take 16, port := portInvalid }] := by
  simp [Receiver.processMsg, Receiver.reset, h, setFirstAddress, defLocator]

/-- When locators accumulated from earlier calls, only the first one (index 0) is overwritten. -/
theorem process_overwrites_index0 {α} (r : Receiver α) p a d l (x : Locator) (xs : List Locator)
    (h : r.unicast = x :: xs) :
    (r.processMsg p a d l).unicast = { x with address := a.take 16 } :: (xs ++ [defLocator]) := by
  simp [Receiver.processMsg, Receiver.reset, h, setFirstAddress]

/-- processMsg grows the multicast list by one default locator. -/
theorem process_multicast {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).multicast = r.multicast ++ [defLocator] := rfl

/-- processMsg parses nothing: the source fields and timestamp are left as they were. -/
theorem process_no_parse {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).sourceVersion = r.sourceVersion ∧
    (r.processMsg p a d l).sourceVendorId = r.sourceVendorId ∧
    (r.processMsg p a d l).sourceGuidPrefix = r.sourceGuidPrefix ∧
    (r.processMsg p a d l).haveTimestamp = r.haveTimestamp ∧
    (r.processMsg p a d l).timestamp = r.timestamp := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The unicast list length grows by one per processMsg call. -/
theorem process_unicast_length {α} (r : Receiver α) p a d l :
    (r.processMsg p a d l).unicast.length = r.unicast.length + 1 := by
  simp only [Receiver.processMsg, Receiver.reset]
  cases r.unicast <;> simp [setFirstAddress]

end MoonDDS.MessageReceiverState