/-!
# MODULE: message_receiver_state
SOURCES: src/cpp/MessageReceiver.cpp
The receiver starts with default interpretation state and empty reply lists. → `init_version`, `init_lists`
`processMsg` resets it and binds the destination prefix, the reply address and the received bytes. → `processMsg_dest`, `processMsg_first_address`, `processMsg_buf`
`extractHeader` rejects any message that does not start with the four octets "RTPS". → `extractHeader_rejects`, `magic_short`

## Source semantics
* The constructor sets sourceVersion = PROTOCOLVERSION. → `init_version`
* The constructor sets sourceVendorId = VENDORID_UNKNOWN. → `init_vendor`
* The constructor sets sourceGuidPrefix = GUIDPREFIX_UNKNOWN. → `init_sourceGuid`
* destGuidPrefix is left uninitialized. → `init_dest`
* The constructor sets haveTimestamp = false. → `init_haveTimestamp`
* The constructor sets timestamp = TIME_INVALID. → `init_timestamp`
* The constructor empties both reply locator lists. → `init_lists`
* `reset()` only builds a temporary `MessageReceiver()`, so none of this object's fields is restored. → `reset_keeps`
* `reset()` appends one default locator to the unicast list. → `reset_unicast`
* `reset()` appends one default locator to the multicast list. → `reset_multicast`
* The default locator is UDPv4 with an invalid address and an invalid port. → `defLoc_spec`
* So the lists grow by one on every call (moonds must clear them instead). → `reset_lists_grow`, `processAll_lengths`
* `processMsg` sets destGuidPrefix to the participant's prefix. → `processMsg_dest`
* `processMsg` sets the address of unicast reply locator 0, which exists after reset. → `processMsg_unicast_nonempty`, `processMsg_first_address`
* From a fresh receiver, one unicast locator (with that address) and one multicast locator remain. → `processMsg_fresh_unicast`, `processMsg_fresh_multicast`
* `processMsg` points the message at the received bytes. → `processMsg_buf`
* … with max_size = length. → `processMsg_max`
* … and w_pos = 0. → `processMsg_wPos`
* (The source assigns a pointer to an array and has an empty `if()`: it does not compile as written; the model
  takes the evident intent.) → `setFirstAddress_length`
* 'R','T','P','S' are the octets 82, 84, 80, 83. → `rtpsMagic_values`
* `extractHeader` returns false unless octets 0..3 are "RTPS". → `extractHeader_rejects`
* Any message starting with "RTPS" passes the check. → `magicOk_of_prefix`
* What follows the check is unwritten in this commit (a parameter). → `extractHeader_accepts`
* A buffer shorter than four octets is rejected (the source reads out of bounds). → `magic_short`

## Statement coverage
* constructor: sourceVersion := PROTOCOLVERSION. → `init_version`
* constructor: sourceVendorId := VENDORID_UNKNOWN. → `init_vendor`
* constructor: sourceGuidPrefix := GUIDPREFIX_UNKNOWN (written twice; destGuidPrefix never set). → `init_sourceGuid`, `init_dest`
* constructor: haveTimestamp := false. → `init_haveTimestamp`
* constructor: timestamp := TIME_INVALID. → `init_timestamp`
* constructor: both locator lists cleared. → `init_lists`
* reset: a temporary receiver is built, changing nothing. → `reset_keeps`
* reset: a locator of kind UDPv4 with invalid address and port is built. → `defLoc_spec`
* reset: it is pushed onto the unicast list. → `reset_unicast`
* reset: it is pushed onto the multicast list. → `reset_multicast`, `reset_lists_grow`
* processMsg: reset is called. → `processAll_lengths`
* processMsg: destGuidPrefix := the participant's prefix. → `processMsg_dest`
* processMsg: unicast locator 0 gets the sender's address. → `processMsg_unicast_nonempty`, `processMsg_first_address`, `setFirstAddress_length`
* processMsg: the buffer is the received data. → `processMsg_buf`
* processMsg: max_size := length. → `processMsg_max`
* processMsg: w_pos := 0. → `processMsg_wPos`
* extractHeader: octets 0..3 other than 'R','T','P','S' → false. → `rtpsMagic_values`, `extractHeader_rejects`, `magic_short`
* extractHeader: otherwise the unwritten remainder decides. → `extractHeader_accepts`, `magicOk_of_prefix`

## Form template identifiers
MessageReceiver → `Receiver`; MessageReceiver() → `Receiver.init`; reset → `reset`; processMsg → `processMsg`;
extractHeader → `extractHeader`; PROTOCOLVERSION/VENDORID_UNKNOWN/GUIDPREFIX_UNKNOWN/TIME_INVALID/
LOCATOR_KIND_UDPv4/LOCATOR_ADDRESS_INVALID/LOCATOR_PORT_INVALID → fields of `Consts`;
unicastReplyLocatorList/multicastReplyLocatorList → `unicast`/`multicast`; msg → `buf`/`maxSize`/`wPos`.
-/

namespace MoonDDS.MessageReceiver

-- § State

/-- Constants from rtps_common.h used by the receiver. -/
structure Consts where
  protocolVersion : Nat × Nat
  vendorUnknown : Nat × Nat
  guidPrefixUnknown : List Nat
  timeInvalid : Int × Nat
  kindUDPv4 : Int
  addressInvalid : List Nat
  portInvalid : Nat

/-- `Locator_t`. -/
structure Locator where
  kind : Int
  address : List Nat
  port : Nat

/-- `MessageReceiver` fields. -/
structure Receiver where
  sourceVersion : Nat × Nat
  sourceVendorId : Nat × Nat
  sourceGuidPrefix : List Nat
  destGuidPrefix : Option (List Nat)
  unicast : List Locator
  multicast : List Locator
  haveTimestamp : Bool
  timestamp : Int × Nat
  buf : List Nat
  maxSize : Int
  wPos : Nat

section
variable (c : Consts)

/-- `MessageReceiver()`; `none` stands for the uninitialized destination prefix. -/
def Receiver.init : Receiver :=
  ⟨c.protocolVersion, c.vendorUnknown, c.guidPrefixUnknown, none, [], [], false, c.timeInvalid, [], 0, 0⟩

/-- The default reply locator built by `reset`. -/
def defLoc : Locator := ⟨c.kindUDPv4, c.addressInvalid, c.portInvalid⟩

/-- `reset()`. -/
def reset (r : Receiver) : Receiver :=
  { r with unicast := r.unicast ++ [defLoc c], multicast := r.multicast ++ [defLoc c] }

/-- Set the address of the first locator. -/
def setFirstAddress (a : List Nat) : List Locator → List Locator
  | [] => []
  | l :: ls => { l with address := a } :: ls

/-- `processMsg(prefix, address, data, length)`. -/
def processMsg (r : Receiver) (p addr data : List Nat) (len : Int) : Receiver :=
  let r1 := reset c r
  { r1 with destGuidPrefix := some p, unicast := setFirstAddress addr r1.unicast,
            buf := data, maxSize := len, wPos := 0 }

-- § Constructor

/-- The constructor sets sourceVersion to PROTOCOLVERSION. -/
theorem init_version : (Receiver.init c).sourceVersion = c.protocolVersion := rfl
/-- The constructor sets sourceVendorId to VENDORID_UNKNOWN. -/
theorem init_vendor : (Receiver.init c).sourceVendorId = c.vendorUnknown := rfl
/-- The constructor sets sourceGuidPrefix to GUIDPREFIX_UNKNOWN. -/
theorem init_sourceGuid : (Receiver.init c).sourceGuidPrefix = c.guidPrefixUnknown := rfl
/-- The constructor leaves destGuidPrefix uninitialized. -/
theorem init_dest : (Receiver.init c).destGuidPrefix = none := rfl
/-- The constructor sets haveTimestamp to false. -/
theorem init_haveTimestamp : (Receiver.init c).haveTimestamp = false := rfl
/-- The constructor sets timestamp to TIME_INVALID. -/
theorem init_timestamp : (Receiver.init c).timestamp = c.timeInvalid := rfl
/-- The constructor clears both reply locator lists. -/
theorem init_lists : (Receiver.init c).unicast = [] ∧ (Receiver.init c).multicast = [] := ⟨rfl, rfl⟩

-- § reset

/-- `reset` does not restore version, vendor, prefixes or timestamp (the temporary constructor changes nothing). -/
theorem reset_keeps (r : Receiver) :
    (reset c r).sourceVersion = r.sourceVersion ∧ (reset c r).sourceVendorId = r.sourceVendorId ∧
    (reset c r).sourceGuidPrefix = r.sourceGuidPrefix ∧ (reset c r).destGuidPrefix = r.destGuidPrefix ∧
    (reset c r).haveTimestamp = r.haveTimestamp ∧ (reset c r).timestamp = r.timestamp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `reset` appends one default locator to the unicast list. -/
theorem reset_unicast (r : Receiver) : (reset c r).unicast = r.unicast ++ [defLoc c] := rfl
/-- `reset` appends one default locator to the multicast list. -/
theorem reset_multicast (r : Receiver) : (reset c r).multicast = r.multicast ++ [defLoc c] := rfl
/-- The default locator is UDPv4 with an invalid address and port. -/
theorem defLoc_spec :
    (defLoc c).kind = c.kindUDPv4 ∧ (defLoc c).address = c.addressInvalid ∧ (defLoc c).port = c.portInvalid :=
  ⟨rfl, rfl, rfl⟩
/-- The reply lists grow by one on every reset. -/
theorem reset_lists_grow (r : Receiver) :
    (reset c r).unicast.length = r.unicast.length + 1 ∧ (reset c r).multicast.length = r.multicast.length + 1 := by
  simp [reset]

-- § processMsg

/-- `setFirstAddress` keeps the list length. -/
theorem setFirstAddress_length (a : List Nat) (l : List Locator) : (setFirstAddress a l).length = l.length := by
  cases l <;> rfl

/-- processMsg sets destGuidPrefix to the participant's prefix. -/
theorem processMsg_dest (r : Receiver) (p a d : List Nat) (n : Int) :
    (processMsg c r p a d n).destGuidPrefix = some p := rfl
/-- processMsg points the message at the received bytes. -/
theorem processMsg_buf (r : Receiver) (p a d : List Nat) (n : Int) : (processMsg c r p a d n).buf = d := rfl
/-- processMsg sets max_size to the received length. -/
theorem processMsg_max (r : Receiver) (p a d : List Nat) (n : Int) : (processMsg c r p a d n).maxSize = n := rfl
/-- processMsg sets w_pos to 0. -/
theorem processMsg_wPos (r : Receiver) (p a d : List Nat) (n : Int) : (processMsg c r p a d n).wPos = 0 := rfl
/-- After processMsg the unicast list is non-empty, so element 0 exists. -/
theorem processMsg_unicast_nonempty (r : Receiver) (p a d : List Nat) (n : Int) :
    (processMsg c r p a d n).unicast ≠ [] := by
  simp only [processMsg, reset]
  cases h : r.unicast <;> simp [setFirstAddress]

/-- processMsg sets the address of unicast reply locator 0. -/
theorem processMsg_first_address (r : Receiver) (p a d : List Nat) (n : Int) :
    ((processMsg c r p a d n).unicast.head? ).map Locator.address = some a := by
  simp only [processMsg, reset]
  cases h : r.unicast <;> simp [setFirstAddress]

/-- From a fresh receiver, processMsg leaves exactly one unicast locator, carrying the sender's address. -/
theorem processMsg_fresh_unicast (p a d : List Nat) (n : Int) :
    (processMsg c (Receiver.init c) p a d n).unicast = [{ defLoc c with address := a }] := rfl
/-- From a fresh receiver, processMsg leaves exactly one default multicast locator. -/
theorem processMsg_fresh_multicast (p a d : List Nat) (n : Int) :
    (processMsg c (Receiver.init c) p a d n).multicast = [defLoc c] := rfl

/-- Processing a sequence of messages. -/
def processAll (r : Receiver) : List (List Nat × List Nat × List Nat × Int) → Receiver
  | [] => r
  | (p, a, d, n) :: ms => processAll (processMsg c r p a d n) ms

/-- The reply lists accumulate: after k messages each list has grown by k. -/
theorem processAll_lengths (r : Receiver) (ms : List (List Nat × List Nat × List Nat × Int)) :
    (processAll c r ms).unicast.length = r.unicast.length + ms.length ∧
    (processAll c r ms).multicast.length = r.multicast.length + ms.length := by
  induction ms generalizing r with
  | nil => simp [processAll]
  | cons m ms ih =>
    obtain ⟨p, a, d, n⟩ := m
    obtain ⟨h1, h2⟩ := ih (processMsg c r p a d n)
    have hu : (processMsg c r p a d n).unicast.length = r.unicast.length + 1 := by
      simp [processMsg, reset, setFirstAddress_length]
    have hm : (processMsg c r p a d n).multicast.length = r.multicast.length + 1 := by
      simp [processMsg, reset]
    show (processAll c (processMsg c r p a d n) ms).unicast.length = _ ∧
      (processAll c (processMsg c r p a d n) ms).multicast.length = _
    rw [h1, h2, hu, hm]; simp; omega

end

-- § extractHeader

/-- The four octets 'R','T','P','S'. -/
def rtpsMagic : List Nat := ['R'.toNat, 'T'.toNat, 'P'.toNat, 'S'.toNat]

/-- 'R','T','P','S' are the octets 82, 84, 80, 83. -/
theorem rtpsMagic_values : rtpsMagic = [82, 84, 80, 83] := by decide

/-- Octets 0..3 are "RTPS". -/
def magicOk (buf : List Nat) : Bool := buf.take 4 == rtpsMagic

/-- `extractHeader`; `rest` is the header parsing after the magic check (not written in this commit). -/
def extractHeader (rest : List Nat → Bool) (buf : List Nat) : Bool :=
  if magicOk buf then rest buf else false

/-- extractHeader returns false unless the message starts with "RTPS". -/
theorem extractHeader_rejects (rest : List Nat → Bool) (buf : List Nat) (h : magicOk buf = false) :
    extractHeader rest buf = false := by
  simp [extractHeader, h]

/-- When the message starts with "RTPS", the result is that of the remaining header parsing. -/
theorem extractHeader_accepts (rest : List Nat → Bool) (buf : List Nat) (h : magicOk buf = true) :
    extractHeader rest buf = rest buf := by
  simp [extractHeader, h]

/-- Any message starting with "RTPS" passes the magic check. -/
theorem magicOk_of_prefix (tail : List Nat) : magicOk (rtpsMagic ++ tail) = true := by
  simp [magicOk, rtpsMagic]

/-- A buffer shorter than four octets is rejected. -/
theorem magic_short (buf : List Nat) (h : buf.length < 4) : magicOk buf = false := by
  cases hq : magicOk buf
  · rfl
  · exfalso
    have he : buf.take 4 = rtpsMagic := beq_iff_eq.mp hq
    have hl := congrArg List.length he
    simp [rtpsMagic] at hl
    omega


-- § Sentence theorems

/-- The receiver starts with default interpretation state and empty reply lists. -/
theorem sentence_summary_1 : (type_of% @init_version) ∧ (type_of% @init_lists) := ⟨@init_version, @init_lists⟩

/-- `processMsg` resets it and binds the destination prefix, the reply address and the received bytes. -/
theorem sentence_summary_2 : (type_of% @processMsg_dest) ∧ (type_of% @processMsg_first_address) ∧ (type_of% @processMsg_buf) := ⟨@processMsg_dest, @processMsg_first_address, @processMsg_buf⟩

/-- `extractHeader` rejects any message that does not start with the four octets "RTPS". -/
theorem sentence_summary_3 : (type_of% @extractHeader_rejects) ∧ (type_of% @magic_short) := ⟨@extractHeader_rejects, @magic_short⟩

/-- The constructor sets sourceVersion = PROTOCOLVERSION. -/
theorem sentence_semantics_1 : (type_of% @init_version) := @init_version

/-- The constructor sets sourceVendorId = VENDORID_UNKNOWN. -/
theorem sentence_semantics_2 : (type_of% @init_vendor) := @init_vendor

/-- The constructor sets sourceGuidPrefix = GUIDPREFIX_UNKNOWN. -/
theorem sentence_semantics_3 : (type_of% @init_sourceGuid) := @init_sourceGuid

/-- destGuidPrefix is left uninitialized. -/
theorem sentence_semantics_4 : (type_of% @init_dest) := @init_dest

/-- The constructor sets haveTimestamp = false. -/
theorem sentence_semantics_5 : (type_of% @init_haveTimestamp) := @init_haveTimestamp

/-- The constructor sets timestamp = TIME_INVALID. -/
theorem sentence_semantics_6 : (type_of% @init_timestamp) := @init_timestamp

/-- The constructor empties both reply locator lists. -/
theorem sentence_semantics_7 : (type_of% @init_lists) := @init_lists

/-- `reset()` only builds a temporary `MessageReceiver()`, so none of this object's fields is restored. -/
theorem sentence_semantics_8 : (type_of% @reset_keeps) := @reset_keeps

/-- `reset()` appends one default locator to the unicast list. -/
theorem sentence_semantics_9 : (type_of% @reset_unicast) := @reset_unicast

/-- `reset()` appends one default locator to the multicast list. -/
theorem sentence_semantics_10 : (type_of% @reset_multicast) := @reset_multicast

/-- The default locator is UDPv4 with an invalid address and an invalid port. -/
theorem sentence_semantics_11 : (type_of% @defLoc_spec) := @defLoc_spec

/-- So the lists grow by one on every call (moonds must clear them instead). -/
theorem sentence_semantics_12 : (type_of% @reset_lists_grow) ∧ (type_of% @processAll_lengths) := ⟨@reset_lists_grow, @processAll_lengths⟩

/-- `processMsg` sets destGuidPrefix to the participant's prefix. -/
theorem sentence_semantics_13 : (type_of% @processMsg_dest) := @processMsg_dest

/-- `processMsg` sets the address of unicast reply locator 0, which exists after reset. -/
theorem sentence_semantics_14 : (type_of% @processMsg_unicast_nonempty) ∧ (type_of% @processMsg_first_address) := ⟨@processMsg_unicast_nonempty, @processMsg_first_address⟩

/-- From a fresh receiver, one unicast locator (with that address) and one multicast locator remain. -/
theorem sentence_semantics_15 : (type_of% @processMsg_fresh_unicast) ∧ (type_of% @processMsg_fresh_multicast) := ⟨@processMsg_fresh_unicast, @processMsg_fresh_multicast⟩

/-- `processMsg` points the message at the received bytes. -/
theorem sentence_semantics_16 : (type_of% @processMsg_buf) := @processMsg_buf

/-- … with max_size = length. -/
theorem sentence_semantics_17 : (type_of% @processMsg_max) := @processMsg_max

/-- … and w_pos = 0. -/
theorem sentence_semantics_18 : (type_of% @processMsg_wPos) := @processMsg_wPos

/-- (The source assigns a pointer to an array and has an empty `if()`: it does not compile as written; the model takes the evident intent.) -/
theorem sentence_semantics_19 : (type_of% @setFirstAddress_length) := @setFirstAddress_length

/-- 'R','T','P','S' are the octets 82, 84, 80, 83. -/
theorem sentence_semantics_20 : (type_of% @rtpsMagic_values) := @rtpsMagic_values

/-- `extractHeader` returns false unless octets 0..3 are "RTPS". -/
theorem sentence_semantics_21 : (type_of% @extractHeader_rejects) := @extractHeader_rejects

/-- Any message starting with "RTPS" passes the check. -/
theorem sentence_semantics_22 : (type_of% @magicOk_of_prefix) := @magicOk_of_prefix

/-- What follows the check is unwritten in this commit (a parameter). -/
theorem sentence_semantics_23 : (type_of% @extractHeader_accepts) := @extractHeader_accepts

/-- A buffer shorter than four octets is rejected (the source reads out of bounds). -/
theorem sentence_semantics_24 : (type_of% @magic_short) := @magic_short

/-- constructor: sourceVersion := PROTOCOLVERSION. -/
theorem sentence_statement_1 : (type_of% @init_version) := @init_version

/-- constructor: sourceVendorId := VENDORID_UNKNOWN. -/
theorem sentence_statement_2 : (type_of% @init_vendor) := @init_vendor

/-- constructor: sourceGuidPrefix := GUIDPREFIX_UNKNOWN (written twice; destGuidPrefix never set). -/
theorem sentence_statement_3 : (type_of% @init_sourceGuid) ∧ (type_of% @init_dest) := ⟨@init_sourceGuid, @init_dest⟩

/-- constructor: haveTimestamp := false. -/
theorem sentence_statement_4 : (type_of% @init_haveTimestamp) := @init_haveTimestamp

/-- constructor: timestamp := TIME_INVALID. -/
theorem sentence_statement_5 : (type_of% @init_timestamp) := @init_timestamp

/-- constructor: both locator lists cleared. -/
theorem sentence_statement_6 : (type_of% @init_lists) := @init_lists

/-- reset: a temporary receiver is built, changing nothing. -/
theorem sentence_statement_7 : (type_of% @reset_keeps) := @reset_keeps

/-- reset: a locator of kind UDPv4 with invalid address and port is built. -/
theorem sentence_statement_8 : (type_of% @defLoc_spec) := @defLoc_spec

/-- reset: it is pushed onto the unicast list. -/
theorem sentence_statement_9 : (type_of% @reset_unicast) := @reset_unicast

/-- reset: it is pushed onto the multicast list. -/
theorem sentence_statement_10 : (type_of% @reset_multicast) ∧ (type_of% @reset_lists_grow) := ⟨@reset_multicast, @reset_lists_grow⟩

/-- processMsg: reset is called. -/
theorem sentence_statement_11 : (type_of% @processAll_lengths) := @processAll_lengths

/-- processMsg: destGuidPrefix := the participant's prefix. -/
theorem sentence_statement_12 : (type_of% @processMsg_dest) := @processMsg_dest

/-- processMsg: unicast locator 0 gets the sender's address. -/
theorem sentence_statement_13 : (type_of% @processMsg_unicast_nonempty) ∧ (type_of% @processMsg_first_address) ∧ (type_of% @setFirstAddress_length) := ⟨@processMsg_unicast_nonempty, @processMsg_first_address, @setFirstAddress_length⟩

/-- processMsg: the buffer is the received data. -/
theorem sentence_statement_14 : (type_of% @processMsg_buf) := @processMsg_buf

/-- processMsg: max_size := length. -/
theorem sentence_statement_15 : (type_of% @processMsg_max) := @processMsg_max

/-- processMsg: w_pos := 0. -/
theorem sentence_statement_16 : (type_of% @processMsg_wPos) := @processMsg_wPos

/-- extractHeader: octets 0..3 other than 'R','T','P','S' -/
theorem sentence_statement_17 : (type_of% @rtpsMagic_values) ∧ (type_of% @extractHeader_rejects) ∧ (type_of% @magic_short) := ⟨@rtpsMagic_values, @extractHeader_rejects, @magic_short⟩

/-- extractHeader: otherwise the unwritten remainder decides. -/
theorem sentence_statement_18 : (type_of% @extractHeader_accepts) ∧ (type_of% @magicOk_of_prefix) := ⟨@extractHeader_accepts, @magicOk_of_prefix⟩

end MoonDDS.MessageReceiver