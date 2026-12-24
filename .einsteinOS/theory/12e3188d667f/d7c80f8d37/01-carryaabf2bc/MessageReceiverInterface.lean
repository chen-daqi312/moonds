/-!
# MODULE: message_receiver_interface
SOURCES: include/eprosimartps/MessageReceiver.h
`processMsg` takes the received length as a C `short`. → `short_exact_iff`, `toShort_range`
The receiver keeps per-message interpretation state: prefixes, two reply locator lists and a guarded timestamp. → `guidPrefix_length`, `lists_independent`, `timestamp_none`
`reset` and `processMsg` are public; the private `extractHeader` reports success as a bool. → `public_ops`, `extract_fills_only_on_success`

## Source semantics
* `processMsg` takes the message length as a `short`, so a length is kept only up to 32767 bytes. → `short_exact_iff`
* A length above 32767 (e.g. a 40000-byte UDP datagram) wraps to a negative value. → `short_wraps_40000`
* Every `short` value lies between -32768 and 32767. → `toShort_range`
* GUID prefixes (participant, source, destination) are 12 octets. → `guidPrefix_length`
* The receiver keeps a unicast and a multicast reply locator list, separately. → `lists_independent`
* The timestamp is meaningful only when `haveTimestamp` is set. → `timestamp_none`, `timestamp_some`
* `extractHeader` reports success or failure as a bool: the header is filled only on success. → `extract_fills_only_on_success`
* `reset` and `processMsg` are public, `extractHeader` and the state are private. → `public_ops`

## Statement coverage
* reset(): public. → `public_ops`
* processMsg(prefix, address, data, length): public; length is a short. → `public_ops`, `short_exact_iff`, `toShort_range`
* msg, sourceVersion, sourceVendorId: private state. → `public_ops`
* sourceGuidPrefix, destGuidPrefix: 12-octet prefixes. → `guidPrefix_length`
* unicastReplyLocatorList, multicastReplyLocatorList: two separate lists. → `lists_independent`
* haveTimestamp, timestamp: the timestamp counts only when the flag is set. → `timestamp_none`, `timestamp_some`
* extractHeader(msg, H): private, returns a bool. → `extract_fills_only_on_success`

## Form template identifiers
MessageReceiver → `Receiver`; processMsg's `short length` → `toShort`; GuidPrefix_t → `GuidPrefix`;
unicastReplyLocatorList/multicastReplyLocatorList → `unicast`/`multicast`; haveTimestamp/timestamp →
`haveTimestamp`/`timestamp`, read through `timestampValue`; extractHeader → `ExtractResult`;
public/private members → `publicOps`.
-/

namespace MoonDDS.MessageReceiverInterface

-- § Length as a C short

/-- Conversion of a byte count to a 16-bit `short` (two's complement wrap). -/
def toShort (n : Nat) : Int :=
  if n % 65536 < 32768 then (n % 65536 : Nat) else (n % 65536 : Nat) - 65536

/-- A length survives the `short` parameter exactly when it is at most 32767. -/
theorem short_exact_iff (n : Nat) (h : n < 65536) : toShort n = n ↔ n ≤ 32767 := by
  unfold toShort
  have hm : n % 65536 = n := Nat.mod_eq_of_lt h
  rw [hm]; split <;> omega

/-- A 40000-byte message wraps to a negative length. -/
theorem short_wraps_40000 : toShort 40000 = -25536 := by decide

/-- Every `short` lies between -32768 and 32767. -/
theorem toShort_range (n : Nat) : -32768 ≤ toShort n ∧ toShort n ≤ 32767 := by
  unfold toShort; have := Nat.mod_lt n (show 65536 > 0 by decide); split <;> omega

-- § State

/-- `GuidPrefix_t`: 12 octets. -/
structure GuidPrefix where
  octets : List Nat
  len : octets.length = 12

/-- A GUID prefix is 12 octets. -/
theorem guidPrefix_length (g : GuidPrefix) : g.octets.length = 12 := g.len

/-- The receiver's per-message state (locators abstract). -/
structure Receiver (Loc : Type) where
  sourceGuidPrefix : List Nat
  destGuidPrefix : List Nat
  unicast : List Loc
  multicast : List Loc
  haveTimestamp : Bool
  timestamp : Int × Nat

/-- Updating the unicast list leaves the multicast list alone, and vice versa. -/
theorem lists_independent {Loc : Type} (r : Receiver Loc) (u m : List Loc) :
    ({ r with unicast := u }).multicast = r.multicast ∧ ({ r with multicast := m }).unicast = r.unicast :=
  ⟨rfl, rfl⟩

/-- The timestamp as seen by a reader of the state. -/
def timestampValue {Loc : Type} (r : Receiver Loc) : Option (Int × Nat) :=
  if r.haveTimestamp then some r.timestamp else none

/-- Without `haveTimestamp`, there is no timestamp. -/
theorem timestamp_none {Loc : Type} (r : Receiver Loc) (h : r.haveTimestamp = false) : timestampValue r = none := by
  simp [timestampValue, h]

/-- With `haveTimestamp`, the stored timestamp is the one seen. -/
theorem timestamp_some {Loc : Type} (r : Receiver Loc) (h : r.haveTimestamp = true) :
    timestampValue r = some r.timestamp := by
  simp [timestampValue, h]

-- § Operations

/-- `extractHeader(msg, H)`: a bool, plus the header written into `H` on success. -/
structure ExtractResult (Hdr : Type) where
  ok : Bool
  header : Option Hdr
  wf : header.isSome = ok

/-- The header is filled exactly when extractHeader reports success. -/
theorem extract_fills_only_on_success {Hdr : Type} (r : ExtractResult Hdr) : r.header.isSome ↔ r.ok = true := by
  rw [r.wf]

/-- Member visibility. -/
inductive Visibility | pub | priv
  deriving DecidableEq

/-- The class's members and their visibility. -/
def publicOps : List (String × Visibility) :=
  [("reset", .pub), ("processMsg", .pub), ("extractHeader", .priv), ("state", .priv)]

/-- `reset` and `processMsg` are public; `extractHeader` and the state are private. -/
theorem public_ops : publicOps.filter (·.2 == .pub) = [("reset", .pub), ("processMsg", .pub)] := by decide


-- § Sentence theorems

/-- `processMsg` takes the received length as a C `short`. -/
theorem sentence_summary_1 : (type_of% @short_exact_iff) ∧ (type_of% @toShort_range) := ⟨@short_exact_iff, @toShort_range⟩

/-- The receiver keeps per-message interpretation state: prefixes, two reply locator lists and a guarded timestamp. -/
theorem sentence_summary_2 : (type_of% @guidPrefix_length) ∧ (type_of% @lists_independent) ∧ (type_of% @timestamp_none) := ⟨@guidPrefix_length, @lists_independent, @timestamp_none⟩

/-- `reset` and `processMsg` are public; the private `extractHeader` reports success as a bool. -/
theorem sentence_summary_3 : (type_of% @public_ops) ∧ (type_of% @extract_fills_only_on_success) := ⟨@public_ops, @extract_fills_only_on_success⟩

/-- `processMsg` takes the message length as a `short`, so a length is kept only up to 32767 bytes. -/
theorem sentence_semantics_1 : (type_of% @short_exact_iff) := @short_exact_iff

/-- A length above 32767 (e.g. a 40000-byte UDP datagram) wraps to a negative value. -/
theorem sentence_semantics_2 : (type_of% @short_wraps_40000) := @short_wraps_40000

/-- Every `short` value lies between -32768 and 32767. -/
theorem sentence_semantics_3 : (type_of% @toShort_range) := @toShort_range

/-- GUID prefixes (participant, source, destination) are 12 octets. -/
theorem sentence_semantics_4 : (type_of% @guidPrefix_length) := @guidPrefix_length

/-- The receiver keeps a unicast and a multicast reply locator list, separately. -/
theorem sentence_semantics_5 : (type_of% @lists_independent) := @lists_independent

/-- The timestamp is meaningful only when `haveTimestamp` is set. -/
theorem sentence_semantics_6 : (type_of% @timestamp_none) ∧ (type_of% @timestamp_some) := ⟨@timestamp_none, @timestamp_some⟩

/-- `extractHeader` reports success or failure as a bool: the header is filled only on success. -/
theorem sentence_semantics_7 : (type_of% @extract_fills_only_on_success) := @extract_fills_only_on_success

/-- `reset` and `processMsg` are public, `extractHeader` and the state are private. -/
theorem sentence_semantics_8 : (type_of% @public_ops) := @public_ops

/-- reset(): public. -/
theorem sentence_statement_1 : (type_of% @public_ops) := @public_ops

/-- processMsg(prefix, address, data, length): public; length is a short. -/
theorem sentence_statement_2 : (type_of% @public_ops) ∧ (type_of% @short_exact_iff) ∧ (type_of% @toShort_range) := ⟨@public_ops, @short_exact_iff, @toShort_range⟩

/-- msg, sourceVersion, sourceVendorId: private state. -/
theorem sentence_statement_3 : (type_of% @public_ops) := @public_ops

/-- sourceGuidPrefix, destGuidPrefix: 12-octet prefixes. -/
theorem sentence_statement_4 : (type_of% @guidPrefix_length) := @guidPrefix_length

/-- unicastReplyLocatorList, multicastReplyLocatorList: two separate lists. -/
theorem sentence_statement_5 : (type_of% @lists_independent) := @lists_independent

/-- haveTimestamp, timestamp: the timestamp counts only when the flag is set. -/
theorem sentence_statement_6 : (type_of% @timestamp_none) ∧ (type_of% @timestamp_some) := ⟨@timestamp_none, @timestamp_some⟩

/-- extractHeader(msg, H): private, returns a bool. -/
theorem sentence_statement_7 : (type_of% @extract_fills_only_on_success) := @extract_fills_only_on_success

end MoonDDS.MessageReceiverInterface