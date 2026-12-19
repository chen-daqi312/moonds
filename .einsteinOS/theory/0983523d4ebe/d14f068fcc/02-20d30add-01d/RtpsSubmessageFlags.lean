/-!
# MODULE: rtps_submessage_flags
SOURCES: include/eprosimartps/rtps_messages.h
`SubmessageHeader_t` with its eight flags packed into one octet, the flag positions of
each submessage, and the content contracts of the four submessage structures
`SubmsgData_t`, `SubmsgHeartbeat_t`, `SubmsgAcknack_t`, `SubmsgGap_t`.

## Source semantics
Each sentence is followed by the theorem(s) proving it.
1. A submessage header is a kind id, a 16-bit length and 8 flags.
   [subHeader_fields, subHeader_valid_iff]
2. The 8 flags pack into one octet, flag i at bit i. [pack_lt_256, pack_bit]
3. Packing and unpacking are inverse. [unpack_pack, pack_unpack_all, pack_unpack]
4. Every submessage carries the endianness flag at bit 0.
   [all_have_E, eFlag_bit0, data_eflag, heartbeat_eflag, acknack_eflag, gap_eflag]
5. DATA also has inlineQos (bit 1), data (bit 2), key (bit 3); HEARTBEAT final (bit 1)
   and liveliness (bit 2); ACKNACK final (bit 1); GAP only E.
   [data_flag_positions, heartbeat_flag_positions, acknack_flag_positions, gap_flag_positions]
6. Within one submessage the flag positions are distinct and inside the octet.
   [data_bits_ok, heartbeat_bits_ok, acknack_bits_ok, gap_bits_ok]
7. Each of the four submessages addresses a reader and a writer entity, as independent
   fields. [data_rw, heartbeat_rw, acknack_rw, gap_rw]
8. A HEARTBEAT announces the range [firstSN, lastSN]: one sample when they are equal,
   none when lastSN = firstSN − 1, and the count is carried unchanged.
   [heartbeat_single, heartbeat_empty, heartbeat_announces_iff]
9. An ACKNACK reports the reader's state as a sequence-number set: a valid set
   (numBits ≤ 256, offsets < numBits) contains only numbers in [base, base+numBits).
   [snset_contains_range, acknack_requested_range]
10. A GAP marks irrelevant every number from gapStart up to (excluding) the gap list
    base, plus the members of the gap list. [gap_start_irrelevant, gap_list_irrelevant]
11. A DATA carries writerSN, an inline QoS list and a serialized payload; the QoS flag is
    set iff the list is non-empty and the data/key flags iff a payload is present, when the
    flags are derived from the contents. [data_flags_consistent]
12. A sequence number is (high, low) with value high·2³² + low.
    [seqnum_value, seqnum_high_mono, seqnum_low_mono]

## Form template identifiers
* `SubmessageHeader_t` → `SubHeader`; `SubmessageFlag flags[8]` → `Flags8`
* pack / unpack of the flags octet → `Flags8.pack` / `Flags8.unpack`
* `SubmsgData_t`/`SubmsgHeartbeat_t`/`SubmsgAcknack_t`/`SubmsgGap_t` →
  `DataSub`/`HeartbeatSub`/`AckNackSub`/`GapSub`
* `SequenceNumber_t` → `SeqNum`; `SequenceNumberSet_t` → `SeqNumSet`; `Parameter_t` → `Parameter`
* `EntityId_t` → `EntityId`
-/

namespace Moonds.Rtps.Flags

-- § flags octet

/-- `SubmessageFlag flags[8]`. -/
structure Flags8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq, Repr

/-- Flag `i` contributes bit `i` of the flags octet. -/
def Flags8.pack (f : Flags8) : Nat :=
  f.b0.toNat + 2 * f.b1.toNat + 4 * f.b2.toNat + 8 * f.b3.toNat +
  16 * f.b4.toNat + 32 * f.b5.toNat + 64 * f.b6.toNat + 128 * f.b7.toNat

/-- Bit `i` of an octet. -/
def bit (n i : Nat) : Bool := n / 2 ^ i % 2 == 1

/-- Unpack an octet into the eight flags. -/
def Flags8.unpack (n : Nat) : Flags8 :=
  ⟨bit n 0, bit n 1, bit n 2, bit n 3, bit n 4, bit n 5, bit n 6, bit n 7⟩

/-- Flag `i` of a flag array. -/
def Flags8.get (f : Flags8) : Nat → Bool
  | 0 => f.b0 | 1 => f.b1 | 2 => f.b2 | 3 => f.b3
  | 4 => f.b4 | 5 => f.b5 | 6 => f.b6 | 7 => f.b7 | _ => false

/-- The packed flags fit in one octet. -/
theorem pack_lt_256 (f : Flags8) : f.pack < 256 := by
  cases f with
  | mk a b c d e g h i =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases h <;>
      cases i <;> decide

/-- Unpacking a packed flag array gives it back. -/
theorem unpack_pack (f : Flags8) : Flags8.unpack f.pack = f := by
  cases f with
  | mk a b c d e g h i =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases h <;>
      cases i <;> decide

/-- Flag `i` sits at bit `i` of the packed octet. -/
theorem pack_bit (f : Flags8) (i : Nat) (hi : i < 8) : bit f.pack i = f.get i := by
  have h := unpack_pack f
  match i, hi with
  | 0, _ => exact congrArg Flags8.b0 h
  | 1, _ => exact congrArg Flags8.b1 h
  | 2, _ => exact congrArg Flags8.b2 h
  | 3, _ => exact congrArg Flags8.b3 h
  | 4, _ => exact congrArg Flags8.b4 h
  | 5, _ => exact congrArg Flags8.b5 h
  | 6, _ => exact congrArg Flags8.b6 h
  | 7, _ => exact congrArg Flags8.b7 h

/-- Exhaustive check over all 256 octets: pack ∘ unpack is the identity. -/
theorem pack_unpack_all :
    (List.range 256).all (fun n => (Flags8.unpack n).pack == n) = true := by
  set_option maxRecDepth 100000 in decide

/-- Packing the flags of any octet gives the octet back. -/
theorem pack_unpack (n : Nat) (h : n < 256) : (Flags8.unpack n).pack = n := by
  have := List.all_eq_true.mp pack_unpack_all n (List.mem_range.mpr h)
  simpa using this

-- § submessage header

/-- `SubmessageHeader_t`: kind id, length, flags. -/
structure SubHeader where
  kindId : Nat
  length : Nat
  flags : Flags8
  deriving Repr

/-- A header is exactly its kind id, length and flags. -/
theorem subHeader_fields (h : SubHeader) : h = ⟨h.kindId, h.length, h.flags⟩ := rfl

/-- `unsigned short submessageLength`: valid when the length fits in 16 bits. -/
def SubHeader.valid (h : SubHeader) : Prop := h.length < 2 ^ 16

/-- A header is valid iff its length is at most 65535. -/
theorem subHeader_valid_iff (h : SubHeader) : h.valid ↔ h.length ≤ 65535 := by
  unfold SubHeader.valid; constructor <;> intro hh <;> simp at * <;> omega

/-- The E flag of a submessage header. -/
def SubHeader.eFlag (h : SubHeader) : Bool := h.flags.b0

/-- The E flag is bit 0 of the packed flags octet. -/
theorem eFlag_bit0 (h : SubHeader) : bit h.flags.pack 0 = h.eFlag :=
  pack_bit h.flags 0 (by decide)

-- § flag positions

/-- DATA flags: E, inlineQos, data, key. -/
def dataFlagBits : List Nat := [0, 1, 2, 3]
/-- HEARTBEAT flags: E, final, liveliness. -/
def heartbeatFlagBits : List Nat := [0, 1, 2]
/-- ACKNACK flags: E, final. -/
def acknackFlagBits : List Nat := [0, 1]
/-- GAP flags: E only. -/
def gapFlagBits : List Nat := [0]

/-- Every submessage carries the endianness flag at bit 0. -/
theorem all_have_E :
    dataFlagBits.head? = some 0 ∧ heartbeatFlagBits.head? = some 0 ∧
    acknackFlagBits.head? = some 0 ∧ gapFlagBits.head? = some 0 := by decide

/-- DATA flags octet from its four booleans. -/
def dataFlags (e q d k : Bool) : Flags8 := ⟨e, q, d, k, false, false, false, false⟩
/-- HEARTBEAT flags octet. -/
def heartbeatFlags (e f l : Bool) : Flags8 := ⟨e, f, l, false, false, false, false, false⟩
/-- ACKNACK flags octet. -/
def acknackFlags (e f : Bool) : Flags8 := ⟨e, f, false, false, false, false, false, false⟩
/-- GAP flags octet. -/
def gapFlags (e : Bool) : Flags8 := ⟨e, false, false, false, false, false, false, false⟩

/-- DATA: E bit 0, inlineQos bit 1, data bit 2, key bit 3, nothing above. -/
theorem data_flag_positions (e q d k : Bool) :
    (dataFlags e q d k).pack = e.toNat + 2 * q.toNat + 4 * d.toNat + 8 * k.toNat := by
  simp [dataFlags, Flags8.pack]

/-- HEARTBEAT: E bit 0, final bit 1, liveliness bit 2. -/
theorem heartbeat_flag_positions (e f l : Bool) :
    (heartbeatFlags e f l).pack = e.toNat + 2 * f.toNat + 4 * l.toNat := by
  simp [heartbeatFlags, Flags8.pack]

/-- ACKNACK: E bit 0, final bit 1. -/
theorem acknack_flag_positions (e f : Bool) :
    (acknackFlags e f).pack = e.toNat + 2 * f.toNat := by
  simp [acknackFlags, Flags8.pack]

/-- GAP: only E at bit 0. -/
theorem gap_flag_positions (e : Bool) : (gapFlags e).pack = e.toNat := by
  cases e <;> rfl

/-- DATA flag positions are distinct and within the octet. -/
theorem data_bits_ok : dataFlagBits.Nodup ∧ ∀ i ∈ dataFlagBits, i < 8 := by decide
/-- HEARTBEAT flag positions are distinct and within the octet. -/
theorem heartbeat_bits_ok : heartbeatFlagBits.Nodup ∧ ∀ i ∈ heartbeatFlagBits, i < 8 := by
  decide
/-- ACKNACK flag positions are distinct and within the octet. -/
theorem acknack_bits_ok : acknackFlagBits.Nodup ∧ ∀ i ∈ acknackFlagBits, i < 8 := by decide
/-- GAP flag positions are distinct and within the octet. -/
theorem gap_bits_ok : gapFlagBits.Nodup ∧ ∀ i ∈ gapFlagBits, i < 8 := by decide

-- § sequence numbers

/-- `EntityId_t`: four octets. -/
abbrev EntityId := Nat × Nat × Nat × Nat

/-- `SequenceNumber_t`. -/
structure SeqNum where
  high : Int
  low : Nat
  deriving DecidableEq, Repr

/-- Value of a sequence number. -/
def SeqNum.value (s : SeqNum) : Int := s.high * 2 ^ 32 + s.low

/-- The value is high·2³² + low. -/
theorem seqnum_value (h : Int) (l : Nat) : (SeqNum.value ⟨h, l⟩) = h * 4294967296 + l := by
  simp [SeqNum.value]

/-- For a fixed low word, a larger high word gives a larger value. -/
theorem seqnum_high_mono (a b : Int) (l : Nat) (h : a < b) :
    (SeqNum.value ⟨a, l⟩) < SeqNum.value ⟨b, l⟩ := by
  simp only [SeqNum.value]; omega

/-- For a fixed high word, a larger low word gives a larger value. -/
theorem seqnum_low_mono (h : Int) (a b : Nat) (hab : a < b) :
    (SeqNum.value ⟨h, a⟩) < SeqNum.value ⟨h, b⟩ := by
  simp only [SeqNum.value]; omega

/-- `SequenceNumberSet_t`: base, bitmap width, member offsets. -/
structure SeqNumSet where
  base : SeqNum
  numBits : Nat
  members : List Nat
  deriving Repr

/-- A set is valid when the bitmap has at most 256 bits and offsets are inside it. -/
def SeqNumSet.valid (s : SeqNumSet) : Prop := s.numBits ≤ 256 ∧ ∀ m ∈ s.members, m < s.numBits

/-- Membership of a sequence-number value. -/
def SeqNumSet.contains (s : SeqNumSet) (v : Int) : Prop := ∃ m ∈ s.members, v = s.base.value + m

/-- A valid set contains only numbers in [base, base + numBits). -/
theorem snset_contains_range (s : SeqNumSet) (hv : s.valid) (v : Int) (hc : s.contains v) :
    s.base.value ≤ v ∧ v < s.base.value + s.numBits := by
  obtain ⟨m, hm, rfl⟩ := hc
  have := hv.2 m hm
  omega

-- § submessage structures

/-- `Parameter_t`. -/
structure Parameter where
  pid : Nat
  value : List Nat
  deriving Repr

/-- `SubmsgData_t`. -/
structure DataSub where
  hdr : SubHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : SeqNum
  inlineQos : List Parameter
  serializedPayload : List Nat

/-- `SubmsgHeartbeat_t`. -/
structure HeartbeatSub where
  hdr : SubHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SeqNum
  lastSN : SeqNum
  count : Nat

/-- `SubmsgAcknack_t`. -/
structure AckNackSub where
  hdr : SubHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SeqNumSet
  count : Nat

/-- `SubmsgGap_t`. -/
structure GapSub where
  hdr : SubHeader
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SeqNum
  gapList : SeqNumSet

/-- DATA flags octet from the structure's booleans. -/
def DataSub.flags (s : DataSub) : Flags8 :=
  dataFlags s.endiannessFlag s.inlineQosFlag s.dataFlag s.keyFlag
/-- HEARTBEAT flags octet. -/
def HeartbeatSub.flags (s : HeartbeatSub) : Flags8 :=
  heartbeatFlags s.endiannessFlag s.finalFlag s.livelinessFlag
/-- ACKNACK flags octet. -/
def AckNackSub.flags (s : AckNackSub) : Flags8 := acknackFlags s.endiannessFlag s.finalFlag
/-- GAP flags octet. -/
def GapSub.flags (s : GapSub) : Flags8 := gapFlags s.endiannessFlag

/-- DATA: bit 0 of the flags octet is the endianness flag. -/
theorem data_eflag (s : DataSub) : bit s.flags.pack 0 = s.endiannessFlag :=
  pack_bit _ 0 (by decide)
/-- HEARTBEAT: bit 0 of the flags octet is the endianness flag. -/
theorem heartbeat_eflag (s : HeartbeatSub) : bit s.flags.pack 0 = s.endiannessFlag :=
  pack_bit _ 0 (by decide)
/-- ACKNACK: bit 0 of the flags octet is the endianness flag. -/
theorem acknack_eflag (s : AckNackSub) : bit s.flags.pack 0 = s.endiannessFlag :=
  pack_bit _ 0 (by decide)
/-- GAP: bit 0 of the flags octet is the endianness flag. -/
theorem gap_eflag (s : GapSub) : bit s.flags.pack 0 = s.endiannessFlag :=
  pack_bit _ 0 (by decide)

/-- DATA addresses a reader and a writer independently. -/
theorem data_rw (s : DataSub) (r w : EntityId) :
    ({ s with readerId := r }).writerId = s.writerId ∧
    ({ s with writerId := w }).readerId = s.readerId := ⟨rfl, rfl⟩
/-- HEARTBEAT addresses a reader and a writer independently. -/
theorem heartbeat_rw (s : HeartbeatSub) (r w : EntityId) :
    ({ s with readerId := r }).writerId = s.writerId ∧
    ({ s with writerId := w }).readerId = s.readerId := ⟨rfl, rfl⟩
/-- ACKNACK addresses a reader and a writer independently. -/
theorem acknack_rw (s : AckNackSub) (r w : EntityId) :
    ({ s with readerId := r }).writerId = s.writerId ∧
    ({ s with writerId := w }).readerId = s.readerId := ⟨rfl, rfl⟩
/-- GAP addresses a reader and a writer independently. -/
theorem gap_rw (s : GapSub) (r w : EntityId) :
    ({ s with readerId := r }).writerId = s.writerId ∧
    ({ s with writerId := w }).readerId = s.readerId := ⟨rfl, rfl⟩

-- § HEARTBEAT

/-- Number of samples a heartbeat announces. -/
def HeartbeatSub.rangeSize (s : HeartbeatSub) : Int := s.lastSN.value - s.firstSN.value + 1

/-- Whether a heartbeat announces a given sequence number. -/
def HeartbeatSub.announces (s : HeartbeatSub) (v : Int) : Prop :=
  s.firstSN.value ≤ v ∧ v ≤ s.lastSN.value

/-- firstSN = lastSN announces exactly one sample. -/
theorem heartbeat_single (s : HeartbeatSub) (h : s.firstSN = s.lastSN) : s.rangeSize = 1 := by
  simp [HeartbeatSub.rangeSize, h]

/-- lastSN = firstSN − 1 announces nothing. -/
theorem heartbeat_empty (s : HeartbeatSub) (h : s.lastSN.value = s.firstSN.value - 1) :
    s.rangeSize = 0 ∧ ∀ v, ¬ s.announces v := by
  refine ⟨by simp only [HeartbeatSub.rangeSize, h]; omega, ?_⟩
  intro v ⟨h1, h2⟩; omega

/-- A number is announced iff it lies in [firstSN, lastSN]; the count does not affect it. -/
theorem heartbeat_announces_iff (s : HeartbeatSub) (c : Nat) (v : Int) :
    ({ s with count := c }).announces v ↔ s.firstSN.value ≤ v ∧ v ≤ s.lastSN.value :=
  Iff.rfl

-- § ACKNACK

/-- Numbers the reader reports through its SN-set state. -/
def AckNackSub.requested (s : AckNackSub) (v : Int) : Prop := s.readerSNState.contains v

/-- With a valid state, everything requested is in [base, base + numBits). -/
theorem acknack_requested_range (s : AckNackSub) (hv : s.readerSNState.valid) (v : Int)
    (h : s.requested v) :
    s.readerSNState.base.value ≤ v ∧ v < s.readerSNState.base.value + s.readerSNState.numBits :=
  snset_contains_range _ hv v h

-- § GAP

/-- Numbers a GAP marks irrelevant. -/
def GapSub.irrelevant (s : GapSub) (v : Int) : Prop :=
  (s.gapStart.value ≤ v ∧ v < s.gapList.base.value) ∨ s.gapList.contains v

/-- gapStart itself is irrelevant when it precedes the list base. -/
theorem gap_start_irrelevant (s : GapSub) (h : s.gapStart.value < s.gapList.base.value) :
    s.irrelevant s.gapStart.value := Or.inl ⟨Int.le_refl _, h⟩

/-- Every member of the gap list is irrelevant. -/
theorem gap_list_irrelevant (s : GapSub) (v : Int) (h : s.gapList.contains v) :
    s.irrelevant v := Or.inr h

-- § DATA

/-- DATA flags derived from the contents: Q iff QoS present, D iff payload present. -/
def DataSub.consistent (s : DataSub) : Prop :=
  (s.inlineQosFlag = !s.inlineQos.isEmpty) ∧
  ((s.dataFlag || s.keyFlag) = !s.serializedPayload.isEmpty)

/-- Setting the flags from the contents makes the DATA consistent, and it still carries
    its writerSN, QoS list and payload unchanged. -/
theorem data_flags_consistent (s : DataSub) :
    let t := { s with inlineQosFlag := !s.inlineQos.isEmpty,
                      dataFlag := !s.serializedPayload.isEmpty, keyFlag := false }
    t.consistent ∧ t.writerSN = s.writerSN ∧ t.inlineQos = s.inlineQos ∧
      t.serializedPayload = s.serializedPayload := by
  simp [DataSub.consistent]

end Moonds.Rtps.Flags
