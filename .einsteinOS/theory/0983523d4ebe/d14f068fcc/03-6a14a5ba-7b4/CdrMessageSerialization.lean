/-!
# MODULE: cdr_message_serialization
SOURCES: src/cpp/CDRMessageCreator.cpp
Serialization of RTPS wire messages into a bounded byte buffer: buffer (re)initialisation,
raw byte appends with overflow detection, endianness-aware fixed-width integers, and the
RTPS message header, submessage header, EntityId, Parameter, SequenceNumber and
SequenceNumberSet encoders. The submessage encoders included at the end of the source file
(DataMsg, HeartbeatMsg, AckNackMsg, GapMsg) belong to other modules.

## Source semantics
1. DEFAULT_ENDIAN is little-endian when `__LITTLE_ENDIAN__` is defined, big-endian when only
   `__BIG_ENDIAN__` is defined, and little-endian when neither macro is defined.
2. Initialising a message discards its previous content: the write position becomes 0, the
   capacity becomes the requested size (RTPSMESSAGE_MAX_SIZE for the default overload), and the
   message endianness is left unchanged.
3. Appending raw bytes fails (ERR_CDRMESSAGE_BUFFER_FULL) exactly when `w_pos + length` exceeds
   `max_size`; on success the bytes land right after the previously written bytes, which are
   unchanged, and `w_pos` grows by `length`.
4. A successful append never leaves `w_pos` above `max_size`.
5. A reversed append writes byte `length-1-i` of the source at offset `i`, and fails under the
   same condition as a plain append.
6. Appending one message to another copies exactly the `w_pos` written bytes of the second.
7. Appending octets one by one is the same as appending them in a single block.
8. A fixed-width integer is copied as-is when the message endianness equals DEFAULT_ENDIAN and
   byte-reversed otherwise; when DEFAULT_ENDIAN matches the host's real byte order the wire
   bytes are exactly the integer's encoding in the message endianness.
9. When DEFAULT_ENDIAN does not match the host byte order, a message declared in DEFAULT_ENDIAN
   receives the host-order bytes, which differ from the declared encoding.
10. The unsigned-short encoder, whose non-default branch writes the high-address octet and then
    the low-address octet, behaves exactly like the generic 2-byte encoder.
11. A signed `long` is sent as its 32-bit two's-complement image; on an LP64 little-endian host
    the 4 bytes taken from the 8-byte object are its low 32 bits.
12. An EntityId is written key0,key1,key2,kind in big endian and the exact reverse in little
    endian, regardless of DEFAULT_ENDIAN; it always occupies 4 bytes.
13. A Parameter is written as id (ushort), length (ushort), then `length` value bytes; in the
    non-default endianness the value bytes are reversed as one block.
14. A SequenceNumber is written as `high` (signed 32 bit) followed by `low` (unsigned 32 bit).
15. A SequenceNumberSet is written only as its base, converted to 64 bits as
    `high * 2^32 + low`; the bitmap is not serialised, and the encoding takes 8 bytes.
16. The RTPS header re-initialises the message to 20 bytes and writes 'R','T','P','S',
    version major/minor, the two vendor-id octets and the 12-octet GUID prefix; it always
    succeeds and fills the buffer exactly, at fixed offsets.
17. The submessage header re-initialises the message to 4 bytes and writes the submessage id,
    the flags octet (flag i ↦ bit i) and the 16-bit submessage size; it always succeeds and
    fills the buffer exactly.
18. The source loop that packs the flags counts an unsigned index down with condition `i >= 0`,
    which is always true (and `0 - 1` wraps to the maximum value), so the intended packing
    (bits 7..0) is what this module specifies.

## Form template identifiers
CDRMessage_t → Msg (buffer/w_pos → buffer, max_size → maxSize, msg_endian → endian);
Endianness_t/LITTLEEND/BIGEND → Endianness.little/big; DEFAULT_ENDIAN → Host.dflt;
host memory byte order → Host.native; initCDRMsg → initMsg / initMsgDefault;
addData → addData; addDataReversed → addDataReversed; appendMsg → appendMsg;
addOctet → addOctet; addUshort → addUshort; addLong/addULong/addLongLong → addLong/addULong/
addLongLong (generic addFixed); addEntityId → addEntityId; addParameter → addParameter;
addSequenceNumber → addSequenceNumber; addSequenceNumberSet → addSequenceNumberSet;
SequenceNumber_t::to64long → SequenceNumber.to64; createHeader → createHeader;
createSubmessageHeader → createSubmessageHeader; BIT(i) packing → packFlags;
RTPSMESSAGE_HEADER_SIZE → rtpsHeaderSize; RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → rtpsSubmsgHeaderSize;
ERR_CDRMESSAGE_BUFFER_FULL / `return false` → `none`.
-/

namespace MoonDDS.CdrMessageSerialization

-- § Endianness

/-- Byte order of a CDR message or of the host. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- The opposite byte order. -/
def Endianness.swap : Endianness → Endianness
  | .big => .little
  | .little => .big

/-- DEFAULT_ENDIAN as chosen by the preprocessor macros. -/
def defaultEndian (littleMacro bigMacro : Bool) : Endianness :=
  if littleMacro then .little else if bigMacro then .big else .little

/-- Semantics 1: `__LITTLE_ENDIAN__` selects little endian. -/
theorem defaultEndian_littleMacro (b : Bool) : defaultEndian true b = .little := rfl

/-- Semantics 1: only `__BIG_ENDIAN__` selects big endian. -/
theorem defaultEndian_bigMacro : defaultEndian false true = .big := rfl

/-- Semantics 1: with neither macro the fallback is little endian. -/
theorem defaultEndian_fallback : defaultEndian false false = .little := rfl

/-- Any byte order other than `e` is `e.swap`. -/
theorem Endianness.eq_swap_of_ne {a b : Endianness} (h : a ≠ b) : a = b.swap := by
  cases a <;> cases b <;> simp_all [Endianness.swap]

/-- Host configuration: the real memory byte order and the DEFAULT_ENDIAN macro choice. -/
structure Host where
  native : Endianness
  dflt : Endianness

/-- The configuration the source assumes: DEFAULT_ENDIAN equals the real byte order. -/
def Host.consistent (h : Host) : Prop := h.native = h.dflt

-- § Integer byte images

/-- Little-endian image of `v` on `n` bytes (low byte first, higher bits dropped). -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => (v % 256).toUInt8 :: leBytes n (v / 256)

/-- Big-endian image: the little-endian image reversed. -/
def beBytes (n v : Nat) : List UInt8 := (leBytes n v).reverse

/-- Image of `v` on `n` bytes in byte order `e`. -/
def encode : Endianness → Nat → Nat → List UInt8
  | .little, n, v => leBytes n v
  | .big, n, v => beBytes n v

/-- Every image of an `n`-byte integer has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Every encoded `n`-byte integer has exactly `n` bytes, in either byte order. -/
theorem encode_length (e : Endianness) (n v : Nat) : (encode e n v).length = n := by
  cases e <;> simp [encode, beBytes, leBytes_length]

/-- Encoding in the opposite byte order is the byte reversal (basis of semantics 8). -/
theorem encode_swap (e : Endianness) (n v : Nat) :
    encode e.swap n v = (encode e n v).reverse := by
  cases e <;> simp [encode, Endianness.swap, beBytes]

/-- Semantics 11: the first `n` bytes of a wider little-endian image are the `n`-byte image
(the low bits of an LP64 `long` on a little-endian host). -/
theorem leBytes_take (n k v : Nat) : (leBytes (n + k) v).take n = leBytes n v := by
  induction n generalizing v with
  | zero => simp [leBytes]
  | succ n ih =>
    rw [Nat.succ_add]
    simp [leBytes, ih]

/-- Semantics 11: an LP64 little-endian `long` contributes its low 32-bit image. -/
theorem lp64_long_low_bytes (v : Nat) : (leBytes 8 v).take 4 = leBytes 4 v :=
  leBytes_take 4 4 v

/-- Two's-complement image of a signed value on `n` bytes. -/
def twos (n : Nat) (v : Int) : Nat := (v % ((2 : Int) ^ (8 * n))).toNat

/-- Semantics 11: a non-negative value in range is its own two's-complement image. -/
theorem twos_of_nonneg (n : Nat) (v : Int) (h0 : 0 ≤ v) (h1 : v < (2 : Int) ^ (8 * n)) :
    twos n v = v.toNat := by
  simp [twos, Int.emod_eq_of_lt h0 h1]

/-- Semantics 11: `-1` is sent as `0xFFFFFFFF`. -/
theorem twos_neg_one : twos 4 (-1) = 4294967295 := by decide

-- § Message buffer

/-- A CDR message: written bytes (their count is `w_pos`), capacity and declared endianness. -/
structure Msg where
  buffer : List UInt8
  maxSize : Nat
  endian : Endianness

/-- The write position `w_pos`. -/
def Msg.wPos (m : Msg) : Nat := m.buffer.length

/-- `initCDRMsg(msg, size)`. -/
def initMsg (m : Msg) (size : Nat) : Msg := { m with buffer := [], maxSize := size }

/-- `initCDRMsg(msg)`: capacity RTPSMESSAGE_MAX_SIZE (passed in as `rtpsMax`). -/
def initMsgDefault (rtpsMax : Nat) (m : Msg) : Msg := initMsg m rtpsMax

/-- Semantics 2: initialisation resets the write position to 0. -/
theorem initMsg_wPos (m : Msg) (s : Nat) : (initMsg m s).wPos = 0 := rfl

/-- Semantics 2: initialisation discards all previously written bytes. -/
theorem initMsg_buffer (m : Msg) (s : Nat) : (initMsg m s).buffer = [] := rfl

/-- Semantics 2: initialisation sets the capacity to the requested size. -/
theorem initMsg_maxSize (m : Msg) (s : Nat) : (initMsg m s).maxSize = s := rfl

/-- Semantics 2: the default overload uses RTPSMESSAGE_MAX_SIZE as capacity. -/
theorem initMsgDefault_maxSize (r : Nat) (m : Msg) : (initMsgDefault r m).maxSize = r := rfl

/-- Semantics 2: initialisation leaves the message endianness unchanged. -/
theorem initMsg_endian (m : Msg) (s : Nat) : (initMsg m s).endian = m.endian := rfl

-- § Raw appends

/-- `addData`: `none` models the thrown ERR_CDRMESSAGE_BUFFER_FULL. -/
def addData (m : Msg) (data : List UInt8) : Option Msg :=
  if m.buffer.length + data.length ≤ m.maxSize then
    some { m with buffer := m.buffer ++ data }
  else none

/-- Semantics 3: the append fails exactly when `w_pos + length > max_size`. -/
theorem addData_eq_none_iff (m : Msg) (d : List UInt8) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData Msg.wPos; split <;> simp <;> omega

/-- Semantics 3: on success the bytes are placed right after the written ones. -/
theorem addData_ok (m : Msg) (d : List UInt8) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; simp_all [Msg.wPos]

/-- Semantics 3: previously written bytes are unchanged by a successful append. -/
theorem addData_prefix {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.buffer.take m.wPos = m.buffer := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

/-- Semantics 3: a successful append advances `w_pos` by `length`. -/
theorem addData_wPos {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

/-- Semantics 4: a successful append never leaves `w_pos` above `max_size`. -/
theorem addData_bounded {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos ≤ m'.maxSize := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]; omega

/-- A successful append keeps the declared endianness. -/
theorem addData_endian {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.endian = m.endian := by
  unfold addData at h; split at h <;> simp at h; subst h; rfl

/-- Two consecutive appends are one append of the concatenation. -/
theorem addData_bind_addData (m : Msg) (a b : List UInt8) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData
  by_cases h1 : m.buffer.length + a.length ≤ m.maxSize
  · by_cases h2 : m.buffer.length + a.length + b.length ≤ m.maxSize
    · simp [h1, List.append_assoc, Nat.add_assoc]
    · simp [h1, h2]; omega
  · have h3 : ¬ (m.buffer.length + (a ++ b).length ≤ m.maxSize) := by simp; omega
    simp [h1]; simp at h3; omega

/-- Unfolding a bound computation after an append. -/
theorem addData_bind (m : Msg) (a : List UInt8) (f : Msg → Option Msg) :
    (addData m a).bind f =
      if m.wPos + a.length ≤ m.maxSize then f { m with buffer := m.buffer ++ a } else none := by
  unfold addData Msg.wPos; split <;> rfl

/-- `addDataReversed`: same bound check, source bytes in reverse order. -/
def addDataReversed (m : Msg) (data : List UInt8) : Option Msg := addData m data.reverse

/-- Semantics 5: offset `i` of the reversed block holds source byte `length-1-i`. -/
theorem reversed_byte (d : List UInt8) (i : Nat) (h : i < d.reverse.length) :
    d.reverse[i] = d[d.length - 1 - i]'(by simp at h; omega) :=
  List.getElem_reverse h

/-- Semantics 5: a reversed append fails under the same condition as a plain append. -/
theorem addDataReversed_eq_none_iff (m : Msg) (d : List UInt8) :
    addDataReversed m d = none ↔ addData m d = none := by
  simp [addDataReversed, addData_eq_none_iff]

/-- `appendMsg(first, second)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buffer

/-- Semantics 6: appending a message copies exactly its `w_pos` written bytes. -/
theorem appendMsg_ok (a b : Msg) (h : a.wPos + b.wPos ≤ a.maxSize) :
    appendMsg a b = some { a with buffer := a.buffer ++ b.buffer } :=
  addData_ok a b.buffer h

-- § Octets

/-- `addOctet`. -/
def addOctet (m : Msg) (o : UInt8) : Option Msg := addData m [o]

/-- A sequence of `addOctet` calls, stopping at the first failure. -/
def addOctets (m : Msg) : List UInt8 → Option Msg
  | [] => some m
  | o :: os => (addOctet m o).bind (fun m' => addOctets m' os)

/-- Semantics 7: octet-by-octet appends equal one block append (on a well-formed message). -/
theorem addOctets_eq_addData (os : List UInt8) :
    ∀ m : Msg, m.wPos ≤ m.maxSize → addOctets m os = addData m os := by
  induction os with
  | nil =>
    intro m h
    simp [addOctets, addData_ok m [] (by simpa using h)]
  | cons o os ih =>
    intro m h
    simp only [addOctets, addOctet]
    rw [addData_bind]
    split
    · rename_i h1
      rw [ih _ (by simp [Msg.wPos] at h1 ⊢; omega)]
      unfold addData
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.singleton_append]
      rw [show m.buffer.length + (0 + 1) + os.length = m.buffer.length + (os.length + 1) by omega]
    · rename_i h1
      symm; rw [addData_eq_none_iff]; simp [Msg.wPos] at h1 ⊢; omega

-- § Fixed-width integers

/-- Generic body of addUshort/addLong/addULong/addLongLong: host-memory bytes copied as-is
when the message endianness is DEFAULT_ENDIAN, reversed otherwise. -/
def addFixed (h : Host) (m : Msg) (n v : Nat) : Option Msg :=
  let o := encode h.native n v
  if m.endian = h.dflt then addData m o else addDataReversed m o

/-- `addULong` (4 bytes). -/
def addULong (h : Host) (m : Msg) (v : Nat) : Option Msg := addFixed h m 4 v

/-- `addLong` (4 bytes, two's complement). -/
def addLong (h : Host) (m : Msg) (v : Int) : Option Msg := addFixed h m 4 (twos 4 v)

/-- `addLongLong` (8 bytes, two's complement). -/
def addLongLong (h : Host) (m : Msg) (v : Int) : Option Msg := addFixed h m 8 (twos 8 v)

/-- Semantics 8: with a consistent host the wire bytes are the encoding in the message order. -/
theorem addFixed_wire (h : Host) (hc : h.consistent) (m : Msg) (n v : Nat) :
    addFixed h m n v = addData m (encode m.endian n v) := by
  unfold addFixed Host.consistent at *
  split
  · rename_i he; rw [he, ← hc]
  · rename_i he
    rw [← hc] at he
    rw [Endianness.eq_swap_of_ne he, encode_swap]; rfl

/-- Semantics 8: in DEFAULT_ENDIAN the host bytes are copied unchanged. -/
theorem addFixed_default (h : Host) (m : Msg) (n v : Nat) (he : m.endian = h.dflt) :
    addFixed h m n v = addData m (encode h.native n v) := by
  simp [addFixed, he]

/-- Semantics 8: outside DEFAULT_ENDIAN the host bytes are reversed. -/
theorem addFixed_nondefault (h : Host) (m : Msg) (n v : Nat) (he : m.endian ≠ h.dflt) :
    addFixed h m n v = addData m (encode h.native n v).reverse := by
  simp [addFixed, he, addDataReversed]

/-- Semantics 9: with a mismatched macro, a DEFAULT_ENDIAN message gets host-order bytes. -/
theorem addFixed_mismatch (h : Host) (m : Msg) (n v : Nat) (he : m.endian = h.dflt)
    (hm : h.native ≠ h.dflt) :
    addFixed h m n v = addData m (encode m.endian.swap n v) := by
  rw [addFixed_default h m n v he, he, ← Endianness.eq_swap_of_ne hm]

/-- Semantics 9: host-order and declared-order images really differ (e.g. the value 1). -/
theorem encode_orders_differ : encode .big 4 1 ≠ encode .little 4 1 := by decide

/-- `addUshort`: the non-default branch writes `o[1]` then `o[0]` with two single-byte appends. -/
def addUshort (h : Host) (m : Msg) (u : Nat) : Option Msg :=
  let o := encode h.native 2 u
  if m.endian = h.dflt then addData m o
  else (addData m [o.getD 1 0]).bind (fun m' => addData m' [o.getD 0 0])

/-- Semantics 10: `addUshort` behaves exactly like the generic 2-byte encoder. -/
theorem addUshort_eq_addFixed (h : Host) (m : Msg) (u : Nat) :
    addUshort h m u = addFixed h m 2 u := by
  unfold addUshort addFixed
  split
  · rfl
  · rw [addData_bind_addData]
    cases h.native <;> simp [encode, beBytes, leBytes, addDataReversed]

/-- Semantics 10 with 8: a consistent host writes the 2-byte encoding in message order. -/
theorem addUshort_wire (h : Host) (hc : h.consistent) (m : Msg) (u : Nat) :
    addUshort h m u = addData m (encode m.endian 2 u) := by
  rw [addUshort_eq_addFixed, addFixed_wire h hc]

/-- Semantics 11: `addLong` writes the 4-byte two's-complement image in message order. -/
theorem addLong_wire (h : Host) (hc : h.consistent) (m : Msg) (v : Int) :
    addLong h m v = addData m (encode m.endian 4 (twos 4 v)) :=
  addFixed_wire h hc m 4 _

-- § EntityId

/-- `EntityId_t`. -/
structure EntityId where
  key0 : UInt8
  key1 : UInt8
  key2 : UInt8
  kind : UInt8

/-- Byte order of `addEntityId`. -/
def entityIdBytes : Endianness → EntityId → List UInt8
  | .big, e => [e.key0, e.key1, e.key2, e.kind]
  | .little, e => [e.kind, e.key2, e.key1, e.key0]

/-- `addEntityId`: four `addOctet` calls; depends only on the message endianness. -/
def addEntityId (m : Msg) (e : EntityId) : Option Msg := addOctets m (entityIdBytes m.endian e)

/-- Semantics 12: big endian writes key0, key1, key2, kind. -/
theorem entityId_big (m : Msg) (e : EntityId) (he : m.endian = .big) (hw : m.wPos ≤ m.maxSize) :
    addEntityId m e = addData m [e.key0, e.key1, e.key2, e.kind] := by
  simp [addEntityId, he, entityIdBytes, addOctets_eq_addData _ m hw]

/-- Semantics 12: little endian is the exact reverse of big endian. -/
theorem entityId_little_reverse (e : EntityId) :
    entityIdBytes .little e = (entityIdBytes .big e).reverse := rfl

/-- Semantics 12: an EntityId always occupies 4 bytes. -/
theorem entityId_length (x : Endianness) (e : EntityId) : (entityIdBytes x e).length = 4 := by
  cases x <;> rfl

-- § Parameter

/-- `Parameter_t`. -/
structure Parameter where
  pid : Nat
  length : Nat
  value : List UInt8

/-- `addParameter`: id, length, then `length` value bytes (reversed as a block if non-default). -/
def addParameter (h : Host) (m : Msg) (p : Parameter) : Option Msg :=
  (addUshort h m p.pid).bind fun m1 =>
    (addUshort h m1 p.length).bind fun m2 =>
      if m2.endian = h.dflt then addData m2 (p.value.take p.length)
      else addDataReversed m2 (p.value.take p.length)

/-- Wire value block of a parameter. -/
def paramValueWire (h : Host) (e : Endianness) (p : Parameter) : List UInt8 :=
  if e = h.dflt then p.value.take p.length else (p.value.take p.length).reverse

/-- Semantics 13: a parameter is id ++ length ++ value block, in one append. -/
theorem addParameter_wire (h : Host) (hc : h.consistent) (m : Msg) (p : Parameter) :
    addParameter h m p =
      addData m (encode m.endian 2 p.pid ++ encode m.endian 2 p.length ++
        paramValueWire h m.endian p) := by
  unfold addParameter paramValueWire
  simp only [addUshort_wire h hc, addData_bind, Msg.wPos, encode_length, List.length_append]
  unfold addData addDataReversed
  by_cases he : m.endian = h.dflt <;>
    simp [he, List.append_assoc, encode_length, addData] <;>
    repeat' split
  all_goals first | rfl | omega | (simp_all; done) | (exfalso; simp_all; omega)

/-- Semantics 13: in the non-default endianness the value bytes are reversed as one block. -/
theorem paramValueWire_nondefault (h : Host) (e : Endianness) (p : Parameter) (he : e ≠ h.dflt) :
    paramValueWire h e p = (p.value.take p.length).reverse := by
  simp [paramValueWire, he]

/-- Semantics 13: the value block holds `length` bytes when the value is long enough. -/
theorem paramValueWire_length (h : Host) (e : Endianness) (p : Parameter)
    (hl : p.length ≤ p.value.length) : (paramValueWire h e p).length = p.length := by
  unfold paramValueWire; split <;> simp <;> omega

-- § Sequence numbers

/-- `SequenceNumber_t`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `SequenceNumber_t::to64long`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def addSequenceNumber (h : Host) (m : Msg) (sn : SequenceNumber) : Option Msg :=
  (addLong h m sn.high).bind (fun m' => addULong h m' sn.low)

/-- Semantics 14: high (signed 32 bit) is followed by low (unsigned 32 bit). -/
theorem addSequenceNumber_wire (h : Host) (hc : h.consistent) (m : Msg) (sn : SequenceNumber) :
    addSequenceNumber h m sn =
      addData m (encode m.endian 4 (twos 4 sn.high) ++ encode m.endian 4 sn.low) := by
  unfold addSequenceNumber addULong
  rw [addLong_wire h hc, ← addData_bind_addData]
  cases hm : addData m (encode m.endian 4 (twos 4 sn.high)) with
  | none => rfl
  | some m' =>
    simp only [Option.bind_some]
    rw [addFixed_wire h hc, addData_endian hm]

/-- `SequenceNumberSet_t`: base plus bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only the 64-bit base is written. -/
def addSequenceNumberSet (h : Host) (m : Msg) (s : SequenceNumberSet) : Option Msg :=
  addLongLong h m s.base.to64

/-- Semantics 15: the base is sent as the 8-byte image of `high * 2^32 + low`. -/
theorem addSequenceNumberSet_wire (h : Host) (hc : h.consistent) (m : Msg) (s : SequenceNumberSet) :
    addSequenceNumberSet h m s = addData m (encode m.endian 8 (twos 8 (s.base.high * 2 ^ 32 + s.base.low))) :=
  addFixed_wire h hc m 8 _

/-- Semantics 15: the bitmap is not serialised. -/
theorem addSequenceNumberSet_bitmap_ignored (h : Host) (m : Msg) (b : SequenceNumber)
    (x y : List Bool) :
    addSequenceNumberSet h m ⟨b, x⟩ = addSequenceNumberSet h m ⟨b, y⟩ := rfl

/-- Semantics 15: a successful SequenceNumberSet encoding takes 8 bytes. -/
theorem addSequenceNumberSet_size (h : Host) (hc : h.consistent) (m m' : Msg)
    (s : SequenceNumberSet) (hs : addSequenceNumberSet h m s = some m') :
    m'.wPos = m.wPos + 8 := by
  rw [addSequenceNumberSet_wire h hc] at hs
  rw [addData_wPos hs, encode_length]

-- § RTPS message header

/-- RTPSMESSAGE_HEADER_SIZE. -/
def rtpsHeaderSize : Nat := 20

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : UInt8
  minor : UInt8
  vendor0 : UInt8
  vendor1 : UInt8
  guidPrefix : Fin 12 → UInt8

/-- The protocol magic written first. -/
def rtpsMagic : List UInt8 := [82, 84, 80, 83]

/-- Semantics 16: the magic bytes are the ASCII codes of 'R','T','P','S'. -/
theorem rtpsMagic_ascii : rtpsMagic = ['R', 'T', 'P', 'S'].map (fun c => c.toNat.toUInt8) := by
  decide

/-- The 20 octets written by `createHeader`. -/
def headerBytes (hd : Header) : List UInt8 :=
  rtpsMagic ++ [hd.major, hd.minor, hd.vendor0, hd.vendor1] ++ List.ofFn hd.guidPrefix

/-- `createHeader`: re-initialise to RTPSMESSAGE_HEADER_SIZE, then 20 `addOctet` calls. -/
def createHeader (m : Msg) (hd : Header) : Option Msg :=
  addOctets (initMsg m rtpsHeaderSize) (headerBytes hd)

/-- Semantics 16: the header has exactly RTPSMESSAGE_HEADER_SIZE octets. -/
theorem headerBytes_length (hd : Header) : (headerBytes hd).length = rtpsHeaderSize := by
  simp [headerBytes, rtpsMagic, rtpsHeaderSize]

/-- Semantics 16: `createHeader` always succeeds, discarding previous content. -/
theorem createHeader_ok (m : Msg) (hd : Header) :
    createHeader m hd = some { m with buffer := headerBytes hd, maxSize := rtpsHeaderSize } := by
  unfold createHeader
  rw [addOctets_eq_addData _ _ (by simp [initMsg, Msg.wPos]),
    addData_ok _ _ (by simp [initMsg, Msg.wPos, headerBytes_length])]
  rfl

/-- Semantics 16: the header fills the buffer exactly. -/
theorem createHeader_full (m m' : Msg) (hd : Header) (h : createHeader m hd = some m') :
    m'.wPos = m'.maxSize := by
  rw [createHeader_ok] at h; cases h; simp [Msg.wPos, headerBytes_length]

/-- Semantics 16: protocol version major/minor sit at offsets 4 and 5. -/
theorem header_version_offsets (hd : Header) :
    (headerBytes hd)[4]? = some hd.major ∧ (headerBytes hd)[5]? = some hd.minor := by
  simp [headerBytes, rtpsMagic]

/-- Semantics 16: the vendor id sits at offsets 6 and 7. -/
theorem header_vendor_offsets (hd : Header) :
    (headerBytes hd)[6]? = some hd.vendor0 ∧ (headerBytes hd)[7]? = some hd.vendor1 := by
  simp [headerBytes, rtpsMagic]

/-- Semantics 16: GUID prefix octet `i` sits at offset `8 + i`. -/
theorem header_prefix_offset (hd : Header) (i : Fin 12) :
    (headerBytes hd)[8 + i.val]? = some (hd.guidPrefix i) := by
  unfold headerBytes
  rw [List.getElem?_append_right (by simp [rtpsMagic])]
  simp [rtpsMagic, -List.ofFn_succ]

-- § Submessage header

/-- RTPSMESSAGE_SUBMESSAGEHEADER_SIZE. -/
def rtpsSubmsgHeaderSize : Nat := 4

/-- Flag packing: list element `i` is bit `i`. -/
def packFlags : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packFlags bs

/-- Semantics 17: bit `i` of the flags octet is flag `i`. -/
theorem packFlags_bit (bs : List Bool) (i : Nat) :
    packFlags bs / 2 ^ i % 2 = if bs.getD i false then 1 else 0 := by
  induction bs generalizing i with
  | nil => simp [packFlags]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [packFlags] <;> omega
    | succ i =>
      have : packFlags (b :: bs) / 2 ^ (i + 1) = packFlags bs / 2 ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        congr 1; cases b <;> simp [packFlags] <;> omega
      rw [this, ih]; simp

/-- Semantics 17: eight flags fit in one octet. -/
theorem packFlags_lt (bs : List Bool) : packFlags bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [packFlags]
  | cons b bs ih => cases b <;> simp [packFlags, Nat.pow_succ] <;> omega

/-- `SubmessageHeader_t`. -/
structure SubmessageHeader where
  submessageId : UInt8
  flags : List Bool

/-- `createSubmessageHeader`: re-initialise to 4 bytes, id, flags octet, 16-bit size. -/
def createSubmessageHeader (h : Host) (m : Msg) (sh : SubmessageHeader) (size : Nat) :
    Option Msg :=
  (addOctets (initMsg m rtpsSubmsgHeaderSize)
    [sh.submessageId, (packFlags sh.flags).toUInt8]).bind (fun m' => addUshort h m' size)

/-- Semantics 17: the submessage header always succeeds with id, flags and size. -/
theorem createSubmessageHeader_ok (h : Host) (hc : h.consistent) (m : Msg)
    (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader h m sh size =
      some { m with
        buffer := ([sh.submessageId, (packFlags sh.flags).toUInt8] ++ encode m.endian 2 size),
        maxSize := rtpsSubmsgHeaderSize } := by
  unfold createSubmessageHeader
  rw [addOctets_eq_addData _ _ (by simp [initMsg, Msg.wPos])]
  rw [addData_bind]
  simp only [initMsg, Msg.wPos, rtpsSubmsgHeaderSize, List.length_cons, List.length_nil]
  simp only [List.nil_append, addUshort_wire h hc]
  rw [addData_ok _ _ (by simp [Msg.wPos, encode_length])]
  simp

/-- Semantics 17: the submessage header fills the buffer exactly. -/
theorem createSubmessageHeader_full (h : Host) (hc : h.consistent) (m m' : Msg)
    (sh : SubmessageHeader) (size : Nat) (hs : createSubmessageHeader h m sh size = some m') :
    m'.wPos = m'.maxSize := by
  rw [createSubmessageHeader_ok h hc] at hs; cases hs
  simp [Msg.wPos, encode_length, rtpsSubmsgHeaderSize]

/-- Semantics 18: the source loop condition `i >= 0` on an unsigned counter is always true. -/
theorem unsigned_loop_condition_always_true : ∀ i : UInt32, 0 ≤ i :=
  fun _ => UInt32.zero_le

/-- Semantics 18: decrementing the unsigned counter past 0 wraps to the maximum value. -/
theorem unsigned_counter_wraps : (0 : UInt32) - 1 = 4294967295 := by decide

end MoonDDS.CdrMessageSerialization
