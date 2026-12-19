/-!
# MODULE: cdr_rtps_headers
SOURCES: src/cpp/CDRMessageCreator.cpp
RTPS message header (createHeader), submessage header (createSubmessageHeader) and the
flag-byte packing loop (packFlags). Also records the unsigned-counter bug in the source.

## Source semantics
16. The RTPS header re-initialises the message to 20 bytes and writes 'R','T','P','S',
    version major/minor, the two vendor-id octets and the 12-octet GUID prefix; it always
    succeeds and fills the buffer exactly, with each field at a fixed offset.
17. The submessage header re-initialises the message to 4 bytes and writes the submessage id,
    the flags octet (flag i ↦ bit i) and the 16-bit submessage size; it always succeeds and
    fills the buffer exactly.
18. The source loop that packs the flags counts an unsigned index down with condition `i >= 0`,
    which is always true for unsigned types (`0 - 1` wraps to the maximum value), so the
    intended packing (bits 7..0) is what this module specifies.

## Form template identifiers
Header_t → Header (major/minor : UInt8, vendor0/1 : UInt8, guidPrefix : Fin 12 → UInt8);
createHeader → createHeader; headerBytes → headerBytes; rtpsHeaderSize = 20;
SubmessageHeader_t → SubmessageHeader (submessageId : UInt8, flags : List Bool);
createSubmessageHeader → createSubmessageHeader; packFlags → packFlags;
rtpsSubmsgHeaderSize = 4; BIT(i) → bit i of packFlags; unsigned loop i≥0 → always true.
-/

namespace MoonDDS.CdrRtpsHeaders

-- § Re-declarations (standalone)

inductive Endianness where
  | big
  | little
  deriving DecidableEq

def Endianness.swap : Endianness → Endianness
  | .big => .little
  | .little => .big

theorem Endianness.eq_swap_of_ne {a b : Endianness} (h : a ≠ b) : a = b.swap := by
  cases a <;> cases b <;> simp_all [Endianness.swap]

structure Host where
  native : Endianness
  dflt   : Endianness

def Host.consistent (h : Host) : Prop := h.native = h.dflt

def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => (v % 256).toUInt8 :: leBytes n (v / 256)

def beBytes (n v : Nat) : List UInt8 := (leBytes n v).reverse

def encode : Endianness → Nat → Nat → List UInt8
  | .little, n, v => leBytes n v
  | .big, n, v => beBytes n v

theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

theorem encode_length (e : Endianness) (n v : Nat) : (encode e n v).length = n := by
  cases e <;> simp [encode, beBytes, leBytes_length]

theorem encode_swap (e : Endianness) (n v : Nat) :
    encode e.swap n v = (encode e n v).reverse := by
  cases e <;> simp [encode, Endianness.swap, beBytes]

structure Msg where
  buffer  : List UInt8
  maxSize : Nat
  endian  : Endianness

def Msg.wPos (m : Msg) : Nat := m.buffer.length

def initMsg (m : Msg) (size : Nat) : Msg := { m with buffer := [], maxSize := size }

def addData (m : Msg) (data : List UInt8) : Option Msg :=
  if m.buffer.length + data.length ≤ m.maxSize then
    some { m with buffer := m.buffer ++ data }
  else none

theorem addData_ok (m : Msg) (d : List UInt8) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; simp_all [Msg.wPos]

theorem addData_wPos {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

theorem addData_bind_addData (m : Msg) (a b : List UInt8) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData
  by_cases h1 : m.buffer.length + a.length ≤ m.maxSize
  · by_cases h2 : m.buffer.length + a.length + b.length ≤ m.maxSize
    · simp [h1, List.append_assoc, Nat.add_assoc]
    · simp [h1, h2]; omega
  · have h3 : ¬ (m.buffer.length + (a ++ b).length ≤ m.maxSize) := by simp; omega
    simp [h1]; simp at h3; omega

theorem addData_bind (m : Msg) (a : List UInt8) (f : Msg → Option Msg) :
    (addData m a).bind f =
      if m.wPos + a.length ≤ m.maxSize then f { m with buffer := m.buffer ++ a } else none := by
  unfold addData Msg.wPos; split <;> rfl

theorem addData_eq_none_iff (m : Msg) (d : List UInt8) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData Msg.wPos; split <;> simp <;> omega

def addDataReversed (m : Msg) (data : List UInt8) : Option Msg := addData m data.reverse

def addOctet (m : Msg) (o : UInt8) : Option Msg := addData m [o]

def addOctets (m : Msg) : List UInt8 → Option Msg
  | [] => some m
  | o :: os => (addOctet m o).bind (fun m' => addOctets m' os)

theorem addOctets_eq_addData (os : List UInt8) :
    ∀ m : Msg, m.wPos ≤ m.maxSize → addOctets m os = addData m os := by
  induction os with
  | nil =>
    intro m h; simp [addOctets, addData_ok m [] (by simpa using h)]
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

def addFixed (h : Host) (m : Msg) (n v : Nat) : Option Msg :=
  let o := encode h.native n v
  if m.endian = h.dflt then addData m o else addDataReversed m o

theorem addFixed_wire (h : Host) (hc : h.consistent) (m : Msg) (n v : Nat) :
    addFixed h m n v = addData m (encode m.endian n v) := by
  unfold addFixed Host.consistent at *
  split
  · rename_i he; rw [he, ← hc]
  · rename_i he; rw [← hc] at he; rw [Endianness.eq_swap_of_ne he, encode_swap]; rfl

def addUshort (h : Host) (m : Msg) (u : Nat) : Option Msg :=
  let o := encode h.native 2 u
  if m.endian = h.dflt then addData m o
  else (addData m [o.getD 1 0]).bind (fun m' => addData m' [o.getD 0 0])

theorem addUshort_eq_addFixed (h : Host) (m : Msg) (u : Nat) :
    addUshort h m u = addFixed h m 2 u := by
  unfold addUshort addFixed; split
  · rfl
  · rw [addData_bind_addData]
    cases h.native <;> simp [encode, beBytes, leBytes, addDataReversed]

theorem addUshort_wire (h : Host) (hc : h.consistent) (m : Msg) (u : Nat) :
    addUshort h m u = addData m (encode m.endian 2 u) := by
  rw [addUshort_eq_addFixed, addFixed_wire h hc]

-- § RTPS header

/-- RTPSMESSAGE_HEADER_SIZE. -/
def rtpsHeaderSize : Nat := 20

/-- `Header_t`. -/
structure Header where
  major      : UInt8
  minor      : UInt8
  vendor0    : UInt8
  vendor1    : UInt8
  guidPrefix : Fin 12 → UInt8

/-- The 4-byte protocol magic 'R','T','P','S'. -/
def rtpsMagic : List UInt8 := [82, 84, 80, 83]

/-- Semantics 16: the magic bytes are the ASCII codes of 'R','T','P','S'. -/
theorem rtpsMagic_ascii :
    rtpsMagic = ['R', 'T', 'P', 'S'].map (fun c => c.toNat.toUInt8) := by decide

/-- The 20 bytes written by `createHeader`. -/
def headerBytes (hd : Header) : List UInt8 :=
  rtpsMagic ++ [hd.major, hd.minor, hd.vendor0, hd.vendor1] ++ List.ofFn hd.guidPrefix

/-- `createHeader`: re-initialise to 20 bytes, then 20 `addOctet` calls. -/
def createHeader (m : Msg) (hd : Header) : Option Msg :=
  addOctets (initMsg m rtpsHeaderSize) (headerBytes hd)

/-- Semantics 16: the header byte list has exactly RTPSMESSAGE_HEADER_SIZE = 20 octets. -/
theorem headerBytes_length (hd : Header) : (headerBytes hd).length = rtpsHeaderSize := by
  simp [headerBytes, rtpsMagic, rtpsHeaderSize]

/-- Semantics 16: `createHeader` always succeeds, discarding the previous message content. -/
theorem createHeader_ok (m : Msg) (hd : Header) :
    createHeader m hd = some { m with buffer := headerBytes hd, maxSize := rtpsHeaderSize } := by
  unfold createHeader
  rw [addOctets_eq_addData _ _ (by simp [initMsg, Msg.wPos])]
  rw [addData_ok _ _ (by simp [initMsg, Msg.wPos, headerBytes_length])]
  rfl

/-- Semantics 16: the header fills the buffer exactly (`wPos = maxSize = 20`). -/
theorem createHeader_full (m m' : Msg) (hd : Header) (h : createHeader m hd = some m') :
    m'.wPos = m'.maxSize := by
  rw [createHeader_ok] at h; cases h; simp [Msg.wPos, headerBytes_length]

/-- Semantics 16: protocol-version major/minor are at offsets 4 and 5. -/
theorem header_version_offsets (hd : Header) :
    (headerBytes hd)[4]? = some hd.major ∧ (headerBytes hd)[5]? = some hd.minor := by
  simp [headerBytes, rtpsMagic]

/-- Semantics 16: vendor-id bytes are at offsets 6 and 7. -/
theorem header_vendor_offsets (hd : Header) :
    (headerBytes hd)[6]? = some hd.vendor0 ∧ (headerBytes hd)[7]? = some hd.vendor1 := by
  simp [headerBytes, rtpsMagic]

/-- Semantics 16: GUID-prefix octet `i` is at byte offset `8 + i`. -/
theorem header_prefix_offset (hd : Header) (i : Fin 12) :
    (headerBytes hd)[8 + i.val]? = some (hd.guidPrefix i) := by
  unfold headerBytes
  rw [List.getElem?_append_right (by simp [rtpsMagic])]
  simp [rtpsMagic, -List.ofFn_succ]

-- § Flag packing

/-- Flag list → packed byte: element `i` is bit `i` (bit 0 = LSB). -/
def packFlags : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packFlags bs

/-- Semantics 17: bit `i` of the packed byte equals flag `i`. -/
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

/-- Semantics 17: `n` flags fit in one `n`-bit value. -/
theorem packFlags_lt (bs : List Bool) : packFlags bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [packFlags]
  | cons b bs ih => cases b <;> simp [packFlags, Nat.pow_succ] <;> omega

/-- Semantics 17: 8 flags always fit in one byte (< 256). -/
theorem packFlags_fits_byte (bs : List Bool) (h : bs.length ≤ 8) :
    packFlags bs < 256 := by
  calc packFlags bs < 2 ^ bs.length := packFlags_lt bs
    _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) h
    _ = 256 := by decide

-- § Submessage header

/-- RTPSMESSAGE_SUBMESSAGEHEADER_SIZE. -/
def rtpsSubmsgHeaderSize : Nat := 4

/-- `SubmessageHeader_t`. -/
structure SubmessageHeader where
  submessageId : UInt8
  flags        : List Bool

/-- `createSubmessageHeader`: re-init to 4 bytes, write id + flags octet + 16-bit size. -/
def createSubmessageHeader (h : Host) (m : Msg) (sh : SubmessageHeader) (size : Nat) :
    Option Msg :=
  (addOctets (initMsg m rtpsSubmsgHeaderSize)
    [sh.submessageId, (packFlags sh.flags).toUInt8]).bind
      (fun m' => addUshort h m' size)

/-- Semantics 17: `createSubmessageHeader` always succeeds. -/
theorem createSubmessageHeader_ok (h : Host) (hc : h.consistent) (m : Msg)
    (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader h m sh size =
      some { m with
        buffer  := [sh.submessageId, (packFlags sh.flags).toUInt8] ++ encode m.endian 2 size,
        maxSize := rtpsSubmsgHeaderSize } := by
  unfold createSubmessageHeader
  rw [addOctets_eq_addData _ _ (by simp [initMsg, Msg.wPos])]
  rw [addData_bind]
  simp only [initMsg, Msg.wPos, rtpsSubmsgHeaderSize, List.length_cons, List.length_nil]
  simp only [List.nil_append, addUshort_wire h hc]
  rw [addData_ok _ _ (by simp [Msg.wPos, encode_length])]
  simp

/-- Semantics 17: the submessage header fills the buffer exactly (`wPos = maxSize = 4`). -/
theorem createSubmessageHeader_full (h : Host) (hc : h.consistent) (m m' : Msg)
    (sh : SubmessageHeader) (size : Nat)
    (hs : createSubmessageHeader h m sh size = some m') : m'.wPos = m'.maxSize := by
  rw [createSubmessageHeader_ok h hc] at hs; cases hs
  simp [Msg.wPos, encode_length, rtpsSubmsgHeaderSize]

/-- Semantics 17: the submessage id is at offset 0. -/
theorem submsg_id_at_zero (h : Host) (hc : h.consistent) (m : Msg)
    (sh : SubmessageHeader) (size : Nat) :
    (createSubmessageHeader h m sh size).map (fun m' => m'.buffer[0]?) =
      some (some sh.submessageId) := by
  rw [createSubmessageHeader_ok h hc]; simp

/-- Semantics 17: the flags octet is at offset 1. -/
theorem submsg_flags_at_one (h : Host) (hc : h.consistent) (m : Msg)
    (sh : SubmessageHeader) (size : Nat) :
    (createSubmessageHeader h m sh size).map (fun m' => m'.buffer[1]?) =
      some (some (packFlags sh.flags).toUInt8) := by
  rw [createSubmessageHeader_ok h hc]; simp

-- § Unsigned loop bug (semantics 18)

/-- Semantics 18 (a): for any unsigned 32-bit integer `i`, the condition `0 ≤ i` is always true.
The source loop `for(uint i = 7; i >= 0; i--)` never exits via its condition. -/
theorem unsigned_loop_condition_always_true : ∀ i : UInt32, 0 ≤ i :=
  fun _ => UInt32.zero_le

/-- Semantics 18 (b): decrementing past 0 wraps to UInt32.max = 4294967295.
After visiting bit 0, the counter becomes 4294967295, which is `>= 0`, so the loop continues. -/
theorem unsigned_counter_wraps : (0 : UInt32) - 1 = 4294967295 := by decide

/-- Semantics 18 (c): `packFlags_bit` already says bit i = flag i; this alias restates it
for a flag that is definitely in range (using `bs.getD` returning the actual element). -/
theorem packFlags_in_range_bit (bs : List Bool) (i : Nat) (hi : i < bs.length) :
    packFlags bs / 2 ^ i % 2 = if bs.getD i false then 1 else 0 :=
  packFlags_bit bs i

end MoonDDS.CdrRtpsHeaders
