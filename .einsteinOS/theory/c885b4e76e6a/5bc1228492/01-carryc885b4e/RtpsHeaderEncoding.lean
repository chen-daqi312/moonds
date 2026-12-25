/-!
# MODULE: rtps_header_encoding
SOURCES: src/cpp/CDRMessageCreator.cpp
Concrete octet layout produced by `CDRMessageCreator::createHeader` and
`createSubmessageHeader`, including the exact buffer capacities they allocate and the
host-endianness handling of the 16-bit submessage length.

## Source semantics
* `createHeader` re-initialises the message with capacity RTPSMESSAGE_HEADER_SIZE (20) and writes,
  octet by octet: 'R','T','P','S', version major, minor, vendorId[0], vendorId[1], then the 12
  guid-prefix octets; `msg->length` is set to `pos`, i.e. 20.
* The header buffer is then exactly full: any later non-empty append to it is refused.
* `createSubmessageHeader` re-initialises with capacity RTPSMESSAGE_SUBMESSAGEHEADER_SIZE (4) and
  writes id, flags, then the uint16 size; the buffer is then exactly full.
* The `try/catch(int)` blocks never fire because no `add*` call throws, so both functions return true.
* `DEFAULT_ENDIAN` is the host endianness. A fresh message is BIGEND and `initCDRMsg` keeps that,
  so the size is written big-endian on either host (swapped on little-endian hosts, native on big).

## Form template identifiers
CDRMessageCreator::createHeader → createHeader; createSubmessageHeader → createSubmessageHeader;
CDRMessage::addOctet loop → addOctets; RTPSMESSAGE_HEADER_SIZE → 20; RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → 4;
DEFAULT_ENDIAN → host; addUInt16 byte order → u16Bytes; Header_t → Header; msg->length → result length.
-/

namespace MoonDDS.RtpsHeaderEncoding

-- § Octet writer

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

def addOctets (buf : List Octet) (cap : Nat) : List Octet → List Octet
  | [] => buf
  | o :: os => addOctets (addData buf cap [o]) cap os

/-- Octet-by-octet writing that fits the capacity writes everything in order. -/
theorem addOctets_fit (buf os : List Octet) (cap : Nat) (h : buf.length + os.length ≤ cap) :
    addOctets buf cap os = buf ++ os := by
  induction os generalizing buf with
  | nil => simp [addOctets]
  | cons o os ih =>
    simp only [addOctets]
    have h1 : buf.length + 1 ≤ cap := by simp at h; omega
    rw [show addData buf cap [o] = buf ++ [o] by simp [addData, h1]]
    rw [ih]
    · simp
    · simp at h ⊢; omega

-- § createHeader

structure Header where
  major : Octet
  minor : Octet
  vendor0 : Octet
  vendor1 : Octet
  guidPrefix : List Octet

def createHeader (H : Header) : List Octet :=
  addOctets [] 20 ([82, 84, 80, 83, H.major, H.minor, H.vendor0, H.vendor1] ++ H.guidPrefix.take 12)

/-- With a 12-octet prefix, `createHeader` writes magic, version, vendor and prefix in order. -/
theorem createHeader_bytes (H : Header) (h : H.guidPrefix.length = 12) :
    createHeader H = [82, 84, 80, 83, H.major, H.minor, H.vendor0, H.vendor1] ++ H.guidPrefix := by
  have ht : H.guidPrefix.take 12 = H.guidPrefix := List.take_of_length_le (by omega)
  unfold createHeader
  rw [ht, addOctets_fit] <;> simp [h]

/-- The header is 20 octets long, so `msg->length = pos = 20`. -/
theorem createHeader_length (H : Header) (h : H.guidPrefix.length = 12) : (createHeader H).length = 20 := by
  rw [createHeader_bytes H h]; simp [h]

/-- The header begins with the ASCII magic "RTPS". -/
theorem createHeader_magic (H : Header) (h : H.guidPrefix.length = 12) :
    (createHeader H).take 4 = [82, 84, 80, 83] := by
  rw [createHeader_bytes H h]; simp

/-- 'R','T','P','S' are the octets 82, 84, 80, 83. -/
theorem magic_ascii : 'R'.toNat = 82 ∧ 'T'.toNat = 84 ∧ 'P'.toNat = 80 ∧ 'S'.toNat = 83 := by decide

/-- The guid prefix occupies octets 8..19. -/
theorem createHeader_prefix (H : Header) (h : H.guidPrefix.length = 12) :
    (createHeader H).drop 8 = H.guidPrefix := by
  rw [createHeader_bytes H h]; simp

/-- With the `Header_t()` defaults the version octets are 2, 1 and the vendor octets 0, 0. -/
theorem createHeader_defaults (p : List Octet) (h : p.length = 12) :
    ((createHeader ⟨2, 1, 0, 0, p⟩).drop 4).take 4 = [2, 1, 0, 0] := by
  rw [createHeader_bytes _ h]; simp

/-- The 20-octet header buffer is full: any later non-empty append is refused. -/
theorem header_buffer_full (H : Header) (h : H.guidPrefix.length = 12) (d : List Octet) (hd : d ≠ []) :
    addData (createHeader H) 20 d = createHeader H := by
  have : d.length ≠ 0 := by simpa using hd
  simp [addData, createHeader_length H h] <;> omega

-- § createSubmessageHeader and byte order

/-- Native in-memory order of a uint16 on a host. -/
def nativeU16 : Endian → Nat → List Octet
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- `addUInt16` order: native if `msg_endian = DEFAULT_ENDIAN`, swapped otherwise. -/
def u16Bytes (host msgEndian : Endian) (n : Nat) : List Octet :=
  if msgEndian = host then nativeU16 host n else (nativeU16 host n).reverse

/-- On either host a BIGEND message gets the size big-endian. -/
theorem u16Bytes_bigend (host : Endian) (n : Nat) : u16Bytes host .big n = [n / 256 % 256, n % 256] := by
  cases host <;> rfl

def createSubmessageHeader (host : Endian) (id flags size : Nat) : List Octet :=
  addOctets [] 4 ([id, flags] ++ u16Bytes host .big size)

/-- The submessage header is id, flags, size-high, size-low on either host. -/
theorem createSubmessageHeader_bytes (host : Endian) (id flags size : Nat) :
    createSubmessageHeader host id flags size = [id, flags, size / 256 % 256, size % 256] := by
  unfold createSubmessageHeader
  rw [u16Bytes_bigend, addOctets_fit] <;> simp

/-- The submessage header buffer is exactly full (4 of 4 octets). -/
theorem submsg_buffer_full (host : Endian) (id flags size : Nat) (d : List Octet) (hd : d ≠ []) :
    addData (createSubmessageHeader host id flags size) 4 d = createSubmessageHeader host id flags size := by
  have : d.length ≠ 0 := by simpa using hd
  simp [addData, createSubmessageHeader_bytes] <;> omega

/-- The two size octets decode (big-endian) back to any 16-bit size. -/
theorem size_field_roundtrip (size : Nat) (h : size < 65536) : size / 256 % 256 * 256 + size % 256 = size := by
  omega

-- § Return values

/-- No `add*` in these functions throws, so the `catch` branch is unreachable and both return true. -/
def addThrows : Bool := false

def createResult : Bool := if addThrows then false else true

theorem create_returns_true : createResult = true := rfl

end MoonDDS.RtpsHeaderEncoding