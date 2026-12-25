/-!
# MODULE: rtps_message_creator_contract
SOURCES: include/eprosimartps/CDRMessageCreator.h
Interface-level contract of the RTPS message creator: how a full message is the RTPS
header followed by one submessage, how a submessage is its 4-octet header followed by
its body, and which submessage kinds the creator builds.

## Source semantics
* `createHeader(msg, H)` writes the 20-octet RTPS header carrying `H.guidPrefix`.
* `createSubmessageHeader(msg, SubMH, size)` writes id, flags and the 16-bit `size`: 4 octets.
* `createSubmessageX(submsg, X)` writes the submessage header followed by the body, whose
  length is the header's length field.
* `createMessageX(msg, guidprefix, X)` writes `createHeader` with `guidprefix`, then appends
  `createSubmessageX`; it is the same composition for every kind X.
* The kinds with creators are Data (0x15), Heartbeat (0x07), AckNack (0x06) and Gap (0x08).
* Appends are bounded by the buffer capacity: when the capacity holds the whole message the
  result is header ++ submessage header ++ body, of length 24 + body length.

## Form template identifiers
CDRMessageCreator → (namespace); createHeader → rtpsHeader; createSubmessageHeader → submsgHeader;
createSubmessageData/Heartbeat/Acknack/Gap → createSubmessage (kind-generic);
createMessageData/Heartbeat/Acknack/Gap → createMessage (kind-generic);
CDRMessage::appendMsg → addData; RTPSMESSAGE_HEADER_SIZE → HEADER_SIZE;
RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → SUBMSG_HEADER_SIZE; DATA/HEARTBEAT/ACKNACK/GAP → Kind.
-/

namespace MoonDDS.RtpsMessageCreatorContract

-- § Building blocks

abbrev Octet := Nat

def HEADER_SIZE : Nat := 20
def SUBMSG_HEADER_SIZE : Nat := 4

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]

/-- Bounded append: refused (buffer unchanged) when it would exceed the capacity. -/
def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

/-- RTPS header with default version 2.1 and unknown vendor. -/
def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def submsgHeader (id flags size : Nat) : List Octet := [id, flags] ++ be16 size

def createSubmessage (cap id flags : Nat) (body : List Octet) : List Octet :=
  addData (submsgHeader id flags body.length) cap body

def createMessage (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap id flags body)

/-- A fitting append concatenates. -/
theorem addData_fit (buf d : List Octet) (cap : Nat) (h : buf.length + d.length ≤ cap) :
    addData buf cap d = buf ++ d := by simp [addData, h]

/-- A non-fitting append leaves the buffer unchanged. -/
theorem addData_nofit (buf d : List Octet) (cap : Nat) (h : ¬ buf.length + d.length ≤ cap) :
    addData buf cap d = buf := by simp [addData, h]

-- § Header

/-- With a 12-octet prefix the RTPS header is exactly RTPSMESSAGE_HEADER_SIZE octets. -/
theorem rtpsHeader_length (pfx : List Octet) (h : pfx.length = 12) : (rtpsHeader pfx).length = HEADER_SIZE := by
  simp [rtpsHeader, h, HEADER_SIZE]

/-- The header carries the given guid prefix after the first 8 octets. -/
theorem rtpsHeader_carries_prefix (pfx : List Octet) : (rtpsHeader pfx).drop 8 = pfx := by
  simp [rtpsHeader]

-- § Submessage header

/-- The submessage header is RTPSMESSAGE_SUBMESSAGEHEADER_SIZE octets. -/
theorem submsgHeader_length (id flags size : Nat) : (submsgHeader id flags size).length = SUBMSG_HEADER_SIZE := rfl

/-- The submessage header starts with the id, then the flags. -/
theorem submsgHeader_id_flags (id flags size : Nat) : (submsgHeader id flags size).take 2 = [id, flags] := rfl

/-- The length field is the size's high octet then low octet. -/
theorem submsgHeader_bytes (id flags size : Nat) :
    submsgHeader id flags size = [id, flags, size / 256 % 256, size % 256] := rfl

/-- The two length octets decode (big-endian) back to any 16-bit size. -/
theorem be16_roundtrip (size : Nat) (h : size < 65536) : size / 256 % 256 * 256 + size % 256 = size := by
  omega

-- § Submessage and message composition

/-- With enough capacity a submessage is its header followed by its body. -/
theorem createSubmessage_full (cap id flags : Nat) (body : List Octet) (h : 4 + body.length ≤ cap) :
    createSubmessage cap id flags body = submsgHeader id flags body.length ++ body := by
  apply addData_fit; simpa [submsgHeader_length, SUBMSG_HEADER_SIZE] using h

/-- The submessage length field equals the body length. -/
theorem createSubmessage_length_field (cap id flags : Nat) (body : List Octet) (h : 4 + body.length ≤ cap) :
    ((createSubmessage cap id flags body).drop 2).take 2 = be16 body.length := by
  rw [createSubmessage_full _ _ _ _ h]; simp [submsgHeader, be16]

/-- With enough capacity a message is header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet)
    (hp : pfx.length = 12) (h : 24 + body.length ≤ cap) :
    createMessage cap pfx id flags body = rtpsHeader pfx ++ submsgHeader id flags body.length ++ body := by
  unfold createMessage
  rw [createSubmessage_full _ _ _ _ (by omega)]
  rw [addData_fit]
  · simp
  · simp [rtpsHeader, submsgHeader, be16, hp]; omega

/-- A full message has length 24 + body length. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet)
    (hp : pfx.length = 12) (h : 24 + body.length ≤ cap) :
    (createMessage cap pfx id flags body).length = 24 + body.length := by
  rw [createMessage_full _ _ _ _ _ hp h]; simp [rtpsHeader, submsgHeader, be16, hp]; omega

/-- Whatever the capacity, a message always begins with the RTPS header. -/
theorem createMessage_starts_with_header (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet) :
    ∃ rest, createMessage cap pfx id flags body = rtpsHeader pfx ++ rest := by
  unfold createMessage addData
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

/-- The composition is the same for every kind: the body always sits at offset 24. -/
theorem createMessage_body_offset (cap : Nat) (pfx : List Octet) (id flags : Nat) (body : List Octet)
    (hp : pfx.length = 12) (h : 24 + body.length ≤ cap) :
    (createMessage cap pfx id flags body).drop 24 = body := by
  rw [createMessage_full _ _ _ _ _ hp h, List.drop_append]
  have hl : (rtpsHeader pfx ++ submsgHeader id flags body.length).length = 24 := by
    simp [rtpsHeader, submsgHeader, be16, hp]
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq hl), hl]; simp

-- § Kinds with creators

inductive Kind where
  | data | heartbeat | acknack | gap
  deriving DecidableEq, Repr

def Kind.id : Kind → Nat
  | .data => 0x15 | .heartbeat => 0x07 | .acknack => 0x06 | .gap => 0x08

/-- The creator kinds carry the RTPS ids 0x15, 0x07, 0x06, 0x08, pairwise distinct. -/
theorem kind_ids (a b : Kind) : (a.id = b.id ↔ a = b) ∧ Kind.data.id = 0x15 ∧ Kind.heartbeat.id = 7 ∧
    Kind.acknack.id = 6 ∧ Kind.gap.id = 8 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  cases a <;> cases b <;> decide

end MoonDDS.RtpsMessageCreatorContract