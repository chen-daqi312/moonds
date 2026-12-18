
## FILE: /mnt/user-data/outputs/AckNackSubmessageEncoder.lean
/-!
# MODULE: acknack_submessage_encoder
SOURCES: src/cpp/submessages/AckNackMsg.hpp
Models createMessageAcknack and createSubmessageAcknack: the 20-octet ACKNACK body, the final flags and the faithful outcome of the buffer handling.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- The body endianness is BIGEND when the incoming flags[0] is set (an_endian_set) and LITTLEEND otherwise (an_endian_clear).
- The body is readerId, writerId, readerSNState, count (anBody_order), 20 octets (anBody_length).
- Only the set's base is written; the bitmap never reaches the wire (anBody_ignores_bitmap).
- The header flags octet is 0x80 E + 0x40 F (an_flagsOctet).
- flags[0] is cleared after the call (an_flag0_cleared).
- The id octet is the struct's submessageId (an_kind_octet).
- Appending the body to the 4-octet header buffer always throws (createSubmessageAcknack_throws).
- createMessageAcknack therefore always returns false (createMessageAcknack_false).
- The heap submsg is never deleted (an_leak).
- The intended wire message is 44 octets (an_intended_length).

## Form template identifiers
- SubmsgAcknack_t → AckNack
- SequenceNumberSet_t → SequenceNumberSet
- createSubmessageAcknack → createSubmessageAcknack / anBody
- createMessageAcknack → createMessageAcknack
- flags layout → anFinalFlags
-/

namespace Moonds.Rtps.AckNackSubmessageEncoder

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § AckNack submessage

/-- `ACKNACK = 0x06` in `SubmessageKind`. -/
def ACKNACK : Nat := 0x06

/-- `SequenceNumberSet_t` as the creator sees it: a base and a bitmap of set members. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `SubmsgAcknack_t` as read and mutated by the creator. -/
structure AckNack where
  submessageId : Nat
  flags : List Bool
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SequenceNumberSet
  count : Nat

/-- Body octets written into the heap `submsg`. -/
def anBody (e : Endian) (a : AckNack) : List Nat :=
  encEntityId e a.readerId ++ encEntityId e a.writerId ++ encSeqNumSet e a.readerSNState.base ++
    encLong e a.count

/-- `flags[7] = E`, `flags[6] = F`, `flags[0..5] = false`. -/
def anFinalFlags (a : AckNack) : List Bool :=
  [false, false, false, false, false, false, a.finalFlag, a.endiannessFlag]

/-- `createSubmessageAcknack(msg, SubM)`. -/
def createSubmessageAcknack (msg : Msg) (a : AckNack) : Outcome Msg :=
  createSubmessageGeneric msg a.submessageId a.flags (anFinalFlags a) (fun e => anBody e a)

/-- `createMessageAcknack(msg, guidprefix, SubM)`; `v0 v1` are the never-initialized vendor octets. -/
def createMessageAcknack (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (a : AckNack) : Outcome Msg :=
  createMessageGeneric msg (messageHeader v0 v1 pfx) (createSubmessageAcknack Msg.default a)

/-- AN1: the body endianness is BIGEND when the incoming `flags[0]` is set. -/
theorem an_endian_set (a : AckNack) (h : a.flags.getD 0 false = true) : endianOfFlag0 a.flags = .big := by
  unfold endianOfFlag0; rw [h]; rfl

/-- AN2: the body endianness is LITTLEEND when the incoming `flags[0]` is clear. -/
theorem an_endian_clear (a : AckNack) (h : a.flags.getD 0 false = false) :
    endianOfFlag0 a.flags = .little := by
  unfold endianOfFlag0; rw [h]; rfl

/-- AN3: the body is readerId, writerId, readerSNState, count in that order. -/
theorem anBody_order (e : Endian) (a : AckNack) :
    anBody e a = encEntityId e a.readerId ++ encEntityId e a.writerId ++
      encSeqNumSet e a.readerSNState.base ++ encLong e a.count := rfl

/-- AN4: the body is 4 + 4 + 8 + 4 = 20 octets. -/
theorem anBody_length (e : Endian) (a : AckNack) : (anBody e a).length = 20 := by
  simp [anBody]

/-- AN5: only the set's 64-bit base is written; two states with equal bases give equal bodies. -/
theorem anBody_ignores_bitmap (e : Endian) (a : AckNack) (bm : List Bool) :
    anBody e { a with readerSNState := { a.readerSNState with bitmap := bm } } = anBody e a := rfl

/-- AN6: the header flags octet is `0x80·E + 0x40·F`. -/
theorem an_flagsOctet (a : AckNack) :
    flagsOctet (anFinalFlags a) =
      (if a.endiannessFlag then 128 else 0) + (if a.finalFlag then 64 else 0) := by
  unfold anFinalFlags
  cases a.endiannessFlag <;> cases a.finalFlag <;> rfl

/-- AN7: after the call `flags[0]` is cleared, so the endianness was chosen from the caller's flags. -/
theorem an_flag0_cleared (a : AckNack) : (anFinalFlags a).getD 0 false = false := rfl

/-- AN8: the submessage id octet is the struct's `submessageId` (not forced to `ACKNACK`). -/
theorem an_kind_octet (e : Endian) (a : AckNack) :
    (intendedSubmessage e a.submessageId (anFinalFlags a) (anBody e a)).head? = some (a.submessageId % 256) := rfl

/-- AN9: the header goes to a 4-octet buffer, so appending the 20-octet body throws `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageAcknack_throws (msg : Msg) (a : AckNack) :
    createSubmessageAcknack msg a = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  apply createSubmessageGeneric_thrown <;> simp [anBody, RTPSMESSAGE_MAX_SIZE]

/-- AN10: `createMessageAcknack` therefore always returns `false`. -/
theorem createMessageAcknack_false (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (a : AckNack) :
    createMessageAcknack msg v0 v1 pfx a = .returnedFalse := by
  unfold createMessageAcknack
  rw [createSubmessageAcknack_throws]
  rfl

/-- `new CDRMessage_t()` executions in one call. -/
def anHeapNew : Nat := 1
/-- `delete` executions in one call. -/
def anHeapDelete : Nat := 0

/-- AN11: the heap `submsg` is never deleted: each call leaks one `CDRMessage_t`. -/
theorem an_leak : anHeapNew - anHeapDelete = 1 := rfl

/-- AN12: the intended wire message is 20 + 4 + 20 = 44 octets. -/
theorem an_intended_length (e : Endian) (v0 v1 : Nat) (pfx : List Nat) (hp : pfx.length = 12) (a : AckNack) :
    (intendedMessage (messageHeader v0 v1 pfx)
      (intendedSubmessage e ACKNACK (anFinalFlags a) (anBody e a))).length = 44 := by
  simp [intendedMessage, intendedSubmessage, headerBytes, messageHeader, anBody, hp]

end Moonds.Rtps.AckNackSubmessageEncoder



## FILE: /mnt/user-data/outputs/CdrMessageBuffer.lean
/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h
Models the `CDRMessage_t` byte buffer and the `CDRMessageCreator` API surface declared in the header. Fixes the default state, the storage lifecycle and the capacity contract every creator relies on.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- The constructor leaves w_pos = 0 (default_wPos).
- The constructor sets max_size = RTPSMESSAGE_MAX_SIZE (default_maxSize).
- The constructor sets msg_endian = BIGEND, value 0 (default_endian).
- The buffer pointer starts null, so destroying an uninitialized message frees nothing (default_free_noop).
- After initCDRMsg(size) the destructor frees exactly that block (init_then_free).
- initCDRMsg(msg, size) empties the message and admits exactly size octets (init_capacity).
- initCDRMsg(msg) uses RTPSMESSAGE_MAX_SIZE and resets w_pos (init_default).
- appendMsg succeeds exactly when both written lengths fit in the first message (appendMsg_spec).
- The class declares create pairs for DATA, HEARTBEAT, ACKNACK and GAP, four distinct kinds (creatorKinds_spec).
- A complete message is a 20-octet header plus one submessage of at least 4 octets (message_min_length).

## Form template identifiers
- CDRMessage_t → Msg { buf, maxSize, endian }
- w_pos → Msg.wPos
- buffer → Storage
- initCDRMsg → initCDRMsg
- appendMsg → appendMsg
- CDRMessageCreator::createMessageX/createSubmessageX → creatorKinds
-/

namespace Moonds.Rtps.CdrMessageBuffer

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § CDRMessage_t

/-- BF1: the `CDRMessage_t` constructor leaves `w_pos = 0`. -/
theorem default_wPos : Msg.default.wPos = 0 := rfl

/-- BF2: the constructor sets `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem default_maxSize : Msg.default.maxSize = RTPSMESSAGE_MAX_SIZE := rfl

/-- BF3: the constructor sets `msg_endian = BIGEND`, whose value is 0. -/
theorem default_endian : Msg.default.endian = .big ∧ Msg.default.endian.code = 0 := ⟨rfl, rfl⟩

/-- `buffer`: null until an `initCDRMsg`, then storage of `max_size` octets. -/
inductive Storage where
  | null
  | block (size : Nat)

/-- The constructor's `buffer = 0`. -/
def Storage.default : Storage := .null

/-- `initCDRMsg` frees the old block and allocates `size` octets. -/
def Storage.init (_old : Storage) (size : Nat) : Storage := .block size

/-- `free` on a null `buffer` releases nothing; on a block, its size. -/
def Storage.released : Storage → Nat
  | .null => 0
  | .block n => n

/-- BF4: the constructor's buffer is null, so the destructor's `free(buffer)` releases nothing. -/
theorem default_free_noop : Storage.default.released = 0 := rfl

/-- BF5: after `initCDRMsg(size)` the destructor frees exactly `size` octets. -/
theorem init_then_free (s : Storage) (n : Nat) : (s.init n).released = n := rfl

/-- BF6: `initCDRMsg(msg, size)` empties the message and makes room for exactly `size` octets. -/
theorem init_capacity (m : Msg) (n : Nat) (d : List Nat) :
    (addData (initCDRMsg m n) d).isSome = true ↔ d.length ≤ n := by
  simp [addData, initCDRMsg]

/-- BF7: `initCDRMsg(msg)` is `initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE)`. -/
theorem init_default (m : Msg) : (initCDRMsg m RTPSMESSAGE_MAX_SIZE).maxSize = 2048 ∧
    (initCDRMsg m RTPSMESSAGE_MAX_SIZE).wPos = 0 := ⟨rfl, rfl⟩

/-- BF8: `appendMsg(first, second)` adds `second`'s written octets to `first`, subject to `first`'s room. -/
theorem appendMsg_spec (a b : Msg) :
    (appendMsg a b).isSome = true ↔ a.wPos + b.wPos ≤ a.maxSize := by
  simp [appendMsg, addData, Msg.wPos]

-- § CDRMessageCreator API

/-- Submessage kinds (by id) the class declares `createMessageX`/`createSubmessageX` pairs for. -/
def creatorKinds : List Nat := [0x15, 0x07, 0x06, 0x08]

/-- BF9: the class builds DATA, HEARTBEAT, ACKNACK and GAP, four distinct kinds. -/
theorem creatorKinds_spec : creatorKinds.length = 4 ∧ creatorKinds.Nodup := by decide

/-- BF10: every `createMessageX` writes the 20-octet header in front of one submessage of at least 4 octets. -/
theorem message_min_length (h : Header) (hp : h.guidPrefix.length = 12) (e : Endian) (k : Nat)
    (fl : List Bool) (body : List Nat) :
    24 ≤ (intendedMessage h (intendedSubmessage e k fl body)).length := by
  simp [intendedMessage, intendedSubmessage, headerBytes, hp]; omega

end Moonds.Rtps.CdrMessageBuffer



## FILE: /mnt/user-data/outputs/CdrPrimitiveSerializer.lean
/-!
# MODULE: cdr_primitive_serializer
SOURCES: src/cpp/CDRMessageCreator.cpp
Models the octet-level writers of CDRMessageCreator.cpp: bounded append, endian-dependent integer, EntityId, Parameter and SequenceNumber encoders, the 20-octet RTPS header and the 4-octet submessage header. The file also textually includes the four submessage .hpp files, modelled in their own modules.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- DEFAULT_ENDIAN is LITTLEEND unless __BIG_ENDIAN__ is defined (defaultEndian_is_little).
- A message in DEFAULT_ENDIAN receives native octet order (orient_default).
- A message in the other endianness receives the octets reversed (orient_other).
- initCDRMsg resets w_pos to 0 (initCDRMsg_wPos), sets max_size (initCDRMsg_maxSize), keeps msg_endian (initCDRMsg_endian), and defaults to RTPSMESSAGE_MAX_SIZE (initCDRMsg_default_size).
- addData succeeds exactly when w_pos + length <= max_size (addData_isSome_iff).
- On success it appends the octets and advances w_pos by length (addData_wPos).
- On overflow it throws ERR_CDRMESSAGE_BUFFER_FULL = 101 (addData_overflow).
- Consecutive writes equal one write of the concatenation (addData_bind).
- addDataReversed has the same bound and reverses the octets (addDataReversed_eq).
- appendMsg adds the second message's written octets (appendMsg_eq).
- addOctet writes one octet (encOctet_eq).
- addUshort writes low-then-high in a little-endian message (encUshort_little) and high-then-low in a big-endian one (encUshort_big).
- addLong, addULong and addLongLong write 4, 4 and 8 octets, reversed in a big-endian message (encLong_big_rev, encULong_big_rev, encLongLong_big_rev).
- addEntityId writes key0,key1,key2,kind for BIGEND (encEntityId_big) and the reverse otherwise (encEntityId_little_rev).
- addParameter writes id, length and value, 4 + length octets (encParameter_length), with the value reversed as a whole in a non-default message (encParameter_big).
- addSequenceNumber writes high as a long then low as an unsigned long (encSeqNum_split).
- addSequenceNumberSet writes only base.to64long(); the bitmap is not serialized (encSeqNumSet_ignores_bitmap).
- to64long is high * 2^32 + low (to64_eq).
- createHeader writes 'R','T','P','S' first (headerBytes_magic) and fills a 20-octet buffer exactly (createHeader_ok).
- After createHeader the buffer is full, so any further non-empty write throws (createHeader_full).
- BIT(i) is 0x0 past index 7 (BIT_out).
- The flags octet ORs BIT(i) over set flags and fits in one octet (flagsOctet_lt).
- The loop guard i >= 0 on an unsigned index is always true (unsigned_guard_always_true) and 0 - 1 wraps to 4294967295 (unsigned_decrement_wraps), so the source loop is not ended by its guard; the model uses the intended 8 iterations.
- createSubmessageHeader re-initializes to 4 octets and writes id, flags and length in msg_endian (createSubmessageHeader_ok).
- The length is an unsigned short, so it is taken modulo 65536 (encUshort_mod).

## Form template identifiers
- addData → addData
- addDataReversed → addDataReversed
- addOctet/addUshort/addLong/addULong/addLongLong → encOctet/encUshort/encLong/encULong/encLongLong
- addEntityId → encEntityId
- addParameter → encParameter
- addSequenceNumber → encSeqNum
- addSequenceNumberSet → encSeqNumSet
- createHeader → createHeader / headerBytes
- createSubmessageHeader → createSubmessageHeader / subHeaderBytes
- DEFAULT_ENDIAN → defaultEndian
-/

namespace Moonds.Rtps.CdrPrimitiveSerializer

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § Default endianness

/-- S1: `DEFAULT_ENDIAN` is `LITTLEEND` when `__BIG_ENDIAN__` is not defined. -/
theorem defaultEndian_is_little : defaultEndian = .little := rfl

/-- S2: in a message whose endianness equals `DEFAULT_ENDIAN`, multi-octet values are copied in native order. -/
theorem orient_default (bs : List Nat) : orient defaultEndian bs = bs := rfl

/-- S3: in a message of the other endianness, the native octets are written last-to-first. -/
theorem orient_other (e : Endian) (h : e ≠ defaultEndian) (bs : List Nat) : orient e bs = bs.reverse := by
  cases e with
  | big => rfl
  | little => exact absurd rfl h

-- § Buffer primitives

/-- S4: `initCDRMsg(msg, size)` leaves `w_pos = 0`. -/
theorem initCDRMsg_wPos (m : Msg) (s : Nat) : (initCDRMsg m s).wPos = 0 := rfl

/-- S5: `initCDRMsg(msg, size)` sets `max_size = size`. -/
theorem initCDRMsg_maxSize (m : Msg) (s : Nat) : (initCDRMsg m s).maxSize = s := rfl

/-- S6: `initCDRMsg` does not change `msg_endian`. -/
theorem initCDRMsg_endian (m : Msg) (s : Nat) : (initCDRMsg m s).endian = m.endian := rfl

/-- S7: the no-size `initCDRMsg(msg)` is `initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE)`. -/
theorem initCDRMsg_default_size (m : Msg) :
    (initCDRMsg m RTPSMESSAGE_MAX_SIZE).maxSize = 2048 := rfl

/-- S8: `addData` succeeds exactly when `w_pos + length ≤ max_size`. -/
theorem addData_isSome_iff (m : Msg) (d : List Nat) :
    (addData m d).isSome = true ↔ m.buf.length + d.length ≤ m.maxSize := by
  unfold addData
  split <;> simp_all

/-- S9: on success `addData` appends the octets and advances `w_pos` by `length`. -/
theorem addData_wPos (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.buf = m.buf ++ d ∧ m'.wPos = m.wPos + d.length ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian := by
  unfold addData at h
  split at h
  · cases h; simp [Msg.wPos]
  · cases h

/-- S10: on overflow `addData` throws `ERR_CDRMESSAGE_BUFFER_FULL = 101` and writes nothing. -/
theorem addData_overflow (m : Msg) (d : List Nat) (h : m.maxSize < m.buf.length + d.length) :
    addData m d = none ∧ ERR_CDRMESSAGE_BUFFER_FULL = 101 :=
  ⟨addData_none (by omega), rfl⟩

/-- S11: two consecutive `addData` calls equal one call on the concatenation (success and failure alike). -/
theorem addData_bind (m : Msg) (a b : List Nat) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData
  by_cases h1 : m.buf.length + a.length ≤ m.maxSize
  · simp [h1, Nat.add_assoc]
  · simp [h1]; omega

/-- S12: `addDataReversed` has the same bound and writes the octets in reverse. -/
theorem addDataReversed_eq (m : Msg) (d : List Nat) : addDataReversed m d = addData m d.reverse := rfl

/-- S13: `appendMsg(first, second)` adds `second`'s first `w_pos` octets to `first`. -/
theorem appendMsg_eq (a b : Msg) : appendMsg a b = addData a b.buf := rfl

-- § Primitive encoders

/-- S14: `addOctet` writes exactly one octet, the value modulo 256. -/
theorem encOctet_eq (o : Nat) : encOctet o = [o % 256] := rfl

/-- S15: `addUshort` writes two octets, low first in a little-endian message. -/
theorem encUshort_little (v : Nat) : encUshort .little v = [v % 256, v / 256 % 256] := rfl

/-- S16: `addUshort` writes two octets, high first in a big-endian message (`o[1]` then `o[0]`). -/
theorem encUshort_big (v : Nat) : encUshort .big v = [v / 256 % 256, v % 256] := rfl

/-- S17: `addLong` writes the 4 low octets of the two's-complement value, reversed in a big-endian message. -/
theorem encLong_big_rev (v : Int) : encLong .big v = (encLong .little v).reverse := rfl

/-- S18: `addULong` writes 4 octets, reversed in a big-endian message. -/
theorem encULong_big_rev (v : Nat) : encULong .big v = (encULong .little v).reverse := rfl

/-- S19: `addLongLong` writes 8 octets, reversed in a big-endian message. -/
theorem encLongLong_big_rev (v : Int) : encLongLong .big v = (encLongLong .little v).reverse := rfl

/-- S20: `addEntityId` writes key0, key1, key2, kind in a big-endian message. -/
theorem encEntityId_big (i : EntityId) :
    encEntityId .big i = [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256] := rfl

/-- S21: in any other message `addEntityId` writes the same four octets in reverse order. -/
theorem encEntityId_little_rev (i : EntityId) : encEntityId .little i = (encEntityId .big i).reverse := rfl

/-- S22: `addParameter` writes the id, the length and the value: 4 + length octets. -/
theorem encParameter_length (e : Endian) (p : Parameter) :
    (encParameter e p).length = 4 + p.value.length := by
  simp [encParameter]; omega

/-- S23: the parameter value is reversed as a whole in a non-default-endian message. -/
theorem encParameter_big (p : Parameter) :
    encParameter .big p = encUshort .big p.pid ++ encUshort .big p.value.length ++ p.value.reverse := rfl

/-- S24: `addSequenceNumber` writes `high` as a long and then `low` as an unsigned long: 8 octets. -/
theorem encSeqNum_split (e : Endian) (sn : SequenceNumber) :
    encSeqNum e sn = encLong e sn.high ++ encULong e sn.low ∧ (encSeqNum e sn).length = 8 :=
  ⟨rfl, encSeqNum_length e sn⟩

/-- `SequenceNumberSet_t` as the creator sees it: a base and a bitmap of set members. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet` applied to a whole set. -/
def encSeqNumSetFull (e : Endian) (s : SequenceNumberSet) : List Nat := encSeqNumSet e s.base

/-- S25: `addSequenceNumberSet` writes only `base.to64long()` as 8 octets; the bitmap is not serialized. -/
theorem encSeqNumSet_ignores_bitmap (e : Endian) (s t : SequenceNumberSet) (h : s.base = t.base) :
    encSeqNumSetFull e s = encSeqNumSetFull e t ∧ (encSeqNumSetFull e s).length = 8 := by
  simp [encSeqNumSetFull, h]

/-- S26: `to64long()` is `high · 2^32 + low`. -/
theorem to64_eq (h : Int) (l : Nat) : SequenceNumber.to64 ⟨h, l⟩ = h * 4294967296 + l := rfl

-- § Message header

/-- With a 12-octet GUID prefix the header image has 20 octets. -/
theorem headerBytes_length (h : Header) (hp : h.guidPrefix.length = 12) : (headerBytes h).length = 20 := by
  simp [headerBytes, hp]

/-- S27: `createHeader` starts with the octets 'R','T','P','S'. -/
theorem headerBytes_magic (h : Header) : (headerBytes h).take 4 = [82, 84, 80, 83] := by
  simp [headerBytes]

/-- S28: `createHeader` re-initializes the message to 20 octets and fills it exactly with the header. -/
theorem createHeader_ok (msg : Msg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader msg h = .ok { buf := headerBytes h, maxSize := 20, endian := msg.endian } := by
  unfold createHeader
  rw [addData_some (by simp [initCDRMsg, headerBytes_length h hp, RTPSMESSAGE_HEADER_SIZE])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- S29: after `createHeader` the message is full, so any further non-empty `addData` throws. -/
theorem createHeader_full (msg : Msg) (h : Header) (hp : h.guidPrefix.length = 12) (d : List Nat)
    (hd : 0 < d.length) : addData { buf := headerBytes h, maxSize := 20, endian := msg.endian } d = none := by
  apply addData_none
  simp only [headerBytes_length h hp]; omega

-- § Submessage header

/-- `BIT(i)`: `2^i` for `i ≤ 7`, `0x0` otherwise. -/
def BIT (i : Nat) : Nat := if i < 8 then 2 ^ i else 0

/-- S30: `BIT(i)` is `0x0` for every index past 7. -/
theorem BIT_out (i : Nat) (h : 8 ≤ i) : BIT i = 0 := by
  simp [BIT]; omega

/-- Any bit list read as a little-endian number is below `2^length`. -/
theorem bitsLE_lt (l : List Bool) : bitsLE l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsLE]
  | cons b bs ih =>
    simp only [bitsLE, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- S31: the flags octet ORs `BIT(i)` over the set flags and always fits in one octet. -/
theorem flagsOctet_lt (fl : List Bool) : flagsOctet fl < 256 := by
  have h1 := bitsLE_lt (fl.take 8)
  have h2 : 2 ^ (fl.take 8).length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by simp only [List.length_take]; exact Nat.min_le_left _ _)
  unfold flagsOctet; omega

/-- S32: the guard `i >= 0` of `for (uint i = 7; i >= 0; i--)` holds for every unsigned `i`. -/
theorem unsigned_guard_always_true (i : UInt32) : (0 : UInt32).toNat ≤ i.toNat := Nat.zero_le _

/-- S33: decrementing the unsigned index 0 wraps to 4294967295, so the guard never ends the loop. -/
theorem unsigned_decrement_wraps : (0 : UInt32) - 1 = 4294967295 := by decide

/-- S34: `createSubmessageHeader` re-initializes to 4 octets and writes id, flags, and the length in `msg_endian`. -/
theorem createSubmessageHeader_ok (msg : Msg) (k : Nat) (fl : List Bool) (s : Nat) :
    createSubmessageHeader msg k fl s =
      .ok { buf := [k % 256, flagsOctet fl % 256] ++ encUshort msg.endian s, maxSize := 4,
            endian := msg.endian } := by
  unfold createSubmessageHeader
  rw [addData_some (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE])]
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, subHeaderBytes, encOctet, leBytes]

/-- S35: the length field is an `unsigned short`, so it carries the size modulo 65536. -/
theorem encUshort_mod (e : Endian) (s : Nat) : encUshort e s = encUshort e (s % 65536) := by
  cases e <;> simp [encUshort, orient, leBytes] <;> omega

end Moonds.Rtps.CdrPrimitiveSerializer



## FILE: /mnt/user-data/outputs/DataSubmessageEncoder.lean
/-!
# MODULE: data_submessage_encoder
SOURCES: src/cpp/submessages/DataMsg.hpp
Models createMessageData and createSubmessageData: the DATA body (extra flags, octetsToInlineQos, ids, sequence number, optional inline QoS and payload), the final flags and the faithful outcome of the buffer handling.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- The body endianness comes from the incoming flags[0] (data_endian).
- The body opens with extra flags 0, octetsToInlineQos, readerId, writerId and writerSN (dataBody_prefix).
- Each inline-QoS parameter takes 4 + length octets and the list ends with PID_SENTINEL and length 0 (qosBlock_spec).
- The payload is copied in a default-endian message and reversed as a whole otherwise (data_payload_orient).
- The body length is 20 plus the QoS block when flags[1] plus the payload when flags[2] or flags[3] (dataBody_length).
- These gates read the caller's flags, not inlineQosFlag, dataFlag or keyFlag (dataBody_ignores_bool_fields).
- The header flags octet is 0x80 E + 0x40 Q + 0x20 D + 0x10 K (data_flagsOctet).
- flags[0..3] are cleared after the call (data_low_flags_cleared).
- The id octet is the struct's submessageId (data_kind_octet).
- A body that fits in RTPSMESSAGE_MAX_SIZE is appended to a 4-octet header buffer and throws (createSubmessageData_throws).
- A longer body is caught inside and the function returns false (createSubmessageData_tooLong).
- When the body fits, createMessageData returns false (createMessageData_false).
- When the body is too long, createMessageData returns true with only the 20-octet header (createMessageData_headerOnly).
- The heap submsg is never deleted (data_leak).
- The intended wire message is 24 octets plus the body (data_intended_length).

## Form template identifiers
- SubmsgData_t → DataSub
- createSubmessageData → createSubmessageData / dataBody
- createMessageData → createMessageData
- inlineQos → qosBlock / paramsBytes
- RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG → OCTETSTOINLINEQOS
- intended wire image → intendedMessage / intendedSubmessage
-/

namespace Moonds.Rtps.DataSubmessageEncoder

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § Data submessage

/-- `DATA = 0x15` in `SubmessageKind`. -/
def DATA : Nat := 0x15

/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` (16 at a3edacb; the 9c151b1 header defining it is a git-media stub). -/
def OCTETSTOINLINEQOS : Nat := 16

/-- `SubmsgData_t` as read and mutated by the creator. -/
structure DataSub where
  submessageId : Nat
  flags : List Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : SequenceNumber
  inlineQos : List Parameter
  payload : List Nat

/-- `addParameter` over the whole `inlineQos` vector, in order. -/
def paramsBytes (e : Endian) : List Parameter → List Nat
  | [] => []
  | p :: ps => encParameter e p ++ paramsBytes e ps

/-- Octets taken by a parameter list: 4 + value length each. -/
def paramsLen : List Parameter → Nat
  | [] => 0
  | p :: ps => 4 + p.value.length + paramsLen ps

/-- The QoS block: parameters, then `PID_SENTINEL` and a zero length. -/
def qosBlock (e : Endian) (ps : List Parameter) : List Nat :=
  paramsBytes e ps ++ encUshort e PID_SENTINEL ++ encUshort e 0

/-- Body octets written into the heap `submsg`; QoS and payload are gated by the incoming `flags[1]`, `flags[2] || flags[3]`. -/
def dataBody (e : Endian) (d : DataSub) : List Nat :=
  encUshort e 0 ++ encUshort e OCTETSTOINLINEQOS ++ encEntityId e d.readerId ++ encEntityId e d.writerId ++
    encSeqNum e d.writerSN ++
    (if d.flags.getD 1 false then qosBlock e d.inlineQos else []) ++
    (if d.flags.getD 2 false || d.flags.getD 3 false then orient e d.payload else [])

/-- `flags[7] = E`, `flags[6] = Q`, `flags[5] = D`, `flags[4] = K`, `flags[0..3] = false`. -/
def dataFinalFlags (d : DataSub) : List Bool :=
  [false, false, false, false, d.keyFlag, d.dataFlag, d.inlineQosFlag, d.endiannessFlag]

/-- `createSubmessageData(msg, DataSubM)`. -/
def createSubmessageData (msg : Msg) (d : DataSub) : Outcome Msg :=
  createSubmessageGeneric msg d.submessageId d.flags (dataFinalFlags d) (fun e => dataBody e d)

/-- `createMessageData(msg, guidprefix, DataSubM)`; `v0 v1` are the never-initialized vendor octets. -/
def createMessageData (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (d : DataSub) : Outcome Msg :=
  createMessageGeneric msg (messageHeader v0 v1 pfx) (createSubmessageData Msg.default d)

/-- The serialized parameter list takes `paramsLen` octets. -/
theorem paramsBytes_length (e : Endian) (ps : List Parameter) : (paramsBytes e ps).length = paramsLen ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [paramsBytes, paramsLen, ih, encParameter]; omega

/-- DT1: the body endianness is BIGEND when the incoming `flags[0]` is set, LITTLEEND otherwise. -/
theorem data_endian (d : DataSub) :
    endianOfFlag0 d.flags = if d.flags.getD 0 false then .big else .little := rfl

/-- DT2: the body opens with extra flags 0 and octetsToInlineQos, then readerId, writerId, writerSN. -/
theorem dataBody_prefix (e : Endian) (d : DataSub) :
    (dataBody e d).take 20 =
      encUshort e 0 ++ encUshort e OCTETSTOINLINEQOS ++ encEntityId e d.readerId ++
        encEntityId e d.writerId ++ encSeqNum e d.writerSN := by
  simp [dataBody, List.take_append, List.take_of_length_le]

/-- DT3: each inline-QoS parameter takes 4 + length octets, and the list ends with `PID_SENTINEL` and length 0. -/
theorem qosBlock_spec (e : Endian) (ps : List Parameter) :
    (qosBlock e ps).length = paramsLen ps + 4 ∧
      (qosBlock e ps).drop (paramsLen ps) = encUshort e PID_SENTINEL ++ encUshort e 0 := by
  constructor
  · simp [qosBlock, paramsBytes_length]
  · have h := paramsBytes_length e ps
    simp only [qosBlock, List.append_assoc]
    rw [← h, List.drop_left]

/-- DT4: the payload is copied as is in a default-endian message and reversed as a whole otherwise. -/
theorem data_payload_orient (d : DataSub) :
    orient .little d.payload = d.payload ∧ orient .big d.payload = d.payload.reverse := ⟨rfl, rfl⟩

/-- DT5: body length = 20 + (QoS block if `flags[1]`) + (payload if `flags[2] || flags[3]`). -/
theorem dataBody_length (e : Endian) (d : DataSub) :
    (dataBody e d).length = 20 + (if d.flags.getD 1 false then paramsLen d.inlineQos + 4 else 0) +
      (if d.flags.getD 2 false || d.flags.getD 3 false then d.payload.length else 0) := by
  unfold dataBody
  split <;> split <;> simp [qosBlock, paramsBytes_length] <;> omega

/-- DT6: the QoS/payload gates read the caller's `flags[1..3]`, not `inlineQosFlag`/`dataFlag`/`keyFlag`. -/
theorem dataBody_ignores_bool_fields (e : Endian) (d : DataSub) (q dt k : Bool) :
    dataBody e { d with inlineQosFlag := q, dataFlag := dt, keyFlag := k } = dataBody e d := rfl

/-- DT7: the header flags octet is `0x80·E + 0x40·Q + 0x20·D + 0x10·K`. -/
theorem data_flagsOctet (d : DataSub) :
    flagsOctet (dataFinalFlags d) =
      (if d.endiannessFlag then 128 else 0) + (if d.inlineQosFlag then 64 else 0) +
        (if d.dataFlag then 32 else 0) + (if d.keyFlag then 16 else 0) := by
  unfold dataFinalFlags
  cases d.endiannessFlag <;> cases d.inlineQosFlag <;> cases d.dataFlag <;> cases d.keyFlag <;> rfl

/-- DT8: after the call `flags[0..3]` are cleared, so later calls see different gates. -/
theorem data_low_flags_cleared (d : DataSub) :
    (dataFinalFlags d).take 4 = [false, false, false, false] := rfl

/-- DT9: the submessage id octet is the struct's `submessageId` (not forced to `DATA`). -/
theorem data_kind_octet (e : Endian) (d : DataSub) :
    (intendedSubmessage e d.submessageId (dataFinalFlags d) (dataBody e d)).head? =
      some (d.submessageId % 256) := rfl

/-- DT10: a body that fits in `RTPSMESSAGE_MAX_SIZE` is then appended to a 4-octet buffer and throws. -/
theorem createSubmessageData_throws (msg : Msg) (d : DataSub)
    (h : (dataBody (endianOfFlag0 d.flags) d).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageData msg d = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  apply createSubmessageGeneric_thrown _ _ _ _ _ _ h
  rw [dataBody_length]; omega

/-- DT11: a body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside and `createSubmessageData` returns `false`. -/
theorem createSubmessageData_tooLong (msg : Msg) (d : DataSub)
    (h : RTPSMESSAGE_MAX_SIZE < (dataBody (endianOfFlag0 d.flags) d).length) :
    createSubmessageData msg d = .returnedFalse :=
  createSubmessageGeneric_tooLong _ _ _ _ _ h

/-- DT12: when the body fits, `createMessageData` returns `false`. -/
theorem createMessageData_false (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (d : DataSub)
    (h : (dataBody (endianOfFlag0 d.flags) d).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createMessageData msg v0 v1 pfx d = .returnedFalse := by
  unfold createMessageData
  rw [createSubmessageData_throws _ _ h]
  rfl

/-- DT13: when the body is too long, `createMessageData` returns `true` with only the 20-octet header. -/
theorem createMessageData_headerOnly (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (hp : pfx.length = 12)
    (d : DataSub) (h : RTPSMESSAGE_MAX_SIZE < (dataBody (endianOfFlag0 d.flags) d).length) :
    createMessageData msg v0 v1 pfx d =
      .ok { buf := headerBytes (messageHeader v0 v1 pfx), maxSize := 20, endian := msg.endian } := by
  unfold createMessageData createMessageGeneric
  rw [createSubmessageData_tooLong _ _ h]
  have hl : (headerBytes (messageHeader v0 v1 pfx)).length = 20 := by
    simp [headerBytes, messageHeader, hp]
  unfold createHeader
  rw [addData_some (by simp [initCDRMsg, hl, RTPSMESSAGE_HEADER_SIZE])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `new CDRMessage_t()` executions in one call. -/
def dataHeapNew : Nat := 1
/-- `delete` executions in one call. -/
def dataHeapDelete : Nat := 0

/-- DT14: the heap `submsg` is never deleted: each call leaks one `CDRMessage_t`. -/
theorem data_leak : dataHeapNew - dataHeapDelete = 1 := rfl

/-- DT15: the intended wire message is 20 + 4 + body octets. -/
theorem data_intended_length (e : Endian) (v0 v1 : Nat) (pfx : List Nat) (hp : pfx.length = 12) (d : DataSub) :
    (intendedMessage (messageHeader v0 v1 pfx)
      (intendedSubmessage e DATA (dataFinalFlags d) (dataBody e d))).length = 24 + (dataBody e d).length := by
  simp [intendedMessage, intendedSubmessage, headerBytes, messageHeader, hp]; omega

end Moonds.Rtps.DataSubmessageEncoder



## FILE: /mnt/user-data/outputs/GapSubmessageEncoder.lean
/-!
# MODULE: gap_submessage_encoder
SOURCES: src/cpp/submessages/GapMsg.hpp
Models createMessageGap and createSubmessageGap: the 24-octet GAP body, the final flags and the faithful outcome of the buffer handling.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- The body endianness is BIGEND when the incoming flags[0] is set (gap_endian_set) and LITTLEEND otherwise (gap_endian_clear).
- The body is readerId, writerId, gapStart, gapList (gapBody_order), 24 octets (gapBody_length).
- Only the gap list's base is written; its bitmap never reaches the wire (gapBody_ignores_bitmap).
- The header flags octet is 0x80 E (gap_flagsOctet).
- flags[0] is cleared after the call (gap_flag0_cleared).
- The id octet is the struct's submessageId (gap_kind_octet).
- Appending the body to the 4-octet header buffer always throws (createSubmessageGap_throws).
- createMessageGap therefore always returns false (createMessageGap_false).
- The heap submsg is never deleted (gap_leak).
- The intended wire message is 48 octets (gap_intended_length).

## Form template identifiers
- SubmsgGap_t → Gap
- createSubmessageGap → createSubmessageGap / gapBody
- createMessageGap → createMessageGap
- flags layout → gapFinalFlags
-/

namespace Moonds.Rtps.GapSubmessageEncoder

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § Gap submessage

/-- `GAP = 0x08` in `SubmessageKind`. -/
def GAP : Nat := 0x08

/-- `SequenceNumberSet_t` as the creator sees it: a base and a bitmap of set members. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `SubmsgGap_t` as read and mutated by the creator. -/
structure Gap where
  submessageId : Nat
  flags : List Bool
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SequenceNumber
  gapList : SequenceNumberSet

/-- Body octets written into the heap `submsg`. -/
def gapBody (e : Endian) (g : Gap) : List Nat :=
  encEntityId e g.readerId ++ encEntityId e g.writerId ++ encSeqNum e g.gapStart ++
    encSeqNumSet e g.gapList.base

/-- `flags[7] = E`, `flags[0..6] = false`. -/
def gapFinalFlags (g : Gap) : List Bool :=
  [false, false, false, false, false, false, false, g.endiannessFlag]

/-- `createSubmessageGap(msg, SubM)`. -/
def createSubmessageGap (msg : Msg) (g : Gap) : Outcome Msg :=
  createSubmessageGeneric msg g.submessageId g.flags (gapFinalFlags g) (fun e => gapBody e g)

/-- `createMessageGap(msg, guidprefix, SubM)`; `v0 v1` are the never-initialized vendor octets. -/
def createMessageGap (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (g : Gap) : Outcome Msg :=
  createMessageGeneric msg (messageHeader v0 v1 pfx) (createSubmessageGap Msg.default g)

/-- GP1: the body endianness is BIGEND when the incoming `flags[0]` is set. -/
theorem gap_endian_set (g : Gap) (h : g.flags.getD 0 false = true) : endianOfFlag0 g.flags = .big := by
  unfold endianOfFlag0; rw [h]; rfl

/-- GP2: the body endianness is LITTLEEND when the incoming `flags[0]` is clear. -/
theorem gap_endian_clear (g : Gap) (h : g.flags.getD 0 false = false) : endianOfFlag0 g.flags = .little := by
  unfold endianOfFlag0; rw [h]; rfl

/-- GP3: the body is readerId, writerId, gapStart, gapList in that order. -/
theorem gapBody_order (e : Endian) (g : Gap) :
    gapBody e g = encEntityId e g.readerId ++ encEntityId e g.writerId ++ encSeqNum e g.gapStart ++
      encSeqNumSet e g.gapList.base := rfl

/-- GP4: the body is 4 + 4 + 8 + 8 = 24 octets. -/
theorem gapBody_length (e : Endian) (g : Gap) : (gapBody e g).length = 24 := by
  simp [gapBody]

/-- GP5: only the gap list's 64-bit base is written; its bitmap never reaches the wire. -/
theorem gapBody_ignores_bitmap (e : Endian) (g : Gap) (bm : List Bool) :
    gapBody e { g with gapList := { g.gapList with bitmap := bm } } = gapBody e g := rfl

/-- GP6: the header flags octet is `0x80·E`. -/
theorem gap_flagsOctet (g : Gap) :
    flagsOctet (gapFinalFlags g) = if g.endiannessFlag then 128 else 0 := by
  unfold gapFinalFlags
  cases g.endiannessFlag <;> rfl

/-- GP7: after the call `flags[0]` is cleared, so the endianness was chosen from the caller's flags. -/
theorem gap_flag0_cleared (g : Gap) : (gapFinalFlags g).getD 0 false = false := rfl

/-- GP8: the submessage id octet is the struct's `submessageId` (not forced to `GAP`). -/
theorem gap_kind_octet (e : Endian) (g : Gap) :
    (intendedSubmessage e g.submessageId (gapFinalFlags g) (gapBody e g)).head? = some (g.submessageId % 256) := rfl

/-- GP9: the header goes to a 4-octet buffer, so appending the 24-octet body throws `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGap_throws (msg : Msg) (g : Gap) :
    createSubmessageGap msg g = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  apply createSubmessageGeneric_thrown <;> simp [gapBody, RTPSMESSAGE_MAX_SIZE]

/-- GP10: `createMessageGap` therefore always returns `false`. -/
theorem createMessageGap_false (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (g : Gap) :
    createMessageGap msg v0 v1 pfx g = .returnedFalse := by
  unfold createMessageGap
  rw [createSubmessageGap_throws]
  rfl

/-- `new CDRMessage_t()` executions in one call. -/
def gapHeapNew : Nat := 1
/-- `delete` executions in one call. -/
def gapHeapDelete : Nat := 0

/-- GP11: the heap `submsg` is never deleted: each call leaks one `CDRMessage_t`. -/
theorem gap_leak : gapHeapNew - gapHeapDelete = 1 := rfl

/-- GP12: the intended wire message is 20 + 4 + 24 = 48 octets. -/
theorem gap_intended_length (e : Endian) (v0 v1 : Nat) (pfx : List Nat) (hp : pfx.length = 12) (g : Gap) :
    (intendedMessage (messageHeader v0 v1 pfx)
      (intendedSubmessage e GAP (gapFinalFlags g) (gapBody e g))).length = 48 := by
  simp [intendedMessage, intendedSubmessage, headerBytes, messageHeader, gapBody, hp]

end Moonds.Rtps.GapSubmessageEncoder



## FILE: /mnt/user-data/outputs/HeartbeatSubmessageEncoder.lean
/-!
# MODULE: heartbeat_submessage_encoder
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp
Models createMessageHeartbeat and createSubmessageHeartbeat: the 28-octet HEARTBEAT body, the final flags and the faithful outcome of the buffer handling.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- The body endianness is BIGEND when the incoming flags[0] is set (hb_endian_set) and LITTLEEND otherwise (hb_endian_clear).
- The body is readerId, writerId, firstSN, lastSN, count (hbBody_order), 28 octets (hbBody_length).
- The header flags octet is 0x80 E + 0x40 F + 0x20 L (hb_flagsOctet).
- flags[0] is cleared after the call (hb_flag0_cleared).
- The id octet is the struct's submessageId (hb_kind_octet).
- Appending the body to the 4-octet header buffer always throws (createSubmessageHeartbeat_throws).
- createMessageHeartbeat therefore always returns false (createMessageHeartbeat_false).
- The heap submsg is never deleted (hb_leak).
- The intended wire message is 52 octets (hb_intended_length).

## Form template identifiers
- SubmsgHeartbeat_t → Heartbeat
- createSubmessageHeartbeat → createSubmessageHeartbeat / hbBody
- createMessageHeartbeat → createMessageHeartbeat
- flags layout → hbFinalFlags
-/

namespace Moonds.Rtps.HeartbeatSubmessageEncoder

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § Heartbeat submessage

/-- `HEARTBEAT = 0x07` in `SubmessageKind`. -/
def HEARTBEAT : Nat := 0x07

/-- `SubmsgHeartbeat_t` as read and mutated by the creator. -/
structure Heartbeat where
  submessageId : Nat
  flags : List Bool
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SequenceNumber
  lastSN : SequenceNumber
  count : Nat

/-- Body octets written into the heap `submsg`. -/
def hbBody (e : Endian) (hb : Heartbeat) : List Nat :=
  encEntityId e hb.readerId ++ encEntityId e hb.writerId ++ encSeqNum e hb.firstSN ++
    encSeqNum e hb.lastSN ++ encLong e hb.count

/-- `flags[7] = E`, `flags[6] = F`, `flags[5] = L`, `flags[0..4] = false`. -/
def hbFinalFlags (hb : Heartbeat) : List Bool :=
  [false, false, false, false, false, hb.livelinessFlag, hb.finalFlag, hb.endiannessFlag]

/-- `createSubmessageHeartbeat(msg, HBSubM)`. -/
def createSubmessageHeartbeat (msg : Msg) (hb : Heartbeat) : Outcome Msg :=
  createSubmessageGeneric msg hb.submessageId hb.flags (hbFinalFlags hb) (fun e => hbBody e hb)

/-- `createMessageHeartbeat(msg, guidprefix, HBSubM)`; `v0 v1` are the never-initialized vendor octets. -/
def createMessageHeartbeat (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (hb : Heartbeat) : Outcome Msg :=
  createMessageGeneric msg (messageHeader v0 v1 pfx) (createSubmessageHeartbeat Msg.default hb)

/-- HB1: the body endianness is BIGEND when the incoming `flags[0]` is set. -/
theorem hb_endian_set (hb : Heartbeat) (h : hb.flags.getD 0 false = true) :
    endianOfFlag0 hb.flags = .big := by
  unfold endianOfFlag0; rw [h]; rfl

/-- HB2: the body endianness is LITTLEEND when the incoming `flags[0]` is clear. -/
theorem hb_endian_clear (hb : Heartbeat) (h : hb.flags.getD 0 false = false) :
    endianOfFlag0 hb.flags = .little := by
  unfold endianOfFlag0; rw [h]; rfl

/-- HB3: the body is readerId, writerId, firstSN, lastSN, count in that order. -/
theorem hbBody_order (e : Endian) (hb : Heartbeat) :
    hbBody e hb = encEntityId e hb.readerId ++ encEntityId e hb.writerId ++ encSeqNum e hb.firstSN ++
      encSeqNum e hb.lastSN ++ encLong e hb.count := rfl

/-- HB4: the body is 4 + 4 + 8 + 8 + 4 = 28 octets. -/
theorem hbBody_length (e : Endian) (hb : Heartbeat) : (hbBody e hb).length = 28 := by
  simp [hbBody]

/-- HB5: the header flags octet is `0x80·E + 0x40·F + 0x20·L`. -/
theorem hb_flagsOctet (hb : Heartbeat) :
    flagsOctet (hbFinalFlags hb) =
      (if hb.endiannessFlag then 128 else 0) + (if hb.finalFlag then 64 else 0) +
        (if hb.livelinessFlag then 32 else 0) := by
  unfold hbFinalFlags
  cases hb.endiannessFlag <;> cases hb.finalFlag <;> cases hb.livelinessFlag <;> rfl

/-- HB6: after the call `flags[0]` is cleared, so the endianness was chosen from the caller's flags. -/
theorem hb_flag0_cleared (hb : Heartbeat) : (hbFinalFlags hb).getD 0 false = false := rfl

/-- HB7: the submessage id octet is the struct's `submessageId` (not forced to `HEARTBEAT`). -/
theorem hb_kind_octet (e : Endian) (hb : Heartbeat) :
    (intendedSubmessage e hb.submessageId (hbFinalFlags hb) (hbBody e hb)).head? = some (hb.submessageId % 256) := by
  rfl

/-- HB8: the header goes to a 4-octet buffer, so appending the 28-octet body throws `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageHeartbeat_throws (msg : Msg) (hb : Heartbeat) :
    createSubmessageHeartbeat msg hb = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  apply createSubmessageGeneric_thrown <;> simp [hbBody, RTPSMESSAGE_MAX_SIZE]

/-- HB9: `createMessageHeartbeat` therefore always returns `false`. -/
theorem createMessageHeartbeat_false (msg : Msg) (v0 v1 : Nat) (pfx : List Nat) (hb : Heartbeat) :
    createMessageHeartbeat msg v0 v1 pfx hb = .returnedFalse := by
  unfold createMessageHeartbeat
  rw [createSubmessageHeartbeat_throws]
  rfl

/-- `new CDRMessage_t()` executions in one call. -/
def hbHeapNew : Nat := 1
/-- `delete` executions in one call. -/
def hbHeapDelete : Nat := 0

/-- HB10: the heap `submsg` is never deleted: each call leaks one `CDRMessage_t`. -/
theorem hb_leak : hbHeapNew - hbHeapDelete = 1 := rfl

/-- HB11: the intended wire message is 20 + 4 + 28 = 52 octets. -/
theorem hb_intended_length (e : Endian) (v0 v1 : Nat) (pfx : List Nat) (hp : pfx.length = 12) (hb : Heartbeat) :
    (intendedMessage (messageHeader v0 v1 pfx)
      (intendedSubmessage e HEARTBEAT (hbFinalFlags hb) (hbBody e hb))).length = 52 := by
  simp [intendedMessage, intendedSubmessage, headerBytes, messageHeader, hbBody, hp]

end Moonds.Rtps.HeartbeatSubmessageEncoder



## FILE: /mnt/user-data/outputs/RtpsSubmessageCatalog.lean
/-!
# MODULE: rtps_submessage_catalog
SOURCES: include/eprosimartps/rtps_messages.h
Models the RTPS message header, the SubmessageKind enumeration and the four submessage structures declared in rtps_messages.h. These are the shared vocabulary of the encoders.

## Source semantics
Reference: reference@9c151b1ee5b5. Constants from the git-media-stubbed rtps_common.h are taken from the first readable descendant (a3edacb).
- The SubmessageKind values are 0x01, 0x06-0x09, 0x0c-0x0f, 0x12, 0x13, 0x15, 0x16 (kind_codes).
- No two kinds share a value (kind_codes_nodup).
- Every kind fits in the one-octet submessageId field (kind_code_lt).
- The thirteen enumerators are the whole enumeration (kind_all_complete).
- Header_t() sets the protocol version to 2.1 (defaultHeader_version).
- Header_t() leaves vendorId uninitialized, so the wire carries whatever octets were there (defaultHeader_vendor_unset).
- submessageLength is an unsigned short, at most 65535 (submessageLength_le).
- SubmessageHeader_t has exactly eight flags (flags_count).
- Data has 4 flag fields, Heartbeat 3, AckNack 2, Gap 1, each starting with endiannessFlag (flagFields_shape).
- Every submessage struct starts its wire fields with readerId then writerId (wireFields_entity_first).

## Form template identifiers
- Header_t → Header / defaultHeader
- SubmessageKind → SubmessageKind (code)
- SubmessageHeader_t → SubmessageHeader
- SubmsgData_t/SubmsgHeartbeat_t/SubmsgAcknack_t/SubmsgGap_t → flagFields, wireFields
-/

namespace Moonds.Rtps.RtpsSubmessageCatalog

-- § Shared model (identical in every module of this theory so that each file verifies alone)

/-- `Endianness_t` from `rtps_all.h`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endian where
  | big
  | little
deriving DecidableEq, Repr

/-- Numeric value of an `Endianness_t` enumerator. -/
def Endian.code : Endian → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: `LITTLEEND` unless `__BIG_ENDIAN__` is defined (the x86-64 build host is little-endian). -/
def defaultEndian : Endian := .little

/-- `RTPSMESSAGE_MAX_SIZE` (value from `rtps_elements.h` at a3edacb, the first descendant where the stubbed header is readable). -/
def RTPSMESSAGE_MAX_SIZE : Nat := 2048
/-- `RTPSMESSAGE_HEADER_SIZE`: the RTPS message header is 20 octets. -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`: a submessage header is 4 octets. -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `ERR_CDRMESSAGE_BUFFER_FULL` from `rtps_error_codes.h`. -/
def ERR_CDRMESSAGE_BUFFER_FULL : Nat := 101
/-- `PID_SENTINEL` (value from `rtps_elem_parameter.h` at a3edacb). -/
def PID_SENTINEL : Nat := 1

/-- `n`-octet little-endian image of `v` (the in-memory layout of an integer on the host). -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: leBytes n (v / 256)

/-- Octets as written for a message of endianness `e` on a little-endian host:
native order when `e = DEFAULT_ENDIAN`, reversed otherwise. -/
def orient : Endian → List Nat → List Nat
  | .little, bs => bs
  | .big, bs => bs.reverse

/-- `CDRMessage_t`: `buffer[0 .. w_pos)` is `buf`, `max_size` is `maxSize`, `msg_endian` is `endian`. -/
structure Msg where
  buf : List Nat
  maxSize : Nat
  endian : Endian

/-- `w_pos`: the number of octets written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buf.length

/-- `CDRMessage_t()`: empty buffer, `max_size = RTPSMESSAGE_MAX_SIZE`, `msg_endian = BIGEND`. -/
def Msg.default : Msg := { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := .big }

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` octets, `w_pos = 0`; `msg_endian` is untouched. -/
def initCDRMsg (m : Msg) (size : Nat) : Msg := { m with buf := [], maxSize := size }

/-- `addData`: append when `w_pos + length ≤ max_size`, otherwise `throw ERR_CDRMESSAGE_BUFFER_FULL` (`none`). -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.buf.length + d.length ≤ m.maxSize then some { m with buf := m.buf ++ d } else none

/-- `addDataReversed`: the same bound check, octets written last-to-first. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `appendMsg(first, second)`: `addData(first, second.buffer, second.w_pos)`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buf

/-- Result of a creator function: normal return of `true`, `return false` from a `catch`, or an escaping `throw`. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | returnedFalse : Outcome α
  | thrown : Nat → Outcome α

/-- `addOctet` payload: one octet. -/
def encOctet (o : Nat) : List Nat := leBytes 1 o
/-- `addUshort` payload. -/
def encUshort (e : Endian) (v : Nat) : List Nat := orient e (leBytes 2 v)
/-- Two's-complement bit pattern of `v` on `bits` bits. -/
def twos (bits : Nat) (v : Int) : Nat := (v % ((2 ^ bits : Nat) : Int)).toNat
/-- `addLong` payload (the low 4 octets of the native `long`). -/
def encLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 4 (twos 32 v))
/-- `addULong` payload (the low 4 octets of the native `unsigned long`). -/
def encULong (e : Endian) (v : Nat) : List Nat := orient e (leBytes 4 v)
/-- `addLongLong` payload. -/
def encLongLong (e : Endian) (v : Int) : List Nat := orient e (leBytes 8 (twos 64 v))

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- `addEntityId` payload: key0,key1,key2,kind for BIGEND, kind,key2,key1,key0 otherwise. -/
def encEntityId : Endian → EntityId → List Nat
  | .big, i => [i.key0 % 256, i.key1 % 256, i.key2 % 256, i.kind % 256]
  | .little, i => [i.kind % 256, i.key2 % 256, i.key1 % 256, i.key0 % 256]

/-- `SequenceNumber_t`: signed `high`, unsigned `low`. -/
structure SequenceNumber where
  high : Int
  low : Nat

/-- `to64long()`: `high · 2^32 + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Int := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber` payload: `addLong(high)` then `addULong(low)`. -/
def encSeqNum (e : Endian) (sn : SequenceNumber) : List Nat := encLong e sn.high ++ encULong e sn.low

/-- `addSequenceNumberSet` payload: only `addLongLong(base.to64long())`. -/
def encSeqNumSet (e : Endian) (base : SequenceNumber) : List Nat := encLongLong e base.to64

/-- `Parameter_t`: identifier and value octets (`length` is the value length). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter` payload: id, length, then the value in native or reversed order. -/
def encParameter (e : Endian) (p : Parameter) : List Nat :=
  encUshort e p.pid ++ encUshort e p.value.length ++ orient e p.value

/-- Little-endian bit list to number: `flags[i]` contributes `BIT(i) = 2^i`. -/
def bitsLE : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsLE bs

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended 8-iteration reading of the loop). -/
def flagsOctet (fl : List Bool) : Nat := bitsLE (fl.take 8)

/-- `msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def endianOfFlag0 (fl : List Bool) : Endian := if fl.getD 0 false then .big else .little

/-- `Header_t`: protocol version, vendor id and GUID prefix. -/
structure Header where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat
  guidPrefix : List Nat

/-- Octets written by `createHeader`. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83] ++ encOctet h.major ++ encOctet h.minor ++ encOctet h.vendor0 ++
    encOctet h.vendor1 ++ (h.guidPrefix.take 12).map (· % 256)

/-- `createHeader(msg, H)`. -/
def createHeader (msg : Msg) (h : Header) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_HEADER_SIZE) (headerBytes h) with
  | some m => .ok m
  | none => .returnedFalse

/-- Octets written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endian) (kind : Nat) (fl : List Bool) (size : Nat) : List Nat :=
  encOctet kind ++ encOctet (flagsOctet fl) ++ encUshort e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (msg : Msg) (kind : Nat) (fl : List Bool) (size : Nat) : Outcome Msg :=
  match addData (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE) (subHeaderBytes msg.endian kind fl size) with
  | some m => .ok m
  | none => .returnedFalse

/-- The heap `CDRMessage_t` a `createSubmessageX` fills: fresh, `RTPSMESSAGE_MAX_SIZE`, endianness `e`. -/
def serializeBody (e : Endian) (body : List Nat) : Option Msg :=
  addData { buf := [], maxSize := RTPSMESSAGE_MAX_SIZE, endian := e } body

/-- Tail shared by every `createSubmessageX`: header into `msg` (return value ignored), then `appendMsg` outside the `try`. -/
def finishSubmessage (msg : Msg) (kind : Nat) (finalFlags : List Bool) (sub : Msg) : Outcome Msg :=
  let hdr := match createSubmessageHeader msg kind finalFlags sub.buf.length with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE
  match appendMsg hdr sub with
  | some m => .ok m
  | none => .thrown ERR_CDRMESSAGE_BUFFER_FULL

/-- Shape of every `createSubmessageX`: endianness from the incoming `flags[0]`, body inside `try`, then the tail. -/
def createSubmessageGeneric (msg : Msg) (kind : Nat) (flags0 finalFlags : List Bool)
    (body : Endian → List Nat) : Outcome Msg :=
  match serializeBody (endianOfFlag0 flags0) (body (endianOfFlag0 flags0)) with
  | none => .returnedFalse
  | some sub => finishSubmessage msg kind finalFlags sub

/-- Shape of every `createMessageX`: header (return ignored), local `submsg`, append; `catch` turns a throw into `false`. -/
def createMessageGeneric (msg : Msg) (h : Header) (sub : Outcome Msg) : Outcome Msg :=
  let m1 := match createHeader msg h with
    | .ok m => m
    | _ => initCDRMsg msg RTPSMESSAGE_HEADER_SIZE
  match sub with
  | .thrown _ => .returnedFalse
  | .returnedFalse => .ok m1
  | .ok s => match appendMsg m1 s with
    | some m => .ok m
    | none => .returnedFalse

/-- The `Header_t` built by `createMessageX`: version 2.1 (`PROTOCOLVERSION`), caller's prefix, vendor id left as found. -/
def messageHeader (vendor0 vendor1 : Nat) (prefix12 : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := vendor0, vendor1 := vendor1, guidPrefix := prefix12 }

/-- Intended (bug-free) submessage image: 4-octet header in the body's endianness, then the body. -/
def intendedSubmessage (e : Endian) (kind : Nat) (finalFlags : List Bool) (body : List Nat) : List Nat :=
  subHeaderBytes e kind finalFlags body.length ++ body

/-- Intended (bug-free) RTPS message: 20-octet header followed by one submessage. -/
def intendedMessage (h : Header) (sub : List Nat) : List Nat := headerBytes h ++ sub

/-- An `n`-octet image has `n` octets. -/
@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- Endian orientation never changes the octet count. -/
@[simp] theorem orient_length (e : Endian) (bs : List Nat) : (orient e bs).length = bs.length := by
  cases e <;> simp [orient]

/-- `addOctet` writes 1 octet. -/
@[simp] theorem encOctet_length (o : Nat) : (encOctet o).length = 1 := by simp [encOctet]
/-- `addUshort` writes 2 octets. -/
@[simp] theorem encUshort_length (e : Endian) (v : Nat) : (encUshort e v).length = 2 := by simp [encUshort]
/-- `addLong` writes 4 octets. -/
@[simp] theorem encLong_length (e : Endian) (v : Int) : (encLong e v).length = 4 := by simp [encLong]
/-- `addULong` writes 4 octets. -/
@[simp] theorem encULong_length (e : Endian) (v : Nat) : (encULong e v).length = 4 := by simp [encULong]
/-- `addLongLong` writes 8 octets. -/
@[simp] theorem encLongLong_length (e : Endian) (v : Int) : (encLongLong e v).length = 8 := by simp [encLongLong]
/-- `addEntityId` writes 4 octets. -/
@[simp] theorem encEntityId_length (e : Endian) (i : EntityId) : (encEntityId e i).length = 4 := by
  cases e <;> rfl
/-- `addSequenceNumber` writes 8 octets. -/
@[simp] theorem encSeqNum_length (e : Endian) (sn : SequenceNumber) : (encSeqNum e sn).length = 8 := by
  simp [encSeqNum]
/-- `addSequenceNumberSet` writes 8 octets. -/
@[simp] theorem encSeqNumSet_length (e : Endian) (b : SequenceNumber) : (encSeqNumSet e b).length = 8 := by
  simp [encSeqNumSet]
/-- The submessage header image has 4 octets. -/
@[simp] theorem subHeaderBytes_length (e : Endian) (k : Nat) (fl : List Bool) (s : Nat) :
    (subHeaderBytes e k fl s).length = 4 := by
  simp [subHeaderBytes]

/-- `addData` within capacity appends the octets. -/
theorem addData_some {m : Msg} {d : List Nat} (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = some { m with buf := m.buf ++ d } := by
  simp [addData, h]

/-- `addData` past capacity throws. -/
theorem addData_none {m : Msg} {d : List Nat} (h : ¬ m.buf.length + d.length ≤ m.maxSize) :
    addData m d = none := by
  simp [addData, h]

/-- After the 4-octet header fills its 4-octet buffer, appending any non-empty submessage overflows. -/
theorem finishSubmessage_thrown (msg sub : Msg) (k : Nat) (fl : List Bool) (hpos : 0 < sub.buf.length) :
    finishSubmessage msg k fl sub = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  have h4 : ([] : List Nat).length + (subHeaderBytes msg.endian k fl sub.buf.length).length ≤
      (initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE).maxSize := by
    simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]
  have hs : createSubmessageHeader msg k fl sub.buf.length =
      .ok { initCDRMsg msg RTPSMESSAGE_SUBMESSAGEHEADER_SIZE with
            buf := [] ++ subHeaderBytes msg.endian k fl sub.buf.length } := by
    unfold createSubmessageHeader
    rw [addData_some (by simpa [initCDRMsg] using h4)]
    simp [initCDRMsg]
  unfold finishSubmessage
  simp only [hs]
  rw [appendMsg, addData_none (by simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE]; omega)]

/-- A body of length `1 ..= RTPSMESSAGE_MAX_SIZE` makes every `createSubmessageX` throw `ERR_CDRMESSAGE_BUFFER_FULL`. -/
theorem createSubmessageGeneric_thrown (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hpos : 0 < (body (endianOfFlag0 f0)).length)
    (hle : (body (endianOfFlag0 f0)).length ≤ RTPSMESSAGE_MAX_SIZE) :
    createSubmessageGeneric msg k f0 ff body = .thrown ERR_CDRMESSAGE_BUFFER_FULL := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_some (by simpa using hle)]
  simp only
  exact finishSubmessage_thrown _ _ _ _ (by simpa using hpos)

/-- A body longer than `RTPSMESSAGE_MAX_SIZE` is caught inside `createSubmessageX`, which returns `false`. -/
theorem createSubmessageGeneric_tooLong (msg : Msg) (k : Nat) (f0 ff : List Bool) (body : Endian → List Nat)
    (hgt : RTPSMESSAGE_MAX_SIZE < (body (endianOfFlag0 f0)).length) :
    createSubmessageGeneric msg k f0 ff body = .returnedFalse := by
  unfold createSubmessageGeneric serializeBody
  rw [addData_none (by simp; omega)]

/-- A submessage that throws makes `createMessageX` return `false`. -/
theorem createMessageGeneric_of_thrown (msg : Msg) (h : Header) (c : Nat) :
    createMessageGeneric msg h (.thrown c) = .returnedFalse := rfl

/-- The intended submessage is the 4-octet header followed by the body. -/
theorem intendedSubmessage_length (e : Endian) (k : Nat) (ff : List Bool) (body : List Nat) :
    (intendedSubmessage e k ff body).length = 4 + body.length := by
  simp [intendedSubmessage]

-- § Submessage kinds (rtps_messages.h)

/-- `SubmessageKind`. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST | INFO_REPLY
  | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
deriving DecidableEq, Repr

/-- Numeric value of each `SubmessageKind` enumerator. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- All thirteen enumerators in declaration order. -/
def SubmessageKind.all : List SubmessageKind :=
  [.PAD, .ACKNACK, .HEARTBEAT, .GAP, .INFO_TS, .INFO_SRC, .INFO_REPLY_IP4, .INFO_DST, .INFO_REPLY,
   .NACK_FRAG, .HEARTBEAT_FRAG, .DATA, .DATA_FRAG]

/-- CT1: the enumerator values are 0x01, 0x06–0x09, 0x0c–0x0f, 0x12, 0x13, 0x15, 0x16. -/
theorem kind_codes :
    SubmessageKind.all.map SubmessageKind.code = [1, 6, 7, 8, 9, 12, 13, 14, 15, 18, 19, 21, 22] := rfl

/-- CT2: no two kinds share a value, so the id octet identifies the kind. -/
theorem kind_codes_nodup : (SubmessageKind.all.map SubmessageKind.code).Nodup := by decide

/-- CT3: every kind value fits in the one-octet `submessageId` field. -/
theorem kind_code_lt (k : SubmessageKind) : k.code < 256 := by
  cases k <;> decide

/-- CT4: the list of enumerators is complete. -/
theorem kind_all_complete (k : SubmessageKind) : k ∈ SubmessageKind.all := by
  cases k <;> decide

-- § Header_t

/-- `Header_t()`: `PROTOCOLVERSION(version)` (2.1, the value at a3edacb); `vendorId` and `guidPrefix` are left as found. -/
def defaultHeader (v0 v1 : Nat) (pfx : List Nat) : Header :=
  { major := 2, minor := 1, vendor0 := v0, vendor1 := v1, guidPrefix := pfx }

/-- CT5: the `Header_t` constructor sets the version to 2.1 whatever the uninitialized fields hold. -/
theorem defaultHeader_version (v0 v1 : Nat) (pfx : List Nat) :
    (defaultHeader v0 v1 pfx).major = 2 ∧ (defaultHeader v0 v1 pfx).minor = 1 := ⟨rfl, rfl⟩

/-- CT6: the vendor id is not initialized: the header image carries whatever octets were there. -/
theorem defaultHeader_vendor_unset (v0 v1 : Nat) (pfx : List Nat) :
    ((headerBytes (defaultHeader v0 v1 pfx)).drop 6).take 2 = [v0 % 256, v1 % 256] := rfl

-- § SubmessageHeader_t

/-- `SubmessageHeader_t`: kind, `unsigned short` length, eight flags. -/
structure SubmessageHeader where
  submessageId : SubmessageKind
  submessageLength : Fin 65536
  flags : Fin 8 → Bool

/-- CT7: `submessageLength` is an `unsigned short`, at most 65535. -/
theorem submessageLength_le (h : SubmessageHeader) : h.submessageLength.val ≤ 65535 := by
  have := h.submessageLength.isLt; omega

/-- CT8: there are exactly eight flags, matching the eight bits of the flags octet. -/
theorem flags_count : (List.finRange 8).length = 8 := by simp

-- § Submessage structures

/-- Boolean flag fields declared by each submessage struct (Data, Heartbeat, AckNack, Gap). -/
def flagFields : List (List String) :=
  [["endiannessFlag", "inlineQosFlag", "dataFlag", "keyFlag"],
   ["endiannessFlag", "finalFlag", "livelinessFlag"],
   ["endiannessFlag", "finalFlag"],
   ["endiannessFlag"]]

/-- CT9: Data declares 4 flag fields, Heartbeat 3, AckNack 2, Gap 1, each beginning with `endiannessFlag`. -/
theorem flagFields_shape :
    flagFields.map List.length = [4, 3, 2, 1] ∧ flagFields.all (fun l => l.head? == some "endiannessFlag") := by
  decide

/-- Wire fields of each submessage struct after the header, in declaration order. -/
def wireFields : List (List String) :=
  [["readerId", "writerId", "writerSN", "inlineQos", "serializedPayload"],
   ["readerId", "writerId", "firstSN", "lastSN", "count"],
   ["readerId", "writerId", "readerSNState", "count"],
   ["readerId", "writerId", "gapStart", "gapList"]]

/-- CT10: every submessage struct places `readerId` then `writerId` first. -/
theorem wireFields_entity_first : wireFields.all (fun l => l.take 2 == ["readerId", "writerId"]) := by
  decide

end Moonds.Rtps.RtpsSubmessageCatalog




[LIGHT FILES — structure only, no LAYER 1a/1b]
  src/cpp/submessages/DataSubMessage.hpp (86 lines)
  include/eprosimartps/MessageReceiver.h (33 lines)
  src/cpp/MessageReceiver.cpp (33 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  include/eprosimartps/rtps_all.h (45 lines)
  include/eprosimartps/rtps_error_codes.h (31 lines)
  utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp (89 lines)
  Makefile (24 lines)
  building/makefiles/eprosimartps.mk.REMOVED.git-id (1 lines)
  building/makefiles/eprosimartps.mk~.REMOVED.git-id (1 lines)
  include/eprosimartps/rtps_common.h.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (3 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (8 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (3 lines)
  output/eprosimartps/release/CDRMessageCreator.d (8 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile~.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/eProsimaLogo.png.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/mainpage.dox (25 lines)
  utils/pcTests/MessageCreatorTest/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (8 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
