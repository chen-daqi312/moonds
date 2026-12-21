
## FILE: /mnt/user-data/outputs/AckNackSubmessageSerializer.lean
/-!
# MODULE: acknack_submessage_serializer
SOURCES: src/cpp/submessages/AckNackMsg.hpp
Serialization of the RTPS ACKNACK submessage and of a full ACKNACK message.

## Source semantics
Body order from the incoming flags[0]; body = reader id, writer id, readerSNState (base only, 8 bytes),
count = 20 bytes; the SN-state bitmap is never written. Flags rewritten to [7]=E,[6]=F,[0..5]=false; id not forced.
createSubmessageAcknack never returns true; createMessageAcknack returns false for cap ≥ 20 (header-only true otherwise).
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- SubmsgAcknack_t → SubmsgAcknack; createSubmessageAcknack / createMessageAcknack → same names
- body → anBodyOp; flag rewrite → anFinalFlags
- CDRMessage_t → CdrMsg (buffer/w_pos → buf, max_size → maxSize, msg_endian → endian)
- ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull; `catch(int)` / escaping throw → Outcome.ret / Outcome.throws
- addData / addDataReversed / addOctet → addData / addDataReversed / addOctet
- addUshort, addLong/addULong/addLongLong, addEntityId, addParameter, addSequenceNumber(Set) → ushortOp, fixedOp 4/8, entityOp, paramOp, seqOp, snsetOp
- a block of writer calls → ChunkOp.seq; `if (c) {…}` → ChunkOp.when
- createHeader / createSubmessageHeader → createHeader / createSubmessageHeader
- RTPSMESSAGE_MAX_SIZE → cap (parameter)
-/

namespace MoonDDS.Theory.AckNackSubmessageSerializer

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § SubmsgAcknack_t

/-- `SubmsgAcknack_t`: incoming header, E/F flags, ids, `readerSNState`, `count`. -/
structure SubmsgAcknack where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SequenceNumberSet
  count : Nat

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def anBodyEndian (s : SubmsgAcknack) : Endianness := if s.header.flags 0 then .big else .little

/-- Body: reader id, writer id, `addSequenceNumberSet(readerSNState)`, `addLong(count)`. -/
def anBodyOp (s : SubmsgAcknack) : ChunkOp := ChunkOp.seq [
  entityOp s.readerId, entityOp s.writerId, snsetOp s.readerSNState, fixedOp 4 s.count]

/-- Flags after the rewrite: `[7]=E, [6]=F, [0..5]=false`. -/
def anFinalFlags (s : SubmsgAcknack) : Nat → Bool := fun i =>
  if i = 7 then s.endiannessFlag else if i = 6 then s.finalFlag
  else if i ≤ 5 then false else s.header.flags i

/-- Header passed to `createSubmessageHeader`. -/
def anFinalHeader (s : SubmsgAcknack) : SubmessageHeader :=
  { kind := s.header.kind, flags := anFinalFlags s }

/-- `createSubmessageAcknack(msg, SubM)`. -/
def createSubmessageAcknack (cap : Nat) (msg : CdrMsg) (s : SubmsgAcknack) : Outcome :=
  createSubmessage cap msg (s.header.flags 0) (anBodyOp s) (anFinalHeader s)

/-- `createMessageAcknack(msg, guidprefix, SubM)`. -/
def createMessageAcknack (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion) (vendor : Nat × Nat)
    (guid : List Nat) (s : SubmsgAcknack) : Bool × CdrMsg :=
  createMessage cap msg { version := v, vendorId := vendor, guidPrefix := guid }
    (fun m => createSubmessageAcknack cap m s)

-- § layout

/-- The body is big endian iff the incoming `flags[0]` is set. -/
theorem an_endian_from_flag0 (s : SubmsgAcknack) :
    (s.header.flags 0 = true → anBodyEndian s = .big) ∧
    (s.header.flags 0 = false → anBodyEndian s = .little) := by
  unfold anBodyEndian; constructor <;> intro h <;> simp [h]

/-- The body is exactly `entity ++ entity ++ base(8) ++ count(4)`. -/
theorem an_body_bytes (s : SubmsgAcknack) (e : Endianness) :
    (anBodyOp s).bytes e =
      entityBytes e s.readerId ++ entityBytes e s.writerId ++
      fixedBytes 8 e s.readerSNState.base.to64 ++ fixedBytes 4 e s.count := by
  simp [anBodyOp, ChunkOp.seq, entityOp, snsetOp, fixedOp]

/-- The ACKNACK body is always 20 bytes. -/
theorem an_body_length (s : SubmsgAcknack) (e : Endianness) :
    ((anBodyOp s).bytes e).length = 20 := by
  rw [an_body_bytes]; simp [entityBytes_length, fixedBytes_length]

/-- The SN‑state bitmap never reaches the wire: the body only depends on its base. -/
theorem an_bitmap_ignored (s : SubmsgAcknack) (bm : List Bool) (e : Endianness) :
    (anBodyOp s).bytes e =
      (anBodyOp { s with readerSNState := { s.readerSNState with bitmap := bm } }).bytes e := by
  simp [an_body_bytes]

-- § flags

/-- After the call `flags[0..5]` are cleared. -/
theorem an_low_flags_cleared (s : SubmsgAcknack) (i : Nat) (hi : i ≤ 5) :
    anFinalFlags s i = false := by
  unfold anFinalFlags
  rw [if_neg (by omega), if_neg (by omega), if_pos hi]

/-- `flags[7..6] = E, F`. -/
theorem an_high_flags (s : SubmsgAcknack) :
    anFinalFlags s 7 = s.endiannessFlag ∧ anFinalFlags s 6 = s.finalFlag := by
  simp [anFinalFlags]

/-- Flags octet: `E·0x80 + F·0x40`. -/
theorem an_flags_octet (s : SubmsgAcknack) :
    flagsByte (anFinalFlags s) =
      (if s.endiannessFlag then 128 else 0) + (if s.finalFlag then 64 else 0) := by
  simp [flagsByte, flagBit, anFinalFlags]
  omega

/-- The RTPS E bit (bit 0) of the emitted octet is always 0. -/
theorem an_flags_bit0_zero (s : SubmsgAcknack) : flagsByte (anFinalFlags s) % 2 = 0 := by
  rw [an_flags_octet]
  split <;> split <;> simp

/-- The submessage id written is the incoming one (not forced to `ACKNACK`). -/
theorem an_kind_from_input (s : SubmsgAcknack) : (anFinalHeader s).kind = s.header.kind := rfl

-- § outcome

/-- With `cap ≥ 20` the append behind the 4‑byte header throws. -/
theorem createSubmessageAcknack_throws (cap : Nat) (msg : CdrMsg) (s : SubmsgAcknack)
    (hcap : 20 ≤ cap) : createSubmessageAcknack cap msg s = .throws .bufferFull :=
  createSubmessage_throws cap msg _ _ _ _
    (body_run_ok cap _ _ (by rw [an_body_length]; exact hcap))
    (by show 0 < ((anBodyOp s).bytes _).length; rw [an_body_length]; omega)

/-- With `cap < 20` the body overflows: `false`, `msg` untouched. -/
theorem createSubmessageAcknack_overflow (cap : Nat) (msg : CdrMsg) (s : SubmsgAcknack)
    (hcap : cap < 20) : createSubmessageAcknack cap msg s = .ret false msg :=
  createSubmessage_bodyError cap msg _ _ _ _ (body_run_err cap _ _ (by rw [an_body_length]; exact hcap))

/-- `createSubmessageAcknack` never returns `true`. -/
theorem createSubmessageAcknack_never_true (cap : Nat) (msg : CdrMsg) (s : SubmsgAcknack)
    (m : CdrMsg) : createSubmessageAcknack cap msg s ≠ .ret true m :=
  createSubmessage_never_true cap msg _ _ _ (by rw [an_body_length]; omega) m

/-- `createMessageAcknack` returns `false` whenever `cap ≥ 20`. -/
theorem createMessageAcknack_false (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (s : SubmsgAcknack) (hcap : 20 ≤ cap) :
    (createMessageAcknack cap msg v vendor guid s).1 = false :=
  createMessage_false_of_fit cap msg _ _ _ _ (by rw [an_body_length]; omega)
    (by rw [an_body_length]; exact hcap)

/-- A `true` result carries only the 20‑byte RTPS header. -/
theorem createMessageAcknack_true_headerOnly (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (hg : guid.length = 12) (s : SubmsgAcknack)
    (ht : (createMessageAcknack cap msg v vendor guid s).1 = true) :
    (createMessageAcknack cap msg v vendor guid s).2.buf =
      headerBytes { version := v, vendorId := vendor, guidPrefix := guid } :=
  createMessage_true_headerOnly cap msg _ hg _ _ _ (by rw [an_body_length]; omega) _ rfl ht

end MoonDDS.Theory.AckNackSubmessageSerializer



## FILE: /mnt/user-data/outputs/CdrMessageBuffer.lean
/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h
Bounded output buffer `CDRMessage_t` and the buffer-level contracts declared by `CDRMessageCreator`.

## Source semantics
`CDRMessage_t()` starts with w_pos 0, no buffer, max_size RTPSMESSAGE_MAX_SIZE and BIGEND; the
destructor frees the buffer. `initCDRMsg(msg,size)` replaces the buffer, sets max_size = size and
w_pos = 0 but keeps msg_endian; the overload without size uses RTPSMESSAGE_MAX_SIZE. `appendMsg`
appends the second message's written bytes to the first and succeeds iff they fit. Buffers created
for a header (20) or submessage header (4) are full once those bytes are written.
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- CDRMessage_t() → emptyMsg cap; initCDRMsg(msg,size) → initCDRMsg; initCDRMsg(msg) → initCDRMsgDefault
- appendMsg → appendMsg
- CDRMessage_t → CdrMsg (buffer/w_pos → buf, max_size → maxSize, msg_endian → endian)
- ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull; `catch(int)` / escaping throw → Outcome.ret / Outcome.throws
- addData / addDataReversed / addOctet → addData / addDataReversed / addOctet
- addUshort, addLong/addULong/addLongLong, addEntityId, addParameter, addSequenceNumber(Set) → ushortOp, fixedOp 4/8, entityOp, paramOp, seqOp, snsetOp
- a block of writer calls → ChunkOp.seq; `if (c) {…}` → ChunkOp.when
- createHeader / createSubmessageHeader → createHeader / createSubmessageHeader
- RTPSMESSAGE_MAX_SIZE → cap (parameter)
-/

namespace MoonDDS.Theory.CdrMessageBuffer

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § CDRMessage_t

/-- The constructor: `w_pos = 0`, no data, `max_size = RTPSMESSAGE_MAX_SIZE`, `BIGEND`. -/
theorem ctor_fields (cap : Nat) :
    (emptyMsg cap).buf = [] ∧ (emptyMsg cap).maxSize = cap ∧ (emptyMsg cap).endian = .big :=
  ⟨rfl, rfl, rfl⟩

/-- A freshly constructed message is well formed. -/
theorem ctor_wf (cap : Nat) : (emptyMsg cap).wf := by simp [CdrMsg.wf, emptyMsg]

/-- `initCDRMsg(msg, size)` resets `w_pos` to 0 and sets `max_size = size`. -/
theorem init_fields (m : CdrMsg) (size : Nat) :
    (initCDRMsg m size).buf = [] ∧ (initCDRMsg m size).maxSize = size := ⟨rfl, rfl⟩

/-- `initCDRMsg` does not touch `msg_endian`. -/
theorem init_keeps_endian (m : CdrMsg) (size : Nat) : (initCDRMsg m size).endian = m.endian := rfl

/-- `initCDRMsg` yields a well‑formed message. -/
theorem init_wf (m : CdrMsg) (size : Nat) : (initCDRMsg m size).wf := by
  simp [CdrMsg.wf, initCDRMsg]

/-- Re‑initializing discards the earlier initialization entirely. -/
theorem init_init (m : CdrMsg) (a b : Nat) : initCDRMsg (initCDRMsg m a) b = initCDRMsg m b := rfl

/-- `initCDRMsg(msg)` (no size) is `initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE)`. -/
def initCDRMsgDefault (cap : Nat) (m : CdrMsg) : CdrMsg := initCDRMsg m cap

/-- The default‑size overload has `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem init_default_size (cap : Nat) (m : CdrMsg) : (initCDRMsgDefault cap m).maxSize = cap := rfl

-- § interface contracts of CDRMessageCreator

/-- `appendMsg(first, second)`: `addData(first, second->buffer, second->w_pos)`. -/
def appendMsg (first second : CdrMsg) : Except CdrError CdrMsg := addData first second.buf

/-- `appendMsg` succeeds iff the second message's bytes fit in the first. -/
theorem append_ok_iff (a b : CdrMsg) :
    (∃ m, appendMsg a b = .ok m) ↔ a.buf.length + b.buf.length ≤ a.maxSize := by
  unfold appendMsg addData
  constructor
  · rintro ⟨m, hm⟩; split at hm
    · cases hm
    · omega
  · intro h; exact ⟨_, if_neg (by omega)⟩

/-- On success `appendMsg` concatenates the buffers. -/
theorem append_concat (a b m : CdrMsg) (h : appendMsg a b = .ok m) : m.buf = a.buf ++ b.buf :=
  (addData_ok a m b.buf h).1

/-- Appending an empty message is a no‑op (for a well‑formed target). -/
theorem append_empty (a : CdrMsg) (cap : Nat) (h : a.wf) : appendMsg a (emptyMsg cap) = .ok a :=
  addData_nil a h

/-- `addData` keeps `max_size` and `msg_endian`, and preserves well‑formedness. -/
theorem addData_preserves (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf :=
  let ⟨_, a, b, c⟩ := addData_ok m m' d h; ⟨a, b, c⟩

/-- A message initialized with `RTPSMESSAGE_HEADER_SIZE` is full after the 20‑byte header:
no further byte can be appended. -/
theorem header_buffer_full (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12)
    (d : List Nat) (hd : 0 < d.length) :
    addData (createHeader m h).2 d = .error .bufferFull := by
  rw [createHeader_eq m h hp]
  unfold addData
  rw [if_pos (by simp [headerBytes, hp]; omega)]

/-- A message initialized with `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` is full after its 4 bytes. -/
theorem subheader_buffer_full (m : CdrMsg) (sh : SubmessageHeader) (n : Nat) (hm : CdrMsg)
    (h : createSubmessageHeader m sh n = .ok hm) (d : List Nat) (hd : 0 < d.length) :
    addData hm d = .error .bufferFull := by
  rw [createSubmessageHeader_eq] at h
  cases h
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

end MoonDDS.Theory.CdrMessageBuffer



## FILE: /mnt/user-data/outputs/CdrPrimitiveSerializer.lean
/-!
# MODULE: cdr_primitive_serializer
SOURCES: src/cpp/CDRMessageCreator.cpp
Byte-level writers of the RTPS message creator: bounded copy, endian-aware integers, entity ids, parameters, sequence numbers, the RTPS header and the submessage header.

## Source semantics
addData throws ERR_CDRMESSAGE_BUFFER_FULL iff w_pos+length > max_size, otherwise appends;
addDataReversed is the same with reversed bytes. Integers are written in host order when msg_endian
equals DEFAULT_ENDIAN, reversed otherwise; unsigned short keeps 16 bits and long 32 bits. Entity ids are
key[0..2],kind for BIGEND and the reversal otherwise (compared with BIGEND, not DEFAULT_ENDIAN).
A parameter is id, length, value (value reversed in non-default order). A sequence number is high then
low; a sequence-number set writes only base.to64long() (8 bytes, bitmap dropped). createHeader writes
20 bytes and returns true; createSubmessageHeader writes id, flags octet and the length in msg_endian.
The flag loop `for(uint i=7;i>=0;i--)` has a guard that is always true (unsigned wrap): the intended
octet (bit i = flags[i]) is modelled, the defect is stated as theorems.
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- CDRMessage_t → CdrMsg (buffer/w_pos → buf, max_size → maxSize, msg_endian → endian)
- ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull; `catch(int)` / escaping throw → Outcome.ret / Outcome.throws
- addData / addDataReversed / addOctet → addData / addDataReversed / addOctet
- addUshort, addLong/addULong/addLongLong, addEntityId, addParameter, addSequenceNumber(Set) → ushortOp, fixedOp 4/8, entityOp, paramOp, seqOp, snsetOp
- a block of writer calls → ChunkOp.seq; `if (c) {…}` → ChunkOp.when
- createHeader / createSubmessageHeader → createHeader / createSubmessageHeader
- RTPSMESSAGE_MAX_SIZE → cap (parameter)
-/

namespace MoonDDS.Theory.CdrPrimitiveSerializer

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § addData / addDataReversed / addOctet

/-- `addData` throws `ERR_CDRMESSAGE_BUFFER_FULL` exactly when `w_pos + length > max_size`. -/
theorem addData_throws_iff (m : CdrMsg) (d : List Nat) :
    addData m d = .error .bufferFull ↔ m.buf.length + d.length > m.maxSize := by
  unfold addData; split <;> simp_all

/-- Otherwise it copies the bytes at `w_pos` and advances `w_pos` by `length`. -/
theorem addData_appends (m : CdrMsg) (d : List Nat) (h : m.buf.length + d.length ≤ m.maxSize) :
    addData m d = .ok { m with buf := m.buf ++ d } := by
  unfold addData; rw [if_neg (by omega)]

/-- `addDataReversed` writes `data[length-1-i]` at `w_pos + i`, i.e. the reversed bytes. -/
theorem addDataReversed_appends (m : CdrMsg) (d : List Nat) (h : m.buf.length + d.length ≤ m.maxSize) :
    addDataReversed m d = .ok { m with buf := m.buf ++ d.reverse } := by
  unfold addDataReversed; rw [if_neg (by omega)]

/-- `addOctet` appends a single byte. -/
theorem addOctet_eq (m : CdrMsg) (o : Nat) : addOctet m o = addData m [o] := rfl

-- § addUshort / addLong / addULong / addLongLong

/-- Default endian: `addUshort` writes LSB first. -/
theorem ushort_little (u : Nat) : ushortBytes .little u = [u % 256, u / 256 % 256] := by
  simp [ushortBytes, defaultEndian, leBytes]

/-- Other endian: `addUshort` writes `o[1]` then `o[0]` (MSB first). -/
theorem ushort_big (u : Nat) : ushortBytes .big u = [u / 256 % 256, u % 256] := by
  simp [ushortBytes, defaultEndian, leBytes]

/-- Only the low 16 bits are written (`unsigned short`). -/
theorem ushort_trunc (e : Endianness) (u : Nat) : ushortBytes e (u % 65536) = ushortBytes e u := by
  unfold ushortBytes leBytes leBytes leBytes
  have h1 : u % 65536 % 256 = u % 256 := by omega
  have h2 : u % 65536 / 256 % 256 = u / 256 % 256 := by omega
  simp [h1, h2]

/-- `addLong`/`addULong` write 4 bytes; `addLongLong` writes 8. -/
theorem fixed_sizes (e : Endianness) (v : Nat) :
    (fixedBytes 4 e v).length = 4 ∧ (fixedBytes 8 e v).length = 8 :=
  ⟨fixedBytes_length 4 e v, fixedBytes_length 8 e v⟩

/-- `addLong` in big endian is MSB first. -/
theorem long_big (v : Nat) :
    fixedBytes 4 .big v = [v / 2^24 % 256, v / 2^16 % 256, v / 2^8 % 256, v % 256] := by
  simp [fixedBytes, defaultEndian, leBytes, Nat.div_div_eq_div_mul]

/-- `addLong` in little endian is LSB first. -/
theorem long_little (v : Nat) :
    fixedBytes 4 .little v = [v % 256, v / 2^8 % 256, v / 2^16 % 256, v / 2^24 % 256] := by
  simp [fixedBytes, defaultEndian, leBytes, Nat.div_div_eq_div_mul]

/-- Only the low 32 bits of a (64‑bit) `long` reach the wire. -/
theorem long_trunc (e : Endianness) (v : Nat) : fixedBytes 4 e (v % 2^32) = fixedBytes 4 e v := by
  have h0 : v % 2^32 % 256 = v % 256 := by omega
  have h1 : v % 2^32 / 256 % 256 = v / 256 % 256 := by omega
  have h2 : v % 2^32 / 256 / 256 % 256 = v / 256 / 256 % 256 := by omega
  have h3 : v % 2^32 / 256 / 256 / 256 % 256 = v / 256 / 256 / 256 % 256 := by omega
  simp [fixedBytes, leBytes, h0, h1, h2, h3]

-- § addEntityId

/-- `BIGEND`: key[0], key[1], key[2], kind. -/
theorem entity_big (id : EntityId) : entityBytes .big id = [id.key0, id.key1, id.key2, id.kind] := by
  simp [entityBytes]

/-- Otherwise: kind, key[2], key[1], key[0] — the reversal. -/
theorem entity_little (id : EntityId) : entityBytes .little id = (entityBytes .big id).reverse := by
  simp [entityBytes]

-- § addParameter

/-- A parameter is id (2) + length (2) + value bytes. -/
theorem param_length (e : Endianness) (p : Parameter) :
    ((paramOp p).bytes e).length = 4 + p.value.length := by
  simp only [paramOp, ChunkOp.seq, ushortOp, payloadOp, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.length_append, ushortBytes_length]
  split <;> simp <;> omega

/-- In non‑default endian the value bytes are reversed. -/
theorem param_value_reversed (p : Parameter) :
    (paramOp p).bytes .big =
      ushortBytes .big p.pid ++ ushortBytes .big p.value.length ++ p.value.reverse := by
  simp [paramOp, ChunkOp.seq, ushortOp, payloadOp, defaultEndian]

-- § addSequenceNumber / addSequenceNumberSet

/-- `addSequenceNumber`: `high` (4 bytes) then `low` (4 bytes). -/
theorem seq_bytes (e : Endianness) (sn : SequenceNumber) :
    (seqOp sn).bytes e = fixedBytes 4 e sn.high ++ fixedBytes 4 e sn.low := by
  simp [seqOp, ChunkOp.seq, fixedOp]

/-- `addSequenceNumberSet` writes only `base.to64long()` as 8 bytes. -/
theorem snset_bytes (e : Endianness) (s : SequenceNumberSet) :
    (snsetOp s).bytes e = fixedBytes 8 e (s.base.high * 2 ^ 32 + s.base.low) := rfl

/-- The bitmap of a `SequenceNumberSet_t` is never serialized. -/
theorem snset_bitmap_ignored (e : Endianness) (s : SequenceNumberSet) (bm : List Bool) :
    (snsetOp s).bytes e = (snsetOp { s with bitmap := bm }).bytes e := rfl

-- § createHeader / createSubmessageHeader

/-- `createHeader` writes "RTPS", version, vendor and prefix — 20 bytes — and returns `true`. -/
theorem createHeader_spec (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    (createHeader m h).1 = true ∧ (createHeader m h).2.buf = headerBytes h ∧
    (createHeader m h).2.buf.length = 20 := by
  rw [createHeader_eq m h hp]; simp [headerBytes, hp]

/-- `createSubmessageHeader`: id, flags octet, then `submsgsize` via `addUshort` in `msg_endian`. -/
theorem createSubmessageHeader_spec (m : CdrMsg) (sh : SubmessageHeader) (n : Nat) :
    createSubmessageHeader m sh n =
      .ok { buf := [sh.kind.code, flagsByte sh.flags] ++ ushortBytes m.endian n,
            maxSize := 4, endian := m.endian } :=
  createSubmessageHeader_eq m sh n

/-- The length field holds `w_pos` truncated to `unsigned short`. -/
theorem subheader_len_trunc (e : Endianness) (sh : SubmessageHeader) (n : Nat) :
    subHeaderBytes e sh (n % 65536) = subHeaderBytes e sh n := by
  simp [subHeaderBytes, ushort_trunc]

-- § the flags loop `for (uint i = 7; i >= 0; i--)`

/-- The guard `i >= 0` holds for every 32‑bit unsigned value, so it never stops the loop. -/
theorem flags_loop_guard_always (i : Fin (2 ^ 32)) : i.val ≥ 0 := Nat.zero_le _

/-- Decrementing `uint` 0 wraps to 4294967295 (and indexes `flags[]` out of bounds). -/
theorem flags_loop_wraps : (0 + 2 ^ 32 - 1) % 2 ^ 32 = 4294967295 ∧ 4294967295 ≥ 8 := by decide

/-- Intended result of the loop: an octet whose bit `i` is `flags[i]`; always `< 256`. -/
theorem flags_octet_bound (f : Nat → Bool) : flagsByte f ≤ 255 := by
  unfold flagsByte
  rcases flagBit_cases f 0 with h0 | h0 <;> rcases flagBit_cases f 1 with h1 | h1 <;>
  rcases flagBit_cases f 2 with h2 | h2 <;> rcases flagBit_cases f 3 with h3 | h3 <;>
  rcases flagBit_cases f 4 with h4 | h4 <;> rcases flagBit_cases f 5 with h5 | h5 <;>
  rcases flagBit_cases f 6 with h6 | h6 <;> rcases flagBit_cases f 7 with h7 | h7 <;>
  simp_all

-- § exception discipline of createHeader

/-- The `try/catch(int)` in `createHeader` never fires for a 12‑octet prefix. -/
theorem createHeader_never_false (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    (createHeader m h).1 ≠ false := by
  rw [createHeader_eq m h hp]; simp

end MoonDDS.Theory.CdrPrimitiveSerializer



## FILE: /mnt/user-data/outputs/DataSubmessageSerializer.lean
/-!
# MODULE: data_submessage_serializer
SOURCES: src/cpp/submessages/DataMsg.hpp
Serialization of the RTPS DATA submessage and of a full DATA message (header + submessage).

## Source semantics
The body uses flags[0] of the *incoming* header for its order (set → BIGEND) and writes extra flags 0,
octets-to-inline-QoS 12, reader id, writer id, writer SN, then the inline QoS + PID_SENTINEL + 0 iff flags[1],
then the payload iff flags[2]||flags[3] (reversed in non-default order). Only afterwards flags are rewritten:
[7]=E,[6]=Q,[5]=D,[4]=K,[0..3]=false, so the E bit lands on 0x80 and bit 0 is always 0; the id is not forced to DATA.
The submessage header goes into a 4-byte buffer and appending the ≥20-byte body throws outside the try:
createSubmessageData never returns true, and createMessageData returns false whenever the body fits,
or true with only the 20-byte header when it does not.
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- SubmsgData_t → SubmsgData; createSubmessageData → createSubmessageData; createMessageData → createMessageData
- body statement block → dataBodyOp; flag rewrite → dataFinalFlags
- CDRMessage_t → CdrMsg (buffer/w_pos → buf, max_size → maxSize, msg_endian → endian)
- ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull; `catch(int)` / escaping throw → Outcome.ret / Outcome.throws
- addData / addDataReversed / addOctet → addData / addDataReversed / addOctet
- addUshort, addLong/addULong/addLongLong, addEntityId, addParameter, addSequenceNumber(Set) → ushortOp, fixedOp 4/8, entityOp, paramOp, seqOp, snsetOp
- a block of writer calls → ChunkOp.seq; `if (c) {…}` → ChunkOp.when
- createHeader / createSubmessageHeader → createHeader / createSubmessageHeader
- RTPSMESSAGE_MAX_SIZE → cap (parameter)
-/

namespace MoonDDS.Theory.DataSubmessageSerializer

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § SubmsgData_t

/-- `SubmsgData_t`: the incoming `SubmessageHeader` (its `flags` are read *before* they are
rewritten), the four semantic flags, ids, writer SN, inline QoS and serialized payload. -/
structure SubmsgData where
  header : SubmessageHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : SequenceNumber
  inlineQos : List Parameter
  payload : List Nat

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def dataBodyEndian (s : SubmsgData) : Endianness := if s.header.flags 0 then .big else .little

/-- Body of `createSubmessageData`, statement by statement: extra flags `0`, octets‑to‑inline‑QoS,
reader id, writer id, writer SN, [if `flags[1]`] parameters + `PID_SENTINEL` + `0`,
[if `flags[2] || flags[3]`] the payload. -/
def dataBodyOp (s : SubmsgData) : ChunkOp := ChunkOp.seq [
  ushortOp 0,
  ushortOp OCTETSTOINLINEQOS_DATASUBMSG,
  entityOp s.readerId,
  entityOp s.writerId,
  seqOp s.writerSN,
  ChunkOp.when (s.header.flags 1)
    (ChunkOp.seq (s.inlineQos.map paramOp ++ [ushortOp PID_SENTINEL, ushortOp 0])),
  ChunkOp.when (s.header.flags 2 || s.header.flags 3) (payloadOp s.payload)]

/-- Flags after the rewrite: `[7]=E, [6]=Q, [5]=D, [4]=K, [0..3]=false`. -/
def dataFinalFlags (s : SubmsgData) : Nat → Bool := fun i =>
  if i = 7 then s.endiannessFlag else if i = 6 then s.inlineQosFlag
  else if i = 5 then s.dataFlag else if i = 4 then s.keyFlag
  else if i ≤ 3 then false else s.header.flags i

/-- Header passed to `createSubmessageHeader`: the id is the incoming one, flags rewritten. -/
def dataFinalHeader (s : SubmsgData) : SubmessageHeader :=
  { kind := s.header.kind, flags := dataFinalFlags s }

/-- `createSubmessageData(msg, DataSubM)` with `RTPSMESSAGE_MAX_SIZE = cap`. -/
def createSubmessageData (cap : Nat) (msg : CdrMsg) (s : SubmsgData) : Outcome :=
  createSubmessage cap msg (s.header.flags 0) (dataBodyOp s) (dataFinalHeader s)

/-- `createMessageData(msg, guidprefix, DataSubM)`; `Header_t()` supplies version and vendor. -/
def createMessageData (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion) (vendor : Nat × Nat)
    (guid : List Nat) (s : SubmsgData) : Bool × CdrMsg :=
  createMessage cap msg { version := v, vendorId := vendor, guidPrefix := guid }
    (fun m => createSubmessageData cap m s)

/-- Serialized size of the inline QoS parameters: `2 + 2 + length` each. -/
def qosLength (l : List Parameter) : Nat := (l.map (fun p => 4 + p.value.length)).sum

-- § layout

/-- The body is written in big endian iff the *incoming* `flags[0]` is set. -/
theorem data_endian_from_flag0 (s : SubmsgData) :
    (s.header.flags 0 = true → dataBodyEndian s = .big) ∧
    (s.header.flags 0 = false → dataBodyEndian s = .little) := by
  unfold dataBodyEndian; constructor <;> intro h <;> simp [h]

/-- Each parameter occupies `4 + length` bytes. -/
theorem params_length (l : List Parameter) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map paramOp)).flatten.length = qosLength l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, qosLength, List.sum_cons]
    simp only [paramOp, ChunkOp.seq, ushortOp, payloadOp, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.length_append, ushortBytes_length]
    split <;> simp <;> omega

/-- Parameter sizes, in the summed form. -/
theorem params_length' (l : List Parameter) (e : Endianness) :
    (List.map (List.length ∘ (fun o => o.bytes e) ∘ paramOp) l).sum = qosLength l := by
  have := params_length l e
  simpa [List.length_flatten, List.map_map] using this

/-- Body size: 20 fixed bytes, plus inline QoS and sentinel (4) iff `flags[1]`, plus the payload
iff `flags[2] || flags[3]`. -/
theorem data_body_length (s : SubmsgData) (e : Endianness) :
    ((dataBodyOp s).bytes e).length =
      20 + (if s.header.flags 1 then qosLength s.inlineQos + 4 else 0)
         + (if s.header.flags 2 || s.header.flags 3 then s.payload.length else 0) := by
  have hp : ((payloadOp s.payload).bytes e).length = s.payload.length := by
    simp only [payloadOp]; split <;> simp
  simp only [dataBodyOp, ChunkOp.seq, ChunkOp.when, ushortOp, entityOp, seqOp, fixedOp,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.length_append,
    ushortBytes_length, entityBytes_length, fixedBytes_length, List.map_append,
    List.flatten_append]
  cases s.header.flags 1 <;> cases (s.header.flags 2 || s.header.flags 3) <;>
    simp [ushortBytes_length, hp, params_length'] <;> omega

/-- The body is never shorter than 20 bytes. -/
theorem data_body_nonempty (s : SubmsgData) (e : Endianness) :
    20 ≤ ((dataBodyOp s).bytes e).length := by
  rw [data_body_length]; omega

/-- Little endian: extra flags `00 00`, octets‑to‑inline‑QoS `0C 00`. -/
theorem data_body_prefix_little (s : SubmsgData) :
    ((dataBodyOp s).bytes .little).take 4 = [0, 0, 12, 0] := by
  simp [dataBodyOp, ChunkOp.seq, ushortOp, ushortBytes, leBytes, defaultEndian,
    OCTETSTOINLINEQOS_DATASUBMSG]

/-- Big endian: extra flags `00 00`, octets‑to‑inline‑QoS `00 0C`. -/
theorem data_body_prefix_big (s : SubmsgData) :
    ((dataBodyOp s).bytes .big).take 4 = [0, 0, 0, 12] := by
  simp [dataBodyOp, ChunkOp.seq, ushortOp, ushortBytes, leBytes, defaultEndian,
    OCTETSTOINLINEQOS_DATASUBMSG]

/-- Without `flags[1]` the inline QoS list is not serialized at all. -/
theorem data_qos_ignored (s : SubmsgData) (e : Endianness) (h : s.header.flags 1 = false) :
    (dataBodyOp s).bytes e = (dataBodyOp { s with inlineQos := [] }).bytes e := by
  simp [dataBodyOp, ChunkOp.seq, ChunkOp.when, h]

/-- Without `flags[2]` or `flags[3]` the payload is not serialized at all. -/
theorem data_payload_ignored (s : SubmsgData) (e : Endianness)
    (h : (s.header.flags 2 || s.header.flags 3) = false) :
    (dataBodyOp s).bytes e = (dataBodyOp { s with payload := [] }).bytes e := by
  simp only [Bool.or_eq_false_iff] at h
  simp [dataBodyOp, ChunkOp.seq, ChunkOp.when, h]

/-- In big endian the payload bytes are written reversed (`addDataReversed`). -/
theorem data_payload_reversed_big (p : List Nat) : (payloadOp p).bytes .big = p.reverse := by
  simp [payloadOp, defaultEndian]

/-- In little endian the payload bytes are copied as is. -/
theorem data_payload_verbatim_little (p : List Nat) : (payloadOp p).bytes .little = p := by
  simp [payloadOp, defaultEndian]

-- § flags

/-- After the call `flags[0..3]` are cleared. -/
theorem data_low_flags_cleared (s : SubmsgData) (i : Nat) (hi : i ≤ 3) :
    dataFinalFlags s i = false := by
  unfold dataFinalFlags
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]

/-- `flags[7..4] = E, Q, D, K`. -/
theorem data_high_flags (s : SubmsgData) :
    dataFinalFlags s 7 = s.endiannessFlag ∧ dataFinalFlags s 6 = s.inlineQosFlag ∧
    dataFinalFlags s 5 = s.dataFlag ∧ dataFinalFlags s 4 = s.keyFlag := by
  simp [dataFinalFlags]

/-- Flags octet: `E·0x80 + Q·0x40 + D·0x20 + K·0x10`. -/
theorem data_flags_octet (s : SubmsgData) :
    flagsByte (dataFinalFlags s) =
      (if s.endiannessFlag then 128 else 0) + (if s.inlineQosFlag then 64 else 0) +
      (if s.dataFlag then 32 else 0) + (if s.keyFlag then 16 else 0) := by
  simp [flagsByte, flagBit, dataFinalFlags]
  omega

/-- The RTPS E bit (bit 0) of the emitted octet is always 0. -/
theorem data_flags_bit0_zero (s : SubmsgData) : flagsByte (dataFinalFlags s) % 2 = 0 := by
  rw [data_flags_octet]
  split <;> split <;> split <;> split <;> simp

/-- The submessage id written is the incoming `submessageId` (it is not forced to `DATA`). -/
theorem data_kind_from_input (s : SubmsgData) : (dataFinalHeader s).kind = s.header.kind := rfl

-- § outcome

/-- If the body fits in `cap`, appending it behind the 4‑byte header throws. -/
theorem createSubmessageData_throws (cap : Nat) (msg : CdrMsg) (s : SubmsgData)
    (hfit : ((dataBodyOp s).bytes (dataBodyEndian s)).length ≤ cap) :
    createSubmessageData cap msg s = .throws .bufferFull :=
  createSubmessage_throws cap msg _ _ _ _ (body_run_ok cap _ _ hfit)
    (by show 0 < ((dataBodyOp s).bytes (dataBodyEndian s)).length
        have := data_body_nonempty s (dataBodyEndian s); omega)

/-- If the body exceeds `cap`, the call returns `false` and `msg` is untouched. -/
theorem createSubmessageData_overflow (cap : Nat) (msg : CdrMsg) (s : SubmsgData)
    (hov : cap < ((dataBodyOp s).bytes (dataBodyEndian s)).length) :
    createSubmessageData cap msg s = .ret false msg :=
  createSubmessage_bodyError cap msg _ _ _ _ (body_run_err cap _ _ hov)

/-- `createSubmessageData` never returns `true`. -/
theorem createSubmessageData_never_true (cap : Nat) (msg : CdrMsg) (s : SubmsgData) (m : CdrMsg) :
    createSubmessageData cap msg s ≠ .ret true m :=
  createSubmessage_never_true cap msg _ _ _
    (by have := data_body_nonempty s (dataBodyEndian s); unfold dataBodyEndian at this; omega) m

/-- `createMessageData` returns `false` whenever the body fits. -/
theorem createMessageData_false (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (s : SubmsgData)
    (hfit : ((dataBodyOp s).bytes (dataBodyEndian s)).length ≤ cap) :
    (createMessageData cap msg v vendor guid s).1 = false :=
  createMessage_false_of_fit cap msg _ _ _ _
    (by have := data_body_nonempty s (dataBodyEndian s); unfold dataBodyEndian at this; omega) hfit

/-- When `createMessageData` returns `true` the message holds only the 20‑byte RTPS header. -/
theorem createMessageData_true_headerOnly (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (hg : guid.length = 12) (s : SubmsgData)
    (ht : (createMessageData cap msg v vendor guid s).1 = true) :
    (createMessageData cap msg v vendor guid s).2.buf =
      headerBytes { version := v, vendorId := vendor, guidPrefix := guid } :=
  createMessage_true_headerOnly cap msg _ hg _ _ _
    (by have := data_body_nonempty s (dataBodyEndian s); unfold dataBodyEndian at this; omega)
    _ rfl ht

end MoonDDS.Theory.DataSubmessageSerializer



## FILE: /mnt/user-data/outputs/GapSubmessageSerializer.lean
/-!
# MODULE: gap_submessage_serializer
SOURCES: src/cpp/submessages/GapMsg.hpp
Serialization of the RTPS GAP submessage and of a full GAP message.

## Source semantics
Body order from the incoming flags[0]; body = reader id, writer id, gapStart, gapList (base only) = 24 bytes;
the gap bitmap is never written. Flags rewritten to [7]=E,[0..6]=false; id not forced. createSubmessageGap never
returns true; createMessageGap returns false for cap ≥ 24 (header-only true otherwise).
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- SubmsgGap_t → SubmsgGap; createSubmessageGap / createMessageGap → same names
- body → gapBodyOp; flag rewrite → gapFinalFlags
- CDRMessage_t → CdrMsg (buffer/w_pos → buf, max_size → maxSize, msg_endian → endian)
- ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull; `catch(int)` / escaping throw → Outcome.ret / Outcome.throws
- addData / addDataReversed / addOctet → addData / addDataReversed / addOctet
- addUshort, addLong/addULong/addLongLong, addEntityId, addParameter, addSequenceNumber(Set) → ushortOp, fixedOp 4/8, entityOp, paramOp, seqOp, snsetOp
- a block of writer calls → ChunkOp.seq; `if (c) {…}` → ChunkOp.when
- createHeader / createSubmessageHeader → createHeader / createSubmessageHeader
- RTPSMESSAGE_MAX_SIZE → cap (parameter)
-/

namespace MoonDDS.Theory.GapSubmessageSerializer

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § SubmsgGap_t

/-- `SubmsgGap_t`: incoming header, E flag, ids, `gapStart`, `gapList`. -/
structure SubmsgGap where
  header : SubmessageHeader
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SequenceNumber
  gapList : SequenceNumberSet

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def gapBodyEndian (s : SubmsgGap) : Endianness := if s.header.flags 0 then .big else .little

/-- Body: reader id, writer id, `addSequenceNumber(gapStart)`, `addSequenceNumberSet(gapList)`. -/
def gapBodyOp (s : SubmsgGap) : ChunkOp := ChunkOp.seq [
  entityOp s.readerId, entityOp s.writerId, seqOp s.gapStart, snsetOp s.gapList]

/-- Flags after the rewrite: `[7]=E, [0..6]=false`. -/
def gapFinalFlags (s : SubmsgGap) : Nat → Bool := fun i =>
  if i = 7 then s.endiannessFlag else if i ≤ 6 then false else s.header.flags i

/-- Header passed to `createSubmessageHeader`. -/
def gapFinalHeader (s : SubmsgGap) : SubmessageHeader :=
  { kind := s.header.kind, flags := gapFinalFlags s }

/-- `createSubmessageGap(msg, SubM)`. -/
def createSubmessageGap (cap : Nat) (msg : CdrMsg) (s : SubmsgGap) : Outcome :=
  createSubmessage cap msg (s.header.flags 0) (gapBodyOp s) (gapFinalHeader s)

/-- `createMessageGap(msg, guidprefix, SubM)`. -/
def createMessageGap (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion) (vendor : Nat × Nat)
    (guid : List Nat) (s : SubmsgGap) : Bool × CdrMsg :=
  createMessage cap msg { version := v, vendorId := vendor, guidPrefix := guid }
    (fun m => createSubmessageGap cap m s)

-- § layout

/-- The body is big endian iff the incoming `flags[0]` is set. -/
theorem gap_endian_from_flag0 (s : SubmsgGap) :
    (s.header.flags 0 = true → gapBodyEndian s = .big) ∧
    (s.header.flags 0 = false → gapBodyEndian s = .little) := by
  unfold gapBodyEndian; constructor <;> intro h <;> simp [h]

/-- The body is exactly `entity ++ entity ++ gapStart(4+4) ++ gapList.base(8)`. -/
theorem gap_body_bytes (s : SubmsgGap) (e : Endianness) :
    (gapBodyOp s).bytes e =
      entityBytes e s.readerId ++ entityBytes e s.writerId ++
      (fixedBytes 4 e s.gapStart.high ++ fixedBytes 4 e s.gapStart.low) ++
      fixedBytes 8 e s.gapList.base.to64 := by
  simp [gapBodyOp, ChunkOp.seq, entityOp, seqOp, snsetOp, fixedOp]

/-- The GAP body is always 24 bytes. -/
theorem gap_body_length (s : SubmsgGap) (e : Endianness) :
    ((gapBodyOp s).bytes e).length = 24 := by
  rw [gap_body_bytes]; simp [entityBytes_length, fixedBytes_length]

/-- The gap‑list bitmap never reaches the wire. -/
theorem gap_bitmap_ignored (s : SubmsgGap) (bm : List Bool) (e : Endianness) :
    (gapBodyOp s).bytes e =
      (gapBodyOp { s with gapList := { s.gapList with bitmap := bm } }).bytes e := by
  simp [gap_body_bytes]

-- § flags

/-- After the call `flags[0..6]` are cleared. -/
theorem gap_low_flags_cleared (s : SubmsgGap) (i : Nat) (hi : i ≤ 6) :
    gapFinalFlags s i = false := by
  unfold gapFinalFlags
  rw [if_neg (by omega), if_pos hi]

/-- `flags[7] = E`. -/
theorem gap_high_flag (s : SubmsgGap) : gapFinalFlags s 7 = s.endiannessFlag := by
  simp [gapFinalFlags]

/-- Flags octet: `E·0x80`. -/
theorem gap_flags_octet (s : SubmsgGap) :
    flagsByte (gapFinalFlags s) = (if s.endiannessFlag then 128 else 0) := by
  simp [flagsByte, flagBit, gapFinalFlags]

/-- The RTPS E bit (bit 0) of the emitted octet is always 0. -/
theorem gap_flags_bit0_zero (s : SubmsgGap) : flagsByte (gapFinalFlags s) % 2 = 0 := by
  rw [gap_flags_octet]
  split <;> simp

/-- The submessage id written is the incoming one (not forced to `GAP`). -/
theorem gap_kind_from_input (s : SubmsgGap) : (gapFinalHeader s).kind = s.header.kind := rfl

-- § outcome

/-- With `cap ≥ 24` the append behind the 4‑byte header throws. -/
theorem createSubmessageGap_throws (cap : Nat) (msg : CdrMsg) (s : SubmsgGap)
    (hcap : 24 ≤ cap) : createSubmessageGap cap msg s = .throws .bufferFull :=
  createSubmessage_throws cap msg _ _ _ _
    (body_run_ok cap _ _ (by rw [gap_body_length]; exact hcap))
    (by show 0 < ((gapBodyOp s).bytes _).length; rw [gap_body_length]; omega)

/-- With `cap < 24` the body overflows: `false`, `msg` untouched. -/
theorem createSubmessageGap_overflow (cap : Nat) (msg : CdrMsg) (s : SubmsgGap)
    (hcap : cap < 24) : createSubmessageGap cap msg s = .ret false msg :=
  createSubmessage_bodyError cap msg _ _ _ _ (body_run_err cap _ _ (by rw [gap_body_length]; exact hcap))

/-- `createSubmessageGap` never returns `true`. -/
theorem createSubmessageGap_never_true (cap : Nat) (msg : CdrMsg) (s : SubmsgGap) (m : CdrMsg) :
    createSubmessageGap cap msg s ≠ .ret true m :=
  createSubmessage_never_true cap msg _ _ _ (by rw [gap_body_length]; omega) m

/-- `createMessageGap` returns `false` whenever `cap ≥ 24`. -/
theorem createMessageGap_false (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (s : SubmsgGap) (hcap : 24 ≤ cap) :
    (createMessageGap cap msg v vendor guid s).1 = false :=
  createMessage_false_of_fit cap msg _ _ _ _ (by rw [gap_body_length]; omega)
    (by rw [gap_body_length]; exact hcap)

/-- A `true` result carries only the 20‑byte RTPS header. -/
theorem createMessageGap_true_headerOnly (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (hg : guid.length = 12) (s : SubmsgGap)
    (ht : (createMessageGap cap msg v vendor guid s).1 = true) :
    (createMessageGap cap msg v vendor guid s).2.buf =
      headerBytes { version := v, vendorId := vendor, guidPrefix := guid } :=
  createMessage_true_headerOnly cap msg _ hg _ _ _ (by rw [gap_body_length]; omega) _ rfl ht

end MoonDDS.Theory.GapSubmessageSerializer



## FILE: /mnt/user-data/outputs/HeartbeatSubmessageSerializer.lean
/-!
# MODULE: heartbeat_submessage_serializer
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp
Serialization of the RTPS HEARTBEAT submessage and of a full HEARTBEAT message.

## Source semantics
Body order from the incoming flags[0] (set → BIGEND); body = reader id, writer id, firstSN, lastSN,
count = 28 bytes. Flags rewritten to [7]=E,[6]=F,[5]=L,[0..4]=false; id not forced. Appending the body behind
the 4-byte header throws, so createSubmessageHeartbeat never returns true and createMessageHeartbeat returns
false for cap ≥ 28 (header-only true otherwise).
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- SubmsgHeartbeat_t → SubmsgHeartbeat; createSubmessageHeartbeat / createMessageHeartbeat → same names
- body → hbBodyOp; flag rewrite → hbFinalFlags
- CDRMessage_t → CdrMsg (buffer/w_pos → buf, max_size → maxSize, msg_endian → endian)
- ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull; `catch(int)` / escaping throw → Outcome.ret / Outcome.throws
- addData / addDataReversed / addOctet → addData / addDataReversed / addOctet
- addUshort, addLong/addULong/addLongLong, addEntityId, addParameter, addSequenceNumber(Set) → ushortOp, fixedOp 4/8, entityOp, paramOp, seqOp, snsetOp
- a block of writer calls → ChunkOp.seq; `if (c) {…}` → ChunkOp.when
- createHeader / createSubmessageHeader → createHeader / createSubmessageHeader
- RTPSMESSAGE_MAX_SIZE → cap (parameter)
-/

namespace MoonDDS.Theory.HeartbeatSubmessageSerializer

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § SubmsgHeartbeat_t

/-- `SubmsgHeartbeat_t`: incoming header, E/F/L flags, ids, `firstSN`, `lastSN`, `count`. -/
structure SubmsgHeartbeat where
  header : SubmessageHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SequenceNumber
  lastSN : SequenceNumber
  count : Nat

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def hbBodyEndian (s : SubmsgHeartbeat) : Endianness := if s.header.flags 0 then .big else .little

/-- Body: reader id, writer id, `firstSN`, `lastSN`, `addLong(count)`. -/
def hbBodyOp (s : SubmsgHeartbeat) : ChunkOp := ChunkOp.seq [
  entityOp s.readerId, entityOp s.writerId, seqOp s.firstSN, seqOp s.lastSN, fixedOp 4 s.count]

/-- Flags after the rewrite: `[7]=E, [6]=F, [5]=L, [0..4]=false`. -/
def hbFinalFlags (s : SubmsgHeartbeat) : Nat → Bool := fun i =>
  if i = 7 then s.endiannessFlag else if i = 6 then s.finalFlag
  else if i = 5 then s.livelinessFlag else if i ≤ 4 then false else s.header.flags i

/-- Header passed to `createSubmessageHeader`. -/
def hbFinalHeader (s : SubmsgHeartbeat) : SubmessageHeader :=
  { kind := s.header.kind, flags := hbFinalFlags s }

/-- `createSubmessageHeartbeat(msg, HBSubM)`. -/
def createSubmessageHeartbeat (cap : Nat) (msg : CdrMsg) (s : SubmsgHeartbeat) : Outcome :=
  createSubmessage cap msg (s.header.flags 0) (hbBodyOp s) (hbFinalHeader s)

/-- `createMessageHeartbeat(msg, guidprefix, HBSubM)`. -/
def createMessageHeartbeat (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion) (vendor : Nat × Nat)
    (guid : List Nat) (s : SubmsgHeartbeat) : Bool × CdrMsg :=
  createMessage cap msg { version := v, vendorId := vendor, guidPrefix := guid }
    (fun m => createSubmessageHeartbeat cap m s)

-- § layout

/-- The body is big endian iff the incoming `flags[0]` is set. -/
theorem hb_endian_from_flag0 (s : SubmsgHeartbeat) :
    (s.header.flags 0 = true → hbBodyEndian s = .big) ∧
    (s.header.flags 0 = false → hbBodyEndian s = .little) := by
  unfold hbBodyEndian; constructor <;> intro h <;> simp [h]

/-- The body is exactly `entity ++ entity ++ firstSN ++ lastSN ++ count`. -/
theorem hb_body_bytes (s : SubmsgHeartbeat) (e : Endianness) :
    (hbBodyOp s).bytes e =
      entityBytes e s.readerId ++ entityBytes e s.writerId ++
      (fixedBytes 4 e s.firstSN.high ++ fixedBytes 4 e s.firstSN.low) ++
      (fixedBytes 4 e s.lastSN.high ++ fixedBytes 4 e s.lastSN.low) ++ fixedBytes 4 e s.count := by
  simp [hbBodyOp, ChunkOp.seq, entityOp, seqOp, fixedOp]

/-- The heartbeat body is always 28 bytes. -/
theorem hb_body_length (s : SubmsgHeartbeat) (e : Endianness) :
    ((hbBodyOp s).bytes e).length = 28 := by
  rw [hb_body_bytes]; simp [entityBytes_length, fixedBytes_length]

-- § flags

/-- After the call `flags[0..4]` are cleared. -/
theorem hb_low_flags_cleared (s : SubmsgHeartbeat) (i : Nat) (hi : i ≤ 4) :
    hbFinalFlags s i = false := by
  unfold hbFinalFlags
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hi]

/-- `flags[7..5] = E, F, L`. -/
theorem hb_high_flags (s : SubmsgHeartbeat) :
    hbFinalFlags s 7 = s.endiannessFlag ∧ hbFinalFlags s 6 = s.finalFlag ∧
    hbFinalFlags s 5 = s.livelinessFlag := by
  simp [hbFinalFlags]

/-- Flags octet: `E·0x80 + F·0x40 + L·0x20`. -/
theorem hb_flags_octet (s : SubmsgHeartbeat) :
    flagsByte (hbFinalFlags s) =
      (if s.endiannessFlag then 128 else 0) + (if s.finalFlag then 64 else 0) +
      (if s.livelinessFlag then 32 else 0) := by
  simp [flagsByte, flagBit, hbFinalFlags]
  omega

/-- The RTPS E bit (bit 0) of the emitted octet is always 0. -/
theorem hb_flags_bit0_zero (s : SubmsgHeartbeat) : flagsByte (hbFinalFlags s) % 2 = 0 := by
  rw [hb_flags_octet]
  split <;> split <;> split <;> simp

/-- The submessage id written is the incoming one (not forced to `HEARTBEAT`). -/
theorem hb_kind_from_input (s : SubmsgHeartbeat) : (hbFinalHeader s).kind = s.header.kind := rfl

-- § outcome

/-- With `cap ≥ 28` the append behind the 4‑byte header throws. -/
theorem createSubmessageHeartbeat_throws (cap : Nat) (msg : CdrMsg) (s : SubmsgHeartbeat)
    (hcap : 28 ≤ cap) : createSubmessageHeartbeat cap msg s = .throws .bufferFull :=
  createSubmessage_throws cap msg _ _ _ _
    (body_run_ok cap _ _ (by rw [hb_body_length]; exact hcap))
    (by show 0 < ((hbBodyOp s).bytes _).length; rw [hb_body_length]; omega)

/-- With `cap < 28` the body overflows: `false`, `msg` untouched. -/
theorem createSubmessageHeartbeat_overflow (cap : Nat) (msg : CdrMsg) (s : SubmsgHeartbeat)
    (hcap : cap < 28) : createSubmessageHeartbeat cap msg s = .ret false msg :=
  createSubmessage_bodyError cap msg _ _ _ _ (body_run_err cap _ _ (by rw [hb_body_length]; exact hcap))

/-- `createSubmessageHeartbeat` never returns `true`. -/
theorem createSubmessageHeartbeat_never_true (cap : Nat) (msg : CdrMsg) (s : SubmsgHeartbeat)
    (m : CdrMsg) : createSubmessageHeartbeat cap msg s ≠ .ret true m :=
  createSubmessage_never_true cap msg _ _ _ (by rw [hb_body_length]; omega) m

/-- `createMessageHeartbeat` returns `false` whenever `cap ≥ 28`. -/
theorem createMessageHeartbeat_false (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (s : SubmsgHeartbeat) (hcap : 28 ≤ cap) :
    (createMessageHeartbeat cap msg v vendor guid s).1 = false :=
  createMessage_false_of_fit cap msg _ _ _ _ (by rw [hb_body_length]; omega)
    (by rw [hb_body_length]; exact hcap)

/-- A `true` result carries only the 20‑byte RTPS header. -/
theorem createMessageHeartbeat_true_headerOnly (cap : Nat) (msg : CdrMsg) (v : ProtocolVersion)
    (vendor : Nat × Nat) (guid : List Nat) (hg : guid.length = 12) (s : SubmsgHeartbeat)
    (ht : (createMessageHeartbeat cap msg v vendor guid s).1 = true) :
    (createMessageHeartbeat cap msg v vendor guid s).2.buf =
      headerBytes { version := v, vendorId := vendor, guidPrefix := guid } :=
  createMessage_true_headerOnly cap msg _ hg _ _ _ (by rw [hb_body_length]; omega) _ rfl ht

end MoonDDS.Theory.HeartbeatSubmessageSerializer



## FILE: /mnt/user-data/outputs/RtpsEndiannessEnum.lean
/-!
# MODULE: rtps_endianness
SOURCES: include/eprosimartps/rtps_all.h
Byte-order enumeration of the RTPS layer and the host default order used by every writer call.

## Source semantics
`Endianness_t` has two enumerators, BIGEND = 0x0 and LITTLEEND = 0x1. The header itself only
comments out a `DEFAULT_ENDIAN` static; the effective default is defined in CDRMessageCreator.cpp
and, because gcc/Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`, is LITTLEEND.
Writing in the default order copies host (LSB-first) bytes; any other order writes them reversed.
rtps_all.h also aggregates rtps_common.h, rtps_messages.h and rtps_error_codes.h (no behaviour).
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- Endianness_t → Endianness (BIGEND → big, LITTLEEND → little)
- DEFAULT_ENDIAN → defaultEndian
- host byte image → leBytes
-/

namespace MoonDDS.Theory.RtpsEndiannessEnum

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § Endianness_t

/-- `BIGEND = 0x0`. -/
theorem bigend_code : Endianness.big.code = 0 := rfl

/-- `LITTLEEND = 0x1`. -/
theorem littleend_code : Endianness.little.code = 1 := rfl

/-- `Endianness_t` has exactly the two enumerators. -/
theorem endianness_cases (e : Endianness) : e = .big ∨ e = .little := by
  cases e <;> simp

/-- Distinct enumerators have distinct values (the encoding is injective). -/
theorem endianness_code_injective (a b : Endianness) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [Endianness.code]

/-- Every value fits in one bit. -/
theorem endianness_code_le_one (e : Endianness) : e.code ≤ 1 := by
  cases e <;> simp [Endianness.code]

-- § DEFAULT_ENDIAN (the commented‑out static is replaced by the definition in the .cpp)

/-- With neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__` (gcc/Linux) the default is `LITTLEEND`. -/
theorem default_endian_little : defaultEndian = .little := rfl

/-- The default is not `BIGEND`, so big‑endian messages take the byte‑swapping paths. -/
theorem big_is_not_default : Endianness.big ≠ defaultEndian := by
  simp [defaultEndian]

/-- Host order of a 2‑byte value is least‑significant byte first. -/
theorem host_order_ushort (u : Nat) : leBytes 2 u = [u % 256, u / 256 % 256] := by
  simp [leBytes]

/-- Non‑default endianness is the byte reversal of host order (`n`‑byte integers). -/
theorem nondefault_is_reversed (n v : Nat) : fixedBytes n .big v = (leBytes n v).reverse := by
  simp [fixedBytes, defaultEndian]

/-- Default endianness is host order. -/
theorem default_is_host (n v : Nat) : fixedBytes n .little v = leBytes n v := by
  simp [fixedBytes, defaultEndian]

end MoonDDS.Theory.RtpsEndiannessEnum



## FILE: /mnt/user-data/outputs/RtpsMessageStructures.lean
/-!
# MODULE: rtps_message_structures
SOURCES: include/eprosimartps/rtps_messages.h
RTPS header, submessage-kind ids, submessage header and the four submessage records (DATA, HEARTBEAT, ACKNACK, GAP).

## Source semantics
`Header_t` is version, vendorId (2 octets) and a 12-octet guidPrefix; its constructor fills the
version via PROTOCOLVERSION. On the wire a header is "RTPS" + version + vendor + prefix = 20 octets.
`SubmessageKind` assigns the RTPS ids PAD 0x01 … DATA_FRAG 0x16, all distinct, non-zero and one octet.
`SubmessageHeader_t` is id, 16-bit length and flags[8], which pack into one octet (flags[i] = bit i).
The fixed wire sizes of the records are DATA 20 (+QoS +payload), HEARTBEAT 28, ACKNACK 20, GAP 24;
a SequenceNumberSet contributes 8 octets (base only).
Model notes: constants RTPSMESSAGE_HEADER_SIZE=20, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE=4,
OCTETSTOINLINEQOS=12, PID_SENTINEL=1 come from rtps_common.h (not in this source set) and follow RTPS 2.x;
RTPSMESSAGE_MAX_SIZE is the parameter `cap`. Partial writes before a throw and heap leaks
(`new CDRMessage_t` never deleted) are not modelled.

## Form template identifiers
- Header_t → Header / defaultHeader, ProtocolVersion_t → ProtocolVersion
- SubmessageKind → SubmessageKind (code = enumerator value)
- SubmessageHeader_t → SubmessageHeader (flags[8] → flags : Nat → Bool), flag packing → flagsByte
- SubmsgData_t / SubmsgHeartbeat_t / SubmsgAcknack_t / SubmsgGap_t → field byte layouts (data_fixed_size …)
-/

namespace MoonDDS.Theory.RtpsMessageStructures

-- § core model (shared, self-contained; identical in every module of this set)

/-- RTPS `Endianness_t`: `BIGEND = 0x0`, `LITTLEEND = 0x1`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric enumerator value of `Endianness_t`. -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- `DEFAULT_ENDIAN`: gcc on Linux defines neither `__LITTLE_ENDIAN__` nor `__BIG_ENDIAN__`,
so the `#else` branch selects `LITTLEEND`; host byte order is modelled as little endian. -/
def defaultEndian : Endianness := .little

/-- Host (little‑endian) in‑memory bytes of the low `n` bytes of `v`. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: leBytes n (v / 256)

/-- `leBytes n v` has exactly `n` bytes. -/
theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]

/-- `ERR_CDRMESSAGE_BUFFER_FULL`, the only error thrown by the writer. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written bytes (`buffer[0..w_pos)`), `max_size`, `msg_endian`. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness

/-- Well‑formedness: `w_pos ≤ max_size`. -/
def CdrMsg.wf (m : CdrMsg) : Prop := m.buf.length ≤ m.maxSize

/-- `addData`: throws when `w_pos + length > max_size`, otherwise appends and advances `w_pos`. -/
def addData (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d }

/-- `addDataReversed`: same bound check, writes the bytes in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Except CdrError CdrMsg :=
  if m.buf.length + d.length > m.maxSize then .error .bufferFull
  else .ok { m with buf := m.buf ++ d.reverse }

/-- `addDataReversed m d` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMsg) (d : List Nat) :
    addDataReversed m d = addData m d.reverse := by
  simp [addDataReversed, addData]

/-- Appending zero bytes to a well‑formed message succeeds and changes nothing. -/
theorem addData_nil (m : CdrMsg) (h : m.wf) : addData m [] = .ok m := by
  cases m
  simp only [CdrMsg.wf] at h
  simp [addData]
  omega

/-- A successful `addData` yields a well‑formed message with the bytes appended. -/
theorem addData_ok (m m' : CdrMsg) (d : List Nat) (h : addData m d = .ok m') :
    m'.buf = m.buf ++ d ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian ∧ m'.wf := by
  unfold addData at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [CdrMsg.wf, List.length_append]
    omega

/-- Run a sequence of writer calls, stopping at the first thrown error. -/
def runOps (m : CdrMsg) : List (CdrMsg → Except CdrError CdrMsg) → Except CdrError CdrMsg
  | [] => .ok m
  | op :: ops =>
    match op m with
    | .ok m' => runOps m' ops
    | .error e => .error e

/-- A writer call together with the bytes it appends (as a function of `msg_endian`). -/
structure ChunkOp where
  run : CdrMsg → Except CdrError CdrMsg
  bytes : Endianness → List Nat
  spec : ∀ m : CdrMsg, m.wf → run m = addData m (bytes m.endian)

/-- Sequencing writer calls equals one `addData` of all their bytes. -/
theorem runOps_chunks (ops : List ChunkOp) (m : CdrMsg) (h : m.wf) :
    runOps m (ops.map ChunkOp.run) = addData m (ops.map (fun o => o.bytes m.endian)).flatten := by
  induction ops generalizing m with
  | nil => simp [runOps, addData_nil m h]
  | cons o os ih =>
    simp only [List.map_cons, runOps, List.flatten_cons]
    rw [o.spec m h]
    cases hd : addData m (o.bytes m.endian) with
    | error e =>
      unfold addData at hd ⊢
      split at hd
      · cases hd; cases e
        rw [if_pos (by simp only [List.length_append]; omega)]
      · cases hd
    | ok m' =>
      obtain ⟨hb, hs, he, hw⟩ := addData_ok m m' _ hd
      simp only
      rw [ih m' hw, he]
      unfold addData
      simp only [hb, hs, List.length_append, List.append_assoc]
      by_cases hc : m.buf.length + (o.bytes m.endian).length +
          (List.map (fun o => o.bytes m.endian) os).flatten.length > m.maxSize
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]
        cases m'; cases m
        simp_all

/-- Sequential composition of writer calls (a C++ statement block). -/
def ChunkOp.seq (ops : List ChunkOp) : ChunkOp where
  run m := runOps m (ops.map ChunkOp.run)
  bytes e := (ops.map (fun o => o.bytes e)).flatten
  spec m h := runOps_chunks ops m h

/-- A writer call guarded by `if (c)`. -/
def ChunkOp.when (c : Bool) (o : ChunkOp) : ChunkOp where
  run m := if c then o.run m else .ok m
  bytes e := if c then o.bytes e else []
  spec m h := by cases c <;> simp [o.spec m h, addData_nil m h]

/-- `addOctet(msg, o)` = `addData(msg, &o, 1)`. -/
def addOctet (m : CdrMsg) (o : Nat) : Except CdrError CdrMsg := addData m [o]

/-- `addOctet` as a writer call. -/
def octetOp (o : Nat) : ChunkOp := ⟨fun m => addOctet m o, fun _ => [o], fun _ _ => rfl⟩

/-- Wire bytes of `addUshort`: host order if `msg_endian == DEFAULT_ENDIAN`, else swapped. -/
def ushortBytes (e : Endianness) (u : Nat) : List Nat :=
  if e = defaultEndian then leBytes 2 u else (leBytes 2 u).reverse

/-- `addUshort`: host bytes, or `o[1]` then `o[0]` when the endianness differs. -/
def addUshort (m : CdrMsg) (u : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes 2 u)
  else (ChunkOp.seq [octetOp (u / 256 % 256), octetOp (u % 256)]).run m

/-- `addUshort` writes exactly `ushortBytes`. -/
theorem addUshort_eq (m : CdrMsg) (u : Nat) (h : m.wf) :
    addUshort m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort ushortBytes
  split
  · rfl
  · rw [(ChunkOp.seq _).spec m h]
    simp [ChunkOp.seq, octetOp, leBytes]

/-- `addUshort` as a writer call. -/
def ushortOp (u : Nat) : ChunkOp := ⟨fun m => addUshort m u, fun e => ushortBytes e u,
  fun m h => addUshort_eq m u h⟩

/-- Wire bytes of an `n`‑byte integer written by `addLong`/`addULong`/`addLongLong`. -/
def fixedBytes (n : Nat) (e : Endianness) (v : Nat) : List Nat :=
  if e = defaultEndian then leBytes n v else (leBytes n v).reverse

/-- `addLong`/`addULong` (n = 4), `addLongLong` (n = 8): `addData` or `addDataReversed` of the
first `n` host bytes. -/
def addFixed (n : Nat) (m : CdrMsg) (v : Nat) : Except CdrError CdrMsg :=
  if m.endian = defaultEndian then addData m (leBytes n v) else addDataReversed m (leBytes n v)

/-- `addFixed` writes exactly `fixedBytes`. -/
theorem addFixed_eq (n : Nat) (m : CdrMsg) (v : Nat) :
    addFixed n m v = addData m (fixedBytes n m.endian v) := by
  unfold addFixed fixedBytes
  split
  · rfl
  · exact addDataReversed_eq _ _

/-- `addFixed` as a writer call. -/
def fixedOp (n v : Nat) : ChunkOp := ⟨fun m => addFixed n m v, fun e => fixedBytes n e v,
  fun m _ => addFixed_eq n m v⟩

/-- `EntityId_t`: three key octets and the kind octet. -/
structure EntityId where
  key0 : Nat
  key1 : Nat
  key2 : Nat
  kind : Nat

/-- Bytes of `addEntityId`: key[0..2],kind when `BIGEND`, else kind,key[2],key[1],key[0]. -/
def entityBytes (e : Endianness) (id : EntityId) : List Nat :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind] else [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId` as a writer call (four `addOctet`s chosen by `msg_endian`). -/
def entityOp (id : EntityId) : ChunkOp where
  run m := if m.endian = .big then
      (ChunkOp.seq [octetOp id.key0, octetOp id.key1, octetOp id.key2, octetOp id.kind]).run m
    else (ChunkOp.seq [octetOp id.kind, octetOp id.key2, octetOp id.key1, octetOp id.key0]).run m
  bytes e := entityBytes e id
  spec m h := by
    unfold entityBytes
    split
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]
    · rw [(ChunkOp.seq _).spec m h]; simp [ChunkOp.seq, octetOp]

/-- `SequenceNumber_t` (`high`, `low`) as raw 32‑bit patterns. -/
structure SequenceNumber where
  high : Nat
  low : Nat

/-- `SequenceNumber_t::to64long()`: `high · 2³² + low`. -/
def SequenceNumber.to64 (sn : SequenceNumber) : Nat := sn.high * 2 ^ 32 + sn.low

/-- `addSequenceNumber`: `addLong(high)` then `addULong(low)`. -/
def seqOp (sn : SequenceNumber) : ChunkOp := ChunkOp.seq [fixedOp 4 sn.high, fixedOp 4 sn.low]

/-- `SequenceNumberSet_t`: bitmap base and the bitmap. -/
structure SequenceNumberSet where
  base : SequenceNumber
  bitmap : List Bool

/-- `addSequenceNumberSet`: only `addLongLong(base.to64long())`; the bitmap is not written. -/
def snsetOp (s : SequenceNumberSet) : ChunkOp := fixedOp 8 s.base.to64

/-- Raw byte block written with `addData` (default endian) or `addDataReversed` (otherwise). -/
def payloadOp (p : List Nat) : ChunkOp where
  run m := if m.endian = defaultEndian then addData m p else addDataReversed m p
  bytes e := if e = defaultEndian then p else p.reverse
  spec m _ := by
    split
    · rfl
    · exact addDataReversed_eq _ _

/-- `Parameter_t`: parameter id and value bytes (`length` = number of value bytes). -/
structure Parameter where
  pid : Nat
  value : List Nat

/-- `addParameter`: `addUshort(id)`, `addUshort(length)`, then the value bytes. -/
def paramOp (p : Parameter) : ChunkOp :=
  ChunkOp.seq [ushortOp p.pid, ushortOp p.value.length, payloadOp p.value]

/-- `ushortBytes` has 2 bytes. -/
theorem ushortBytes_length (e : Endianness) (u : Nat) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> simp [leBytes_length]

/-- `fixedBytes n` has `n` bytes. -/
theorem fixedBytes_length (n : Nat) (e : Endianness) (v : Nat) : (fixedBytes n e v).length = n := by
  unfold fixedBytes; split <;> simp [leBytes_length]

/-- `entityBytes` has 4 bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  unfold entityBytes; split <;> rfl

/-- `RTPSMESSAGE_HEADER_SIZE` (RTPS 2.x: 20; defined in `rtps_common.h`, outside this set). -/
def RTPSMESSAGE_HEADER_SIZE : Nat := 20
/-- `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` (RTPS 2.x: 4). -/
def RTPSMESSAGE_SUBMESSAGEHEADER_SIZE : Nat := 4
/-- `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG` ("octet to inline Qos is 12"). -/
def OCTETSTOINLINEQOS_DATASUBMSG : Nat := 12
/-- `PID_SENTINEL` (RTPS 2.x: 0x0001). -/
def PID_SENTINEL : Nat := 1

/-- `initCDRMsg(msg, size)`: fresh buffer of `size` bytes, `w_pos = 0`, endianness kept. -/
def initCDRMsg (m : CdrMsg) (size : Nat) : CdrMsg := { buf := [], maxSize := size, endian := m.endian }

/-- `CDRMessage_t()` constructor: empty, `max_size = RTPSMESSAGE_MAX_SIZE` (`cap`), `BIGEND`. -/
def emptyMsg (cap : Nat) : CdrMsg := { buf := [], maxSize := cap, endian := .big }

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat

/-- `Header_t`: version, vendorId (2 octets), guidPrefix (12 octets). -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- Bytes written by `createHeader`: 'R','T','P','S', major, minor, vendor[0..1], prefix[0..11]. -/
def headerBytes (h : Header) : List Nat :=
  [82, 84, 80, 83, h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ h.guidPrefix

/-- `createHeader`: `initCDRMsg(msg, RTPSMESSAGE_HEADER_SIZE)` then one `addOctet` per byte;
returns `false` if anything throws. -/
def createHeader (m : CdrMsg) (h : Header) : Bool × CdrMsg :=
  match (ChunkOp.seq ((headerBytes h).map octetOp)).run (initCDRMsg m RTPSMESSAGE_HEADER_SIZE) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m RTPSMESSAGE_HEADER_SIZE)

/-- Flattening singleton chunks gives back the list. -/
theorem flatten_octets (l : List Nat) (e : Endianness) :
    (List.map (fun o => o.bytes e) (l.map octetOp)).flatten = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [octetOp] at ih ⊢; exact ih

/-- With a 12‑byte GUID prefix the header is exactly the 20 `headerBytes`. -/
theorem createHeader_eq (m : CdrMsg) (h : Header) (hp : h.guidPrefix.length = 12) :
    createHeader m h = (true, { buf := headerBytes h, maxSize := 20, endian := m.endian }) := by
  unfold createHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq, flatten_octets]
  have hl : (headerBytes h).length = 20 := by simp [headerBytes, hp]
  unfold addData
  rw [if_neg (by simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE, hl])]
  simp [initCDRMsg, RTPSMESSAGE_HEADER_SIZE]

/-- `SubmessageKind` with its RTPS ids. -/
inductive SubmessageKind where
  | PAD | ACKNACK | HEARTBEAT | GAP | INFO_TS | INFO_SRC | INFO_REPLY_IP4 | INFO_DST
  | INFO_REPLY | NACK_FRAG | HEARTBEAT_FRAG | DATA | DATA_FRAG
  deriving DecidableEq, Repr

/-- Enumerator values of `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Nat
  | .PAD => 0x01 | .ACKNACK => 0x06 | .HEARTBEAT => 0x07 | .GAP => 0x08 | .INFO_TS => 0x09
  | .INFO_SRC => 0x0c | .INFO_REPLY_IP4 => 0x0d | .INFO_DST => 0x0e | .INFO_REPLY => 0x0f
  | .NACK_FRAG => 0x12 | .HEARTBEAT_FRAG => 0x13 | .DATA => 0x15 | .DATA_FRAG => 0x16

/-- `SubmessageHeader_t`: id and `flags[8]` (index → bool). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : Nat → Bool

/-- Contribution of `flags[i]` to the flags octet: `BIT(i)` when set. -/
def flagBit (f : Nat → Bool) (i : Nat) : Nat := if f i then 2 ^ i else 0

/-- The flags octet `OR_{i<8, flags[i]} BIT(i)` (intended result of the loop). -/
def flagsByte (f : Nat → Bool) : Nat :=
  flagBit f 0 + flagBit f 1 + flagBit f 2 + flagBit f 3 +
  flagBit f 4 + flagBit f 5 + flagBit f 6 + flagBit f 7

/-- Each flag contributes either 0 or `2^i`. -/
theorem flagBit_cases (f : Nat → Bool) (i : Nat) : flagBit f i = 0 ∨ flagBit f i = 2 ^ i := by
  unfold flagBit; split <;> simp

/-- Bytes of `createSubmessageHeader`: id, flags octet, `addUshort(size)`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : Nat) : List Nat :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, size)`: `initCDRMsg(msg, 4)` then id, flags, length. -/
def createSubmessageHeader (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    Except CdrError CdrMsg :=
  (ChunkOp.seq [octetOp sh.kind.code, octetOp (flagsByte sh.flags), ushortOp size]).run
    (initCDRMsg m RTPSMESSAGE_SUBMESSAGEHEADER_SIZE)

/-- `createSubmessageHeader` always fills its 4‑byte buffer exactly. -/
theorem createSubmessageHeader_eq (m : CdrMsg) (sh : SubmessageHeader) (size : Nat) :
    createSubmessageHeader m sh size =
      .ok { buf := subHeaderBytes m.endian sh size, maxSize := 4, endian := m.endian } := by
  unfold createSubmessageHeader
  rw [(ChunkOp.seq _).spec _ (by simp [CdrMsg.wf, initCDRMsg])]
  simp only [ChunkOp.seq]
  unfold addData
  simp [initCDRMsg, RTPSMESSAGE_SUBMESSAGEHEADER_SIZE, octetOp, ushortOp, ushortBytes_length,
    subHeaderBytes]

/-- Result of a C++ call that returns `bool` or lets an `int` exception escape. -/
inductive Outcome where
  | ret (ok : Bool) (m : CdrMsg)
  | throws (e : CdrError)

/-- Common shape of `createSubmessageData/Heartbeat/Acknack/Gap`: build the body in a fresh
`RTPSMESSAGE_MAX_SIZE` (`cap`) buffer with endianness `flags[0] ? BIGEND : LITTLEEND`; on a
caught error return `false` (msg untouched); otherwise rewrite the flags, write the submessage
header into `msg` and `appendMsg(msg, submsg)` outside the `try`. -/
def createSubmessage (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (finalHdr : SubmessageHeader) : Outcome :=
  match body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } with
  | .error _ => .ret false msg
  | .ok sub =>
    match createSubmessageHeader msg finalHdr sub.buf.length with
    | .error e => .throws e
    | .ok hm =>
      match addData hm sub.buf with
      | .error e => .throws e
      | .ok m => .ret true m

/-- A non‑empty body never fits behind the 4‑byte header buffer: the append throws. -/
theorem createSubmessage_throws (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (sub : CdrMsg)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .ok sub)
    (hne : 0 < sub.buf.length) :
    createSubmessage cap msg flag0 body hdr = .throws .bufferFull := by
  unfold createSubmessage
  rw [hrun]
  simp only [createSubmessageHeader_eq]
  unfold addData
  rw [if_pos (by simp [subHeaderBytes, ushortBytes_length]; omega)]

/-- If the body throws (caught), the call returns `false` and leaves `msg` untouched. -/
theorem createSubmessage_bodyError (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader) (e : CdrError)
    (hrun : body.run { buf := [], maxSize := cap, endian := if flag0 then .big else .little } = .error e) :
    createSubmessage cap msg flag0 body hdr = .ret false msg := by
  unfold createSubmessage; rw [hrun]

/-- Body bytes when it fits in `cap`. -/
theorem body_run_ok (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hfit : (body.bytes e).length ≤ cap) :
    body.run { buf := [], maxSize := cap, endian := e } =
      .ok { buf := body.bytes e, maxSize := cap, endian := e } := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_neg (by simp; omega)]
  rfl

/-- Body overflow when it exceeds `cap`. -/
theorem body_run_err (cap : Nat) (e : Endianness) (body : ChunkOp)
    (hov : cap < (body.bytes e).length) :
    body.run { buf := [], maxSize := cap, endian := e } = .error .bufferFull := by
  rw [body.spec _ (by simp [CdrMsg.wf])]
  unfold addData
  rw [if_pos (by simp; omega)]

/-- A body whose bytes are non‑empty: `createSubmessage` either returns `false` (body overflow)
or throws (header append) — it never returns `true`. -/
theorem createSubmessage_never_true (cap : Nat) (msg : CdrMsg) (flag0 : Bool) (body : ChunkOp)
    (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) :
    (∀ m, createSubmessage cap msg flag0 body hdr ≠ .ret true m) := by
  intro m
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap msg flag0 body hdr _ (body_run_ok cap _ body hfit) hne]
    intro h; cases h
  · rw [createSubmessage_bodyError cap msg flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))]
    intro h; cases h

/-- Common shape of `createMessageData/Heartbeat/Acknack/Gap`: `createHeader(msg, &H)` with
`H.guidPrefix = guidprefix`, a local `CDRMessage_t submsg`, `createSubmessageX(&submsg, ...)`,
`appendMsg(msg, &submsg)`; any escaping `int` is caught and yields `false`. -/
def createMessage (cap : Nat) (msg : CdrMsg) (h : Header)
    (sub : CdrMsg → Outcome) : Bool × CdrMsg :=
  let m1 := (createHeader msg h).2
  match sub (emptyMsg cap) with
  | .throws _ => (false, m1)
  | .ret _ s =>
    match addData m1 s.buf with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

/-- For every submessage builder of the shape above, a `true` result means the message holds
only the 20 header bytes: no submessage ever reaches the output. -/
theorem createMessage_true_headerOnly (cap : Nat) (msg : CdrMsg) (h : Header)
    (hp : h.guidPrefix.length = 12) (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length) (r : Bool × CdrMsg)
    (hr : createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr) = r)
    (ht : r.1 = true) : r.2.buf = headerBytes h := by
  subst hr
  unfold createMessage at ht ⊢
  simp only [createHeader_eq msg h hp] at ht ⊢
  by_cases hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap
  · rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne] at ht
    simp at ht
  · rw [createSubmessage_bodyError cap _ flag0 body hdr .bufferFull
      (body_run_err cap _ body (by omega))] at ht ⊢
    simp only [emptyMsg] at ht ⊢
    rw [addData_nil _ (by simp [CdrMsg.wf, headerBytes, hp])]

/-- When the body fits, `createMessage` returns `false`. -/
theorem createMessage_false_of_fit (cap : Nat) (msg : CdrMsg) (h : Header)
    (flag0 : Bool) (body : ChunkOp) (hdr : SubmessageHeader)
    (hne : 0 < (body.bytes (if flag0 then .big else .little)).length)
    (hfit : (body.bytes (if flag0 then .big else .little)).length ≤ cap) :
    (createMessage cap msg h (fun s => createSubmessage cap s flag0 body hdr)).1 = false := by
  unfold createMessage
  dsimp only
  rw [createSubmessage_throws cap _ flag0 body hdr _ (body_run_ok cap _ body hfit) hne]

-- § SubmessageKind

/-- Enumerator values: PAD 0x01, ACKNACK 0x06, HEARTBEAT 0x07, GAP 0x08, INFO_TS 0x09,
INFO_SRC 0x0c, INFO_REPLY_IP4 0x0d, INFO_DST 0x0e, INFO_REPLY 0x0f, NACK_FRAG 0x12,
HEARTBEAT_FRAG 0x13, DATA 0x15, DATA_FRAG 0x16. -/
theorem submessage_codes :
    SubmessageKind.PAD.code = 0x01 ∧ SubmessageKind.ACKNACK.code = 0x06 ∧
    SubmessageKind.HEARTBEAT.code = 0x07 ∧ SubmessageKind.GAP.code = 0x08 ∧
    SubmessageKind.INFO_TS.code = 0x09 ∧ SubmessageKind.INFO_SRC.code = 0x0c ∧
    SubmessageKind.INFO_REPLY_IP4.code = 0x0d ∧ SubmessageKind.INFO_DST.code = 0x0e ∧
    SubmessageKind.INFO_REPLY.code = 0x0f ∧ SubmessageKind.NACK_FRAG.code = 0x12 ∧
    SubmessageKind.HEARTBEAT_FRAG.code = 0x13 ∧ SubmessageKind.DATA.code = 0x15 ∧
    SubmessageKind.DATA_FRAG.code = 0x16 := by
  simp [SubmessageKind.code]

/-- Different kinds have different ids. -/
theorem submessage_code_injective (a b : SubmessageKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> simp_all [SubmessageKind.code]

/-- Every id fits in the single `submessageId` octet. -/
theorem submessage_code_octet (k : SubmessageKind) : k.code < 256 := by
  cases k <;> simp [SubmessageKind.code]

/-- No id is zero. -/
theorem submessage_code_pos (k : SubmessageKind) : 0 < k.code := by
  cases k <;> simp [SubmessageKind.code]

-- § Header_t

/-- `Header_t()`: version from `PROTOCOLVERSION`, `vendorId` and `guidPrefix` as given. -/
def defaultHeader (v : ProtocolVersion) (vendor : Nat × Nat) (guid : List Nat) : Header :=
  { version := v, vendorId := vendor, guidPrefix := guid }

/-- A header with a 12‑octet prefix serializes to 4 + 2 + 2 + 12 = 20 octets. -/
theorem header_length (v : ProtocolVersion) (vendor : Nat × Nat) (guid : List Nat)
    (hg : guid.length = 12) : (headerBytes (defaultHeader v vendor guid)).length = 20 := by
  simp [headerBytes, defaultHeader, hg]

/-- The header starts with the protocol id "RTPS". -/
theorem header_magic (h : Header) : (headerBytes h).take 4 = [82, 84, 80, 83] := by
  simp [headerBytes]

/-- Octets 4..7 are version major, minor, vendorId[0], vendorId[1]. -/
theorem header_version_vendor (h : Header) :
    ((headerBytes h).drop 4).take 4 =
      [h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] := by
  simp [headerBytes]

/-- Octets 8..19 are the GUID prefix. -/
theorem header_prefix (h : Header) : (headerBytes h).drop 8 = h.guidPrefix := by
  simp [headerBytes]

-- § SubmessageHeader_t

/-- The eight `SubmessageFlag`s pack into one octet. -/
theorem flags_octet_lt (f : Nat → Bool) : flagsByte f < 256 := by
  unfold flagsByte
  rcases flagBit_cases f 0 with h0 | h0 <;> rcases flagBit_cases f 1 with h1 | h1 <;>
  rcases flagBit_cases f 2 with h2 | h2 <;> rcases flagBit_cases f 3 with h3 | h3 <;>
  rcases flagBit_cases f 4 with h4 | h4 <;> rcases flagBit_cases f 5 with h5 | h5 <;>
  rcases flagBit_cases f 6 with h6 | h6 <;> rcases flagBit_cases f 7 with h7 | h7 <;>
  simp_all

/-- `flags[0]` is bit 0 of the octet. -/
theorem flags_octet_bit0 (f : Nat → Bool) : flagsByte f % 2 = if f 0 then 1 else 0 := by
  unfold flagsByte
  have h0 : flagBit f 0 = if f 0 then 1 else 0 := by simp [flagBit]
  rcases flagBit_cases f 1 with h1 | h1 <;> rcases flagBit_cases f 2 with h2 | h2 <;>
  rcases flagBit_cases f 3 with h3 | h3 <;> rcases flagBit_cases f 4 with h4 | h4 <;>
  rcases flagBit_cases f 5 with h5 | h5 <;> rcases flagBit_cases f 6 with h6 | h6 <;>
  rcases flagBit_cases f 7 with h7 | h7 <;>
  (rw [h0, h1, h2, h3, h4, h5, h6, h7]; split <;> simp)

/-- `flags[7]` is bit 7 (0x80) of the octet. -/
theorem flags_octet_bit7 (f : Nat → Bool) : flagsByte f / 128 = if f 7 then 1 else 0 := by
  unfold flagsByte
  have h7 : flagBit f 7 = if f 7 then 128 else 0 := by simp [flagBit]
  rcases flagBit_cases f 0 with h0 | h0 <;> rcases flagBit_cases f 1 with h1 | h1 <;>
  rcases flagBit_cases f 2 with h2 | h2 <;> rcases flagBit_cases f 3 with h3 | h3 <;>
  rcases flagBit_cases f 4 with h4 | h4 <;> rcases flagBit_cases f 5 with h5 | h5 <;>
  rcases flagBit_cases f 6 with h6 | h6 <;>
  (rw [h0, h1, h2, h3, h4, h5, h6, h7]; split <;> simp)

/-- A submessage header is 4 octets: id, flags, 2‑octet length. -/
theorem subheader_length (e : Endianness) (sh : SubmessageHeader) (n : Nat) :
    (subHeaderBytes e sh n).length = 4 := by
  simp [subHeaderBytes, ushortBytes_length]

-- § submessage structures (fixed wire sizes of their fields)

/-- DATA fixed part: extraFlags 2 + octetsToInlineQos 2 + readerId 4 + writerId 4 + writerSN 8 = 20. -/
theorem data_fixed_size (e : Endianness) (r w : EntityId) (sn : SequenceNumber) :
    (ushortBytes e 0 ++ ushortBytes e OCTETSTOINLINEQOS_DATASUBMSG ++ entityBytes e r ++
      entityBytes e w ++ (seqOp sn).bytes e).length = 20 := by
  simp [ushortBytes_length, entityBytes_length, seqOp, ChunkOp.seq, fixedOp, fixedBytes_length]

/-- HEARTBEAT: readerId 4 + writerId 4 + firstSN 8 + lastSN 8 + count 4 = 28. -/
theorem heartbeat_size (e : Endianness) (r w : EntityId) (a b : SequenceNumber) (c : Nat) :
    (entityBytes e r ++ entityBytes e w ++ (seqOp a).bytes e ++ (seqOp b).bytes e ++
      fixedBytes 4 e c).length = 28 := by
  simp [entityBytes_length, seqOp, ChunkOp.seq, fixedOp, fixedBytes_length]

/-- ACKNACK: readerId 4 + writerId 4 + readerSNState 8 + count 4 = 20. -/
theorem acknack_size (e : Endianness) (r w : EntityId) (s : SequenceNumberSet) (c : Nat) :
    (entityBytes e r ++ entityBytes e w ++ (snsetOp s).bytes e ++ fixedBytes 4 e c).length = 20 := by
  simp [entityBytes_length, snsetOp, fixedOp, fixedBytes_length]

/-- GAP: readerId 4 + writerId 4 + gapStart 8 + gapList 8 = 24. -/
theorem gap_size (e : Endianness) (r w : EntityId) (a : SequenceNumber) (s : SequenceNumberSet) :
    (entityBytes e r ++ entityBytes e w ++ (seqOp a).bytes e ++ (snsetOp s).bytes e).length = 24 := by
  simp [entityBytes_length, seqOp, ChunkOp.seq, snsetOp, fixedOp, fixedBytes_length]

end MoonDDS.Theory.RtpsMessageStructures




[LIGHT FILES — structure only, no LAYER 1a/1b]
  src/cpp/submessages/DataSubMessage.hpp (86 lines)
  include/eprosimartps/MessageReceiver.h (33 lines)
  src/cpp/MessageReceiver.cpp (33 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  include/eprosimartps/rtps_error_codes.h (31 lines)
  utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp (89 lines)
  Makefile (24 lines)
  utils/doxygen/doxygenfiles/mainpage.dox (25 lines)
  output/eprosimartps/debug/CDRMessage.d (3 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (8 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/release/CDRMessage.d (3 lines)
  output/eprosimartps/release/CDRMessageCreator.d (8 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (8 lines)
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
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile~.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/eProsimaLogo.png.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
