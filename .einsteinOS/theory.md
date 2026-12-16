
## FILE: /mnt/user-data/outputs/CdrMessageBuffer.lean
/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h, src/cpp/CDRMessageCreator.cpp
Bounded, append-only octet buffer behind every RTPS message (`CDRMessage_t`) and the
raw writers on it: `initCDRMsg`, `addData`, `addDataReversed`, `addOctet`, `appendMsg`.
A write either fits entirely and advances the write position, or raises
`ERR_CDRMESSAGE_BUFFER_FULL` (101) before touching the buffer.

## Source semantics
* `CDRMessage_t()` starts with `w_pos = 0`, no buffer, `max_size = RTPSMESSAGE_MAX_SIZE`,
  `msg_endian = BIGEND`.
* `initCDRMsg(msg, size)` frees the old buffer, allocates `size` bytes, sets
  `max_size = size`, `w_pos = 0`; it does NOT touch `msg_endian`.
  `initCDRMsg(msg)` is the same with `size = RTPSMESSAGE_MAX_SIZE`.
* `addData(msg, d, len)` throws `ERR_CDRMESSAGE_BUFFER_FULL` iff `w_pos + len > max_size`
  (checked before `memcpy`); otherwise copies `d` at `w_pos` and adds `len` to `w_pos`.
* `addDataReversed` has the same bound and writes `buffer[w_pos+i] = d[len-1-i]`.
* `addOctet(msg, o)` is `addData(msg, &o, 1)`.
* `appendMsg(first, second)` is `addData(first, second->buffer, second->w_pos)`:
  only the written prefix of `second` is copied; its capacity and endianness are ignored.
* The model keeps only the written prefix `buffer[0, w_pos)` as `data`, so `w_pos = data.length`.
  Writes are `Except CdrError`: a thrown error carries no buffer (the C++ check happens
  before any byte is written).

## Form template identifiers
* `CDRMessage_t` → `CdrMessage` (`buffer[0,w_pos)` → `data`, `max_size` → `maxSize`,
  `msg_endian` → `endian`, `w_pos` → `CdrMessage.wPos`)
* `Endianness_t {BIGEND=0, LITTLEEND=1}` → `Endianness {big, little}`
* `ERR_CDRMESSAGE_BUFFER_FULL` → `CdrError.bufferFull` (`CdrError.code = 101`)
* `RTPSMESSAGE_MAX_SIZE` → parameter `defaultMax`
* `CDRMessage_t::CDRMessage_t` → `CdrMessage.fresh`; `initCDRMsg` → `initCDRMsg`,
  `initCDRMsgDefault`; `addData` → `addData`; `addDataReversed` → `addDataReversed`;
  `addOctet` → `addOctet`; `appendMsg` → `appendMsg`
-/

namespace MoonDDS.CdrMessageBuffer

/-- `octet` -/
abbrev Octet := UInt8

/-- `Endianness_t`. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Numeric value of `Endianness_t` (`BIGEND = 0x0`, `LITTLEEND = 0x1`). -/
def Endianness.code : Endianness → Nat
  | .big => 0
  | .little => 1

/-- Errors thrown by the writers. -/
inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

/-- `ERR_CDRMESSAGE_BUFFER_FULL` is the `int` 101 (caught by `catch(int)`). -/
def CdrError.code : CdrError → Int
  | .bufferFull => 101

/-- `CDRMessage_t`, keeping the written prefix only. -/
structure CdrMessage where
  data : List Octet
  maxSize : Nat
  endian : Endianness

/-- `w_pos`. -/
def CdrMessage.wPos (m : CdrMessage) : Nat := m.data.length

/-- `CDRMessage_t()` constructor. -/
def CdrMessage.fresh (defaultMax : Nat) : CdrMessage :=
  { data := [], maxSize := defaultMax, endian := .big }

/-- `initCDRMsg(msg, size)`. -/
def initCDRMsg (m : CdrMessage) (size : Nat) : CdrMessage :=
  { m with data := [], maxSize := size }

/-- `initCDRMsg(msg)`. -/
def initCDRMsgDefault (defaultMax : Nat) (m : CdrMessage) : CdrMessage :=
  initCDRMsg m defaultMax

/-- `addData(msg, d, len)`. -/
def addData (m : CdrMessage) (d : List Octet) : Except CdrError CdrMessage :=
  if m.wPos + d.length > m.maxSize then .error .bufferFull
  else .ok { m with data := m.data ++ d }

/-- `addDataReversed(msg, d, len)`. -/
def addDataReversed (m : CdrMessage) (d : List Octet) : Except CdrError CdrMessage :=
  if m.wPos + d.length > m.maxSize then .error .bufferFull
  else .ok { m with data := m.data ++ d.reverse }

/-- `addOctet(msg, o)`. -/
def addOctet (m : CdrMessage) (o : Octet) : Except CdrError CdrMessage :=
  addData m [o]

/-- `appendMsg(first, second)`. -/
def appendMsg (first second : CdrMessage) : Except CdrError CdrMessage :=
  addData first second.data

-- § Endianness and error codes

/-- `BIGEND = 0x0`. -/
theorem big_code : Endianness.big.code = 0 := rfl

/-- `LITTLEEND = 0x1`. -/
theorem little_code : Endianness.little.code = 1 := rfl

/-- The two endianness values are distinct. -/
theorem big_ne_little : Endianness.big ≠ Endianness.little := by decide

/-- `ERR_CDRMESSAGE_BUFFER_FULL` is 101. -/
theorem bufferFull_code : CdrError.bufferFull.code = 101 := rfl

/-- Every error a writer can throw is `ERR_CDRMESSAGE_BUFFER_FULL`, so `catch(int)` handles all of them. -/
theorem error_is_bufferFull (e : CdrError) : e = .bufferFull := by cases e; rfl

-- § Construction

/-- A fresh `CDRMessage_t` has `w_pos = 0`. -/
theorem fresh_wPos (n : Nat) : (CdrMessage.fresh n).wPos = 0 := rfl

/-- A fresh `CDRMessage_t` has `max_size = RTPSMESSAGE_MAX_SIZE`. -/
theorem fresh_maxSize (n : Nat) : (CdrMessage.fresh n).maxSize = n := rfl

/-- A fresh `CDRMessage_t` is big-endian. -/
theorem fresh_endian (n : Nat) : (CdrMessage.fresh n).endian = .big := rfl

-- § initCDRMsg

/-- `initCDRMsg` resets `w_pos` to 0. -/
theorem init_wPos (m : CdrMessage) (s : Nat) : (initCDRMsg m s).wPos = 0 := rfl

/-- `initCDRMsg` discards the previously written bytes (the old buffer is freed). -/
theorem init_data (m : CdrMessage) (s : Nat) : (initCDRMsg m s).data = [] := rfl

/-- `initCDRMsg(msg, size)` sets `max_size = size`. -/
theorem init_maxSize (m : CdrMessage) (s : Nat) : (initCDRMsg m s).maxSize = s := rfl

/-- `initCDRMsg` leaves `msg_endian` unchanged. -/
theorem init_endian (m : CdrMessage) (s : Nat) : (initCDRMsg m s).endian = m.endian := rfl

/-- Re-initialising forgets the first initialisation: only the last size counts. -/
theorem init_init (m : CdrMessage) (a b : Nat) :
    initCDRMsg (initCDRMsg m a) b = initCDRMsg m b := rfl

/-- `initCDRMsg(msg)` uses `RTPSMESSAGE_MAX_SIZE`. -/
theorem initDefault_maxSize (n : Nat) (m : CdrMessage) :
    (initCDRMsgDefault n m).maxSize = n := rfl

/-- `initCDRMsg(msg)` is `initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE)`. -/
theorem initDefault_eq (n : Nat) (m : CdrMessage) :
    initCDRMsgDefault n m = initCDRMsg m n := rfl

-- § addData

/-- `addData` throws exactly when `w_pos + len > max_size`. -/
theorem addData_error_iff (m : CdrMessage) (d : List Octet) :
    addData m d = .error .bufferFull ↔ m.maxSize < m.wPos + d.length := by
  unfold addData
  by_cases h : m.wPos + d.length > m.maxSize
  · simp [h] <;> omega
  · simp [h] <;> omega

/-- `addData` succeeds exactly when `w_pos + len ≤ max_size`. -/
theorem addData_ok_iff (m : CdrMessage) (d : List Octet) :
    (∃ m', addData m d = .ok m') ↔ m.wPos + d.length ≤ m.maxSize := by
  unfold addData
  by_cases h : m.wPos + d.length > m.maxSize
  · simp [h] <;> omega
  · simp [h] <;> omega

/-- On success `addData` copies `d` right after the already written bytes. -/
theorem addData_data {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.data = m.data ++ d := by
  unfold addData at h
  split at h
  · cases h
  · cases h; rfl

/-- On success `addData` advances `w_pos` by `len`. -/
theorem addData_wPos {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.wPos = m.wPos + d.length := by
  simp [CdrMessage.wPos, addData_data h]

/-- `addData` never changes `max_size`. -/
theorem addData_maxSize {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.maxSize = m.maxSize := by
  unfold addData at h
  split at h
  · cases h
  · cases h; rfl

/-- `addData` never changes `msg_endian`. -/
theorem addData_endian {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.endian = m.endian := by
  unfold addData at h
  split at h
  · cases h
  · cases h; rfl

/-- After a successful `addData`, `w_pos ≤ max_size` (no write past the buffer). -/
theorem addData_in_bounds {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.wPos ≤ m'.maxSize := by
  have hok : m.wPos + d.length ≤ m.maxSize := (addData_ok_iff m d).1 ⟨m', h⟩
  rw [addData_wPos h, addData_maxSize h]; exact hok

/-- Bytes already written are never overwritten by `addData`. -/
theorem addData_prefix {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m')
    (i : Nat) (hi : i < m.wPos) : m'.data[i]? = m.data[i]? := by
  rw [addData_data h, List.getElem?_append_left hi]

/-- Writing zero bytes succeeds whenever the buffer is in bounds and changes nothing. -/
theorem addData_nil (m : CdrMessage) (h : m.wPos ≤ m.maxSize) : addData m [] = .ok m := by
  unfold addData
  have : ¬ (m.wPos + ([] : List Octet).length > m.maxSize) := by simp; omega
  simp only [this, ite_false, List.append_nil]

/-- Two consecutive `addData` calls behave as one `addData` of the concatenation
(same result and same error). -/
theorem addData_append (m : CdrMessage) (a b : List Octet) :
    (addData m a >>= fun m' => addData m' b) = addData m (a ++ b) := by
  by_cases h1 : m.wPos + a.length > m.maxSize
  · have h2 : m.wPos + (a ++ b).length > m.maxSize := by simp only [List.length_append]; omega
    simp only [addData, h1, h2, ite_true]; rfl
  · have e : addData m a = .ok { m with data := m.data ++ a } := by
      simp only [addData, h1, ite_false]
    rw [e]
    show addData { m with data := m.data ++ a } b = _
    simp only [addData, CdrMessage.wPos, List.length_append, List.append_assoc, Nat.add_assoc]

-- § addDataReversed

/-- `addDataReversed` is `addData` of the reversed bytes. -/
theorem addDataReversed_eq (m : CdrMessage) (d : List Octet) :
    addDataReversed m d = addData m d.reverse := by
  unfold addDataReversed addData; simp

/-- `addDataReversed` has the same bound as `addData`. -/
theorem addDataReversed_ok_iff (m : CdrMessage) (d : List Octet) :
    (∃ m', addDataReversed m d = .ok m') ↔ m.wPos + d.length ≤ m.maxSize := by
  rw [addDataReversed_eq, addData_ok_iff, List.length_reverse]

/-- `addDataReversed` writes `buffer[w_pos+i] = d[len-1-i]`. -/
theorem addDataReversed_index {m m' : CdrMessage} {d : List Octet}
    (h : addDataReversed m d = .ok m') (i : Nat) (hi : i < d.length) :
    m'.data[m.wPos + i]? = d[d.length - 1 - i]? := by
  rw [addDataReversed_eq] at h
  rw [addData_data h, CdrMessage.wPos, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_reverse hi]

/-- `addDataReversed` advances `w_pos` by `len`. -/
theorem addDataReversed_wPos {m m' : CdrMessage} {d : List Octet}
    (h : addDataReversed m d = .ok m') : m'.wPos = m.wPos + d.length := by
  rw [addDataReversed_eq] at h
  rw [addData_wPos h, List.length_reverse]

/-- On one byte `addDataReversed` and `addData` coincide. -/
theorem addDataReversed_single (m : CdrMessage) (o : Octet) :
    addDataReversed m [o] = addData m [o] := by
  rw [addDataReversed_eq]; rfl

-- § addOctet

/-- `addOctet` is `addData` of one byte. -/
theorem addOctet_eq (m : CdrMessage) (o : Octet) : addOctet m o = addData m [o] := rfl

/-- `addOctet` succeeds iff there is room for one more byte. -/
theorem addOctet_ok_iff (m : CdrMessage) (o : Octet) :
    (∃ m', addOctet m o = .ok m') ↔ m.wPos + 1 ≤ m.maxSize := by
  rw [addOctet_eq, addData_ok_iff]; rfl

/-- `addOctet` appends the octet at the end. -/
theorem addOctet_data {m m' : CdrMessage} {o : Octet} (h : addOctet m o = .ok m') :
    m'.data = m.data ++ [o] := addData_data h

-- § appendMsg

/-- `appendMsg` copies the written prefix of the second message onto the first. -/
theorem appendMsg_data {f s m' : CdrMessage} (h : appendMsg f s = .ok m') :
    m'.data = f.data ++ s.data := addData_data h

/-- `appendMsg` succeeds iff `first.w_pos + second.w_pos ≤ first.max_size`. -/
theorem appendMsg_ok_iff (f s : CdrMessage) :
    (∃ m', appendMsg f s = .ok m') ↔ f.wPos + s.wPos ≤ f.maxSize :=
  addData_ok_iff f s.data

/-- `appendMsg` ignores the second message's capacity and endianness. -/
theorem appendMsg_ignores (f s : CdrMessage) (k : Nat) (e : Endianness) :
    appendMsg f { s with maxSize := k, endian := e } = appendMsg f s := rfl

/-- `appendMsg` keeps the first message's endianness. -/
theorem appendMsg_endian {f s m' : CdrMessage} (h : appendMsg f s = .ok m') :
    m'.endian = f.endian := addData_endian h

end MoonDDS.CdrMessageBuffer



## FILE: /mnt/user-data/outputs/RtpsWireEncoding.lean
/-!
# MODULE: rtps_wire_encoding
SOURCES: include/eprosimartps/CDRMessageCreator.h, src/cpp/CDRMessageCreator.cpp
Endianness-aware field writers of the RTPS message creator: `addUshort`, `addEntityId`,
`addParameter`, and the two fixed-layout headers `createHeader` (20-byte RTPS header) and
`createSubmessageHeader` (4-byte submessage header with its flag byte).

## Source semantics
* `DEFAULT_ENDIAN` is the host order: `LITTLEEND` if `__LITTLE_ENDIAN__`, `BIGEND` if
  `__BIG_ENDIAN__`, otherwise `LITTLEEND`.
* `addUshort` writes the host bytes when `msg_endian == DEFAULT_ENDIAN`, otherwise the two
  host bytes swapped; on every host this is the 16-bit value in `msg_endian` byte order.
* `addEntityId` writes `key0 key1 key2 kind` for `BIGEND` and the reverse for `LITTLEEND`.
* `addParameter` writes `parameterId` and `length` as ushorts, then `length` value bytes,
  copied as-is in host order and byte-reversed otherwise.
* `createHeader` re-initialises the message to `RTPSMESSAGE_HEADER_SIZE` bytes and writes
  `'R' 'T' 'P' 'S'`, version major/minor, the two vendorId octets and the 12 guidPrefix
  octets; it returns `false` only if a write throws, which happens iff the size is < 20.
* `createSubmessageHeader` re-initialises to `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` and writes
  `submessageId`, the flag byte (bit i set iff `flags[i]`) and the length as a ushort in the
  message's own `msg_endian` (not in the E flag).
* Source defect, recorded and not reproduced: the flag loop `for(uint i=7;i>=0;i--)` has an
  unsigned guard that never becomes false; the model implements the intended 8-bit loop.
* Constants live in `rtps_common.h`, absent at this commit; they are parameters here
  (`headerSize`, `subHeaderSize`), and results are stated for the RTPS values 20 and 4.

## Form template identifiers
* `DEFAULT_ENDIAN` → `defaultEndian` / parameter `host`
* `addUshort` → `addUshort`; `addEntityId` → `addEntityId`; `addParameter` → `addParameter`
* `Header_t` → `Header`; `createHeader` → `createHeader`; `RTPSMESSAGE_HEADER_SIZE` → `headerSize`
* `SubmessageHeader_t` → `SubmessageHeader`; `createSubmessageHeader` → `createSubmessageHeader`;
  `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` → `subHeaderSize`; flag loop → `flagsByte`/`bitsToNat`
* `EntityId_t` → `EntityId`; `Parameter_t` → `Parameter`; `SubmessageKind` → `SubmessageKind.code`
* buffer primitives as in `cdr_message_buffer` (`CdrMessage`, `addData`, `addOctet`, …)
-/

namespace MoonDDS.RtpsWireEncoding

abbrev Octet := UInt8

inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

structure CdrMessage where
  data : List Octet
  maxSize : Nat
  endian : Endianness

def CdrMessage.wPos (m : CdrMessage) : Nat := m.data.length

def initCDRMsg (m : CdrMessage) (size : Nat) : CdrMessage :=
  { m with data := [], maxSize := size }

def addData (m : CdrMessage) (d : List Octet) : Except CdrError CdrMessage :=
  if m.wPos + d.length > m.maxSize then .error .bufferFull
  else .ok { m with data := m.data ++ d }

def addDataReversed (m : CdrMessage) (d : List Octet) : Except CdrError CdrMessage :=
  addData m d.reverse

def addOctet (m : CdrMessage) (o : Octet) : Except CdrError CdrMessage := addData m [o]

/-- A sequence of `addOctet` calls, as in the bodies of `createHeader`/`createSubmessageHeader`. -/
def addOctets (m : CdrMessage) : List Octet → Except CdrError CdrMessage
  | [] => .ok m
  | o :: os => addOctet m o >>= fun m' => addOctets m' os

-- § Buffer facts used below

/-- Binding a successful step continues with its value. -/
theorem ok_bind {α β : Type} (a : α) (f : α → Except CdrError β) :
    (Except.ok a >>= f) = f a := rfl

/-- Binding a thrown error propagates it. -/
theorem error_bind {α β : Type} (e : CdrError) (f : α → Except CdrError β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- Two `addData` calls equal one `addData` of the concatenation. -/
theorem addData_append (m : CdrMessage) (a b : List Octet) :
    (addData m a >>= fun m' => addData m' b) = addData m (a ++ b) := by
  by_cases h1 : m.wPos + a.length > m.maxSize
  · have h2 : m.wPos + (a ++ b).length > m.maxSize := by simp only [List.length_append]; omega
    simp only [addData, h1, h2, ite_true]; rfl
  · have e : addData m a = .ok { m with data := m.data ++ a } := by
      simp only [addData, h1, ite_false]
    rw [e]
    show addData { m with data := m.data ++ a } b = _
    simp only [addData, CdrMessage.wPos, List.length_append, List.append_assoc, Nat.add_assoc]

/-- On success `addData` appends the bytes. -/
theorem addData_data {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.data = m.data ++ d := by
  unfold addData at h; split at h
  · cases h
  · cases h; rfl

/-- On success `addData` keeps `msg_endian`. -/
theorem addData_endian {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.endian = m.endian := by
  unfold addData at h; split at h
  · cases h
  · cases h; rfl

/-- `addData` succeeds iff the bytes fit. -/
theorem addData_ok_iff (m : CdrMessage) (d : List Octet) :
    (∃ m', addData m d = .ok m') ↔ m.wPos + d.length ≤ m.maxSize := by
  unfold addData
  by_cases h : m.wPos + d.length > m.maxSize
  · simp [h] <;> omega
  · simp [h] <;> omega

/-- `addData m []` is the identity when in bounds. -/
theorem addData_nil (m : CdrMessage) (h : m.wPos ≤ m.maxSize) : addData m [] = .ok m := by
  have : ¬ (m.wPos + ([] : List Octet).length > m.maxSize) := by simp; omega
  simp only [addData, this, ite_false, List.append_nil]

/-- A run of `addOctet` equals one `addData` of the same bytes. -/
theorem addOctets_eq : ∀ (m : CdrMessage) (os : List Octet), m.wPos ≤ m.maxSize →
    addOctets m os = addData m os
  | m, [], h => by rw [addData_nil m h]; rfl
  | m, o :: os, _ => by
      show (addData m [o] >>= fun m' => addOctets m' os) = _
      have step : ∀ m', addData m [o] = .ok m' → addOctets m' os = addData m' os := by
        intro m' hm'
        have hb : m'.wPos ≤ m'.maxSize := by
          unfold addData at hm'; split at hm'
          · cases hm'
          · cases hm'; simp only [CdrMessage.wPos, List.length_append, List.length_cons, List.length_nil] at *; omega
        exact addOctets_eq m' os hb
      rw [show o :: os = [o] ++ os from rfl, ← addData_append m [o] os]
      cases hx : addData m [o] with
      | error e => rfl
      | ok m' => exact step m' hx

-- § DEFAULT_ENDIAN

/-- `DEFAULT_ENDIAN` from the compiler's endianness macro (`none` = neither macro defined). -/
def defaultEndian : Option Endianness → Endianness
  | some e => e
  | none => .little

/-- With `__LITTLE_ENDIAN__`, `DEFAULT_ENDIAN = LITTLEEND`. -/
theorem defaultEndian_little : defaultEndian (some .little) = .little := rfl

/-- With `__BIG_ENDIAN__`, `DEFAULT_ENDIAN = BIGEND`. -/
theorem defaultEndian_big : defaultEndian (some .big) = .big := rfl

/-- With neither macro, `DEFAULT_ENDIAN` falls back to `LITTLEEND`. -/
theorem defaultEndian_none : defaultEndian none = .little := rfl

-- § addUshort

/-- Low octet of an `unsigned short`. -/
def lo (u : UInt16) : Octet := u.toUInt8
/-- High octet of an `unsigned short`. -/
def hi (u : UInt16) : Octet := (u >>> 8).toUInt8

/-- In-memory bytes of `u` on a host of order `host` (`(octet*)&U`). -/
def nativeBytes (host : Endianness) (u : UInt16) : List Octet :=
  match host with
  | .little => [lo u, hi u]
  | .big => [hi u, lo u]

/-- The wire bytes of `u` in byte order `e`. -/
def ushortBytes (e : Endianness) (u : UInt16) : List Octet :=
  match e with
  | .big => [hi u, lo u]
  | .little => [lo u, hi u]

/-- `addUshort(msg, U)`, literally: host bytes, or `o[1]` then `o[0]`. -/
def addUshort (host : Endianness) (m : CdrMessage) (u : UInt16) : Except CdrError CdrMessage :=
  let o := nativeBytes host u
  if m.endian = host then addData m o
  else addData m [o[1]!] >>= fun m' => addData m' [o[0]!]

/-- The high and low octets recompose the 16-bit value. -/
theorem hi_lo_recompose (u : UInt16) : (hi u).toNat * 256 + (lo u).toNat = u.toNat := by
  have hu := u.toNat_lt
  simp only [hi, lo, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp
  omega

/-- On any host, `addUshort` writes `U` in the message's `msg_endian` order. -/
theorem addUshort_eq (host : Endianness) (m : CdrMessage) (u : UInt16) :
    addUshort host m u = addData m (ushortBytes m.endian u) := by
  unfold addUshort
  cases host <;> cases he : m.endian <;>
    simp [nativeBytes, ushortBytes] <;>
    exact addData_append m _ _

/-- A big-endian ushort is high octet first. -/
theorem ushortBytes_big (u : UInt16) : ushortBytes .big u = [hi u, lo u] := rfl

/-- A little-endian ushort is low octet first. -/
theorem ushortBytes_little (u : UInt16) : ushortBytes .little u = [lo u, hi u] := rfl

/-- The two byte orders are reverses of each other. -/
theorem ushortBytes_little_reverse (u : UInt16) :
    ushortBytes .little u = (ushortBytes .big u).reverse := rfl

/-- A ushort always takes two bytes. -/
theorem ushortBytes_length (e : Endianness) (u : UInt16) : (ushortBytes e u).length = 2 := by
  cases e <;> rfl

/-- Decoding the bytes with the same order gives back `U`. -/
theorem ushortBytes_decode (e : Endianness) (u : UInt16) :
    (match e, ushortBytes e u with
     | .big, [a, b] => a.toNat * 256 + b.toNat
     | .little, [a, b] => b.toNat * 256 + a.toNat
     | _, _ => 0) = u.toNat := by
  cases e <;> simp only [ushortBytes] <;> exact hi_lo_recompose u

/-- `addUshort` succeeds iff two more bytes fit. -/
theorem addUshort_ok_iff (host : Endianness) (m : CdrMessage) (u : UInt16) :
    (∃ m', addUshort host m u = .ok m') ↔ m.wPos + 2 ≤ m.maxSize := by
  rw [addUshort_eq, addData_ok_iff, ushortBytes_length]

-- § addEntityId

/-- `EntityId_t`. -/
structure EntityId where
  key0 : Octet
  key1 : Octet
  key2 : Octet
  kind : Octet

/-- Wire bytes of an `EntityId_t` for each byte order. -/
def entityBytes (e : Endianness) (id : EntityId) : List Octet :=
  match e with
  | .big => [id.key0, id.key1, id.key2, id.kind]
  | .little => [id.kind, id.key2, id.key1, id.key0]

/-- `addEntityId(msg, ID)`, four `addOctet` calls chosen by `msg_endian`. -/
def addEntityId (m : CdrMessage) (id : EntityId) : Except CdrError CdrMessage :=
  addOctets m (entityBytes m.endian id)

/-- `addEntityId` is one `addData` of the four bytes. -/
theorem addEntityId_eq (m : CdrMessage) (h : m.wPos ≤ m.maxSize) (id : EntityId) :
    addEntityId m id = addData m (entityBytes m.endian id) := addOctets_eq m _ h

/-- Big-endian order is `entityKey[0..2]` then `entityKind`. -/
theorem entityBytes_big (id : EntityId) :
    entityBytes .big id = [id.key0, id.key1, id.key2, id.kind] := rfl

/-- Little-endian order is the exact reverse of big-endian order. -/
theorem entityBytes_little (id : EntityId) :
    entityBytes .little id = (entityBytes .big id).reverse := rfl

/-- An `EntityId_t` takes four bytes. -/
theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  cases e <;> rfl

-- § addParameter

/-- `Parameter_t`. -/
structure Parameter where
  parameterId : UInt16
  length : UInt16
  value : List Octet

/-- A parameter whose value holds exactly `length` bytes (what `memcpy` reads). -/
def Parameter.WellFormed (p : Parameter) : Prop := p.value.length = p.length.toNat

/-- The value bytes as copied: as-is in host order, reversed otherwise. -/
def paramValueBytes (host e : Endianness) (p : Parameter) : List Octet :=
  if e = host then p.value else p.value.reverse

/-- `addParameter(msg, param)`. -/
def addParameter (host : Endianness) (m : CdrMessage) (p : Parameter) :
    Except CdrError CdrMessage := do
  let m1 ← addUshort host m p.parameterId
  let m2 ← addUshort host m1 p.length
  if m2.endian = host then addData m2 p.value else addDataReversed m2 p.value

/-- `addParameter` writes `id`, `length` (as ushorts in `msg_endian`) and the value bytes. -/
theorem addParameter_eq (host : Endianness) (m : CdrMessage) (p : Parameter) :
    addParameter host m p =
      addData m (ushortBytes m.endian p.parameterId ++ ushortBytes m.endian p.length
                 ++ paramValueBytes host m.endian p) := by
  unfold addParameter
  simp only [addUshort_eq]
  rw [← addData_append m (ushortBytes m.endian p.parameterId ++ ushortBytes m.endian p.length),
      ← addData_append m (ushortBytes m.endian p.parameterId)]
  cases h1 : addData m (ushortBytes m.endian p.parameterId) with
  | error e => simp only [error_bind]
  | ok m1 =>
    have e1 := addData_endian h1
    simp only [ok_bind, e1]
    cases h2 : addData m1 (ushortBytes m.endian p.length) with
    | error e => simp only [error_bind]
    | ok m2 =>
      have e2 := addData_endian h2
      simp only [ok_bind, e2, e1]
      unfold paramValueBytes addDataReversed
      split <;> rfl

/-- In host byte order the value is copied verbatim. -/
theorem paramValue_host (host : Endianness) (p : Parameter) :
    paramValueBytes host host p = p.value := by simp [paramValueBytes]

/-- In the other byte order the value is byte-reversed as a whole. -/
theorem paramValue_swapped (host e : Endianness) (p : Parameter) (h : e ≠ host) :
    paramValueBytes host e p = p.value.reverse := by simp [paramValueBytes, h]

/-- A well-formed parameter occupies `4 + length` bytes. -/
theorem addParameter_size (host e : Endianness) (p : Parameter) (hw : p.WellFormed) :
    (ushortBytes e p.parameterId ++ ushortBytes e p.length ++ paramValueBytes host e p).length
      = 4 + p.length.toNat := by
  unfold Parameter.WellFormed at hw
  unfold paramValueBytes
  split <;> simp [ushortBytes_length, hw] <;> omega

-- § createHeader

/-- `Header_t` (the 12 guidPrefix octets as a function of the index). -/
structure Header where
  major : Octet
  minor : Octet
  vendor0 : Octet
  vendor1 : Octet
  guidPrefix : Fin 12 → Octet

/-- Bytes written by `createHeader`, in order. -/
def headerBytes (h : Header) : List Octet :=
  [82, 84, 80, 83, h.major, h.minor, h.vendor0, h.vendor1] ++ List.ofFn h.guidPrefix

/-- `createHeader(msg, header)`: result flag and the message after the call
(on a caught throw the C++ keeps a partial buffer; that case needs `headerSize < 20`). -/
def createHeader (headerSize : Nat) (m : CdrMessage) (h : Header) : Bool × CdrMessage :=
  match addOctets (initCDRMsg m headerSize) (headerBytes h) with
  | .ok m' => (true, m')
  | .error _ => (false, initCDRMsg m headerSize)

/-- The RTPS header is 20 bytes. -/
theorem headerBytes_length (h : Header) : (headerBytes h).length = 20 := by
  simp [headerBytes]

/-- `createHeader` returns `true` iff the header size is at least 20. -/
theorem createHeader_ok_iff (hs : Nat) (m : CdrMessage) (h : Header) :
    (createHeader hs m h).1 = true ↔ 20 ≤ hs := by
  unfold createHeader
  rw [addOctets_eq _ _ (by simp [initCDRMsg, CdrMessage.wPos])]
  have hl := headerBytes_length h
  by_cases hc : 20 ≤ hs
  · have : ¬ ((initCDRMsg m hs).wPos + (headerBytes h).length > (initCDRMsg m hs).maxSize) := by
      simp [initCDRMsg, CdrMessage.wPos, hl]; omega
    simp only [addData, this, ite_false]; simp [hc]
  · have : (initCDRMsg m hs).wPos + (headerBytes h).length > (initCDRMsg m hs).maxSize := by
      simp [initCDRMsg, CdrMessage.wPos, hl]; omega
    simp only [addData, this, ite_true]; simp [hc]

/-- With `RTPSMESSAGE_HEADER_SIZE ≥ 20`, the message holds exactly the header bytes. -/
theorem createHeader_data (hs : Nat) (hc : 20 ≤ hs) (m : CdrMessage) (h : Header) :
    (createHeader hs m h).2.data = headerBytes h := by
  unfold createHeader
  rw [addOctets_eq _ _ (by simp [initCDRMsg, CdrMessage.wPos])]
  have : ¬ ((initCDRMsg m hs).wPos + (headerBytes h).length > (initCDRMsg m hs).maxSize) := by
    simp [initCDRMsg, CdrMessage.wPos, headerBytes_length]; omega
  simp only [addData, this, ite_false]; simp [initCDRMsg]

/-- After `createHeader`, `w_pos = 20`. -/
theorem createHeader_wPos (hs : Nat) (hc : 20 ≤ hs) (m : CdrMessage) (h : Header) :
    (createHeader hs m h).2.wPos = 20 := by
  simp [CdrMessage.wPos, createHeader_data hs hc, headerBytes_length]

/-- `createHeader` sets `max_size = RTPSMESSAGE_HEADER_SIZE`. -/
theorem createHeader_maxSize (hs : Nat) (m : CdrMessage) (h : Header) :
    (createHeader hs m h).2.maxSize = hs := by
  unfold createHeader
  split
  · rename_i m' hm
    rw [addOctets_eq _ _ (by simp [initCDRMsg, CdrMessage.wPos])] at hm
    unfold addData at hm; split at hm
    · cases hm
    · cases hm; rfl
  · rfl

/-- `createHeader` leaves `msg_endian` unchanged. -/
theorem createHeader_endian (hs : Nat) (m : CdrMessage) (h : Header) :
    (createHeader hs m h).2.endian = m.endian := by
  unfold createHeader
  split
  · rename_i m' hm
    rw [addOctets_eq _ _ (by simp [initCDRMsg, CdrMessage.wPos])] at hm
    have := addData_endian hm
    exact this
  · rfl

/-- The header starts with the magic `'R' 'T' 'P' 'S'`. -/
theorem headerBytes_magic (h : Header) :
    (headerBytes h).take 4 = ['R'.toNat.toUInt8, 'T'.toNat.toUInt8,
                              'P'.toNat.toUInt8, 'S'.toNat.toUInt8] := by
  simp [headerBytes]

/-- Bytes 4 and 5 are the protocol version major and minor. -/
theorem headerBytes_version (h : Header) :
    (headerBytes h)[4]? = some h.major ∧ (headerBytes h)[5]? = some h.minor := by
  simp [headerBytes]

/-- Bytes 6 and 7 are `vendorId[0]` and `vendorId[1]`. -/
theorem headerBytes_vendor (h : Header) :
    (headerBytes h)[6]? = some h.vendor0 ∧ (headerBytes h)[7]? = some h.vendor1 := by
  simp [headerBytes]

/-- Byte `8 + i` is `guidPrefix[i]`. -/
theorem headerBytes_guidPrefix (h : Header) (i : Fin 12) :
    (headerBytes h)[8 + i.val]? = some (h.guidPrefix i) := by
  rw [headerBytes, List.getElem?_append_right (by simp)]
  have hk : 8 + i.val - [82, 84, 80, 83, h.major, h.minor, h.vendor0, h.vendor1].length = i.val := by
    simp
  rw [hk, List.getElem?_ofFn]
  simp [i.isLt]

-- § createSubmessageHeader

/-- `SubmessageKind` codes. -/
inductive SubmessageKind where
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4 | infoDst
  | infoReply | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

/-- Numeric `SubmessageKind`. -/
def SubmessageKind.code : SubmessageKind → Octet
  | .pad => 0x01 | .acknack => 0x06 | .heartbeat => 0x07 | .gap => 0x08
  | .infoTs => 0x09 | .infoSrc => 0x0c | .infoReplyIp4 => 0x0d | .infoDst => 0x0e
  | .infoReply => 0x0f | .nackFrag => 0x12 | .heartbeatFrag => 0x13
  | .data => 0x15 | .dataFrag => 0x16

/-- `DATA = 0x15`. -/
theorem data_code : SubmessageKind.data.code = 0x15 := rfl

/-- Distinct submessage kinds have distinct codes. -/
theorem code_injective (a b : SubmessageKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-- `SubmessageHeader_t` (`flags[i]` as the i-th list entry). -/
structure SubmessageHeader where
  kind : SubmessageKind
  flags : List Bool

/-- `Σ flags[i]·2^i`. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- The flag octet (`flags | BIT(i)` for each set flag). -/
def flagsByte (fs : List Bool) : Octet := (bitsToNat fs).toUInt8

/-- A flag list of length `n` encodes below `2^n`. -/
theorem bitsToNat_lt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt bs
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      split <;> omega

/-- Bit `i` of the encoding is `flags[i]`. -/
theorem bitsToNat_bit : ∀ (bs : List Bool) (i : Nat) (h : i < bs.length),
    (bitsToNat bs / 2 ^ i) % 2 = if bs[i] then 1 else 0
  | [], _, h => absurd h (by simp)
  | b :: bs, 0, _ => by
      simp only [bitsToNat, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      split <;> omega
  | b :: bs, i + 1, h => by
      have ih := bitsToNat_bit bs i (by simp at h; omega)
      simp only [bitsToNat, List.getElem_cons_succ]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      have : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by split <;> omega
      rw [this]; exact ih

/-- With 8 flags the encoding fits in the octet unchanged. -/
theorem flagsByte_toNat (fs : List Bool) (h : fs.length = 8) :
    (flagsByte fs).toNat = bitsToNat fs := by
  have hl := bitsToNat_lt fs
  rw [h] at hl
  simp [flagsByte]; omega

/-- Bit `i` of the flag octet is `flags[i]`. -/
theorem flagsByte_bit (fs : List Bool) (h : fs.length = 8) (i : Nat) (hi : i < 8) :
    ((flagsByte fs).toNat / 2 ^ i) % 2 = if fs[i]'(by omega) then 1 else 0 := by
  rw [flagsByte_toNat fs h]; exact bitsToNat_bit fs i (by omega)

/-- Source defect: the loop counter is `uint`, so `i--` from 0 wraps instead of going below 0. -/
theorem flag_loop_wraps : (0 : UInt32) - 1 = 0xFFFFFFFF := by decide

/-- Source defect: the guard `i >= 0` holds for every `uint`, so the loop never exits by its guard. -/
theorem flag_loop_guard_always (i : UInt32) : 0 ≤ i.toNat := Nat.zero_le _

/-- Bytes written by `createSubmessageHeader`. -/
def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : UInt16) : List Octet :=
  [sh.kind.code, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)`. -/
def createSubmessageHeader (host : Endianness) (subHeaderSize : Nat) (m : CdrMessage)
    (sh : SubmessageHeader) (size : UInt16) : Bool × CdrMessage :=
  let m0 := initCDRMsg m subHeaderSize
  match addOctet m0 sh.kind.code >>= fun m1 => addOctet m1 (flagsByte sh.flags) >>=
          fun m2 => addUshort host m2 size with
  | .ok m' => (true, m')
  | .error _ => (false, m0)

/-- The submessage header body is one `addData` of `subHeaderBytes`. -/
theorem createSubmessageHeader_bytes (host : Endianness) (m : CdrMessage)
    (sh : SubmessageHeader) (size : UInt16) :
    (addOctet m sh.kind.code >>= fun m1 => addOctet m1 (flagsByte sh.flags) >>=
       fun m2 => addUshort host m2 size) =
      addData m (subHeaderBytes m.endian sh size) := by
  unfold addOctet subHeaderBytes
  cases h1 : addData m [sh.kind.code] with
  | error e =>
    have : ¬ m.wPos + 1 ≤ m.maxSize := fun hc => by
      obtain ⟨m', hm'⟩ := (addData_ok_iff m [sh.kind.code]).2 hc
      rw [h1] at hm'; cases hm'
    have : m.wPos + (subHeaderBytes m.endian sh size).length > m.maxSize := by
      simp [subHeaderBytes, ushortBytes_length]; omega
    simp only [subHeaderBytes] at this
    simp only [addData, this, ite_true]; cases e; rfl
  | ok m1 =>
    have e1 := addData_endian h1
    rw [show [sh.kind.code, flagsByte sh.flags] ++ ushortBytes m.endian size
          = [sh.kind.code] ++ ([flagsByte sh.flags] ++ ushortBytes m.endian size) from rfl,
        ← addData_append m [sh.kind.code], h1, ok_bind, ok_bind, ← addData_append m1]
    cases h2 : addData m1 [flagsByte sh.flags] with
    | error _ => rfl
    | ok m2 => simp only [ok_bind, addUshort_eq, addData_endian h2, e1]

/-- With `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE ≥ 4`, `createSubmessageHeader` returns `true`. -/
theorem createSubmessageHeader_ok (host : Endianness) (shs : Nat) (hc : 4 ≤ shs) (m : CdrMessage)
    (sh : SubmessageHeader) (size : UInt16) :
    createSubmessageHeader host shs m sh size =
      (true, { m with data := subHeaderBytes m.endian sh size, maxSize := shs }) := by
  unfold createSubmessageHeader
  simp only
  rw [createSubmessageHeader_bytes]
  have : ¬ ((initCDRMsg m shs).wPos + (subHeaderBytes (initCDRMsg m shs).endian sh size).length
            > (initCDRMsg m shs).maxSize) := by
    simp [initCDRMsg, CdrMessage.wPos, subHeaderBytes, ushortBytes_length]; omega
  simp only [addData, this, ite_false]; rfl

/-- The submessage header is 4 bytes. -/
theorem subHeaderBytes_length (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    (subHeaderBytes e sh size).length = 4 := by
  simp [subHeaderBytes, ushortBytes_length]

/-- The length field is written in the target message's `msg_endian`, not from the E flag. -/
theorem subHeader_length_uses_msg_endian (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    (subHeaderBytes e sh size).drop 2 = ushortBytes e size := by
  simp [subHeaderBytes]

/-- Byte 0 of the submessage header is the submessage id. -/
theorem subHeader_id (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    (subHeaderBytes e sh size)[0]? = some sh.kind.code := by simp [subHeaderBytes]

/-- Byte 1 of the submessage header is the flag octet. -/
theorem subHeader_flags (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    (subHeaderBytes e sh size)[1]? = some (flagsByte sh.flags) := by simp [subHeaderBytes]

end MoonDDS.RtpsWireEncoding



## FILE: /mnt/user-data/outputs/DataSubmessageAssembly.lean
/-!
# MODULE: data_submessage_assembly
SOURCES: src/cpp/submessages/DataSubMessage.hpp, include/eprosimartps/CDRMessageCreator.h
Assembly of an RTPS DATA submessage (`createSubmessageData`) and of a whole one-submessage RTPS
message (`createMessageData`): the body layout, its byte order, and the actual control flow of
this commit, which is proved never to emit a DATA submessage; the intended wire image is given
separately as the contract moonds implements.

## Source semantics
* The body is written into a fresh `RTPSMESSAGE_MAX_SIZE` buffer whose byte order is `BIGEND`
  when `flags[0]` is set and `LITTLEEND` otherwise.
* Body layout: extraFlags `0` (ushort), octetsToInlineQos (ushort), readerId, writerId; if
  `flags[1]` every inline-QoS parameter then `PID_SENTINEL` and `0` (ushorts); if `flags[2]`
  or `flags[3]` the serialized payload, copied as-is in host order and byte-reversed otherwise.
* A throw while writing the body is caught: `createSubmessageData` returns `false` and leaves
  `msg` untouched.
* Otherwise `createSubmessageHeader(msg, …, w_pos)` re-initialises `msg` to the 4-byte
  submessage-header capacity and `appendMsg(msg, body)` then throws (the body is ≥ 12 bytes);
  that throw is outside the `try`, so it leaves `createSubmessageData`.
* `createMessageData` writes the 20-byte RTPS header into `msg`, builds the submessage into a
  local `CDRMessage_t`, catches the throw and returns `false`; it returns `true` only when the
  body overflowed, and then `msg` holds just the RTPS header. In every case `msg` ends up
  holding exactly the RTPS header.
* Intended wire image: RTPS header, then submessage header with length = body length (as an
  `unsigned short`), then the body; it fits a buffer iff `24 + body ≤ capacity`.
* Field writers are used in the normal form proved in `rtps_wire_encoding`
  (`addUshort_eq`, `addEntityId_eq`, `addParameter_eq`, `createHeader_data`,
  `createSubmessageHeader_ok`); buffer laws are those of `cdr_message_buffer`.
* Constants of `rtps_common.h` (absent at this commit) are fields of `Consts`.
  Not modeled: the `new CDRMessage_t()` body buffer is never deleted (a leak).

## Form template identifiers
* `DataSubM_t` → `DataSubM` (`SubmessageHeader.flags[i]` → `DataSubM.flag i`,
  `serializedPayload` → `payload`)
* `createSubmessageData` → `createSubmessageDataAsWritten`; try-block body → `buildBodySteps`,
  its bytes → `bodyBytes`; body order → `bodyEndian`
* `createMessageData` → `createMessageDataAsWritten`; intended → `dataSubmessageBytes`,
  `dataMessageBytes`, `createMessageData`
* `RTPSMESSAGE_MAX_SIZE`, `RTPSMESSAGE_HEADER_SIZE`, `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`,
  `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG`, `PID_SENTINEL` → `Consts` fields
-/

namespace MoonDDS.DataSubmessageAssembly

abbrev Octet := UInt8

inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

inductive CdrError where
  | bufferFull
  deriving DecidableEq, Repr

structure CdrMessage where
  data : List Octet
  maxSize : Nat
  endian : Endianness

def CdrMessage.wPos (m : CdrMessage) : Nat := m.data.length

def CdrMessage.fresh (n : Nat) : CdrMessage := { data := [], maxSize := n, endian := .big }

def initCDRMsg (m : CdrMessage) (size : Nat) : CdrMessage := { m with data := [], maxSize := size }

def addData (m : CdrMessage) (d : List Octet) : Except CdrError CdrMessage :=
  if m.wPos + d.length > m.maxSize then .error .bufferFull
  else .ok { m with data := m.data ++ d }

def appendMsg (first second : CdrMessage) : Except CdrError CdrMessage := addData first second.data

/-- Constants from `rtps_common.h`. -/
structure Consts where
  maxSize : Nat
  headerSize : Nat
  subHeaderSize : Nat
  octetsToInlineQos : UInt16
  pidSentinel : UInt16

-- Wire images of the field writers (normal forms proved in `rtps_wire_encoding`).

def lo (u : UInt16) : Octet := u.toUInt8
def hi (u : UInt16) : Octet := (u >>> 8).toUInt8

def ushortBytes (e : Endianness) (u : UInt16) : List Octet :=
  match e with
  | .big => [hi u, lo u]
  | .little => [lo u, hi u]

structure EntityId where
  key0 : Octet
  key1 : Octet
  key2 : Octet
  kind : Octet

def entityBytes (e : Endianness) (id : EntityId) : List Octet :=
  match e with
  | .big => [id.key0, id.key1, id.key2, id.kind]
  | .little => [id.kind, id.key2, id.key1, id.key0]

structure Parameter where
  parameterId : UInt16
  length : UInt16
  value : List Octet

def hostOrder (host e : Endianness) (b : List Octet) : List Octet :=
  if e = host then b else b.reverse

def paramBytes (host e : Endianness) (p : Parameter) : List Octet :=
  ushortBytes e p.parameterId ++ ushortBytes e p.length ++ hostOrder host e p.value

structure Header where
  major : Octet
  minor : Octet
  vendor0 : Octet
  vendor1 : Octet
  guidPrefix : Fin 12 → Octet

def headerBytes (h : Header) : List Octet :=
  [82, 84, 80, 83, h.major, h.minor, h.vendor0, h.vendor1] ++ List.ofFn h.guidPrefix

structure SubmessageHeader where
  kindCode : Octet
  flags : List Bool

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

def flagsByte (fs : List Bool) : Octet := (bitsToNat fs).toUInt8

def subHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : UInt16) : List Octet :=
  [sh.kindCode, flagsByte sh.flags] ++ ushortBytes e size

def writeUshort (m : CdrMessage) (u : UInt16) := addData m (ushortBytes m.endian u)
def writeEntityId (m : CdrMessage) (id : EntityId) := addData m (entityBytes m.endian id)
def writeParameter (host : Endianness) (m : CdrMessage) (p : Parameter) :=
  addData m (paramBytes host m.endian p)
def writePayload (host : Endianness) (m : CdrMessage) (b : List Octet) :=
  addData m (hostOrder host m.endian b)

/-- `createHeader` with `RTPSMESSAGE_HEADER_SIZE ≥ 20` (`createHeader_data`). -/
def createHeaderNF (c : Consts) (m : CdrMessage) (h : Header) : CdrMessage :=
  { m with data := headerBytes h, maxSize := c.headerSize }

/-- `createSubmessageHeader` with capacity ≥ 4 (`createSubmessageHeader_ok`). -/
def createSubmessageHeaderNF (c : Consts) (m : CdrMessage) (sh : SubmessageHeader)
    (size : UInt16) : CdrMessage :=
  { m with data := subHeaderBytes m.endian sh size, maxSize := c.subHeaderSize }

/-- `DataSubM_t`. -/
structure DataSubM where
  header : SubmessageHeader
  readerId : EntityId
  writerId : EntityId
  inlineQos : List Parameter
  payload : List Octet

/-- `SubmessageHeader.flags[i]`. -/
def DataSubM.flag (d : DataSubM) (i : Nat) : Bool := d.header.flags.getD i false

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def bodyEndian (d : DataSubM) : Endianness := if d.flag 0 then .big else .little

/-- Bytes of the DATA body for byte order `e`. -/
def bodyBytes (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM) : List Octet :=
  ushortBytes e 0 ++ ushortBytes e c.octetsToInlineQos ++ entityBytes e d.readerId
    ++ entityBytes e d.writerId
    ++ (if d.flag 1 then (d.inlineQos.map (paramBytes host e)).flatten
          ++ ushortBytes e c.pidSentinel ++ ushortBytes e 0 else [])
    ++ (if d.flag 2 || d.flag 3 then hostOrder host e d.payload else [])

/-- The try-block of `createSubmessageData`, call by call. -/
def buildBodySteps (host : Endianness) (c : Consts) (d : DataSubM) (m : CdrMessage) :
    Except CdrError CdrMessage := do
  let m ← writeUshort m 0
  let m ← writeUshort m c.octetsToInlineQos
  let m ← writeEntityId m d.readerId
  let m ← writeEntityId m d.writerId
  let m ← (if d.flag 1 then do
              let m ← d.inlineQos.foldlM (writeParameter host) m
              let m ← writeUshort m c.pidSentinel
              writeUshort m 0
            else pure m)
  if d.flag 2 || d.flag 3 then writePayload host m d.payload else pure m

/-- The body buffer: `new CDRMessage_t()`, `initCDRMsg`, then the byte order from `flags[0]`. -/
def bodyBuffer (c : Consts) (d : DataSubM) : CdrMessage :=
  { initCDRMsg (CdrMessage.fresh c.maxSize) c.maxSize with endian := bodyEndian d }

/-- `createSubmessageData(msg, DataSubM)` as written: `.error` is a throw leaving the function. -/
def createSubmessageDataAsWritten (host : Endianness) (c : Consts) (m : CdrMessage)
    (d : DataSubM) : Except CdrError (Bool × CdrMessage) :=
  match buildBodySteps host c d (bodyBuffer c d) with
  | .error _ => .ok (false, m)
  | .ok body =>
    match appendMsg (createSubmessageHeaderNF c m d.header body.wPos.toUInt16) body with
    | .ok m2 => .ok (true, m2)
    | .error e => .error e

/-- `createMessageData(msg, guidprefix, DataSubM)` as written (`dh` = `Header_t()`). -/
def createMessageDataAsWritten (host : Endianness) (c : Consts) (dh : Header) (msg : CdrMessage)
    (gp : Fin 12 → Octet) (d : DataSubM) : Bool × CdrMessage :=
  let m1 := createHeaderNF c msg { dh with guidPrefix := gp }
  match createSubmessageDataAsWritten host c (CdrMessage.fresh c.maxSize) d with
  | .error _ => (false, m1)
  | .ok (_, s) =>
    match appendMsg m1 s with
    | .ok m2 => (true, m2)
    | .error _ => (false, m1)

-- § Buffer laws

theorem ok_bind {α β : Type} (a : α) (f : α → Except CdrError β) :
    (Except.ok a >>= f) = f a := rfl

theorem addData_data {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.data = m.data ++ d := by
  unfold addData at h; split at h
  · cases h
  · cases h; rfl

theorem addData_endian {m m' : CdrMessage} {d : List Octet} (h : addData m d = .ok m') :
    m'.endian = m.endian := by
  unfold addData at h; split at h
  · cases h
  · cases h; rfl

theorem addData_append (m : CdrMessage) (a b : List Octet) :
    (addData m a >>= fun m' => addData m' b) = addData m (a ++ b) := by
  by_cases h1 : m.wPos + a.length > m.maxSize
  · have h2 : m.wPos + (a ++ b).length > m.maxSize := by simp only [List.length_append]; omega
    simp only [addData, h1, h2, ite_true]; rfl
  · have e : addData m a = .ok { m with data := m.data ++ a } := by
      simp only [addData, h1, ite_false]
    rw [e]
    show addData { m with data := m.data ++ a } b = _
    simp only [addData, CdrMessage.wPos, List.length_append, List.append_assoc, Nat.add_assoc]

/-- A write whose bytes depend only on the (unchanging) byte order fuses with the previous one. -/
theorem seq (m : CdrMessage) (A : List Octet) (F : Endianness → List Octet) :
    (addData m A >>= fun m' => addData m' (F m'.endian)) = addData m (A ++ F m.endian) := by
  rw [← addData_append]
  cases h : addData m A with
  | error _ => rfl
  | ok m1 => show addData m1 _ = addData m1 _; rw [addData_endian h]

/-- `seq` followed by a continuation. -/
theorem seq_k {β : Type} (m : CdrMessage) (A : List Octet) (F : Endianness → List Octet)
    (k : CdrMessage → Except CdrError β) :
    (addData m A >>= fun m' => addData m' (F m'.endian) >>= k) =
      addData m (A ++ F m.endian) >>= k := by
  rw [← seq, bind_assoc]

/-- The inline-QoS loop writes every parameter in order. -/
theorem params_seq_k {β : Type} (host : Endianness) (k : CdrMessage → Except CdrError β) :
    ∀ (ps : List Parameter) (m : CdrMessage) (A : List Octet),
    (addData m A >>= fun m' => ps.foldlM (writeParameter host) m' >>= k) =
      addData m (A ++ (ps.map (paramBytes host m.endian)).flatten) >>= k
  | [], m, A => by simp
  | p :: ps, m, A => by
      simp only [List.foldlM_cons, bind_assoc]
      rw [show (fun m' => writeParameter host m' p >>= fun x => List.foldlM (writeParameter host) x ps >>= k)
            = (fun m' => addData m' ((fun e => paramBytes host e p) m'.endian) >>=
                 fun x => List.foldlM (writeParameter host) x ps >>= k) from rfl,
          seq_k m A (fun e => paramBytes host e p), params_seq_k host k ps m]
      simp [List.append_assoc]

-- § Body layout

/-- The try-block of `createSubmessageData` writes exactly `bodyBytes` in the buffer's order. -/
theorem buildBody_eq (host : Endianness) (c : Consts) (d : DataSubM) (m : CdrMessage) :
    buildBodySteps host c d m = addData m (bodyBytes host c m.endian d) := by
  unfold buildBodySteps
  simp only [writeUshort, writeEntityId, writePayload]
  rw [seq_k m _ (fun e => ushortBytes e c.octetsToInlineQos),
      seq_k m _ (fun e => entityBytes e d.readerId),
      seq_k m _ (fun e => entityBytes e d.writerId)]
  unfold bodyBytes
  by_cases q1 : d.flag 1 <;> by_cases q2 : (d.flag 2 || d.flag 3) <;>
    simp only [q1, q2, ite_true, ite_false, Bool.false_eq_true, bind_assoc, pure_bind,
      List.append_nil, bind_pure]
  · rw [params_seq_k host _ d.inlineQos m,
        seq_k m _ (fun e => ushortBytes e c.pidSentinel)]
    rw [show (fun m' => addData m' (ushortBytes m'.endian 0) >>= fun x =>
              addData x (hostOrder host x.endian d.payload))
          = (fun m' => addData m' ((fun e => ushortBytes e 0) m'.endian) >>= fun x =>
              addData x ((fun e => hostOrder host e d.payload) x.endian)) from rfl,
        seq_k m _ (fun e => ushortBytes e 0), seq m _ (fun e => hostOrder host e d.payload)]
    simp [List.append_assoc]
  · rw [params_seq_k host _ d.inlineQos m,
        seq_k m _ (fun e => ushortBytes e c.pidSentinel), seq m _ (fun e => ushortBytes e 0)]
    simp [List.append_assoc]
  · rw [seq m _ (fun e => hostOrder host e d.payload)]

/-- The body's byte order is `BIGEND` when `flags[0]` is set. -/
theorem bodyEndian_set (d : DataSubM) (h : d.flag 0 = true) : bodyEndian d = .big := by
  simp [bodyEndian, h]

/-- The body's byte order is `LITTLEEND` when `flags[0]` is clear. -/
theorem bodyEndian_clear (d : DataSubM) (h : d.flag 0 = false) : bodyEndian d = .little := by
  simp [bodyEndian, h]

/-- The body buffer is empty, has `RTPSMESSAGE_MAX_SIZE` capacity and the `flags[0]` order. -/
theorem bodyBuffer_spec (c : Consts) (d : DataSubM) :
    (bodyBuffer c d).data = [] ∧ (bodyBuffer c d).maxSize = c.maxSize ∧
    (bodyBuffer c d).endian = bodyEndian d := ⟨rfl, rfl, rfl⟩

theorem ushortBytes_length (e : Endianness) (u : UInt16) : (ushortBytes e u).length = 2 := by
  cases e <;> rfl

theorem entityBytes_length (e : Endianness) (id : EntityId) : (entityBytes e id).length = 4 := by
  cases e <;> rfl

/-- The fixed part of the body is extraFlags `0`, octetsToInlineQos, readerId, writerId. -/
theorem body_prefix (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM) :
    (bodyBytes host c e d).take 12 =
      ushortBytes e 0 ++ ushortBytes e c.octetsToInlineQos ++ entityBytes e d.readerId
        ++ entityBytes e d.writerId := by
  unfold bodyBytes
  rw [List.append_assoc]
  apply List.take_left'
  simp [ushortBytes_length, entityBytes_length]

/-- The body is at least 12 bytes. -/
theorem body_length_ge (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM) :
    12 ≤ (bodyBytes host c e d).length := by
  unfold bodyBytes
  simp only [List.length_append, ushortBytes_length, entityBytes_length]
  omega

/-- Without `flags[1]` no inline QoS is written. -/
theorem body_no_qos (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM)
    (h : d.flag 1 = false) :
    bodyBytes host c e d = ushortBytes e 0 ++ ushortBytes e c.octetsToInlineQos
      ++ entityBytes e d.readerId ++ entityBytes e d.writerId
      ++ (if d.flag 2 || d.flag 3 then hostOrder host e d.payload else []) := by
  simp [bodyBytes, h]

/-- With `flags[1]` the parameter list is closed by `PID_SENTINEL` and a zero length. -/
theorem body_qos_sentinel (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM)
    (h : d.flag 1 = true) :
    bodyBytes host c e d = ushortBytes e 0 ++ ushortBytes e c.octetsToInlineQos
      ++ entityBytes e d.readerId ++ entityBytes e d.writerId
      ++ ((d.inlineQos.map (paramBytes host e)).flatten
            ++ ushortBytes e c.pidSentinel ++ ushortBytes e 0)
      ++ (if d.flag 2 || d.flag 3 then hostOrder host e d.payload else []) := by
  simp [bodyBytes, h]

/-- Without `flags[2]` and `flags[3]` no payload is written. -/
theorem body_no_payload (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM)
    (h2 : d.flag 2 = false) (h3 : d.flag 3 = false) :
    bodyBytes host c e d = ushortBytes e 0 ++ ushortBytes e c.octetsToInlineQos
      ++ entityBytes e d.readerId ++ entityBytes e d.writerId
      ++ (if d.flag 1 then (d.inlineQos.map (paramBytes host e)).flatten
            ++ ushortBytes e c.pidSentinel ++ ushortBytes e 0 else []) := by
  simp [bodyBytes, h2, h3]

/-- With `flags[2]` or `flags[3]`, the body ends with the payload in the host-relative order. -/
theorem body_payload_suffix (host : Endianness) (c : Consts) (e : Endianness) (d : DataSubM)
    (h : (d.flag 2 || d.flag 3) = true) :
    ∃ pre, bodyBytes host c e d = pre ++ hostOrder host e d.payload := by
  unfold bodyBytes; simp only [h, ite_true]; exact ⟨_, rfl⟩

/-- In host byte order the payload is copied verbatim. -/
theorem payload_host (host : Endianness) (b : List Octet) : hostOrder host host b = b := by
  simp [hostOrder]

/-- In the other byte order the payload is byte-reversed as a whole. -/
theorem payload_swapped (host e : Endianness) (b : List Octet) (h : e ≠ host) :
    hostOrder host e b = b.reverse := by simp [hostOrder, h]

/-- The body fits its buffer iff it is at most `RTPSMESSAGE_MAX_SIZE` bytes. -/
theorem buildBody_ok_iff (host : Endianness) (c : Consts) (d : DataSubM) :
    (∃ b, buildBodySteps host c d (bodyBuffer c d) = .ok b) ↔
      (bodyBytes host c (bodyEndian d) d).length ≤ c.maxSize := by
  rw [buildBody_eq]
  unfold addData
  simp only [bodyBuffer, initCDRMsg, CdrMessage.fresh, CdrMessage.wPos, List.length_nil,
    Nat.zero_add]
  by_cases h : (bodyBytes host c (bodyEndian d) d).length > c.maxSize
  · simp [h] <;> omega
  · simp [h] <;> omega

-- § createSubmessageData as written

/-- If the body overflows, the throw is caught: `false`, and `msg` is untouched. -/
theorem sub_asWritten_overflow (host : Endianness) (c : Consts) (m : CdrMessage) (d : DataSubM)
    (h : c.maxSize < (bodyBytes host c (bodyEndian d) d).length) :
    createSubmessageDataAsWritten host c m d = .ok (false, m) := by
  unfold createSubmessageDataAsWritten
  rw [buildBody_eq]
  have : (bodyBuffer c d).wPos + (bodyBytes host c (bodyBuffer c d).endian d).length
          > (bodyBuffer c d).maxSize := by
    simp only [bodyBuffer, initCDRMsg, CdrMessage.wPos, CdrMessage.fresh]; simp; omega
  simp only [addData, this, ite_true]

/-- If the body fits and the submessage-header capacity is below 16 (RTPS: 4), the final
`appendMsg` throws out of `createSubmessageData`. -/
theorem sub_asWritten_throws (host : Endianness) (c : Consts) (hs : c.subHeaderSize < 16)
    (m : CdrMessage) (d : DataSubM)
    (h : (bodyBytes host c (bodyEndian d) d).length ≤ c.maxSize) :
    createSubmessageDataAsWritten host c m d = .error .bufferFull := by
  unfold createSubmessageDataAsWritten
  rw [buildBody_eq]
  have hfit : ¬ ((bodyBuffer c d).wPos + (bodyBytes host c (bodyBuffer c d).endian d).length
          > (bodyBuffer c d).maxSize) := by
    simp only [bodyBuffer, initCDRMsg, CdrMessage.wPos, CdrMessage.fresh]; simp; omega
  simp only [addData, hfit, ite_false]
  have hge := body_length_ge host c (bodyEndian d) d
  have hover : (createSubmessageHeaderNF c m d.header
        ((bodyBuffer c d).data ++ bodyBytes host c (bodyBuffer c d).endian d).length.toUInt16).wPos
        + ((bodyBuffer c d).data ++ bodyBytes host c (bodyBuffer c d).endian d).length >
      (createSubmessageHeaderNF c m d.header
        ((bodyBuffer c d).data ++ bodyBytes host c (bodyBuffer c d).endian d).length.toUInt16).maxSize := by
    simp only [createSubmessageHeaderNF, CdrMessage.wPos, bodyBuffer, initCDRMsg]
    simp [subHeaderBytes, ushortBytes_length]
    omega
  simp only [CdrMessage.wPos] at hover
  simp only [appendMsg, addData, CdrMessage.wPos, hover, ite_true]

/-- `createSubmessageData` as written never returns `true`. -/
theorem sub_asWritten_never_true (host : Endianness) (c : Consts) (hs : c.subHeaderSize < 16)
    (m m' : CdrMessage) (d : DataSubM) :
    createSubmessageDataAsWritten host c m d ≠ .ok (true, m') := by
  by_cases h : (bodyBytes host c (bodyEndian d) d).length ≤ c.maxSize
  · rw [sub_asWritten_throws host c hs m d h]; intro hc; cases hc
  · rw [sub_asWritten_overflow host c m d (by omega)]; intro hc; cases hc

-- § createMessageData as written

/-- `createMessageData` returns `true` exactly when the body overflowed. -/
theorem msg_asWritten_true_iff (host : Endianness) (c : Consts) (hh : 20 ≤ c.headerSize)
    (hs : c.subHeaderSize < 16) (dh : Header) (msg : CdrMessage) (gp : Fin 12 → Octet)
    (d : DataSubM) :
    (createMessageDataAsWritten host c dh msg gp d).1 = true ↔
      c.maxSize < (bodyBytes host c (bodyEndian d) d).length := by
  unfold createMessageDataAsWritten
  by_cases h : (bodyBytes host c (bodyEndian d) d).length ≤ c.maxSize
  · rw [sub_asWritten_throws host c hs _ d h]; simp; omega
  · rw [sub_asWritten_overflow host c _ d (by omega)]
    have : ¬ ((createHeaderNF c msg { dh with guidPrefix := gp }).wPos
              + (CdrMessage.fresh c.maxSize).data.length
              > (createHeaderNF c msg { dh with guidPrefix := gp }).maxSize) := by
      simp [createHeaderNF, CdrMessage.wPos, CdrMessage.fresh, headerBytes]; omega
    simp only [appendMsg, addData, this, ite_false]; simp; omega

/-- After `createMessageData`, `msg` holds exactly the 20-byte RTPS header: no DATA submessage
is ever emitted by this commit. -/
theorem msg_asWritten_header_only (host : Endianness) (c : Consts) (hh : 20 ≤ c.headerSize)
    (hs : c.subHeaderSize < 16) (dh : Header) (msg : CdrMessage) (gp : Fin 12 → Octet)
    (d : DataSubM) :
    (createMessageDataAsWritten host c dh msg gp d).2.data = headerBytes { dh with guidPrefix := gp } := by
  unfold createMessageDataAsWritten
  by_cases h : (bodyBytes host c (bodyEndian d) d).length ≤ c.maxSize
  · rw [sub_asWritten_throws host c hs _ d h]; rfl
  · rw [sub_asWritten_overflow host c _ d (by omega)]
    have : ¬ ((createHeaderNF c msg { dh with guidPrefix := gp }).wPos
              + (CdrMessage.fresh c.maxSize).data.length
              > (createHeaderNF c msg { dh with guidPrefix := gp }).maxSize) := by
      simp [createHeaderNF, CdrMessage.wPos, CdrMessage.fresh, headerBytes]; omega
    simp only [appendMsg, addData, this, ite_false]
    simp [createHeaderNF, CdrMessage.fresh]

/-- The guid prefix argument is what the emitted header carries. -/
theorem msg_header_guid (dh : Header) (gp : Fin 12 → Octet) :
    ({ dh with guidPrefix := gp } : Header).guidPrefix = gp := rfl

-- § Intended DATA message (contract for moonds)

/-- DATA submessage: submessage header (length = body length as `unsigned short`) then body. -/
def dataSubmessageBytes (host : Endianness) (c : Consts) (d : DataSubM) : List Octet :=
  let e := bodyEndian d
  let b := bodyBytes host c e d
  subHeaderBytes e d.header b.length.toUInt16 ++ b

/-- Whole message: RTPS header then the DATA submessage. -/
def dataMessageBytes (host : Endianness) (c : Consts) (h : Header) (d : DataSubM) : List Octet :=
  headerBytes h ++ dataSubmessageBytes host c d

/-- Intended `createMessageData` into a buffer of capacity `cap`. -/
def createMessageData (host : Endianness) (c : Consts) (cap : Nat) (msg : CdrMessage)
    (h : Header) (d : DataSubM) : Except CdrError CdrMessage :=
  addData (initCDRMsg msg cap) (dataMessageBytes host c h d)

theorem headerBytes_length (h : Header) : (headerBytes h).length = 20 := by simp [headerBytes]

theorem subHeaderBytes_length (e : Endianness) (sh : SubmessageHeader) (s : UInt16) :
    (subHeaderBytes e sh s).length = 4 := by simp [subHeaderBytes, ushortBytes_length]

/-- The message is `24 + body` bytes. -/
theorem dataMessage_length (host : Endianness) (c : Consts) (h : Header) (d : DataSubM) :
    (dataMessageBytes host c h d).length = 24 + (bodyBytes host c (bodyEndian d) d).length := by
  simp [dataMessageBytes, dataSubmessageBytes, headerBytes_length, subHeaderBytes_length]
  omega

/-- The message starts with the RTPS header. -/
theorem dataMessage_header (host : Endianness) (c : Consts) (h : Header) (d : DataSubM) :
    (dataMessageBytes host c h d).take 20 = headerBytes h := by
  simp [dataMessageBytes, headerBytes_length]

/-- Byte 20 is the submessage id. -/
theorem dataMessage_id (host : Endianness) (c : Consts) (h : Header) (d : DataSubM) :
    (dataMessageBytes host c h d)[20]? = some d.header.kindCode := by
  rw [dataMessageBytes, List.getElem?_append_right (by simp [headerBytes_length])]
  simp [headerBytes_length, dataSubmessageBytes, subHeaderBytes]

/-- Byte 21 is the flag octet. -/
theorem dataMessage_flags (host : Endianness) (c : Consts) (h : Header) (d : DataSubM) :
    (dataMessageBytes host c h d)[21]? = some (flagsByte d.header.flags) := by
  rw [dataMessageBytes, List.getElem?_append_right (by simp [headerBytes_length])]
  simp [headerBytes_length, dataSubmessageBytes, subHeaderBytes]

/-- The body starts at offset 24. -/
theorem dataMessage_body (host : Endianness) (c : Consts) (h : Header) (d : DataSubM) :
    (dataMessageBytes host c h d).drop 24 = bodyBytes host c (bodyEndian d) d := by
  simp [dataMessageBytes, dataSubmessageBytes, subHeaderBytes, headerBytes, ushortBytes]
  cases bodyEndian d <;> rfl

/-- The length field is the body length modulo 2^16 (`unsigned short`). -/
theorem length_field_wraps (n : Nat) : n.toUInt16.toNat = n % 65536 := by simp

/-- For a body below 64 KiB the length field equals the body length. -/
theorem length_field_exact (n : Nat) (h : n < 65536) : n.toUInt16.toNat = n := by simp; omega

/-- The length field is written in the body's byte order and decodes to the body length. -/
theorem length_field_decode (e : Endianness) (n : Nat) (hn : n < 65536) :
    (match e, ushortBytes e n.toUInt16 with
     | .big, [a, b] => a.toNat * 256 + b.toNat
     | .little, [a, b] => b.toNat * 256 + a.toNat
     | _, _ => 0) = n := by
  have key : (hi n.toUInt16).toNat * 256 + (lo n.toUInt16).toNat = n := by
    simp only [hi, lo, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp; omega
  cases e <;> simp only [ushortBytes] <;> exact key

/-- The intended `createMessageData` succeeds iff `24 + body ≤ capacity`. -/
theorem createMessageData_ok_iff (host : Endianness) (c : Consts) (cap : Nat) (msg : CdrMessage)
    (h : Header) (d : DataSubM) :
    (∃ m', createMessageData host c cap msg h d = .ok m') ↔
      24 + (bodyBytes host c (bodyEndian d) d).length ≤ cap := by
  unfold createMessageData addData
  rw [dataMessage_length]
  simp only [initCDRMsg, CdrMessage.wPos, List.length_nil, Nat.zero_add]
  by_cases hc : 24 + (bodyBytes host c (bodyEndian d) d).length > cap
  · simp [hc] <;> omega
  · simp [hc] <;> omega

/-- On success the intended buffer holds exactly the message bytes. -/
theorem createMessageData_data (host : Endianness) (c : Consts) (cap : Nat) (msg m' : CdrMessage)
    (h : Header) (d : DataSubM) (hok : createMessageData host c cap msg h d = .ok m') :
    m'.data = dataMessageBytes host c h d := by
  unfold createMessageData at hok
  rw [addData_data hok]; rfl

end MoonDDS.DataSubmessageAssembly




[LIGHT FILES — structure only, no LAYER 1a/1b]
  include/eprosimartps/rtps_all.h (43 lines)
  include/eprosimartps/rtps_error_codes.h (31 lines)
  include/eprosimartps/rtps_messages.h (81 lines)
  Makefile (24 lines)
  building/makefiles/eprosimartps.mk.REMOVED.git-id (1 lines)
  include/eprosimartps/rtps_common.h.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (3 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (7 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageCreator.d (5 lines)
  output/eprosimartps/debug/MessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (3 lines)
  output/eprosimartps/release/CDRMessageCreator.d (7 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageCreator.d (5 lines)
  output/eprosimartps/release/MessageCreator.o.REMOVED.git-id (1 lines)
