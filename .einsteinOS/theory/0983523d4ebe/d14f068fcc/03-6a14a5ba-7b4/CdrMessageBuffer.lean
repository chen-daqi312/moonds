/-!
# MODULE: cdr_message_buffer
SOURCES: src/cpp/CDRMessageCreator.cpp
The CDR message buffer (CDRMessage_t): (re)initialisation and raw byte appends with
overflow detection. `none` models the C++ exception ERR_CDRMESSAGE_BUFFER_FULL.

## Source semantics
2. Initialising a message discards its previous content: the write position becomes 0, the
   capacity becomes the requested size (RTPSMESSAGE_MAX_SIZE for the default overload), and the
   message endianness is left unchanged.
3. Appending raw bytes fails exactly when `w_pos + length` exceeds `max_size`; on success the
   bytes land right after the previously written bytes, which are unchanged, and `w_pos` grows
   by `length`.
4. A successful append never leaves `w_pos` above `max_size`.
5. A reversed append writes byte `length-1-i` of the source at offset `i`, and fails under the
   same condition as a plain append.
6. Appending one message to another copies exactly the `w_pos` written bytes of the second.

## Form template identifiers
CDRMessage_t → Msg (buffer → buffer, w_pos → wPos = buffer.length,
max_size → maxSize, msg_endian → endian);
initCDRMsg(size) → initMsg; initCDRMsg() → initMsgDefault rtpsMax;
addData → addData; addDataReversed → addDataReversed; appendMsg → appendMsg;
ERR_CDRMESSAGE_BUFFER_FULL → `none`.
-/

namespace MoonDDS.CdrMessageBuffer

/-- Byte order (re-declared locally so this module compiles standalone). -/
inductive Endianness where | big | little deriving DecidableEq

/-- A CDR message: written bytes (count = `wPos`), capacity and declared byte order. -/
structure Msg where
  buffer  : List UInt8
  maxSize : Nat
  endian  : Endianness

/-- Write position `w_pos` = number of bytes written so far. -/
def Msg.wPos (m : Msg) : Nat := m.buffer.length

-- § initCDRMsg

/-- `initCDRMsg(msg, size)`: discard content, set capacity to `size`. -/
def initMsg (m : Msg) (size : Nat) : Msg := { m with buffer := [], maxSize := size }

/-- `initCDRMsg(msg)`: discard content, set capacity to `rtpsMax`. -/
def initMsgDefault (rtpsMax : Nat) (m : Msg) : Msg := initMsg m rtpsMax

/-- Semantics 2: initialisation resets `w_pos` to 0. -/
theorem initMsg_wPos (m : Msg) (s : Nat) : (initMsg m s).wPos = 0 := rfl

/-- Semantics 2: initialisation discards all previously written bytes. -/
theorem initMsg_buffer (m : Msg) (s : Nat) : (initMsg m s).buffer = [] := rfl

/-- Semantics 2: initialisation sets the capacity to the requested size. -/
theorem initMsg_maxSize (m : Msg) (s : Nat) : (initMsg m s).maxSize = s := rfl

/-- Semantics 2: the default overload uses `rtpsMax` as capacity. -/
theorem initMsgDefault_maxSize (r : Nat) (m : Msg) : (initMsgDefault r m).maxSize = r := rfl

/-- Semantics 2: initialisation leaves the declared byte order unchanged. -/
theorem initMsg_endian (m : Msg) (s : Nat) : (initMsg m s).endian = m.endian := rfl

-- § addData

/-- `addData`: append `data` to `m`; `none` = ERR_CDRMESSAGE_BUFFER_FULL. -/
def addData (m : Msg) (data : List UInt8) : Option Msg :=
  if m.buffer.length + data.length ≤ m.maxSize then
    some { m with buffer := m.buffer ++ data }
  else none

/-- Semantics 3: the append fails exactly when `w_pos + length > max_size`. -/
theorem addData_eq_none_iff (m : Msg) (d : List UInt8) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData Msg.wPos; split <;> simp <;> omega

/-- Semantics 3: on success the bytes land right after the previously written ones. -/
theorem addData_ok (m : Msg) (d : List UInt8) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; simp_all [Msg.wPos]

/-- Semantics 3: previously written bytes are the prefix of the new buffer. -/
theorem addData_prefix {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.buffer.take m.wPos = m.buffer := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

/-- Semantics 3: a successful append advances `w_pos` by `length`. -/
theorem addData_wPos {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

/-- Semantics 4: a successful append never exceeds `max_size`. -/
theorem addData_bounded {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos ≤ m'.maxSize := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]; omega

/-- A successful append preserves the declared byte order. -/
theorem addData_endian {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.endian = m.endian := by
  unfold addData at h; split at h <;> simp at h; subst h; rfl

/-- A successful append preserves `max_size`. -/
theorem addData_maxSize {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.maxSize = m.maxSize := by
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

/-- Unfolding a monadic bind after `addData`. -/
theorem addData_bind (m : Msg) (a : List UInt8) (f : Msg → Option Msg) :
    (addData m a).bind f =
      if m.wPos + a.length ≤ m.maxSize then f { m with buffer := m.buffer ++ a } else none := by
  unfold addData Msg.wPos; split <;> rfl

-- § addDataReversed

/-- `addDataReversed`: same overflow check, but source bytes are written in reverse order. -/
def addDataReversed (m : Msg) (data : List UInt8) : Option Msg := addData m data.reverse

/-- Semantics 5: offset `i` of the reversed block holds source byte `length-1-i`. -/
theorem reversed_byte (d : List UInt8) (i : Nat) (h : i < d.reverse.length) :
    d.reverse[i] = d[d.length - 1 - i]'(by simp at h; omega) :=
  List.getElem_reverse h

/-- Semantics 5: a reversed append fails under the same condition as a plain append. -/
theorem addDataReversed_eq_none_iff (m : Msg) (d : List UInt8) :
    addDataReversed m d = none ↔ addData m d = none := by
  simp [addDataReversed, addData_eq_none_iff]

/-- Semantics 5: a reversed append also advances `w_pos` by `length`. -/
theorem addDataReversed_wPos {m m' : Msg} {d : List UInt8} (h : addDataReversed m d = some m') :
    m'.wPos = m.wPos + d.length := by
  unfold addDataReversed at h
  rw [addData_wPos h]; simp

-- § appendMsg

/-- `appendMsg(first, second)`: append the written portion of `second` to `first`. -/
def appendMsg (first second : Msg) : Option Msg := addData first second.buffer

/-- Semantics 6: a successful append copies exactly the `wPos` bytes of `second`. -/
theorem appendMsg_ok (a b : Msg) (h : a.wPos + b.wPos ≤ a.maxSize) :
    appendMsg a b = some { a with buffer := a.buffer ++ b.buffer } :=
  addData_ok a b.buffer h

/-- Semantics 6: `appendMsg` appends exactly `b.wPos` bytes to `a`. -/
theorem appendMsg_wPos {a a' b : Msg} (h : appendMsg a b = some a') :
    a'.wPos = a.wPos + b.wPos :=
  addData_wPos h

/-- Semantics 6: `appendMsg` fails iff the combined write positions exceed `a.maxSize`. -/
theorem appendMsg_eq_none_iff (a b : Msg) :
    appendMsg a b = none ↔ a.wPos + b.wPos > a.maxSize :=
  addData_eq_none_iff a b.buffer

end MoonDDS.CdrMessageBuffer
