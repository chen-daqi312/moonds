/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h
The bounded, append-only octet buffer `CDRMessage_t` and the byte-level writers of
`CDRMessageCreator` that do not interpret their data: `initCDRMsg` (both overloads),
`addData`, `addDataReversed`, `appendMsg`, plus the destructor.

## Source semantics
Each sentence is followed by the theorem(s) proving it.
1. A fresh `CDRMessage_t` has `w_pos = 0`, no buffer contents, `max_size =
   RTPSMESSAGE_MAX_SIZE` and `msg_endian = BIGEND`.
   [default_wPos, default_buf, default_maxSize, default_endian]
2. The destructor releases the buffer. [release_empty]
3. `w_pos` is the number of bytes written; it never exceeds `max_size`.
   [default_wf, init_wf, addData_wf, appendMsg_wf]
4. `initCDRMsg(msg, size)` sets the capacity to `size` with nothing written.
   [init_maxSize, init_wPos]
5. `initCDRMsg(msg)` does the same with `RTPSMESSAGE_MAX_SIZE`.
   [initDefault_maxSize, initDefault_wPos]
6. `addData` returns true and appends its octets at `w_pos` when they fit.
   [addData_ok_iff, addData_buf, addData_wPos]
7. Otherwise it returns false and leaves the message unchanged.
   [addData_fail_flag, addData_fail]
8. A write never changes the capacity or the byte order. [addData_keeps_meta]
9. Bytes already written are never modified (append-only).
   [addData_prefix, appendMsg_prefix]
10. `addDataReversed` appends the same octets in reverse order, under the same capacity
    rule. [addDataReversed_ok_iff, addDataReversed_buf]
11. `appendMsg(a, b)` appends the written part of `b` to `a` under the same rule.
    [appendMsg_ok_iff, appendMsg_buf, appendMsg_wPos]

## Form template identifiers
* `CDRMessage_t` → `CdrMsg` (`buf` = written octets, so `w_pos = buf.length`)
* `RTPSMESSAGE_MAX_SIZE` → `defaultMaxSize` (parameter, defined in rtps_common.h)
* default constructor → `CdrMsg.default`; destructor → `CdrMsg.release`
* `initCDRMsg(msg,size)` / `initCDRMsg(msg)` → `CdrMsg.init` / `CdrMsg.initDefault`
* `addData` / `addDataReversed` / `appendMsg` → same names, returning `(ok, msg')`
-/

namespace Moonds.Rtps.CdrBuffer

-- § model

/-- Byte order (`Endianness_t`). -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- `CDRMessage_t`: written octets (as naturals < 256), capacity, byte order. -/
structure CdrMsg where
  buf : List Nat
  maxSize : Nat
  endian : Endianness
  deriving Repr

/-- `w_pos`: current write position in bytes. -/
def CdrMsg.wPos (m : CdrMsg) : Nat := m.buf.length

/-- The default constructor of `CDRMessage_t`. -/
def CdrMsg.default (defaultMaxSize : Nat) : CdrMsg :=
  { buf := [], maxSize := defaultMaxSize, endian := .big }

/-- Well-formedness: write position within capacity, every element an octet. -/
def CdrMsg.WF (m : CdrMsg) : Prop := m.wPos ≤ m.maxSize ∧ ∀ b ∈ m.buf, b < 256

-- § constructor

/-- A fresh message starts at write position 0. -/
theorem default_wPos (s : Nat) : (CdrMsg.default s).wPos = 0 := rfl

/-- A fresh message has no buffer contents. -/
theorem default_buf (s : Nat) : (CdrMsg.default s).buf = [] := rfl

/-- A fresh message has capacity `RTPSMESSAGE_MAX_SIZE`. -/
theorem default_maxSize (s : Nat) : (CdrMsg.default s).maxSize = s := rfl

/-- A fresh message is big endian. -/
theorem default_endian (s : Nat) : (CdrMsg.default s).endian = .big := rfl

/-- A fresh message is well formed. -/
theorem default_wf (s : Nat) : (CdrMsg.default s).WF :=
  ⟨Nat.zero_le _, fun _ h => by simp [CdrMsg.default] at h⟩

-- § initCDRMsg

/-- `initCDRMsg(msg, size)`: capacity `size`, nothing written; byte order kept. -/
def CdrMsg.init (m : CdrMsg) (size : Nat) : CdrMsg :=
  { m with buf := [], maxSize := size }

/-- Initialising with a size sets the capacity to that size. -/
theorem init_maxSize (m : CdrMsg) (s : Nat) : (m.init s).maxSize = s := rfl

/-- Initialising resets the write position. -/
theorem init_wPos (m : CdrMsg) (s : Nat) : (m.init s).wPos = 0 := rfl

/-- Initialising yields a well-formed message. -/
theorem init_wf (m : CdrMsg) (s : Nat) : (m.init s).WF :=
  ⟨Nat.zero_le _, fun _ h => by simp [CdrMsg.init] at h⟩

/-- The default-size overload is the sized one at `RTPSMESSAGE_MAX_SIZE`. -/
def CdrMsg.initDefault (defaultMaxSize : Nat) (m : CdrMsg) : CdrMsg := m.init defaultMaxSize

/-- `initCDRMsg(msg)` gives capacity `RTPSMESSAGE_MAX_SIZE`. -/
theorem initDefault_maxSize (s : Nat) (m : CdrMsg) : (m.initDefault s).maxSize = s := rfl

-- § addData

/-- `addData`: append `d` if it fits, returning success and the new message. -/
def addData (m : CdrMsg) (d : List Nat) : Bool × CdrMsg :=
  if m.wPos + d.length ≤ m.maxSize then (true, { m with buf := m.buf ++ d }) else (false, m)

/-- `addData` succeeds exactly when the data fits in the remaining capacity. -/
theorem addData_ok_iff (m : CdrMsg) (d : List Nat) :
    (addData m d).1 = true ↔ m.wPos + d.length ≤ m.maxSize := by
  unfold addData; split <;> simp_all

/-- On success the bytes are appended at the write position. -/
theorem addData_buf (m : CdrMsg) (d : List Nat) (h : m.wPos + d.length ≤ m.maxSize) :
    (addData m d).2.buf = m.buf ++ d := by
  simp [addData, h]

/-- On success `w_pos` advances by the number of bytes. -/
theorem addData_wPos (m : CdrMsg) (d : List Nat) (h : m.wPos + d.length ≤ m.maxSize) :
    (addData m d).2.wPos = m.wPos + d.length := by
  simp only [CdrMsg.wPos]; rw [addData_buf m d h, List.length_append]

/-- On failure the message is left unchanged. -/
theorem addData_fail (m : CdrMsg) (d : List Nat) (h : ¬ m.wPos + d.length ≤ m.maxSize) :
    (addData m d).2 = m := by
  simp [addData, h]

/-- Already-written bytes are preserved (append-only). -/
theorem addData_prefix (m : CdrMsg) (d : List Nat) :
    ∃ t, (addData m d).2.buf = m.buf ++ t := by
  unfold addData; split
  · exact ⟨d, rfl⟩
  · exact ⟨[], by simp⟩

/-- Capacity and byte order are never changed by a write. -/
theorem addData_keeps_meta (m : CdrMsg) (d : List Nat) :
    (addData m d).2.maxSize = m.maxSize ∧ (addData m d).2.endian = m.endian := by
  unfold addData; split <;> simp

/-- Writing octets preserves well-formedness. -/
theorem addData_wf (m : CdrMsg) (d : List Nat) (hm : m.WF) (hd : ∀ b ∈ d, b < 256) :
    (addData m d).2.WF := by
  unfold addData; split
  · rename_i h
    refine ⟨by simpa [CdrMsg.wPos] using h, ?_⟩
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hm.2 b hb
    · exact hd b hb
  · exact hm

-- § addDataReversed

/-- `addDataReversed`: the same octets, in reverse order. -/
def addDataReversed (m : CdrMsg) (d : List Nat) : Bool × CdrMsg := addData m d.reverse

/-- Reversed write succeeds under exactly the same capacity condition. -/
theorem addDataReversed_ok_iff (m : CdrMsg) (d : List Nat) :
    (addDataReversed m d).1 = true ↔ m.wPos + d.length ≤ m.maxSize := by
  unfold addDataReversed; rw [addData_ok_iff, List.length_reverse]

/-- Reversed write appends the reversed bytes. -/
theorem addDataReversed_buf (m : CdrMsg) (d : List Nat) (h : m.wPos + d.length ≤ m.maxSize) :
    (addDataReversed m d).2.buf = m.buf ++ d.reverse := by
  unfold addDataReversed; apply addData_buf; simpa using h


-- § extra contracts

/-- On failure the returned flag is false. -/
theorem addData_fail_flag (m : CdrMsg) (d : List Nat) (h : ¬ m.wPos + d.length ≤ m.maxSize) :
    (addData m d).1 = false := by
  simp [addData, h]

/-- `initCDRMsg(msg)` resets the write position. -/
theorem initDefault_wPos (s : Nat) (m : CdrMsg) : (m.initDefault s).wPos = 0 := rfl

-- § appendMsg

/-- `appendMsg(a, b)`: append the written part of `b` to `a`. -/
def appendMsg (a b : CdrMsg) : Bool × CdrMsg := addData a b.buf

/-- Appending succeeds iff the second message's bytes fit in the first. -/
theorem appendMsg_ok_iff (a b : CdrMsg) :
    (appendMsg a b).1 = true ↔ a.wPos + b.wPos ≤ a.maxSize := addData_ok_iff a b.buf

/-- On success the result is the concatenation. -/
theorem appendMsg_buf (a b : CdrMsg) (h : a.wPos + b.wPos ≤ a.maxSize) :
    (appendMsg a b).2.buf = a.buf ++ b.buf := addData_buf a b.buf h

/-- Lengths add on success. -/
theorem appendMsg_wPos (a b : CdrMsg) (h : a.wPos + b.wPos ≤ a.maxSize) :
    (appendMsg a b).2.wPos = a.wPos + b.wPos := addData_wPos a b.buf h

/-- Appending well-formed messages keeps the target well formed. -/
theorem appendMsg_wf (a b : CdrMsg) (ha : a.WF) (hb : b.WF) : (appendMsg a b).2.WF :=
  addData_wf a b.buf ha hb.2

/-- Destruction: releasing the buffer leaves nothing owned. Modelled as the empty
    message; the default constructor's empty buffer makes `free(0)` harmless. -/
def CdrMsg.release (m : CdrMsg) : CdrMsg := { m with buf := [] }

/-- After release nothing is held. -/
theorem release_empty (m : CdrMsg) : m.release.wPos = 0 := rfl


/-- Appending never modifies bytes already written in the target. -/
theorem appendMsg_prefix (a b : CdrMsg) : ∃ t, (appendMsg a b).2.buf = a.buf ++ t :=
  addData_prefix a b.buf

end Moonds.Rtps.CdrBuffer
