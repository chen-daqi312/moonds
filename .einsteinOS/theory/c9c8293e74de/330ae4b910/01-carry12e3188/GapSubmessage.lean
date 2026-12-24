/-!
# MODULE: gap_submessage
SOURCES: src/cpp/submessages/GapMsg.hpp, include/eprosimartps/CDRMessageCreator.h
Construction of an RTPS GAP submessage (`createSubmessageGap`) and of a complete RTPS message
holding one gap (`createMessageGap`).

## Source semantics
* The body is serialized into a fresh temporary before any flag is looked at: readerId (4),
  writerId (4), gapStart (8), gapList (SN-set: base 8, numBits 4, 4 per bitmap word), in the
  temporary's initial endianness; there is no count field, and the flag never changes the body.
* The flags octet is reset to 0 and then, in a loop executed 8 times, bit 0 is set when
  endiannessFlag holds; the temporary's endianness becomes BIGEND when endiannessFlag holds,
  LITTLEEND otherwise. One pass equals eight passes. No other flag bit exists.
* The computed flags are stored back into the caller's submessage header.
* A submessage header (id as given by the caller, flags, body length) and the body are
  written to the output, whose length is set to its position; the result is always true.
* `createMessageGap` writes a default RTPS header (protocol version, vendor unknown) with the
  GUID prefix, builds the submessage in a fresh big-endian temporary, appends it and sets the
  length to the position.

## Form template identifiers
SubmsgGap_t → Gap; SequenceNumberSet_t → SNSet; gapStart → gapStart; gapList → gapList;
the `for(i=7..0)` loop → flagLoop / flagStep; createSubmessageGap → createSubmessage;
createMessageGap → createMessage; CDRMessage_t output → Out; initial temporary endianness → e0.
-/

namespace MoonDDS.GapSubmessage

-- § Encodings

/-- Endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit encoding. -/
def enc16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 32-bit encoding. -/
def enc32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 32-bit decoding. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- A 32-bit field is four octets. -/
theorem enc32_length (e : Endian) (n : Nat) : (enc32 e n).length = 4 := by cases e <;> rfl
/-- A 16-bit field is two octets. -/
theorem enc16_length (e : Endian) (n : Nat) : (enc16 e n).length = 2 := by cases e <;> rfl

/-- Sequence number (high, low as 32-bit patterns). -/
structure SeqNum where
  high : Nat
  low : Nat
  deriving DecidableEq, Repr

/-- Sequence number bytes: high then low. -/
def snBytes (e : Endian) (s : SeqNum) : List Nat := enc32 e s.high ++ enc32 e s.low

/-- A sequence number is eight octets. -/
theorem snBytes_length (e : Endian) (s : SeqNum) : (snBytes e s).length = 8 := by
  simp [snBytes, enc32_length]

/-- Sequence-number set: bitmap base, number of bits, 32-bit bitmap words (RTPS layout). -/
structure SNSet where
  base : SeqNum
  numBits : Nat
  bitmap : List Nat

/-- Bytes of a sequence-number set. -/
def snsetBytes (e : Endian) (s : SNSet) : List Nat :=
  snBytes e s.base ++ enc32 e s.numBits ++ s.bitmap.flatMap (enc32 e)

/-- An SN-set occupies 12 octets plus 4 per bitmap word. -/
theorem snsetBytes_length (e : Endian) (s : SNSet) :
    (snsetBytes e s).length = 12 + 4 * s.bitmap.length := by
  simp only [snsetBytes, List.length_append, snBytes_length, enc32_length]
  have : ∀ l : List Nat, (l.flatMap (enc32 e)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, enc32_length, ih]; omega
  rw [this]

-- § Gap record and flags

/-- `SubmsgGap_t` (header id/flags inlined). -/
structure Gap where
  submessageId : Nat
  flags : Nat
  endiannessFlag : Bool
  readerId : List Nat
  writerId : List Nat
  gapStart : SeqNum
  gapList : SNSet

/-- One pass of the flag loop. -/
def flagStep (h : Gap) (st : Nat × Endian) : Nat × Endian :=
  if h.endiannessFlag then (st.1 ||| 1, .big) else (st.1, .little)

/-- The loop run k times. -/
def flagLoop (h : Gap) : Nat → Nat × Endian → Nat × Endian
  | 0, st => st
  | k + 1, st => flagLoop h k (flagStep h st)

/-- Expected flags octet. -/
def flagValue (h : Gap) : Nat := if h.endiannessFlag then 1 else 0

/-- Expected temporary endianness. -/
def endianOf (h : Gap) : Endian := if h.endiannessFlag then .big else .little

/-- One pass from zero flags yields the expected flags and endianness. -/
theorem flagStep_zero (h : Gap) (e : Endian) : flagStep h (0, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases e <;> decide

/-- A further pass changes nothing. -/
theorem flagStep_fix (h : Gap) (e : Endian) :
    flagStep h (flagValue h, e) = (flagValue h, endianOf h) := by
  unfold flagStep flagValue endianOf
  cases h.endiannessFlag <;> cases e <;> decide

/-- Once reached, the expected state is stable under the loop. -/
theorem flagLoop_fix (h : Gap) (k : Nat) :
    flagLoop h k (flagValue h, endianOf h) = (flagValue h, endianOf h) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [flagLoop, flagStep_fix, ih]

/-- Any positive number of passes from zero gives the expected state (loop idempotence). -/
theorem flagLoop_pos (h : Gap) (k : Nat) (e : Endian) :
    flagLoop h (k + 1) (0, e) = (flagValue h, endianOf h) := by
  simp only [flagLoop, flagStep_zero, flagLoop_fix]

/-- The eight-pass loop of the source gives the expected state. -/
theorem flagLoop_eight (h : Gap) (e : Endian) :
    flagLoop h 8 (0, e) = (flagValue h, endianOf h) := flagLoop_pos h 7 e

/-- Bit 0 of the flags is set exactly when endiannessFlag holds. -/
theorem bit0_iff (h : Gap) : flagValue h % 2 = 1 ↔ h.endiannessFlag = true := by
  unfold flagValue; cases h.endiannessFlag <;> decide

/-- No other flag bit is ever set. -/
theorem flags_lt_2 (h : Gap) : flagValue h < 2 := by
  unfold flagValue; cases h.endiannessFlag <;> decide

/-- The temporary becomes big-endian exactly when endiannessFlag holds. -/
theorem endian_big_iff (h : Gap) : endianOf h = .big ↔ h.endiannessFlag = true := by
  unfold endianOf; cases h.endiannessFlag <;> decide

-- § Body

/-- Body bytes, serialized in the temporary's initial endianness `e0`. -/
def body (e0 : Endian) (h : Gap) : List Nat :=
  h.readerId ++ h.writerId ++ snBytes e0 h.gapStart ++ snsetBytes e0 h.gapList

/-- The body does not depend on the flag nor on the previous flags octet. -/
theorem body_flag_independent (e0 : Endian) (h : Gap) (a : Bool) (x : Nat) :
    body e0 { h with endiannessFlag := a, flags := x } = body e0 h := rfl

/-- With 4-octet entity ids the body is 28 octets plus 4 per bitmap word. -/
theorem body_length (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (body e0 h).length = 28 + 4 * h.gapList.bitmap.length := by
  simp [body, snsetBytes_length, snBytes_length, hr, hw]; omega

/-- The body begins with the reader id. -/
theorem body_ids (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4) :
    (body e0 h).take 4 = h.readerId := by
  simp [body, List.append_assoc, hr]

/-- The gap start follows the two entity ids (octets 8..15) and decodes back. -/
theorem body_gapStart (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    ((body e0 h).drop 8).take 8 = snBytes e0 h.gapStart := by
  have h8 : (h.readerId ++ h.writerId).length = 8 := by simp [hr, hw]
  show ((h.readerId ++ h.writerId ++ snBytes e0 h.gapStart ++ snsetBytes e0 h.gapList).drop 8).take 8 = _
  rw [List.append_assoc (h.readerId ++ h.writerId), ← h8, List.drop_left, h8,
    List.take_append_of_le_length (by simp [snBytes_length])]
  rw [← snBytes_length e0 h.gapStart, List.take_length]

-- § Submessage and message

/-- Output message: written bytes, endianness, length field. -/
structure Out where
  buf : List Nat
  endian : Endian
  length : Nat

/-- `createSubmessageGap`: (result, output, updated record, temporary endianness). -/
def createSubmessage (out : Out) (e0 : Endian) (h : Gap) : Bool × Out × Gap × Endian :=
  let st := flagLoop h 8 (0, e0)
  let h' := { h with flags := st.1 }
  let b := body e0 h
  let buf := out.buf ++ [h'.submessageId, h'.flags] ++ enc16 out.endian b.length ++ b
  (true, { out with buf := buf, length := buf.length }, h', st.2)

/-- createSubmessageGap always returns true. -/
theorem createSubmessage_ok (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).1 = true := rfl

/-- The computed flags are stored back into the caller's record; nothing else changes there. -/
theorem createSubmessage_record (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.2.1 = { h with flags := flagValue h } := by
  simp [createSubmessage, flagLoop_eight]

/-- The temporary ends big-endian iff endiannessFlag (after the body was written). -/
theorem createSubmessage_endian (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.2.2 = endianOf h := by
  simp [createSubmessage, flagLoop_eight]

/-- Output layout: previous bytes, id, flags, body length, body. -/
theorem createSubmessage_bytes (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.1.buf =
      o.buf ++ [h.submessageId, flagValue h] ++ enc16 o.endian (body e0 h).length ++ body e0 h := by
  simp [createSubmessage, flagLoop_eight]

/-- The submessage id is copied from the caller's header, not forced to GAP. -/
theorem createSubmessage_id (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.1.buf.getD o.buf.length 0 = h.submessageId := by
  rw [createSubmessage_bytes]; simp [List.getD_eq_getElem?_getD, List.append_assoc]

/-- The output length field equals the output position. -/
theorem createSubmessage_length (o : Out) (e0 : Endian) (h : Gap) :
    (createSubmessage o e0 h).2.1.length = (createSubmessage o e0 h).2.1.buf.length := rfl

/-- The submessage adds 4 header octets plus the body. -/
theorem createSubmessage_size (o : Out) (e0 : Endian) (h : Gap) (hr : h.readerId.length = 4)
    (hw : h.writerId.length = 4) :
    (createSubmessage o e0 h).2.1.buf.length = o.buf.length + 32 + 4 * h.gapList.bitmap.length := by
  rw [createSubmessage_bytes]; simp [body_length e0 h hr hw, enc16_length]; omega

/-- RTPS header bytes with vendor unknown (0,0). -/
def headerBytes (vMajor vMinor : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, vMajor, vMinor, 0, 0] ++ guid

/-- `createMessageGap`: header, then the submessage built in a fresh big-endian temporary. -/
def createMessage (vMajor vMinor : Nat) (guid : List Nat) (e0 : Endian) (out : Out) (h : Gap) :
    Bool × Out × Gap :=
  let r := createSubmessage { buf := [], endian := .big, length := 0 } e0 h
  let buf := out.buf ++ headerBytes vMajor vMinor guid ++ r.2.1.buf
  (true, { out with buf := buf, length := buf.length }, r.2.2.1)

/-- createMessageGap always returns true. -/
theorem createMessage_ok a b g e0 o h : (createMessage a b g e0 o h).1 = true := rfl

/-- The message is the header followed by the submessage (big-endian length field). -/
theorem createMessage_bytes a b g e0 (o : Out) h :
    (createMessage a b g e0 o h).2.1.buf =
      o.buf ++ headerBytes a b g ++ ([h.submessageId, flagValue h] ++
        enc16 .big (body e0 h).length ++ body e0 h) := by
  simp [createMessage, createSubmessage, flagLoop_eight]

/-- On an empty output the message starts with "RTPS" and is 52 + 4·words octets long. -/
theorem createMessage_shape a b (g : List Nat) e0 (h : Gap) (hg : g.length = 12)
    (hr : h.readerId.length = 4) (hw : h.writerId.length = 4) :
    let r := (createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1
    r.buf.take 4 = [82, 84, 80, 83] ∧ r.buf.length = 52 + 4 * h.gapList.bitmap.length ∧
      r.length = r.buf.length := by
  simp [createMessage, createSubmessage, headerBytes, body_length e0 h hr hw, enc16_length, hg]
  omega

/-- The GUID prefix is carried in octets 8..19 of the header. -/
theorem createMessage_guid a b (g : List Nat) e0 (h : Gap) (hg : g.length = 12) :
    (((createMessage a b g e0 { buf := [], endian := .big, length := 0 } h).2.1.buf.drop 8).take 12) = g := by
  simp [createMessage, headerBytes, hg]

/-- The record returned by createMessageGap carries the computed flags. -/
theorem createMessage_record a b g e0 o (h : Gap) :
    (createMessage a b g e0 o h).2.2 = { h with flags := flagValue h } := by
  simp [createMessage, createSubmessage, flagLoop_eight]

end MoonDDS.GapSubmessage