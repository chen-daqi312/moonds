
## FILE: /mnt/user-data/outputs/CdrMessageBuffer.lean
/-!
# MODULE: cdr_message_buffer
SOURCES: include/eprosimartps/CDRMessageCreator.h, src/cpp/CDRMessageCreator.cpp
A bounded, endianness-tagged byte buffer (`CDRMessage_t`) and the primitive writers of
`CDRMessageCreator` (`initCDRMsg`, `addData`, `addDataReversed`, `addOctet`, `addUshort`,
`addEntityId`, `addParameter`, `appendMsg`), modelled with C++ mutation-plus-exception
semantics: a failed operation keeps every byte written before its `throw`.

## Source semantics
S1. `DEFAULT_ENDIAN` is `LITTLEEND` if `__LITTLE_ENDIAN__` is defined, else `BIGEND` if
    `__BIG_ENDIAN__` is defined, else `LITTLEEND`; with gcc on Linux neither macro is defined,
    so it is `LITTLEEND`, matching the little-endian hosts moonds targets.
S2. A default-constructed `CDRMessage_t` has `w_pos = 0`, no buffer, `max_size =
    RTPSMESSAGE_MAX_SIZE` and `msg_endian = BIGEND`.
S3. `initCDRMsg(msg, size)` discards the old contents, allocates `size` bytes, sets
    `max_size = size`, `w_pos = 0`, and leaves `msg_endian` unchanged.
S4. `initCDRMsg(msg)` is `initCDRMsg(msg, RTPSMESSAGE_MAX_SIZE)`.
S5. `addData` throws `ERR_CDRMESSAGE_BUFFER_FULL` exactly when `w_pos + length > max_size`,
    and in that case the message is left untouched.
S6. When it does not throw, `addData` copies the bytes at `w_pos` and advances `w_pos` by
    `length`.
S7. No writer ever changes `max_size` or `msg_endian`.
S8. `addDataReversed` performs the same capacity check and writes `data[length-1-i]` at
    position `w_pos + i`.
S9. `addOctet` is `addData` of one byte.
S10. Writing a list of octets one by one equals one `addData` of the whole list when it fits;
     when it does not fit, the octets that fit are written before the throw.
S11. `addUshort` writes the value's bytes low-then-high when `msg_endian = DEFAULT_ENDIAN`
     and high-then-low otherwise.
S12. In the swapped branch `addUshort` writes the two bytes with two separate `addData`
     calls, so with exactly one free byte it writes the high byte and then throws, whereas
     the native branch writes nothing.
S13. `addEntityId` writes `entityKey[0..2], entityKind` for big-endian messages and the exact
     reverse, `entityKind, entityKey[2..0]`, otherwise.
S14. `addParameter` writes `parameterId` and `length` as ushorts, then `length` value bytes,
     reversed when `msg_endian ≠ DEFAULT_ENDIAN`.
S15. `appendMsg(first, second)` is `addData(first, second.buffer, second.w_pos)`.
S16. Every writer preserves the invariant `w_pos ≤ max_size`.

## Form template identifiers
CDRMessage_t → CdrMessage; buffer/w_pos → CdrMessage.buffer / CdrMessage.wPos;
max_size → CdrMessage.maxSize; msg_endian → CdrMessage.endian; Endianness_t → Endianness;
DEFAULT_ENDIAN → defaultEndian; ERR_CDRMESSAGE_BUFFER_FULL → CdrError.bufferFull;
RTPSMESSAGE_MAX_SIZE → (parameter) maxMsgSize; initCDRMsg → initMsg / initMsgDefault;
addData → addData; addDataReversed → addDataReversed; addOctet → addOctet;
(sequence of addOctet) → addOctets; addUshort → addUshort; addEntityId → addEntityId;
addParameter → addParameter; appendMsg → appendMsg; EntityId_t → EntityId;
Parameter_t → Parameter; void-with-throw → Op = CdrMessage → Outcome; `;` → Op.seq.
-/

namespace MoonDDS.Theory.CdrMessageBuffer

-- § Types

inductive Endianness where
  | big
  | little
deriving DecidableEq, Repr

inductive CdrError where
  | bufferFull
deriving DecidableEq, Repr

/-- `CDRMessage_t`: `buffer` holds the bytes written so far, so `w_pos = buffer.length`. -/
structure CdrMessage where
  buffer : List UInt8
  maxSize : Nat
  endian : Endianness
  allocated : Bool
deriving DecidableEq, Repr

def CdrMessage.wPos (m : CdrMessage) : Nat := m.buffer.length

/-- Result of a mutating C++ call: the (possibly partially written) message and the
exception it threw, if any. -/
structure Outcome where
  msg : CdrMessage
  err : Option CdrError
deriving DecidableEq, Repr

abbrev Op := CdrMessage → Outcome

def Op.ok : Op := fun m => ⟨m, none⟩

/-- C++ statement sequencing: a throw skips the rest but keeps the mutations so far. -/
def Op.seq (a b : Op) : Op := fun m =>
  match a m with
  | ⟨m', some e⟩ => ⟨m', some e⟩
  | ⟨m', none⟩ => b m'

-- § Default endianness

def defaultEndianFor (littleMacro bigMacro : Bool) : Endianness :=
  if littleMacro then .little else if bigMacro then .big else .little

/-- The configuration of the moonds build: gcc on Linux defines neither macro. -/
def defaultEndian : Endianness := defaultEndianFor false false

/-- S1: the preprocessor cascade picks `LITTLEEND`, `BIGEND`, `LITTLEEND` in that order. -/
theorem defaultEndianFor_cases (l b : Bool) :
    defaultEndianFor l b = (if l = false ∧ b = true then .big else .little) := by
  cases l <;> cases b <;> rfl

/-- S1: with neither macro defined (gcc/Linux) the default is little-endian. -/
theorem defaultEndian_eq_little : defaultEndian = .little := rfl

-- § Construction and initialisation

variable (maxMsgSize : Nat)

/-- `CDRMessage_t::CDRMessage_t()`. -/
def CdrMessage.fresh : CdrMessage :=
  { buffer := [], maxSize := maxMsgSize, endian := .big, allocated := false }

/-- S2: a fresh message is empty, unallocated, sized `RTPSMESSAGE_MAX_SIZE`, big-endian. -/
theorem fresh_spec :
    (CdrMessage.fresh maxMsgSize).wPos = 0 ∧ (CdrMessage.fresh maxMsgSize).allocated = false ∧
    (CdrMessage.fresh maxMsgSize).maxSize = maxMsgSize ∧
    (CdrMessage.fresh maxMsgSize).endian = .big :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `initCDRMsg(msg, size)`. -/
def initMsg (m : CdrMessage) (size : Nat) : CdrMessage :=
  { buffer := [], maxSize := size, endian := m.endian, allocated := true }

/-- `initCDRMsg(msg)`. -/
def initMsgDefault (m : CdrMessage) : CdrMessage := initMsg m maxMsgSize

/-- S3: initialisation empties the buffer, allocates `size` bytes, keeps the endianness. -/
theorem initMsg_spec (m : CdrMessage) (size : Nat) :
    (initMsg m size).wPos = 0 ∧ (initMsg m size).maxSize = size ∧
    (initMsg m size).endian = m.endian ∧ (initMsg m size).allocated = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- S3: the previous contents are irrelevant — only the endianness survives. -/
theorem initMsg_forgets (m₁ m₂ : CdrMessage) (size : Nat) (h : m₁.endian = m₂.endian) :
    initMsg m₁ size = initMsg m₂ size := by
  simp [initMsg, h]

/-- S4: the size-less overload uses `RTPSMESSAGE_MAX_SIZE`. -/
theorem initMsgDefault_eq (m : CdrMessage) :
    initMsgDefault maxMsgSize m = initMsg m maxMsgSize := rfl

-- § addData

def addData (bytes : List UInt8) : Op := fun m =>
  if m.wPos + bytes.length > m.maxSize then ⟨m, some .bufferFull⟩
  else ⟨{ m with buffer := m.buffer ++ bytes }, none⟩

/-- S5: `addData` throws exactly on overflow. -/
theorem addData_err_iff (bytes : List UInt8) (m : CdrMessage) :
    (addData bytes m).err = some .bufferFull ↔ m.wPos + bytes.length > m.maxSize := by
  unfold addData; split <;> simp_all

/-- S5: on overflow the message is untouched (the throw precedes `memcpy`). -/
theorem addData_overflow (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length > m.maxSize) : addData bytes m = ⟨m, some .bufferFull⟩ := by
  simp [addData, h]

/-- S6: on success the bytes are appended at `w_pos`. -/
theorem addData_ok (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length ≤ m.maxSize) :
    addData bytes m = ⟨{ m with buffer := m.buffer ++ bytes }, none⟩ := by
  simp [addData, Nat.not_lt.mpr h]

/-- S6: on success `w_pos` advances by `length`. -/
theorem addData_wPos (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length ≤ m.maxSize) :
    (addData bytes m).msg.wPos = m.wPos + bytes.length := by
  rw [addData_ok bytes m h]; simp [CdrMessage.wPos]

/-- S7: `addData` keeps `max_size`, `msg_endian` and the allocation flag. -/
theorem addData_frame (bytes : List UInt8) (m : CdrMessage) :
    (addData bytes m).msg.maxSize = m.maxSize ∧ (addData bytes m).msg.endian = m.endian ∧
    (addData bytes m).msg.allocated = m.allocated := by
  unfold addData; split <;> simp

/-- S16: `addData` preserves `w_pos ≤ max_size`. -/
theorem addData_inv (bytes : List UInt8) (m : CdrMessage) (h : m.wPos ≤ m.maxSize) :
    (addData bytes m).msg.wPos ≤ (addData bytes m).msg.maxSize := by
  unfold addData; split
  · exact h
  · simp [CdrMessage.wPos] at *; omega

-- § addDataReversed

def addDataReversed (bytes : List UInt8) : Op := fun m =>
  if m.wPos + bytes.length > m.maxSize then ⟨m, some .bufferFull⟩
  else ⟨{ m with buffer := m.buffer ++ bytes.reverse }, none⟩

/-- S8: `addDataReversed` is `addData` of the reversed bytes (same check, same length). -/
theorem addDataReversed_eq (bytes : List UInt8) :
    addDataReversed bytes = addData bytes.reverse := by
  funext m; simp [addDataReversed, addData]

/-- S8: position `w_pos + i` receives `data[length-1-i]`. -/
theorem addDataReversed_getElem (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length ≤ m.maxSize) (i : Nat) (hi : i < bytes.length) :
    (addDataReversed bytes m).msg.buffer[m.wPos + i]? = bytes[bytes.length - 1 - i]? := by
  rw [addDataReversed_eq, addData_ok _ _ (by simpa using h)]
  simp only [CdrMessage.wPos]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_reverse hi]

/-- S7: `addDataReversed` keeps the frame. -/
theorem addDataReversed_frame (bytes : List UInt8) (m : CdrMessage) :
    (addDataReversed bytes m).msg.maxSize = m.maxSize ∧
    (addDataReversed bytes m).msg.endian = m.endian := by
  rw [addDataReversed_eq]; exact ⟨(addData_frame _ m).1, (addData_frame _ m).2.1⟩

-- § Octets

def addOctet (o : UInt8) : Op := addData [o]

/-- S9: `addOctet` is a one-byte `addData`. -/
theorem addOctet_eq (o : UInt8) : addOctet o = addData [o] := rfl

/-- A run of `addOctet` statements. -/
def addOctets : List UInt8 → Op
  | [] => Op.ok
  | o :: os => Op.seq (addOctet o) (addOctets os)

/-- S10: writing octets one by one equals a single `addData` when they fit. -/
theorem addOctets_ok (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length ≤ m.maxSize) : addOctets bytes m = addData bytes m := by
  induction bytes generalizing m with
  | nil => simp [addOctets, Op.ok, addData_ok [] m (by simpa using h)]
  | cons o os ih =>
    have h1 : m.wPos + [o].length ≤ m.maxSize := by simp at h ⊢; omega
    simp only [addOctets, Op.seq, addOctet, addData_ok [o] m h1]
    have h2 : ({ m with buffer := m.buffer ++ [o] } : CdrMessage).wPos + os.length ≤
        ({ m with buffer := m.buffer ++ [o] } : CdrMessage).maxSize := by
      simp [CdrMessage.wPos] at h ⊢; omega
    rw [ih _ h2, addData_ok _ _ h2, addData_ok _ _ h]
    simp

/-- S10: when they do not fit, exactly the octets that fit are written, then it throws. -/
theorem addOctets_overflow (bytes : List UInt8) (m : CdrMessage)
    (hle : m.wPos ≤ m.maxSize) (h : m.wPos + bytes.length > m.maxSize) :
    addOctets bytes m =
      ⟨{ m with buffer := m.buffer ++ bytes.take (m.maxSize - m.wPos) }, some .bufferFull⟩ := by
  induction bytes generalizing m with
  | nil => simp at h; omega
  | cons o os ih =>
    simp only [addOctets, Op.seq, addOctet]
    by_cases hz : m.wPos = m.maxSize
    · rw [addData_overflow [o] m (by simp; omega)]
      simp [hz]
    · have h1 : m.wPos + [o].length ≤ m.maxSize := by simp; omega
      rw [addData_ok [o] m h1]
      have hle' : ({ m with buffer := m.buffer ++ [o] } : CdrMessage).wPos ≤
          ({ m with buffer := m.buffer ++ [o] } : CdrMessage).maxSize := by
        simp [CdrMessage.wPos] at h1 ⊢; omega
      have h' : ({ m with buffer := m.buffer ++ [o] } : CdrMessage).wPos + os.length >
          ({ m with buffer := m.buffer ++ [o] } : CdrMessage).maxSize := by
        simp [CdrMessage.wPos] at h ⊢; omega
      simp only [ih _ hle' h']
      have hk : m.maxSize - m.buffer.length = (m.maxSize - (m.buffer.length + 1)) + 1 := by
        simp [CdrMessage.wPos] at hz hle; omega
      simp [CdrMessage.wPos, hk, List.take_succ_cons]

-- § addUshort

def ushortLo (u : UInt16) : UInt8 := u.toUInt8
def ushortHi (u : UInt16) : UInt8 := (u >>> 8).toUInt8

/-- The bytes `addUshort` produces for a message of endianness `e` on a little-endian host. -/
def ushortBytes (e : Endianness) (u : UInt16) : List UInt8 :=
  if e = defaultEndian then [ushortLo u, ushortHi u] else [ushortHi u, ushortLo u]

/-- `addUshort`, statement for statement: native `memcpy` of 2 bytes, or `o[1]` then `o[0]`. -/
def addUshort (u : UInt16) : Op := fun m =>
  if m.endian = defaultEndian then addData [ushortLo u, ushortHi u] m
  else Op.seq (addData [ushortHi u]) (addData [ushortLo u]) m

/-- S11: the two bytes reassemble the value (low byte first in little-endian order). -/
theorem ushort_bytes_reassemble (u : UInt16) :
    (ushortLo u).toNat + 256 * (ushortHi u).toNat = u.toNat := by
  simp [ushortLo, ushortHi, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight]
  have := u.toNat_lt; omega

/-- S11: when it fits, `addUshort` appends `ushortBytes msg_endian u`. -/
theorem addUshort_ok (u : UInt16) (m : CdrMessage) (h : m.wPos + 2 ≤ m.maxSize) :
    addUshort u m = addData (ushortBytes m.endian u) m := by
  unfold addUshort ushortBytes
  split
  · rfl
  · have h1 : m.wPos + [ushortHi u].length ≤ m.maxSize := by simp; omega
    have h2 : ({ m with buffer := m.buffer ++ [ushortHi u] } : CdrMessage).wPos +
        [ushortLo u].length ≤ m.maxSize := by simp [CdrMessage.wPos] at h ⊢; omega
    simp only [Op.seq, addData_ok _ m h1]
    rw [addData_ok _ _ h2, addData_ok _ _ (by simpa using h)]
    simp

/-- S11: little-endian messages get low byte first, big-endian ones high byte first. -/
theorem ushortBytes_spec (u : UInt16) :
    ushortBytes .little u = [ushortLo u, ushortHi u] ∧
    ushortBytes .big u = [ushortHi u, ushortLo u] := by
  simp [ushortBytes, defaultEndian, defaultEndianFor]

/-- S12: with one free byte, the swapped branch leaves the high byte written and throws. -/
theorem addUshort_partial_swapped (u : UInt16) (m : CdrMessage)
    (he : m.endian ≠ defaultEndian) (h : m.wPos + 1 = m.maxSize) :
    addUshort u m = ⟨{ m with buffer := m.buffer ++ [ushortHi u] }, some .bufferFull⟩ := by
  have h1 : m.wPos + [ushortHi u].length ≤ m.maxSize := by simp; omega
  simp only [addUshort, he, ↓reduceIte, Op.seq, addData_ok _ m h1]
  rw [addData_overflow]
  simp [CdrMessage.wPos] at h ⊢; omega

/-- S12: with one free byte, the native branch writes nothing and throws. -/
theorem addUshort_partial_native (u : UInt16) (m : CdrMessage)
    (he : m.endian = defaultEndian) (h : m.wPos + 1 = m.maxSize) :
    addUshort u m = ⟨m, some .bufferFull⟩ := by
  simp only [addUshort, he, ↓reduceIte]
  exact addData_overflow _ m (by simp; omega)

/-- S7: `addUshort` keeps `max_size` and `msg_endian`. -/
theorem addUshort_frame (u : UInt16) (m : CdrMessage) :
    (addUshort u m).msg.maxSize = m.maxSize ∧ (addUshort u m).msg.endian = m.endian := by
  unfold addUshort
  split
  · exact ⟨(addData_frame _ m).1, (addData_frame _ m).2.1⟩
  · have h0 := addData_frame [ushortHi u] m
    unfold Op.seq
    rcases hA : addData [ushortHi u] m with ⟨m1, e1⟩
    rw [hA] at h0
    cases e1 with
    | some e => exact ⟨h0.1, h0.2.1⟩
    | none =>
      have h1 := addData_frame [ushortLo u] m1
      exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1⟩

-- § addEntityId

/-- `EntityId_t`: three key octets and a kind octet. -/
structure EntityId where
  key0 : UInt8
  key1 : UInt8
  key2 : UInt8
  kind : UInt8
deriving DecidableEq, Repr

def entityIdBytes (e : Endianness) (id : EntityId) : List UInt8 :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind]
  else [id.kind, id.key2, id.key1, id.key0]

def addEntityId (id : EntityId) : Op := fun m => addOctets (entityIdBytes m.endian id) m

/-- S13: the little-endian layout is the reverse of the big-endian one. -/
theorem entityIdBytes_little (id : EntityId) :
    entityIdBytes .little id = (entityIdBytes .big id).reverse := by
  simp [entityIdBytes]

/-- S13: when it fits, `addEntityId` appends the four octets of its layout. -/
theorem addEntityId_ok (id : EntityId) (m : CdrMessage) (h : m.wPos + 4 ≤ m.maxSize) :
    addEntityId id m = addData (entityIdBytes m.endian id) m := by
  unfold addEntityId
  apply addOctets_ok
  unfold entityIdBytes; split <;> simpa using h

-- § addParameter

/-- `Parameter_t`: id, declared length and the value buffer. -/
structure Parameter where
  pid : UInt16
  length : UInt16
  value : List UInt8
deriving DecidableEq, Repr

def Parameter.payload (p : Parameter) : List UInt8 := p.value.take p.length.toNat

def addParameter (p : Parameter) : Op :=
  Op.seq (addUshort p.pid) <| Op.seq (addUshort p.length) fun m =>
    if m.endian = defaultEndian then addData p.payload m
    else addDataReversed p.payload m

/-- The bytes `addParameter` appends for a message of endianness `e`. -/
def parameterBytes (e : Endianness) (p : Parameter) : List UInt8 :=
  ushortBytes e p.pid ++ ushortBytes e p.length ++
    (if e = defaultEndian then p.payload else p.payload.reverse)

/-- S14: when it fits, `addParameter` appends id, length and the (possibly reversed) value. -/
theorem addParameter_ok (p : Parameter) (m : CdrMessage)
    (h : m.wPos + 4 + p.payload.length ≤ m.maxSize) :
    addParameter p m = addData (parameterBytes m.endian p) m := by
  have hu : ∀ e u, (ushortBytes e u).length = 2 := by
    intro e u; unfold ushortBytes; split <;> rfl
  unfold addParameter Op.seq
  have h1 : m.wPos + 2 ≤ m.maxSize := by omega
  rw [addUshort_ok _ _ h1, addData_ok _ _ (by rw [hu]; omega)]
  dsimp only
  have h2 : ({ m with buffer := m.buffer ++ ushortBytes m.endian p.pid } : CdrMessage).wPos + 2
      ≤ m.maxSize := by simp [CdrMessage.wPos, hu] at h ⊢; omega
  rw [addUshort_ok _ _ h2, addData_ok _ _ (by simp [CdrMessage.wPos, hu] at h ⊢; omega)]
  dsimp only
  have hlen : m.wPos + (parameterBytes m.endian p).length ≤ m.maxSize := by
    simp [CdrMessage.wPos] at h
    unfold parameterBytes; split <;> simp [CdrMessage.wPos, hu] <;> omega
  rw [addData_ok _ _ hlen]
  split
  · rw [addData_ok _ _ (by simp [CdrMessage.wPos, hu] at h ⊢; omega)]
    simp [parameterBytes, *]
  · rw [addDataReversed_eq, addData_ok _ _ (by simp [CdrMessage.wPos, hu] at h ⊢; omega)]
    simp [parameterBytes, *]

/-- S14: the value occupies exactly `length` bytes when the buffer is that long. -/
theorem parameter_payload_length (p : Parameter) (h : p.length.toNat ≤ p.value.length) :
    p.payload.length = p.length.toNat := by
  simp [Parameter.payload]; omega

-- § appendMsg

def appendMsg (second : CdrMessage) : Op := addData second.buffer

/-- S15: `appendMsg` copies the first `w_pos` bytes of the second message. -/
theorem appendMsg_eq (second : CdrMessage) (first : CdrMessage)
    (h : first.wPos + second.wPos ≤ first.maxSize) :
    appendMsg second first = ⟨{ first with buffer := first.buffer ++ second.buffer }, none⟩ :=
  addData_ok _ _ h

/-- S15: appending throws exactly when the concatenation would exceed `max_size`. -/
theorem appendMsg_err_iff (second first : CdrMessage) :
    (appendMsg second first).err = some .bufferFull ↔
      first.wPos + second.wPos > first.maxSize :=
  addData_err_iff _ _

/-- S16: sequencing preserves the invariant if both parts do. -/
theorem seq_inv (a b : Op)
    (ha : ∀ m : CdrMessage, m.wPos ≤ m.maxSize → (a m).msg.wPos ≤ (a m).msg.maxSize)
    (hb : ∀ m : CdrMessage, m.wPos ≤ m.maxSize → (b m).msg.wPos ≤ (b m).msg.maxSize)
    (m : CdrMessage) (h : m.wPos ≤ m.maxSize) :
    (Op.seq a b m).msg.wPos ≤ (Op.seq a b m).msg.maxSize := by
  unfold Op.seq
  have := ha m h
  split <;> rename_i heq <;> rw [heq] at this
  · exact this
  · exact hb _ this

/-- S16: `addUshort` preserves `w_pos ≤ max_size`. -/
theorem addUshort_inv (u : UInt16) (m : CdrMessage) (h : m.wPos ≤ m.maxSize) :
    (addUshort u m).msg.wPos ≤ (addUshort u m).msg.maxSize := by
  unfold addUshort; split
  · exact addData_inv _ m h
  · exact seq_inv _ _ (addData_inv _) (addData_inv _) m h

/-- S16: `addOctets` (hence `addEntityId`) preserves `w_pos ≤ max_size`. -/
theorem addOctets_inv (bytes : List UInt8) (m : CdrMessage) (h : m.wPos ≤ m.maxSize) :
    (addOctets bytes m).msg.wPos ≤ (addOctets bytes m).msg.maxSize := by
  induction bytes generalizing m with
  | nil => exact h
  | cons o os ih => exact seq_inv _ _ (addData_inv _) (fun m' h' => ih m' h') m h

/-- S16: `addParameter` preserves `w_pos ≤ max_size`. -/
theorem addParameter_inv (p : Parameter) (m : CdrMessage) (h : m.wPos ≤ m.maxSize) :
    (addParameter p m).msg.wPos ≤ (addParameter p m).msg.maxSize := by
  unfold addParameter
  refine seq_inv _ _ (addUshort_inv _) ?_ m h
  refine seq_inv _ _ (addUshort_inv _) ?_
  intro m' h'; split
  · exact addData_inv _ m' h'
  · rw [addDataReversed_eq]; exact addData_inv _ m' h'

end MoonDDS.Theory.CdrMessageBuffer



## FILE: /mnt/user-data/outputs/RtpsMessageStructures.lean
/-!
# MODULE: rtps_message_structures
SOURCES: include/eprosimartps/rtps_messages.h
The RTPS message data model of the early eprosimartps: the message `Header_t` and its
defaults, the `SubmessageKind` id table, `SubmessageHeader_t` and the DATA submessage
`DataSubM_t`. Pure data — the byte encodings live in rtps_header_encoding and
data_submessage_encoding.

## Source semantics
R1. `Header_t` holds a protocol version, a vendor id and a GUID prefix.
R2. A default-constructed `Header_t` has version `PROTOCOLVERSION`, vendor
    `VENDORID_UNKNOWN` and prefix `GUIDPREFIX_UNKNOWN`.
R3. Overwriting only `guidPrefix` of a default header (as `createMessageData` does) keeps the
    default version and vendor.
R4. The protocol version is two octets (major, minor), the vendor id two octets and the GUID
    prefix twelve octets, so the fixed header fields occupy 16 octets after the 4-octet magic.
R5. `SubmessageKind` assigns PAD=0x01, ACKNACK=0x06, HEARTBEAT=0x07, GAP=0x08, INFO_TS=0x09,
    INFO_SRC=0x0c, INFO_REPLY_IP4=0x0d, INFO_DST=0x0e, INFO_REPLY=0x0f, NACK_FRAG=0x12,
    HEARTBEAT_FRAG=0x13, DATA=0x15, DATA_FRAG=0x16.
R6. There are exactly thirteen submessage kinds.
R7. Distinct kinds have distinct ids, so the id identifies the kind.
R8. Every id fits in one octet (all are below 0x17).
R9. `SubmessageHeader_t` holds a kind, a 16-bit `submessageLength` and eight flags.
R10. `DataSubM_t` holds a submessage header, reader and writer entity ids, an ordered list of
     inline-QoS parameters and a serialized payload (bytes plus 16-bit length).

## Form template identifiers
Header_t → Header; ProtocolVersion_t → ProtocolVersion; VendorId_t → VendorId;
GuidPrefix_t → GuidPrefix; PROTOCOLVERSION / VENDORID_UNKNOWN / GUIDPREFIX_UNKNOWN →
fields of RtpsCommonConstants (defined in rtps_common.h, outside this module);
Header_t() → Header.default; SubmessageKind → SubmessageKind (code, ofCode);
SubmessageHeader_t → SubmessageHeader; SubmessageFlag[8] → Fin 8 → Bool;
DataSubM_t → DataSubmessage; EntityId_t → EntityId; Parameter_t → Parameter;
SerializedPayload_t → SerializedPayload.
-/

namespace MoonDDS.Theory.RtpsMessageStructures

-- § Header

structure ProtocolVersion where
  major : UInt8
  minor : UInt8
deriving DecidableEq, Repr

/-- `VendorId_t`: two octets. -/
abbrev VendorId := UInt8 × UInt8

/-- `GuidPrefix_t`: twelve octets. -/
abbrev GuidPrefix := Fin 12 → UInt8

/-- `Header_t`. -/
structure Header where
  version : ProtocolVersion
  vendorId : VendorId
  guidPrefix : GuidPrefix

/-- Constants defined in `rtps_common.h` (not part of this module's sources). -/
structure RtpsCommonConstants where
  protocolVersion : ProtocolVersion
  vendorIdUnknown : VendorId
  guidPrefixUnknown : GuidPrefix

/-- `Header_t::Header_t()`. -/
def Header.default (C : RtpsCommonConstants) : Header :=
  { version := C.protocolVersion, vendorId := C.vendorIdUnknown,
    guidPrefix := C.guidPrefixUnknown }

/-- R1: a header is determined by its version, vendor id and GUID prefix. -/
theorem Header.ext' (h₁ h₂ : Header) (hv : h₁.version = h₂.version)
    (hvd : h₁.vendorId = h₂.vendorId) (hg : h₁.guidPrefix = h₂.guidPrefix) : h₁ = h₂ := by
  cases h₁; cases h₂; simp_all

/-- R2: the default header uses the three `rtps_common.h` defaults. -/
theorem Header.default_spec (C : RtpsCommonConstants) :
    (Header.default C).version = C.protocolVersion ∧
    (Header.default C).vendorId = C.vendorIdUnknown ∧
    (Header.default C).guidPrefix = C.guidPrefixUnknown :=
  ⟨rfl, rfl, rfl⟩

/-- R3: setting only the prefix keeps the default version and vendor. -/
theorem Header.default_with_prefix (C : RtpsCommonConstants) (g : GuidPrefix) :
    ({ Header.default C with guidPrefix := g } : Header).version = C.protocolVersion ∧
    ({ Header.default C with guidPrefix := g } : Header).vendorId = C.vendorIdUnknown ∧
    ({ Header.default C with guidPrefix := g } : Header).guidPrefix = g :=
  ⟨rfl, rfl, rfl⟩

/-- The header fields as octets, in declaration order. -/
def Header.fieldOctets (h : Header) : List UInt8 :=
  [h.version.major, h.version.minor, h.vendorId.1, h.vendorId.2] ++ List.ofFn h.guidPrefix

/-- R4: version (2) + vendor (2) + prefix (12) = 16 octets, 20 with the "RTPS" magic. -/
theorem Header.fieldOctets_length (h : Header) :
    h.fieldOctets.length = 2 + 2 + 12 ∧ 4 + h.fieldOctets.length = 20 := by
  simp [Header.fieldOctets]

-- § Submessage kinds

inductive SubmessageKind where
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4 | infoDst | infoReply
  | nackFrag | heartbeatFrag | data | dataFrag
deriving DecidableEq, Repr

def SubmessageKind.all : List SubmessageKind :=
  [.pad, .acknack, .heartbeat, .gap, .infoTs, .infoSrc, .infoReplyIp4, .infoDst, .infoReply,
   .nackFrag, .heartbeatFrag, .data, .dataFrag]

def SubmessageKind.code : SubmessageKind → UInt8
  | .pad => 0x01 | .acknack => 0x06 | .heartbeat => 0x07 | .gap => 0x08 | .infoTs => 0x09
  | .infoSrc => 0x0c | .infoReplyIp4 => 0x0d | .infoDst => 0x0e | .infoReply => 0x0f
  | .nackFrag => 0x12 | .heartbeatFrag => 0x13 | .data => 0x15 | .dataFrag => 0x16

def SubmessageKind.ofCode (c : UInt8) : Option SubmessageKind :=
  SubmessageKind.all.find? (fun k => k.code == c)

/-- R5: the id table of the `SubmessageKind` enum. -/
theorem SubmessageKind.code_table :
    SubmessageKind.all.map SubmessageKind.code =
      [0x01, 0x06, 0x07, 0x08, 0x09, 0x0c, 0x0d, 0x0e, 0x0f, 0x12, 0x13, 0x15, 0x16] := rfl

/-- R5: the DATA submessage id is 0x15. -/
theorem SubmessageKind.data_code : SubmessageKind.data.code = 0x15 := rfl

/-- R6: `all` lists every kind exactly once, and there are thirteen. -/
theorem SubmessageKind.all_complete (k : SubmessageKind) :
    k ∈ SubmessageKind.all ∧ SubmessageKind.all.length = 13 ∧ SubmessageKind.all.Nodup := by
  refine ⟨by cases k <;> decide, rfl, by decide⟩

/-- R7: the id map is injective. -/
theorem SubmessageKind.code_injective (a b : SubmessageKind) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

/-- R7: decoding the id gives back the kind. -/
theorem SubmessageKind.ofCode_code (k : SubmessageKind) : SubmessageKind.ofCode k.code = some k := by
  cases k <;> rfl

/-- R8: every id is below 0x17, hence a single octet. -/
theorem SubmessageKind.code_lt (k : SubmessageKind) : k.code.toNat < 0x17 := by
  cases k <;> decide

-- § Submessage header and DATA submessage

/-- `SubmessageHeader_t`. -/
structure SubmessageHeader where
  kind : SubmessageKind
  length : UInt16
  flags : Fin 8 → Bool

/-- R9: the length is a 16-bit quantity and there are eight flags. -/
theorem SubmessageHeader.shape (h : SubmessageHeader) :
    h.length.toNat < 65536 ∧ (List.ofFn h.flags).length = 8 := by
  exact ⟨h.length.toNat_lt, by simp⟩

structure EntityId where
  key0 : UInt8
  key1 : UInt8
  key2 : UInt8
  kind : UInt8
deriving DecidableEq, Repr

structure Parameter where
  pid : UInt16
  length : UInt16
  value : List UInt8
deriving DecidableEq, Repr

structure SerializedPayload where
  length : UInt16
  data : List UInt8
deriving DecidableEq, Repr

/-- `DataSubM_t`. -/
structure DataSubmessage where
  header : SubmessageHeader
  readerId : EntityId
  writerId : EntityId
  inlineQos : List Parameter
  payload : SerializedPayload

/-- R10: a DATA submessage is exactly its five components (constructor is injective). -/
theorem DataSubmessage.mk_inj (h₁ h₂ : SubmessageHeader) (r₁ r₂ w₁ w₂ : EntityId)
    (q₁ q₂ : List Parameter) (p₁ p₂ : SerializedPayload)
    (e : DataSubmessage.mk h₁ r₁ w₁ q₁ p₁ = DataSubmessage.mk h₂ r₂ w₂ q₂ p₂) :
    h₁ = h₂ ∧ r₁ = r₂ ∧ w₁ = w₂ ∧ q₁ = q₂ ∧ p₁ = p₂ := by
  cases e; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- R10: inline QoS is an ordered sequence — order of parameters is significant. -/
theorem DataSubmessage.inlineQos_ordered (d : DataSubmessage) (p q : Parameter) (hpq : p ≠ q) :
    ({ d with inlineQos := [p, q] } : DataSubmessage).inlineQos ≠
      ({ d with inlineQos := [q, p] } : DataSubmessage).inlineQos := by
  simp [hpq]

end MoonDDS.Theory.RtpsMessageStructures



## FILE: /mnt/user-data/outputs/RtpsHeaderEncoding.lean
/-!
# MODULE: rtps_header_encoding
SOURCES: src/cpp/CDRMessageCreator.cpp, include/eprosimartps/CDRMessageCreator.h
Byte encoding of the 20-octet RTPS message header (`createHeader`) and the 4-octet
submessage header (`createSubmessageHeader`) into a freshly re-initialised `CDRMessage_t`,
including the flag-octet packing and the defect in the source's flag loop.

## Source semantics
H1. `createHeader` re-initialises the message to `RTPSMESSAGE_HEADER_SIZE` bytes, keeping
    its endianness and discarding earlier contents.
H2. It then writes, one octet at a time, 'R' 'T' 'P' 'S', version major, version minor,
    vendorId[0], vendorId[1] and guidPrefix[0..11]: twenty octets.
H3. The magic is the ASCII octets 0x52 0x54 0x50 0x53.
H4. If `RTPSMESSAGE_HEADER_SIZE ≥ 20`, `createHeader` returns true and the message holds
    exactly those twenty octets.
H5. If it is smaller, the overflow is caught, `createHeader` returns false and the message
    holds the first `RTPSMESSAGE_HEADER_SIZE` octets of the header.
H6. The header octets do not depend on the message endianness.
H7. `createSubmessageHeader` re-initialises the message to
    `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE` bytes, keeping its endianness.
H8. It writes the submessage id octet, the flags octet, then `submsgsize` as a ushort in the
    message's endianness.
H9. The intended flags octet has bit i set exactly when `flags[i]` is set, so the eight flags
    can be read back from it.
H10. Building the octet by OR-ing `BIT(i)` for i = 7 down to 0 gives that same octet.
H11. The source loop `for (uint i = 7; i >= 0; i--)` cannot exit: an unsigned `i >= 0` is
     always true, `0 - 1` wraps to 4294967295, and `flags[4294967295]` lies outside the
     eight-element array (undefined behaviour). The model uses the intended loop.
H12. `createSubmessageHeader` returns true exactly when
     `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE ≥ 4`, and then the message holds exactly four
     octets: id, flags, size.
H13. The length written is the `submsgsize` argument; `SubmessageHeader_t::submessageLength`
     is not read.

## Form template identifiers
createHeader → createHeader; createSubmessageHeader → createSubmessageHeader;
RTPSMESSAGE_HEADER_SIZE → hdrSize; RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → subHdrSize;
Header_t → Header; SubmessageHeader_t → SubmessageHeader (id = SubmessageKind octet);
BIT(i) → bit i; flags loop → flagsLoop; packed flags → flagsByte; read-back → bitAt;
`catch(int) return false` → catchToBool; CDRMessage_t / addOctet / addUshort / initCDRMsg →
restated from cdr_message_buffer under the same names.
-/

namespace MoonDDS.Theory.RtpsHeaderEncoding

-- § Restated base (identical to cdr_message_buffer)

inductive Endianness where
  | big
  | little
deriving DecidableEq, Repr

inductive CdrError where
  | bufferFull
deriving DecidableEq, Repr

structure CdrMessage where
  buffer : List UInt8
  maxSize : Nat
  endian : Endianness
  allocated : Bool
deriving DecidableEq, Repr

def CdrMessage.wPos (m : CdrMessage) : Nat := m.buffer.length

structure Outcome where
  msg : CdrMessage
  err : Option CdrError
deriving DecidableEq, Repr

abbrev Op := CdrMessage → Outcome

def Op.ok : Op := fun m => ⟨m, none⟩

def Op.seq (a b : Op) : Op := fun m =>
  match a m with
  | ⟨m', some e⟩ => ⟨m', some e⟩
  | ⟨m', none⟩ => b m'

def defaultEndian : Endianness := .little

def initMsg (m : CdrMessage) (size : Nat) : CdrMessage :=
  { buffer := [], maxSize := size, endian := m.endian, allocated := true }

def addData (bytes : List UInt8) : Op := fun m =>
  if m.wPos + bytes.length > m.maxSize then ⟨m, some .bufferFull⟩
  else ⟨{ m with buffer := m.buffer ++ bytes }, none⟩

/-- Base: `addData` appends when it fits (cdr_message_buffer S6). -/
theorem addData_ok (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length ≤ m.maxSize) :
    addData bytes m = ⟨{ m with buffer := m.buffer ++ bytes }, none⟩ := by
  simp [addData, Nat.not_lt.mpr h]

/-- Base: `addData` throws untouched on overflow (cdr_message_buffer S5). -/
theorem addData_overflow (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length > m.maxSize) : addData bytes m = ⟨m, some .bufferFull⟩ := by
  simp [addData, h]

def addOctet (o : UInt8) : Op := addData [o]

def addOctets : List UInt8 → Op
  | [] => Op.ok
  | o :: os => Op.seq (addOctet o) (addOctets os)

/-- Base: octet-by-octet writing equals one `addData` when it fits (cdr_message_buffer S10). -/
theorem addOctets_ok (bytes : List UInt8) (m : CdrMessage)
    (h : m.wPos + bytes.length ≤ m.maxSize) : addOctets bytes m = addData bytes m := by
  induction bytes generalizing m with
  | nil => simp [addOctets, Op.ok, addData_ok [] m (by simpa using h)]
  | cons o os ih =>
    have h1 : m.wPos + [o].length ≤ m.maxSize := by simp at h ⊢; omega
    simp only [addOctets, Op.seq, addOctet, addData_ok [o] m h1]
    have h2 : ({ m with buffer := m.buffer ++ [o] } : CdrMessage).wPos + os.length ≤
        ({ m with buffer := m.buffer ++ [o] } : CdrMessage).maxSize := by
      simp [CdrMessage.wPos] at h ⊢; omega
    rw [ih _ h2, addData_ok _ _ h2, addData_ok _ _ h]
    simp

/-- Base: on overflow, the octets that fit are written before the throw (cdr_message_buffer S10). -/
theorem addOctets_overflow (bytes : List UInt8) (m : CdrMessage)
    (hle : m.wPos ≤ m.maxSize) (h : m.wPos + bytes.length > m.maxSize) :
    addOctets bytes m =
      ⟨{ m with buffer := m.buffer ++ bytes.take (m.maxSize - m.wPos) }, some .bufferFull⟩ := by
  induction bytes generalizing m with
  | nil => simp at h; omega
  | cons o os ih =>
    simp only [addOctets, Op.seq, addOctet]
    by_cases hz : m.wPos = m.maxSize
    · rw [addData_overflow [o] m (by simp; omega)]
      simp [hz]
    · have h1 : m.wPos + [o].length ≤ m.maxSize := by simp; omega
      rw [addData_ok [o] m h1]
      have hle' : ({ m with buffer := m.buffer ++ [o] } : CdrMessage).wPos ≤
          ({ m with buffer := m.buffer ++ [o] } : CdrMessage).maxSize := by
        simp [CdrMessage.wPos] at h1 ⊢; omega
      have h' : ({ m with buffer := m.buffer ++ [o] } : CdrMessage).wPos + os.length >
          ({ m with buffer := m.buffer ++ [o] } : CdrMessage).maxSize := by
        simp [CdrMessage.wPos] at h ⊢; omega
      simp only [ih _ hle' h']
      have hk : m.maxSize - m.buffer.length = (m.maxSize - (m.buffer.length + 1)) + 1 := by
        simp [CdrMessage.wPos] at hz hle; omega
      simp [CdrMessage.wPos, hk, List.take_succ_cons]

def ushortLo (u : UInt16) : UInt8 := u.toUInt8
def ushortHi (u : UInt16) : UInt8 := (u >>> 8).toUInt8

def ushortBytes (e : Endianness) (u : UInt16) : List UInt8 :=
  if e = defaultEndian then [ushortLo u, ushortHi u] else [ushortHi u, ushortLo u]

def addUshort (u : UInt16) : Op := fun m =>
  if m.endian = defaultEndian then addData [ushortLo u, ushortHi u] m
  else Op.seq (addData [ushortHi u]) (addData [ushortLo u]) m

/-- Base: `addUshort` appends `ushortBytes` when it fits (cdr_message_buffer S11). -/
theorem addUshort_ok (u : UInt16) (m : CdrMessage) (h : m.wPos + 2 ≤ m.maxSize) :
    addUshort u m = addData (ushortBytes m.endian u) m := by
  unfold addUshort ushortBytes
  split
  · rfl
  · have h1 : m.wPos + [ushortHi u].length ≤ m.maxSize := by simp; omega
    have h2 : ({ m with buffer := m.buffer ++ [ushortHi u] } : CdrMessage).wPos +
        [ushortLo u].length ≤ m.maxSize := by simp [CdrMessage.wPos] at h ⊢; omega
    simp only [Op.seq, addData_ok _ m h1]
    rw [addData_ok _ _ h2, addData_ok _ _ (by simpa using h)]
    simp

/-- An `addUshort` that does not fit always reports the overflow. -/
theorem addUshort_overflow_err (u : UInt16) (m : CdrMessage) (h : m.wPos + 2 > m.maxSize) :
    (addUshort u m).err = some .bufferFull := by
  unfold addUshort
  split
  · rw [addData_overflow _ m (by simpa using h)]
  · unfold Op.seq
    by_cases h1 : m.wPos + 1 ≤ m.maxSize
    · rw [addData_ok [ushortHi u] m (by simpa using h1)]
      dsimp only
      rw [addData_overflow _ _ (by simp [CdrMessage.wPos] at h ⊢; omega)]
    · rw [addData_overflow [ushortHi u] m (by simp; omega)]

/-- `try { ... } catch (int) { return false; } return true;` -/
def catchToBool (o : Outcome) : Bool × CdrMessage := (o.err.isNone, o.msg)

-- § Message header

structure Header where
  versionMajor : UInt8
  versionMinor : UInt8
  vendorId : UInt8 × UInt8
  guidPrefix : Fin 12 → UInt8

def rtpsMagic : List UInt8 := ['R'.toNat.toUInt8, 'T'.toNat.toUInt8, 'P'.toNat.toUInt8,
  'S'.toNat.toUInt8]

def headerBytes (h : Header) : List UInt8 :=
  rtpsMagic ++ [h.versionMajor, h.versionMinor, h.vendorId.1, h.vendorId.2] ++
    List.ofFn h.guidPrefix

/-- `createHeader(msg, header)` with `RTPSMESSAGE_HEADER_SIZE = hdrSize`. -/
def createHeader (hdrSize : Nat) (h : Header) (m : CdrMessage) : Bool × CdrMessage :=
  catchToBool (addOctets (headerBytes h) (initMsg m hdrSize))

/-- H1: the message is rebuilt from scratch: only its endianness influences the result. -/
theorem createHeader_reinit (hdrSize : Nat) (h : Header) (m₁ m₂ : CdrMessage)
    (he : m₁.endian = m₂.endian) : createHeader hdrSize h m₁ = createHeader hdrSize h m₂ := by
  simp [createHeader, initMsg, he]

/-- H1: the resulting message has `max_size = RTPSMESSAGE_HEADER_SIZE` and the old endianness. -/
theorem createHeader_frame (hdrSize : Nat) (h : Header) (m : CdrMessage) :
    (createHeader hdrSize h m).2.maxSize = hdrSize ∧
    (createHeader hdrSize h m).2.endian = m.endian := by
  unfold createHeader catchToBool
  by_cases hs : 20 ≤ hdrSize
  · rw [addOctets_ok _ _ (by simp [initMsg, CdrMessage.wPos, headerBytes, rtpsMagic]; omega),
      addData_ok _ _ (by simp [initMsg, CdrMessage.wPos, headerBytes, rtpsMagic]; omega)]
    simp [initMsg]
  · rw [addOctets_overflow _ _ (by simp [initMsg, CdrMessage.wPos])
      (by simp [initMsg, CdrMessage.wPos, headerBytes, rtpsMagic]; omega)]
    simp [initMsg]

/-- H2: the header is magic, version, vendor id, then the twelve prefix octets — 20 octets. -/
theorem headerBytes_layout (h : Header) :
    (headerBytes h).length = 20 ∧
    (headerBytes h).take 4 = rtpsMagic ∧
    (headerBytes h).drop 4 = [h.versionMajor, h.versionMinor, h.vendorId.1, h.vendorId.2] ++
      List.ofFn h.guidPrefix := by
  simp [headerBytes, rtpsMagic]

/-- H3: the magic is "RTPS" = 0x52 0x54 0x50 0x53. -/
theorem rtpsMagic_eq : rtpsMagic = [0x52, 0x54, 0x50, 0x53] := by decide

/-- H4: with room for 20 octets, `createHeader` succeeds with exactly the header octets. -/
theorem createHeader_ok (hdrSize : Nat) (h : Header) (m : CdrMessage) (hs : 20 ≤ hdrSize) :
    createHeader hdrSize h m = (true, { initMsg m hdrSize with buffer := headerBytes h }) := by
  have hl : (initMsg m hdrSize).wPos + (headerBytes h).length ≤ (initMsg m hdrSize).maxSize := by
    simp [initMsg, CdrMessage.wPos, headerBytes, rtpsMagic]; omega
  unfold createHeader catchToBool
  rw [addOctets_ok _ _ hl, addData_ok _ _ hl]
  simp [initMsg]

/-- H4: in particular the buffer is exactly the twenty header octets. -/
theorem createHeader_ok_buffer (hdrSize : Nat) (h : Header) (m : CdrMessage)
    (hs : 20 ≤ hdrSize) : (createHeader hdrSize h m).2.buffer = headerBytes h := by
  rw [createHeader_ok _ _ _ hs]

/-- H5: with less room, it returns false holding the octets that fit. -/
theorem createHeader_short (hdrSize : Nat) (h : Header) (m : CdrMessage) (hs : hdrSize < 20) :
    (createHeader hdrSize h m).1 = false ∧
    (createHeader hdrSize h m).2.buffer = (headerBytes h).take hdrSize := by
  have hl : (initMsg m hdrSize).wPos + (headerBytes h).length > (initMsg m hdrSize).maxSize := by
    simp [initMsg, CdrMessage.wPos, headerBytes, rtpsMagic]; omega
  unfold createHeader catchToBool
  rw [addOctets_overflow _ _ (by simp [initMsg, CdrMessage.wPos]) hl]
  simp [initMsg, CdrMessage.wPos]

/-- H6: the header octets are the same for both endiannesses. -/
theorem createHeader_endian_free (hdrSize : Nat) (h : Header) (m : CdrMessage) :
    (createHeader hdrSize h m).2.buffer =
      (createHeader hdrSize h { m with endian := .big }).2.buffer := by
  by_cases hs : 20 ≤ hdrSize
  · rw [createHeader_ok_buffer _ _ _ hs, createHeader_ok_buffer _ _ _ hs]
  · rw [(createHeader_short _ _ _ (by omega)).2, (createHeader_short _ _ _ (by omega)).2]

-- § Flags octet

/-- `BIT(i)`. -/
def bit (i : Nat) : UInt8 := (1 : UInt8) <<< i.toUInt8

def ofBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
  (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
  (if b6 then 64 else 0) ||| (if b7 then 128 else 0)

/-- The packed flags octet. -/
def flagsByte (f : Fin 8 → Bool) : UInt8 := ofBits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

/-- Reading bit `i` of an octet. -/
def bitAt (x : UInt8) (i : Nat) : Bool := ((x >>> i.toUInt8) &&& 1) != 0

/-- H9 (finite core): bit i of the packed octet is the i-th of eight booleans. -/
theorem ofBits_bitAt : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ i : Fin 8,
    bitAt (ofBits b0 b1 b2 b3 b4 b5 b6 b7) i.val =
      [b0, b1, b2, b3, b4, b5, b6, b7][i.val]'(by simp) := by
  decide

/-- H9: bit i of the flags octet is `flags[i]`. -/
theorem flagsByte_bitAt (f : Fin 8 → Bool) (i : Fin 8) : bitAt (flagsByte f) i.val = f i := by
  rw [flagsByte, ofBits_bitAt]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl

/-- H9: the flags octet determines all eight flags. -/
theorem flagsByte_injective (f g : Fin 8 → Bool) (h : flagsByte f = flagsByte g) : f = g := by
  funext i; rw [← flagsByte_bitAt f i, ← flagsByte_bitAt g i, h]

/-- The intended loop: `for i = 7 … 0: if (flags[i]) flags_octet |= BIT(i)`. -/
def flagsLoop (f : Fin 8 → Bool) : UInt8 :=
  [7, 6, 5, 4, 3, 2, 1, 0].foldl
    (fun acc (i : Fin 8) => if f i then acc ||| bit i.val else acc) 0

/-- H10 (finite core): the descending OR loop packs eight booleans like `ofBits`. -/
theorem flagsLoop_ofBits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    flagsLoop (fun i => [b0, b1, b2, b3, b4, b5, b6, b7][i.val]'(by simp)) =
      ofBits b0 b1 b2 b3 b4 b5 b6 b7 := by
  decide

/-- H10: OR-ing `BIT(i)` from 7 down to 0 yields the packed flags octet. -/
theorem flagsLoop_eq (f : Fin 8 → Bool) : flagsLoop f = flagsByte f := by
  have hf : f = (fun i => [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7][i.val]'(by simp)) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl
  rw [hf, flagsLoop_ofBits]; rfl

/-- H11: the guard `i >= 0` of an unsigned 32-bit `i` is never false. -/
theorem source_loop_guard_always_true (i : UInt32) : decide (i ≥ 0) = true := by
  simp [UInt32.zero_le]

/-- H11: decrementing past 0 wraps to 4294967295, which indexes outside `flags[8]`. -/
theorem source_loop_wraps_out_of_bounds :
    ((0 : UInt32) - 1).toNat = 4294967295 ∧ ¬ (((0 : UInt32) - 1).toNat < 8) := by
  decide

-- § Submessage header

structure SubmessageHeader where
  /-- the `SubmessageKind` value, as written by `addOctet` -/
  id : UInt8
  submessageLength : UInt16
  flags : Fin 8 → Bool

def submessageHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    List UInt8 :=
  [sh.id, flagsByte sh.flags] ++ ushortBytes e size

/-- `createSubmessageHeader(msg, SubMH, submsgsize)` with the intended flag loop. -/
def createSubmessageHeader (subHdrSize : Nat) (sh : SubmessageHeader) (size : UInt16)
    (m : CdrMessage) : Bool × CdrMessage :=
  catchToBool (Op.seq (addOctets [sh.id, flagsLoop sh.flags]) (addUshort size)
    (initMsg m subHdrSize))

/-- Base: a ushort is two octets in either byte order. -/
theorem ushortBytes_length (e : Endianness) (u : UInt16) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> rfl

/-- H7 + H8 + H12: with room for 4 octets it succeeds with id, flags octet, size. -/
theorem createSubmessageHeader_ok (subHdrSize : Nat) (sh : SubmessageHeader) (size : UInt16)
    (m : CdrMessage) (hs : 4 ≤ subHdrSize) :
    createSubmessageHeader subHdrSize sh size m =
      (true, { initMsg m subHdrSize with buffer := submessageHeaderBytes m.endian sh size }) := by
  unfold createSubmessageHeader catchToBool Op.seq
  rw [addOctets_ok _ _ (by simp [initMsg, CdrMessage.wPos]; omega),
    addData_ok _ _ (by simp [initMsg, CdrMessage.wPos]; omega)]
  dsimp only
  rw [addUshort_ok _ _ (by simp [initMsg, CdrMessage.wPos]; omega),
    addData_ok _ _ (by simp [initMsg, CdrMessage.wPos, ushortBytes_length]; omega)]
  simp [initMsg, submessageHeaderBytes, flagsLoop_eq]

/-- H7: the submessage header keeps the message endianness and is sized
`RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`. -/
theorem createSubmessageHeader_frame (subHdrSize : Nat) (sh : SubmessageHeader)
    (size : UInt16) (m : CdrMessage) (hs : 4 ≤ subHdrSize) :
    (createSubmessageHeader subHdrSize sh size m).2.endian = m.endian ∧
    (createSubmessageHeader subHdrSize sh size m).2.maxSize = subHdrSize := by
  rw [createSubmessageHeader_ok _ _ _ _ hs]; exact ⟨rfl, rfl⟩

/-- H8: the size field is the last two octets, in the message's byte order. -/
theorem submessageHeaderBytes_size (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    (submessageHeaderBytes e sh size).drop 2 = ushortBytes e size ∧
    (submessageHeaderBytes e sh size).take 2 = [sh.id, flagsByte sh.flags] := by
  simp [submessageHeaderBytes]

/-- H12: `createSubmessageHeader` returns true exactly when there is room for 4 octets. -/
theorem createSubmessageHeader_true_iff (subHdrSize : Nat) (sh : SubmessageHeader)
    (size : UInt16) (m : CdrMessage) :
    (createSubmessageHeader subHdrSize sh size m).1 = true ↔ 4 ≤ subHdrSize := by
  constructor
  · intro ht
    refine Nat.le_of_not_lt fun hlt => ?_
    revert ht
    unfold createSubmessageHeader catchToBool Op.seq
    by_cases h2 : 2 ≤ subHdrSize
    · rw [addOctets_ok _ _ (by simp [initMsg, CdrMessage.wPos]; omega),
        addData_ok _ _ (by simp [initMsg, CdrMessage.wPos]; omega)]
      dsimp only
      rw [addUshort_overflow_err _ _ (by simp [initMsg, CdrMessage.wPos]; omega)]
      simp
    · rw [addOctets_overflow _ _ (by simp [initMsg, CdrMessage.wPos])
        (by simp [initMsg, CdrMessage.wPos]; omega)]
      simp
  · intro hs; rw [createSubmessageHeader_ok _ _ _ _ hs]

/-- H13: `SubMH->submessageLength` has no influence; only `submsgsize` is written. -/
theorem createSubmessageHeader_ignores_length (subHdrSize : Nat) (sh : SubmessageHeader)
    (len : UInt16) (size : UInt16) (m : CdrMessage) :
    createSubmessageHeader subHdrSize { sh with submessageLength := len } size m =
      createSubmessageHeader subHdrSize sh size m := rfl

end MoonDDS.Theory.RtpsHeaderEncoding



## FILE: /mnt/user-data/outputs/DataSubmessageEncoding.lean
/-!
# MODULE: data_submessage_encoding
SOURCES: src/cpp/submessages/DataSubMessage.hpp, src/cpp/CDRMessageCreator.cpp, include/eprosimartps/CDRMessageCreator.h, include/eprosimartps/rtps_messages.h
Serialization of an RTPS DATA submessage (`createSubmessageData`) and of a complete DATA
message, header plus submessage (`createMessageData`), as written at this commit, together
with the intended layout and the consequences of the size constants actually used.

## Source semantics
D1. The DATA body is built in a separate message initialised to `RTPSMESSAGE_MAX_SIZE`
    whose endianness is BIGEND when `flags[0]` is set and LITTLEEND otherwise.
D2. The body starts with a ushort 0 (extra flags), the ushort
    `RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG`, the reader id and the writer id: 12 octets.
D3. When `flags[1]` is set, each inline-QoS parameter follows in order, then `PID_SENTINEL`
    and 0 as ushorts; otherwise no QoS octets are written.
D4. When `flags[2]` or `flags[3]` is set, the serialized payload follows (`length` octets),
    reversed when the body endianness is not `DEFAULT_ENDIAN`; otherwise no payload octets.
D5. Every part of the body is written in the body's endianness.
D6. If the body does not fit, the overflow is caught: `createSubmessageData` returns false
    and leaves its target message untouched.
D7. Otherwise it writes the submessage header (sized by the body's `w_pos`) into the target
    message and then appends the body; a throw from that append is not caught.
D8. `w_pos` is passed as an `unsigned short`, so the size field is the body length modulo
    65536.
D9. Since writing the submessage header shrinks the target to
    `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE`, the append throws `ERR_CDRMESSAGE_BUFFER_FULL`
    whenever that size is below 4 + body length — always, for the RTPS value 4 — and the
    target keeps only the four submessage-header octets.
D10. If the size constants were large enough, the target would hold exactly the submessage
     header followed by the body.
D11. `createMessageData` writes the header built from the default `Header_t` with the given
     GUID gp, builds the submessage in a fresh local message, appends it, and returns
     false if anything throws.
D12. In `createMessageData` the local message is fresh, hence big-endian, so the submessage
     header is written big-endian whatever `flags[0]` says.
D13. With `RTPSMESSAGE_HEADER_SIZE ≥ 20` and the RTPS submessage-header size 4, a body that
     fits makes `createMessageData` return false, leaving only the 20 header octets.
D14. A body that does not fit makes `createMessageData` return true with only the 20 header
     octets: the DATA submessage is silently dropped.
D15. If all size constants were large enough, `createMessageData` would return true with
     header, submessage header and body, in that order.

## Form template identifiers
createSubmessageData → createSubmessageData; createMessageData → createMessageData;
DataSubM_t → DataSubmessage; SubmessageHeader_t → SubmessageHeader; inlineQos → inlineQos;
serializedPayload → payload; RTPSMESSAGE_MAX_SIZE → Sizes.maxMsg;
RTPSMESSAGE_HEADER_SIZE → Sizes.hdr; RTPSMESSAGE_SUBMESSAGEHEADER_SIZE → Sizes.subHdr;
RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG → Sizes.octetsToInlineQos;
PID_SENTINEL → Sizes.pidSentinel; body message → bodyStart / bodyOps / bodyBytes;
flags[0] → bodyEndian; `try/catch(int)` → CallResult.thrown / ret; byte writers, Exact
(write-or-throw contract) → restated from cdr_message_buffer under the same names.
-/

namespace MoonDDS.Theory.DataSubmessageEncoding

-- § Restated base (identical to cdr_message_buffer)

inductive Endianness where
  | big
  | little
deriving DecidableEq, Repr

inductive CdrError where
  | bufferFull
deriving DecidableEq, Repr

structure CdrMessage where
  buffer : List UInt8
  maxSize : Nat
  endian : Endianness
  allocated : Bool
deriving DecidableEq, Repr

def CdrMessage.wPos (m : CdrMessage) : Nat := m.buffer.length

def CdrMessage.fresh (maxMsg : Nat) : CdrMessage :=
  { buffer := [], maxSize := maxMsg, endian := .big, allocated := false }

structure Outcome where
  msg : CdrMessage
  err : Option CdrError
deriving DecidableEq, Repr

abbrev Op := CdrMessage → Outcome

def Op.ok : Op := fun m => ⟨m, none⟩

def Op.seq (a b : Op) : Op := fun m =>
  match a m with
  | ⟨m', some e⟩ => ⟨m', some e⟩
  | ⟨m', none⟩ => b m'

def defaultEndian : Endianness := .little

def initMsg (m : CdrMessage) (size : Nat) : CdrMessage :=
  { buffer := [], maxSize := size, endian := m.endian, allocated := true }

def addData (bytes : List UInt8) : Op := fun m =>
  if m.wPos + bytes.length > m.maxSize then ⟨m, some .bufferFull⟩
  else ⟨{ m with buffer := m.buffer ++ bytes }, none⟩

def addDataReversed (bytes : List UInt8) : Op := fun m =>
  if m.wPos + bytes.length > m.maxSize then ⟨m, some .bufferFull⟩
  else ⟨{ m with buffer := m.buffer ++ bytes.reverse }, none⟩

def addOctet (o : UInt8) : Op := addData [o]

def addOctets : List UInt8 → Op
  | [] => Op.ok
  | o :: os => Op.seq (addOctet o) (addOctets os)

def ushortLo (u : UInt16) : UInt8 := u.toUInt8
def ushortHi (u : UInt16) : UInt8 := (u >>> 8).toUInt8

def ushortBytes (e : Endianness) (u : UInt16) : List UInt8 :=
  if e = defaultEndian then [ushortLo u, ushortHi u] else [ushortHi u, ushortLo u]

def addUshort (u : UInt16) : Op := fun m =>
  if m.endian = defaultEndian then addData [ushortLo u, ushortHi u] m
  else Op.seq (addData [ushortHi u]) (addData [ushortLo u]) m

structure EntityId where
  key0 : UInt8
  key1 : UInt8
  key2 : UInt8
  kind : UInt8
deriving DecidableEq, Repr

def entityIdBytes (e : Endianness) (id : EntityId) : List UInt8 :=
  if e = .big then [id.key0, id.key1, id.key2, id.kind]
  else [id.kind, id.key2, id.key1, id.key0]

def addEntityId (id : EntityId) : Op := fun m => addOctets (entityIdBytes m.endian id) m

structure Parameter where
  pid : UInt16
  length : UInt16
  value : List UInt8
deriving DecidableEq, Repr

def Parameter.payload (p : Parameter) : List UInt8 := p.value.take p.length.toNat

def addParameter (p : Parameter) : Op :=
  Op.seq (addUshort p.pid) <| Op.seq (addUshort p.length) fun m =>
    if m.endian = defaultEndian then addData p.payload m
    else addDataReversed p.payload m

def parameterBytes (e : Endianness) (p : Parameter) : List UInt8 :=
  ushortBytes e p.pid ++ (ushortBytes e p.length ++
    (if e = defaultEndian then p.payload else p.payload.reverse))

def appendMsg (second : CdrMessage) : Op := addData second.buffer

-- § Write-or-throw contract

/-- `o` appends `f endian` when it fits. -/
def Writes (o : Op) (f : Endianness → List UInt8) : Prop :=
  ∀ m : CdrMessage, m.wPos + (f m.endian).length ≤ m.maxSize →
    o m = ⟨{ m with buffer := m.buffer ++ f m.endian }, none⟩

/-- `o` throws when `f endian` does not fit. -/
def Fails (o : Op) (f : Endianness → List UInt8) : Prop :=
  ∀ m : CdrMessage, m.wPos ≤ m.maxSize → m.wPos + (f m.endian).length > m.maxSize →
    (o m).err = some .bufferFull

def Exact (o : Op) (f : Endianness → List UInt8) : Prop := Writes o f ∧ Fails o f

/-- Base: `addData` writes its bytes or throws (cdr_message_buffer S5/S6). -/
theorem exact_addData (bytes : List UInt8) : Exact (addData bytes) (fun _ => bytes) := by
  constructor
  · intro m h; simp [addData, Nat.not_lt.mpr h]
  · intro m _ h; simp [addData, h]

/-- Base: the empty statement writes nothing and never throws. -/
theorem exact_ok : Exact Op.ok (fun _ => []) := by
  constructor
  · intro m _; simp [Op.ok]
  · intro m hle h; simp at h; omega

/-- Base: C++ sequencing of two write-or-throw statements writes the concatenation. -/
theorem exact_seq {a b : Op} {f g : Endianness → List UInt8} (ha : Exact a f)
    (hb : Exact b g) : Exact (Op.seq a b) (fun e => f e ++ g e) := by
  constructor
  · intro m h
    have h1 : m.wPos + (f m.endian).length ≤ m.maxSize := by simp at h; omega
    simp only [Op.seq, ha.1 m h1]
    have h2 : ({ m with buffer := m.buffer ++ f m.endian } : CdrMessage).wPos +
        (g ({ m with buffer := m.buffer ++ f m.endian } : CdrMessage).endian).length ≤
        ({ m with buffer := m.buffer ++ f m.endian } : CdrMessage).maxSize := by
      simp [CdrMessage.wPos] at h ⊢; omega
    rw [hb.1 _ h2]; simp
  · intro m hle h
    by_cases h1 : m.wPos + (f m.endian).length ≤ m.maxSize
    · simp only [Op.seq, ha.1 m h1]
      exact hb.2 _ (by simp [CdrMessage.wPos] at h1 ⊢; omega)
        (by simp [CdrMessage.wPos] at h ⊢; omega)
    · have hf := ha.2 m hle (by omega)
      unfold Op.seq
      rcases hA : a m with ⟨m', e'⟩
      rw [hA] at hf
      cases e' with
      | none => simp at hf
      | some e => simp_all

/-- Base: a writer that branches on `msg_endian` writes the branch for that endianness. -/
theorem exact_byEndian (o : Endianness → Op) (f : Endianness → Endianness → List UInt8)
    (h : ∀ e, Exact (o e) (f e)) : Exact (fun m => o m.endian m) (fun e => f e e) :=
  ⟨fun m hm => (h m.endian).1 m hm, fun m hle hm => (h m.endian).2 m hle hm⟩

/-- Base: the contract only depends on the bytes produced, pointwise. -/
theorem exact_congr {o : Op} {f g : Endianness → List UInt8} (h : Exact o f)
    (hfg : ∀ e, f e = g e) : Exact o g := by
  have : f = g := funext hfg
  subst this; exact h

/-- Base: `addDataReversed` writes the reversed bytes or throws (cdr_message_buffer S8). -/
theorem exact_addDataReversed (bytes : List UInt8) :
    Exact (addDataReversed bytes) (fun _ => bytes.reverse) := by
  have : addDataReversed bytes = addData bytes.reverse := by
    funext m; simp [addDataReversed, addData]
  rw [this]; exact exact_addData _

/-- Base: a run of `addOctet` writes the octets or throws (cdr_message_buffer S10). -/
theorem exact_addOctets (bytes : List UInt8) : Exact (addOctets bytes) (fun _ => bytes) := by
  induction bytes with
  | nil => exact exact_ok
  | cons o os ih => exact exact_congr (exact_seq (exact_addData [o]) ih) (fun _ => rfl)

/-- Base: `addUshort` writes `ushortBytes` or throws (cdr_message_buffer S11/S12). -/
theorem exact_addUshort (u : UInt16) : Exact (addUshort u) (fun e => ushortBytes e u) := by
  have hb : ∀ e, Exact (if e = defaultEndian then addData [ushortLo u, ushortHi u]
      else Op.seq (addData [ushortHi u]) (addData [ushortLo u]))
      (fun _ => ushortBytes e u) := by
    intro e
    by_cases he : e = defaultEndian
    · simp only [he, ↓reduceIte, ushortBytes]; exact exact_addData _
    · simp only [he, ↓reduceIte, ushortBytes]
      exact exact_seq (exact_addData _) (exact_addData _)
  have := exact_byEndian _ _ hb
  refine exact_congr ?_ (fun _ => rfl)
  have heq : addUshort u = fun m => (if m.endian = defaultEndian then
      addData [ushortLo u, ushortHi u] else
      Op.seq (addData [ushortHi u]) (addData [ushortLo u])) m := by
    funext m; unfold addUshort; split <;> rfl
  rw [heq]; exact this

/-- Base: `addEntityId` writes its endian-dependent layout or throws (cdr_message_buffer S13). -/
theorem exact_addEntityId (id : EntityId) :
    Exact (addEntityId id) (fun e => entityIdBytes e id) :=
  exact_byEndian (fun e => addOctets (entityIdBytes e id)) (fun e _ => entityIdBytes e id)
    (fun _ => exact_addOctets _)

/-- Base: `addParameter` writes id, length, value or throws (cdr_message_buffer S14). -/
theorem exact_addParameter (p : Parameter) :
    Exact (addParameter p) (fun e => parameterBytes e p) := by
  have hv : Exact (fun m => if m.endian = defaultEndian then addData p.payload m
      else addDataReversed p.payload m)
      (fun e => if e = defaultEndian then p.payload else p.payload.reverse) := by
    have := exact_byEndian (fun e => if e = defaultEndian then addData p.payload
        else addDataReversed p.payload)
      (fun e _ => if e = defaultEndian then p.payload else p.payload.reverse)
      (by
        intro e; by_cases he : e = defaultEndian
        · simp only [he, ↓reduceIte]; exact exact_addData _
        · simp only [he, ↓reduceIte]; exact exact_addDataReversed _)
    refine exact_congr ?_ (fun _ => rfl)
    have heq : (fun m => if m.endian = defaultEndian then addData p.payload m
        else addDataReversed p.payload m) = fun m => (if m.endian = defaultEndian
          then addData p.payload else addDataReversed p.payload) m := by
      funext m; split <;> rfl
    rw [heq]; exact this
  exact exact_seq (exact_addUshort _) (exact_seq (exact_addUshort _) hv)

/-- Base: a ushort is two octets in either byte order. -/
theorem ushortBytes_length (e : Endianness) (u : UInt16) : (ushortBytes e u).length = 2 := by
  unfold ushortBytes; split <;> rfl

/-- Base: an entity id is four octets in either byte order. -/
theorem entityIdBytes_length (e : Endianness) (id : EntityId) :
    (entityIdBytes e id).length = 4 := by
  unfold entityIdBytes; split <;> rfl

-- § Message and submessage headers (restated from rtps_header_encoding)

structure Header where
  versionMajor : UInt8
  versionMinor : UInt8
  vendorId : UInt8 × UInt8
  guidPrefix : Fin 12 → UInt8

/-- `PROTOCOLVERSION`, `VENDORID_UNKNOWN`, `GUIDPREFIX_UNKNOWN` from `rtps_common.h`. -/
structure HeaderDefaults where
  versionMajor : UInt8
  versionMinor : UInt8
  vendorIdUnknown : UInt8 × UInt8
  guidPrefixUnknown : Fin 12 → UInt8

def rtpsMagic : List UInt8 := [0x52, 0x54, 0x50, 0x53]

def headerBytes (h : Header) : List UInt8 :=
  rtpsMagic ++ [h.versionMajor, h.versionMinor, h.vendorId.1, h.vendorId.2] ++
    List.ofFn h.guidPrefix

/-- Base: the RTPS header is twenty octets (rtps_header_encoding H2). -/
theorem headerBytes_length (h : Header) : (headerBytes h).length = 20 := by
  simp [headerBytes, rtpsMagic]

def catchToBool (o : Outcome) : Bool × CdrMessage := (o.err.isNone, o.msg)

def createHeader (hdrSize : Nat) (h : Header) (m : CdrMessage) : Bool × CdrMessage :=
  catchToBool (addOctets (headerBytes h) (initMsg m hdrSize))

/-- Base: `createHeader` with room for 20 octets (rtps_header_encoding H4). -/
theorem createHeader_ok (hdrSize : Nat) (h : Header) (m : CdrMessage) (hs : 20 ≤ hdrSize) :
    createHeader hdrSize h m = (true, { initMsg m hdrSize with buffer := headerBytes h }) := by
  unfold createHeader catchToBool
  rw [(exact_addOctets _).1 _ (by simp [initMsg, CdrMessage.wPos, headerBytes_length]; omega)]
  simp [initMsg]

def ofBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : UInt8 :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
  (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
  (if b6 then 64 else 0) ||| (if b7 then 128 else 0)

/-- The packed flags octet (the intended flag loop, see rtps_header_encoding H10/H11). -/
def flagsByte (f : Fin 8 → Bool) : UInt8 := ofBits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

structure SubmessageHeader where
  id : UInt8
  submessageLength : UInt16
  flags : Fin 8 → Bool

def submessageHeaderBytes (e : Endianness) (sh : SubmessageHeader) (size : UInt16) :
    List UInt8 :=
  [sh.id, flagsByte sh.flags] ++ ushortBytes e size

def createSubmessageHeader (subHdrSize : Nat) (sh : SubmessageHeader) (size : UInt16)
    (m : CdrMessage) : Bool × CdrMessage :=
  catchToBool (Op.seq (addOctets [sh.id, flagsByte sh.flags]) (addUshort size)
    (initMsg m subHdrSize))

/-- Base: `createSubmessageHeader` with room for 4 octets (rtps_header_encoding H12). -/
theorem createSubmessageHeader_ok (subHdrSize : Nat) (sh : SubmessageHeader) (size : UInt16)
    (m : CdrMessage) (hs : 4 ≤ subHdrSize) :
    createSubmessageHeader subHdrSize sh size m =
      (true, { initMsg m subHdrSize with buffer := submessageHeaderBytes m.endian sh size }) := by
  unfold createSubmessageHeader catchToBool
  rw [(exact_seq (exact_addOctets _) (exact_addUshort size)).1 _
    (by simp [initMsg, CdrMessage.wPos, ushortBytes_length]; omega)]
  simp [initMsg, submessageHeaderBytes]

-- § DATA body

/-- Size constants of `rtps_common.h` used by this module. -/
structure Sizes where
  maxMsg : Nat
  hdr : Nat
  subHdr : Nat
  octetsToInlineQos : UInt16
  pidSentinel : UInt16

structure SerializedPayload where
  length : UInt16
  data : List UInt8
deriving DecidableEq, Repr

def SerializedPayload.bytes (p : SerializedPayload) : List UInt8 := p.data.take p.length.toNat

structure DataSubmessage where
  header : SubmessageHeader
  readerId : EntityId
  writerId : EntityId
  inlineQos : List Parameter
  payload : SerializedPayload

/-- `submsg->msg_endian = flags[0] ? BIGEND : LITTLEEND`. -/
def bodyEndian (d : DataSubmessage) : Endianness := if d.header.flags 0 then .big else .little

/-- `new CDRMessage_t(); initCDRMsg(submsg); submsg->msg_endian = …`. -/
def bodyStart (K : Sizes) (d : DataSubmessage) : CdrMessage :=
  { initMsg (CdrMessage.fresh K.maxMsg) K.maxMsg with endian := bodyEndian d }

def addParams : List Parameter → Op
  | [] => Op.ok
  | p :: ps => Op.seq (addParameter p) (addParams ps)

def paramsBytes (e : Endianness) : List Parameter → List UInt8
  | [] => []
  | p :: ps => parameterBytes e p ++ paramsBytes e ps

def qosOps (K : Sizes) (d : DataSubmessage) : Op :=
  if d.header.flags 1 then
    Op.seq (addParams d.inlineQos) (Op.seq (addUshort K.pidSentinel) (addUshort 0))
  else Op.ok

def qosBytes (K : Sizes) (d : DataSubmessage) (e : Endianness) : List UInt8 :=
  if d.header.flags 1 then
    paramsBytes e d.inlineQos ++ (ushortBytes e K.pidSentinel ++ ushortBytes e 0)
  else []

def payloadOps (d : DataSubmessage) : Op :=
  if d.header.flags 2 || d.header.flags 3 then
    fun m => if m.endian = defaultEndian then addData d.payload.bytes m
      else addDataReversed d.payload.bytes m
  else Op.ok

def payloadBytes (d : DataSubmessage) (e : Endianness) : List UInt8 :=
  if d.header.flags 2 || d.header.flags 3 then
    (if e = defaultEndian then d.payload.bytes else d.payload.bytes.reverse)
  else []

def bodyOps (K : Sizes) (d : DataSubmessage) : Op :=
  Op.seq (addUshort 0) <| Op.seq (addUshort K.octetsToInlineQos) <|
    Op.seq (addEntityId d.readerId) <| Op.seq (addEntityId d.writerId) <|
      Op.seq (qosOps K d) (payloadOps d)

def bodyBytes (K : Sizes) (d : DataSubmessage) (e : Endianness) : List UInt8 :=
  ushortBytes e 0 ++ (ushortBytes e K.octetsToInlineQos ++ (entityIdBytes e d.readerId ++
    (entityIdBytes e d.writerId ++ (qosBytes K d e ++ payloadBytes d e))))

/-- D3: the inline-QoS loop writes every parameter in list order, or throws. -/
theorem exact_addParams (ps : List Parameter) :
    Exact (addParams ps) (fun e => paramsBytes e ps) := by
  induction ps with
  | nil => exact exact_ok
  | cons p ps ih => exact exact_seq (exact_addParameter p) ih

/-- D3: the inline-QoS block writes `qosBytes`, or throws. -/
theorem exact_qosOps (K : Sizes) (d : DataSubmessage) : Exact (qosOps K d) (qosBytes K d) := by
  unfold qosOps qosBytes
  split
  · exact exact_seq (exact_addParams _) (exact_seq (exact_addUshort _) (exact_addUshort _))
  · exact exact_ok

/-- D4: the payload block writes `payloadBytes`, or throws. -/
theorem exact_payloadOps (d : DataSubmessage) : Exact (payloadOps d) (payloadBytes d) := by
  unfold payloadOps payloadBytes
  split
  · have := exact_byEndian (fun e => if e = defaultEndian then addData d.payload.bytes
        else addDataReversed d.payload.bytes)
      (fun e _ => if e = defaultEndian then d.payload.bytes else d.payload.bytes.reverse)
      (by
        intro e; by_cases he : e = defaultEndian
        · simp only [he, ↓reduceIte]; exact exact_addData _
        · simp only [he, ↓reduceIte]; exact exact_addDataReversed _)
    have heq : (fun m => if m.endian = defaultEndian then addData d.payload.bytes m
        else addDataReversed d.payload.bytes m) = fun m => (if m.endian = defaultEndian
          then addData d.payload.bytes else addDataReversed d.payload.bytes) m := by
      funext m; split <;> rfl
    rw [heq]; exact this
  · exact exact_ok

/-- D2–D5: the whole body writes `bodyBytes` in the body endianness, or throws. -/
theorem exact_bodyOps (K : Sizes) (d : DataSubmessage) : Exact (bodyOps K d) (bodyBytes K d) :=
  exact_seq (exact_addUshort _) <| exact_seq (exact_addUshort _) <|
    exact_seq (exact_addEntityId _) <| exact_seq (exact_addEntityId _) <|
      exact_seq (exact_qosOps K d) (exact_payloadOps d)

/-- D1: the body is a fresh `RTPSMESSAGE_MAX_SIZE` buffer, big-endian iff `flags[0]`. -/
theorem bodyStart_spec (K : Sizes) (d : DataSubmessage) :
    (bodyStart K d).wPos = 0 ∧ (bodyStart K d).maxSize = K.maxMsg ∧
    (bodyStart K d).endian = (if d.header.flags 0 then .big else .little) :=
  ⟨rfl, rfl, rfl⟩

/-- D2: the first twelve body octets are extra flags, octets-to-inline-QoS, reader, writer. -/
theorem bodyBytes_gp (K : Sizes) (d : DataSubmessage) (e : Endianness) :
    (bodyBytes K d e).take 12 = ushortBytes e 0 ++ ushortBytes e K.octetsToInlineQos ++
      entityIdBytes e d.readerId ++ entityIdBytes e d.writerId := by
  have h1 := ushortBytes_length e 0
  have h2 := ushortBytes_length e K.octetsToInlineQos
  have h3 := entityIdBytes_length e d.readerId
  have h4 := entityIdBytes_length e d.writerId
  have hsplit : bodyBytes K d e = (ushortBytes e 0 ++ ushortBytes e K.octetsToInlineQos ++
      entityIdBytes e d.readerId ++ entityIdBytes e d.writerId) ++
      (qosBytes K d e ++ payloadBytes d e) := by simp [bodyBytes]
  rw [hsplit, List.take_left' (by simp [h1, h2, h3, h4])]

/-- D2: the body is therefore at least twelve octets long. -/
theorem bodyBytes_length_ge (K : Sizes) (d : DataSubmessage) (e : Endianness) :
    12 ≤ (bodyBytes K d e).length := by
  simp [bodyBytes, ushortBytes_length, entityIdBytes_length]; omega

/-- D3: with `flags[1]`, the parameters then `PID_SENTINEL`, 0 follow the fixed part. -/
theorem qosBytes_present (K : Sizes) (d : DataSubmessage) (e : Endianness)
    (h : d.header.flags 1 = true) :
    qosBytes K d e = paramsBytes e d.inlineQos ++ ushortBytes e K.pidSentinel ++
      ushortBytes e 0 := by
  simp [qosBytes, h]

/-- D3: parameters keep their order: the QoS octets are the concatenation in list order. -/
theorem paramsBytes_append (e : Endianness) (ps qs : List Parameter) :
    paramsBytes e (ps ++ qs) = paramsBytes e ps ++ paramsBytes e qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [paramsBytes, ih]

/-- D3: without `flags[1]`, no QoS octets. -/
theorem qosBytes_absent (K : Sizes) (d : DataSubmessage) (e : Endianness)
    (h : d.header.flags 1 = false) : qosBytes K d e = [] := by
  simp [qosBytes, h]

/-- D4: with `flags[2]` or `flags[3]`, the payload follows, reversed for non-default order. -/
theorem payloadBytes_present (d : DataSubmessage) (e : Endianness)
    (h : (d.header.flags 2 || d.header.flags 3) = true) :
    payloadBytes d e =
      (if e = defaultEndian then d.payload.bytes else d.payload.bytes.reverse) := by
  simp only [payloadBytes, h, ↓reduceIte]

/-- D4: the payload contributes `length` octets when the data buffer is that long. -/
theorem payload_bytes_length (p : SerializedPayload) (h : p.length.toNat ≤ p.data.length) :
    p.bytes.length = p.length.toNat := by
  simp [SerializedPayload.bytes]; omega

/-- D4: without `flags[2]` and `flags[3]`, no payload octets. -/
theorem payloadBytes_absent (d : DataSubmessage) (e : Endianness)
    (h : (d.header.flags 2 || d.header.flags 3) = false) : payloadBytes d e = [] := by
  simp [payloadBytes, h]

/-- D5: when it fits, building the body yields exactly `bodyBytes` in the body endianness. -/
theorem bodyOps_ok (K : Sizes) (d : DataSubmessage)
    (h : (bodyBytes K d (bodyEndian d)).length ≤ K.maxMsg) :
    bodyOps K d (bodyStart K d) =
      ⟨{ bodyStart K d with buffer := bodyBytes K d (bodyEndian d) }, none⟩ := by
  rw [(exact_bodyOps K d).1 _ (by simpa [bodyStart, initMsg, CdrMessage.wPos] using h)]
  rfl

-- § createSubmessageData

/-- The body length passed on as `submsgsize`. -/
def bodyLen (K : Sizes) (d : DataSubmessage) : Nat := (bodyBytes K d (bodyEndian d)).length

/-- The submessage-header octets for this body, in byte order `e`. -/
def subHeaderFor (e : Endianness) (K : Sizes) (d : DataSubmessage) : List UInt8 :=
  submessageHeaderBytes e d.header (bodyLen K d).toUInt16

/-- Outcome of a C++ call that returns a `bool` and may let an exception escape. -/
structure CallResult where
  msg : CdrMessage
  thrown : Option CdrError
  ret : Bool

/-- `createSubmessageData(msg, DataSubM)` at this commit. -/
def createSubmessageData (K : Sizes) (d : DataSubmessage) (m : CdrMessage) : CallResult :=
  let body := bodyOps K d (bodyStart K d)
  match body.err with
  | some _ => ⟨m, none, false⟩
  | none =>
    let m1 := (createSubmessageHeader K.subHdr d.header body.msg.wPos.toUInt16 m).2
    let o := appendMsg body.msg m1
    ⟨o.msg, o.err, true⟩

/-- D6: a body that does not fit makes it return false with the target untouched. -/
theorem createSubmessageData_body_overflow (K : Sizes) (d : DataSubmessage) (m : CdrMessage)
    (h : bodyLen K d > K.maxMsg) :
    createSubmessageData K d m = ⟨m, none, false⟩ := by
  have hf := (exact_bodyOps K d).2 (bodyStart K d)
    (by simp [bodyStart, initMsg, CdrMessage.wPos])
    (by simpa [bodyStart, initMsg, CdrMessage.wPos, bodyLen] using h)
  simp [createSubmessageData, hf]

/-- D7 + D10: with large enough constants, the target is submessage header then body. -/
theorem createSubmessageData_ok (K : Sizes) (d : DataSubmessage) (m : CdrMessage)
    (hb : bodyLen K d ≤ K.maxMsg) (hs : 4 + bodyLen K d ≤ K.subHdr) :
    createSubmessageData K d m =
      ⟨{ initMsg m K.subHdr with
          buffer := subHeaderFor m.endian K d ++ bodyBytes K d (bodyEndian d) }, none, true⟩ := by
  have hs' : 4 + (bodyBytes K d (bodyEndian d)).length ≤ K.subHdr := hs
  have hok : ¬ (4 + (bodyBytes K d (bodyEndian d)).length > K.subHdr) := by omega
  simp only [createSubmessageData, bodyOps_ok K d hb]
  simp [createSubmessageHeader_ok _ _ _ _ (show 4 ≤ K.subHdr by omega), appendMsg, addData, CdrMessage.wPos, initMsg,
    submessageHeaderBytes, ushortBytes_length, subHeaderFor, bodyLen, hok]

/-- D8: the size field carries the body length modulo 65536. -/
theorem size_field_mod (n : Nat) : n.toUInt16.toNat = n % 65536 := by
  simp [Nat.toUInt16]

/-- D9: whenever `RTPSMESSAGE_SUBMESSAGEHEADER_SIZE < 4 + body length`, the append throws
and only the submessage header remains. -/
theorem createSubmessageData_throws (K : Sizes) (d : DataSubmessage) (m : CdrMessage)
    (hb : bodyLen K d ≤ K.maxMsg) (h4 : 4 ≤ K.subHdr) (hs : K.subHdr < 4 + bodyLen K d) :
    createSubmessageData K d m =
      ⟨{ initMsg m K.subHdr with buffer := subHeaderFor m.endian K d },
        some .bufferFull, true⟩ := by
  have hl : (subHeaderFor m.endian K d).length = 4 := by
    simp [subHeaderFor, submessageHeaderBytes, ushortBytes_length]
  have hs' : K.subHdr < 4 + (bodyBytes K d (bodyEndian d)).length := hs
  simp only [createSubmessageData, bodyOps_ok K d hb]
  simp [createSubmessageHeader_ok _ _ _ _ h4, appendMsg, addData, CdrMessage.wPos, initMsg, submessageHeaderBytes, ushortBytes_length,
    subHeaderFor, bodyLen]
  have hbl : bodyLen K d = (bodyBytes K d (bodyEndian d)).length := rfl
  simp [hs']

/-- D9: with the RTPS value 4 the append always throws. -/
theorem createSubmessageData_throws_rtps (K : Sizes) (d : DataSubmessage) (m : CdrMessage)
    (hb : bodyLen K d ≤ K.maxMsg) (h4 : K.subHdr = 4) :
    (createSubmessageData K d m).thrown = some .bufferFull := by
  have := bodyBytes_length_ge K d (bodyEndian d)
  rw [createSubmessageData_throws K d m hb (by omega) (by simp [bodyLen]; omega)]

-- § createMessageData

def defaultHeaderWith (C : HeaderDefaults) (gp : Fin 12 → UInt8) : Header :=
  { versionMajor := C.versionMajor, versionMinor := C.versionMinor,
    vendorId := C.vendorIdUnknown, guidPrefix := gp }

/-- `createMessageData(msg, guidgp, DataSubM)` at this commit. -/
def createMessageData (K : Sizes) (C : HeaderDefaults) (gp : Fin 12 → UInt8)
    (d : DataSubmessage) (m : CdrMessage) : Bool × CdrMessage :=
  let m1 := (createHeader K.hdr (defaultHeaderWith C gp) m).2
  let r := createSubmessageData K d (CdrMessage.fresh K.maxMsg)
  match r.thrown with
  | some _ => (false, m1)
  | none =>
    let o := appendMsg r.msg m1
    (o.err.isNone, o.msg)

/-- D11: the header written is the default header with only the GUID gp replaced. -/
theorem defaultHeaderWith_spec (C : HeaderDefaults) (gp : Fin 12 → UInt8) :
    headerBytes (defaultHeaderWith C gp) =
      rtpsMagic ++ [C.versionMajor, C.versionMinor, C.vendorIdUnknown.1,
        C.vendorIdUnknown.2] ++ List.ofFn gp := rfl

/-- D12: the local submessage target is fresh, hence big-endian. -/
theorem local_target_big (K : Sizes) : (CdrMessage.fresh K.maxMsg).endian = .big := rfl

/-- D12 + D13: with the RTPS sizes and a fitting body, `createMessageData` returns false and
`msg` holds only the twenty header octets. -/
theorem createMessageData_false (K : Sizes) (C : HeaderDefaults) (gp : Fin 12 → UInt8)
    (d : DataSubmessage) (m : CdrMessage) (hh : 20 ≤ K.hdr)
    (hb : bodyLen K d ≤ K.maxMsg) (h4 : K.subHdr = 4) :
    createMessageData K C gp d m =
      (false, { initMsg m K.hdr with buffer := headerBytes (defaultHeaderWith C gp) }) := by
  have hge := bodyBytes_length_ge K d (bodyEndian d)
  simp only [createMessageData, createSubmessageData_throws K d _ hb (by omega)
    (by simp [bodyLen]; omega), createHeader_ok _ _ _ hh]

/-- D12: the submessage-header octets produced in that run use big-endian order. -/
theorem createMessageData_subheader_big (K : Sizes) (d : DataSubmessage)
    (hb : bodyLen K d ≤ K.maxMsg) (h4 : K.subHdr = 4) :
    (createSubmessageData K d (CdrMessage.fresh K.maxMsg)).msg.buffer = subHeaderFor .big K d := by
  have hge := bodyBytes_length_ge K d (bodyEndian d)
  rw [createSubmessageData_throws K d _ hb (by omega) (by simp [bodyLen]; omega)]
  rfl

/-- D14: a body that does not fit is dropped and `createMessageData` returns true. -/
theorem createMessageData_drops (K : Sizes) (C : HeaderDefaults) (gp : Fin 12 → UInt8)
    (d : DataSubmessage) (m : CdrMessage) (hh : 20 ≤ K.hdr) (hb : bodyLen K d > K.maxMsg) :
    createMessageData K C gp d m =
      (true, { initMsg m K.hdr with buffer := headerBytes (defaultHeaderWith C gp) }) := by
  simp only [createMessageData, createSubmessageData_body_overflow K d _ hb,
    createHeader_ok _ _ _ hh]
  have hle : 20 + 0 ≤ K.hdr := hh
  simp [appendMsg, addData, CdrMessage.fresh, CdrMessage.wPos, initMsg, headerBytes_length]
  simp [show ¬ K.hdr < 20 by omega]

/-- D15: with large enough constants the message is header, submessage header, body. -/
theorem createMessageData_intended (K : Sizes) (C : HeaderDefaults) (gp : Fin 12 → UInt8)
    (d : DataSubmessage) (m : CdrMessage) (hb : bodyLen K d ≤ K.maxMsg)
    (hs : 4 + bodyLen K d ≤ K.subHdr) (hh : 24 + bodyLen K d ≤ K.hdr) :
    createMessageData K C gp d m =
      (true, { initMsg m K.hdr with
        buffer := headerBytes (defaultHeaderWith C gp) ++
          (subHeaderFor .big K d ++ bodyBytes K d (bodyEndian d)) }) := by
  have hl : (subHeaderFor .big K d).length = 4 := by
    simp [subHeaderFor, submessageHeaderBytes, ushortBytes_length]
  simp only [createMessageData, createSubmessageData_ok K d _ hb hs,
    createHeader_ok _ _ _ (show 20 ≤ K.hdr by omega)]
  have hbl : bodyLen K d = (bodyBytes K d (bodyEndian d)).length := rfl
  have hfit : ¬ (20 + (4 + (bodyBytes K d (bodyEndian d)).length) > K.hdr) := by omega
  simp [appendMsg, addData, CdrMessage.wPos, initMsg, headerBytes_length]
  simp [CdrMessage.fresh, hl, show ¬ K.hdr < 20 + (4 + (bodyBytes K d (bodyEndian d)).length) by omega]

end MoonDDS.Theory.DataSubmessageEncoding




[LIGHT FILES — structure only, no LAYER 1a/1b]
  include/eprosimartps/rtps_all.h (43 lines)
  include/eprosimartps/rtps_error_codes.h (31 lines)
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
