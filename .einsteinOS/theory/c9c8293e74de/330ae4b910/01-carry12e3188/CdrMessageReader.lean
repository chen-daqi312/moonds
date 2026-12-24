/-!
# MODULE: cdr_message_reader
SOURCES: src/cpp/MessageReceiver.cpp, include/eprosimartps/MessageReceiver.h
The deserialization primitives of `MessageReceiver`: header magic check, entity id, raw and
reversed data, 16/32-bit integers, sequence numbers, octets and the inline parameter list.

## Source semantics
* Bounded reads fail (return false, position unchanged) when `pos + n >= max_size`; with the
  non-strict comparison the final n bytes of a message can never be read.
* `readData` copies n bytes from pos without a bound check and without advancing;
  `readDataReversed` copies them in reverse order.
* `readInt32`/`readUInt32`/`readInt16` copy in order when the message endianness equals the
  host endianness (DEFAULT_ENDIAN) and reversed otherwise: the value obtained is the bytes
  decoded in the message endianness, whatever the host; they advance by 4/4/2.
* `readEntityId` copies four octets verbatim and advances by 4.
* `readSequenceNumber` checks 8 bytes, then reads high (int32) and low (uint32): advance 8.
* `readOctet` reads one octet and advances by 1.
* `readParameterList` repeatedly reads an id; on PID_SENTINEL (0x0001) it skips the
  sentinel's 2-octet length and stops; otherwise reads a length, copies that many value
  octets, appends the parameter in order and skips the value.
* `extractHeader` checks the absolute octets 0..3 against 'R','T','P','S' and returns false on
  mismatch; otherwise returns true without filling the header.

## Form template identifiers
CDRMessage_t → RMsg; DEFAULT_ENDIAN → host (parameter); readData → readData;
readDataReversed → readDataReversed; readInt32 → readInt32; readUInt32 → readUInt32;
readInt16 → readInt16; readEntityId → readEntityId; readSequenceNumber → readSequenceNumber;
readOctet → readOctet; readParameterList → readParamList (with loop fuel);
Parameter_t → Param; PID_SENTINEL → pidSentinel; extractHeader → extractHeader.
-/

namespace MoonDDS.CdrMessageReader

-- § Encodings

/-- Endianness. -/
inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

/-- 16-bit decoding in an endianness. -/
def dec16 : Endian → List Nat → Nat
  | .big, [a, b] => a * 256 + b
  | .little, [a, b] => b * 256 + a
  | _, _ => 0

/-- 32-bit decoding in an endianness. -/
def dec32 : Endian → List Nat → Nat
  | .big, [a, b, c, d] => a * 16777216 + b * 65536 + c * 256 + d
  | .little, [a, b, c, d] => d * 16777216 + c * 65536 + b * 256 + a
  | _, _ => 0

/-- Decoding reversed bytes in one endianness equals decoding the bytes in the other. -/
theorem dec32_rev (a b c d : Nat) :
    dec32 .big [d, c, b, a] = dec32 .little [a, b, c, d] ∧
    dec32 .little [d, c, b, a] = dec32 .big [a, b, c, d] := by
  simp [dec32]

-- § Message view

/-- Incoming message: bytes, read position, max_size, endianness. -/
structure RMsg where
  buf : List Nat
  pos : Nat
  maxSize : Nat
  endian : Endian
  deriving DecidableEq, Repr

/-- Octet at an absolute index (0 past the end of the given bytes). -/
def byteAt (m : RMsg) (i : Nat) : Nat := m.buf.getD i 0

/-- `readData`: n octets from pos, no bound check, no advance. -/
def readData (m : RMsg) (n : Nat) : List Nat := (List.range n).map (fun i => byteAt m (m.pos + i))

/-- `readDataReversed`: the same octets in reverse order. -/
def readDataReversed (m : RMsg) (n : Nat) : List Nat := (readData m n).reverse

/-- readData always yields exactly n octets. -/
theorem readData_length (m : RMsg) (n : Nat) : (readData m n).length = n := by simp [readData]

/-- readData copies the octets starting at the current position in order. -/
theorem readData_four (m : RMsg) :
    readData m 4 = [byteAt m m.pos, byteAt m (m.pos + 1), byteAt m (m.pos + 2), byteAt m (m.pos + 3)] := by
  simp [readData, List.range_succ]

/-- readDataReversed copies the octets in reverse order. -/
theorem readDataReversed_four (m : RMsg) :
    readDataReversed m 4 =
      [byteAt m (m.pos + 3), byteAt m (m.pos + 2), byteAt m (m.pos + 1), byteAt m m.pos] := by
  simp [readDataReversed, readData_four]

/-- readData does not depend on max_size: it performs no bound check. -/
theorem readData_unbounded (m : RMsg) (n k : Nat) : readData { m with maxSize := k } n = readData m n := rfl

-- § Fixed-width reads

/-- `readOctet`. -/
def readOctet (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 1 ≥ m.maxSize then none else some (byteAt m m.pos, { m with pos := m.pos + 1 })

/-- `readEntityId`: four octets verbatim. -/
def readEntityId (m : RMsg) : Option (List Nat × RMsg) :=
  if m.pos + 4 ≥ m.maxSize then none else some (readData m 4, { m with pos := m.pos + 4 })

/-- `readInt32` with host endianness `host`. -/
def readInt32 (host : Endian) (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 4 ≥ m.maxSize then none
  else
    let raw := if m.endian = host then readData m 4 else readDataReversed m 4
    some (dec32 host raw, { m with pos := m.pos + 4 })

/-- `readUInt32` (same bytes as readInt32; value is the 32-bit pattern). -/
def readUInt32 (host : Endian) (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 4 ≥ m.maxSize then none
  else
    let raw := if m.endian = host then readData m 4 else readDataReversed m 4
    some (dec32 host raw, { m with pos := m.pos + 4 })

/-- `readInt16`. -/
def readInt16 (host : Endian) (m : RMsg) : Option (Nat × RMsg) :=
  if m.pos + 2 ≥ m.maxSize then none
  else
    let raw := if m.endian = host then [byteAt m m.pos, byteAt m (m.pos + 1)]
               else [byteAt m (m.pos + 1), byteAt m m.pos]
    some (dec16 host raw, { m with pos := m.pos + 2 })

/-- readOctet reads the octet at pos and advances by one. -/
theorem readOctet_spec (m : RMsg) (h : m.pos + 1 < m.maxSize) :
    readOctet m = some (byteAt m m.pos, { m with pos := m.pos + 1 }) := by
  simp [readOctet]; omega

/-- The last octet of a message is never readable (non-strict bound). -/
theorem readOctet_last (m : RMsg) (h : m.pos + 1 = m.maxSize) : readOctet m = none := by
  simp [readOctet]; omega

/-- readEntityId copies four octets verbatim, independent of endianness. -/
theorem readEntityId_spec (m : RMsg) (h : m.pos + 4 < m.maxSize) :
    readEntityId m = some (readData m 4, { m with pos := m.pos + 4 }) := by
  simp [readEntityId]; omega

/-- readInt32 yields the bytes decoded in the message endianness, for any host endianness. -/
theorem readInt32_spec (host : Endian) (m : RMsg) :
    readInt32 host m = if m.pos + 4 ≥ m.maxSize then none
      else some (dec32 m.endian (readData m 4), { m with pos := m.pos + 4 }) := by
  unfold readInt32
  split
  · rfl
  · rw [readData_four, readDataReversed_four]
    cases host <;> cases he : m.endian <;> simp [dec32]

/-- A bounded 32-bit read fails exactly when pos + 4 ≥ max_size. -/
theorem readInt32_fail (host : Endian) (m : RMsg) : readInt32 host m = none ↔ m.pos + 4 ≥ m.maxSize := by
  rw [readInt32_spec]; split <;> simp_all

/-- When exactly four octets remain they cannot be read. -/
theorem readInt32_tail (host : Endian) (m : RMsg) (h : m.pos + 4 = m.maxSize) : readInt32 host m = none :=
  (readInt32_fail host m).2 (by omega)

/-- readUInt32 and readInt32 read the same bit pattern. -/
theorem readUInt32_eq (host : Endian) (m : RMsg) : readUInt32 host m = readInt32 host m := rfl

/-- readInt16 yields the two bytes decoded in the message endianness, for any host. -/
theorem readInt16_spec (host : Endian) (m : RMsg) :
    readInt16 host m = if m.pos + 2 ≥ m.maxSize then none
      else some (dec16 m.endian [byteAt m m.pos, byteAt m (m.pos + 1)], { m with pos := m.pos + 2 }) := by
  unfold readInt16
  split
  · rfl
  · cases host <;> cases he : m.endian <;> simp [dec16]

/-- `readSequenceNumber`: bound check on 8, then high and low. -/
def readSequenceNumber (host : Endian) (m : RMsg) : Option ((Nat × Nat) × RMsg) :=
  if m.pos + 8 ≥ m.maxSize then none
  else
    match readInt32 host m with
    | none => none
    | some (hi, m1) =>
      match readUInt32 host m1 with
      | none => none
      | some (lo, m2) => some ((hi, lo), m2)

/-- readSequenceNumber reads high then low in message endianness and advances by eight. -/
theorem readSequenceNumber_spec (host : Endian) (m : RMsg) (h : m.pos + 8 < m.maxSize) :
    readSequenceNumber host m =
      some ((dec32 m.endian (readData m 4), dec32 m.endian (readData { m with pos := m.pos + 4 } 4)),
            { m with pos := m.pos + 8 }) := by
  have h1 : ¬ (m.pos + 8 ≥ m.maxSize) := by omega
  have h2 : ¬ (m.pos + 4 ≥ m.maxSize) := by omega
  have h3 : ¬ (m.pos + 4 + 4 ≥ m.maxSize) := by omega
  simp only [readSequenceNumber, h1, ite_false, readUInt32_eq, readInt32_spec, h2]

/-- readSequenceNumber fails exactly when fewer than nine octets lie before max_size. -/
theorem readSequenceNumber_fail (host : Endian) (m : RMsg) (h : m.pos + 8 ≥ m.maxSize) :
    readSequenceNumber host m = none := by
  simp [readSequenceNumber, h]

-- § Parameter list

/-- An inline parameter. -/
structure Param where
  parameterId : Nat
  length : Nat
  value : List Nat
  deriving DecidableEq, Repr

/-- PID_SENTINEL (RTPS value 0x0001). -/
def pidSentinel : Nat := 1

/-- `readParameterList`, with `fuel` bounding the loop. A failed bounded read aborts (none). -/
def readParamList (host : Endian) : Nat → RMsg → List Param → Option (List Param × RMsg)
  | 0, _, _ => none
  | fuel + 1, m, acc =>
    match readInt16 host m with
    | none => none
    | some (pid, m1) =>
      if pid = pidSentinel then some (acc, { m1 with pos := m1.pos + 2 })
      else
        match readInt16 host m1 with
        | none => none
        | some (len, m2) =>
          readParamList host fuel { m2 with pos := m2.pos + len }
            (acc ++ [{ parameterId := pid, length := len, value := readData m2 len }])

/-- A sentinel id ends the list and skips its 2-octet length field. -/
theorem paramList_sentinel (host : Endian) (fuel : Nat) (m m1 : RMsg) (acc : List Param)
    (h : readInt16 host m = some (pidSentinel, m1)) :
    readParamList host (fuel + 1) m acc = some (acc, { m1 with pos := m1.pos + 2 }) := by
  simp [readParamList, h]

/-- A non-sentinel id reads a length, records the value octets and skips them. -/
theorem paramList_step (host : Endian) (fuel : Nat) (m m1 m2 : RMsg) (acc : List Param) (pid len : Nat)
    (h1 : readInt16 host m = some (pid, m1)) (hp : pid ≠ pidSentinel)
    (h3 : readInt16 host m1 = some (len, m2)) :
    readParamList host (fuel + 1) m acc =
      readParamList host fuel { m2 with pos := m2.pos + len }
        (acc ++ [{ parameterId := pid, length := len, value := readData m2 len }]) := by
  simp [readParamList, h1, hp, h3]

/-- Each recorded parameter value has exactly the announced length. -/
theorem param_value_length (m2 : RMsg) (pid len : Nat) :
    ({ parameterId := pid, length := len, value := readData m2 len } : Param).value.length = len :=
  readData_length m2 len

/-- A failed id read aborts the list. -/
theorem paramList_fail (host : Endian) (fuel : Nat) (m : RMsg) (acc : List Param)
    (h : readInt16 host m = none) : readParamList host (fuel + 1) m acc = none := by
  simp [readParamList, h]

/-- Parameters are kept in reading order: the result extends what was already read. -/
theorem paramList_prefix (host : Endian) (fuel : Nat) :
    ∀ (m : RMsg) (acc l : List Param) (m' : RMsg),
      readParamList host fuel m acc = some (l, m') → ∃ rest, l = acc ++ rest := by
  induction fuel with
  | zero => intro m acc l m' h; simp [readParamList] at h
  | succ f ih =>
    intro m acc l m' h
    simp only [readParamList] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨[], by simp⟩
      · split at h
        · cases h
        · obtain ⟨rest, hr⟩ := ih _ _ _ _ h
          exact ⟨_, by rw [hr, List.append_assoc]⟩

-- § Header magic

/-- `extractHeader`: compares absolute octets 0..3 with 'R','T','P','S'; no field is parsed. -/
def extractHeader (m : RMsg) : Bool :=
  byteAt m 0 == 82 && byteAt m 1 == 84 && byteAt m 2 == 80 && byteAt m 3 == 83

/-- extractHeader succeeds exactly when the message starts with "RTPS". -/
theorem extractHeader_iff (m : RMsg) :
    extractHeader m = true ↔
      byteAt m 0 = 82 ∧ byteAt m 1 = 84 ∧ byteAt m 2 = 80 ∧ byteAt m 3 = 83 := by
  simp [extractHeader, Bool.and_eq_true, and_assoc]

/-- extractHeader uses absolute offsets: the read position is irrelevant. -/
theorem extractHeader_pos (m : RMsg) (p : Nat) : extractHeader { m with pos := p } = extractHeader m := rfl

/-- A message beginning with "RTPS" passes, whatever follows. -/
theorem extractHeader_magic (rest : List Nat) (p k : Nat) (e : Endian) :
    extractHeader { buf := [82, 84, 80, 83] ++ rest, pos := p, maxSize := k, endian := e } = true := rfl

end MoonDDS.CdrMessageReader