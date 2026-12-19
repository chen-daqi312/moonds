/-!
# MODULE: cdr_entity_id_parameter
SOURCES: src/cpp/CDRMessageCreator.cpp
Serialization of EntityId_t (addEntityId) and Parameter_t (addParameter).

## Source semantics
12. An EntityId is written key0,key1,key2,kind in big endian and the exact reverse (kind,key2,
    key1,key0) in little endian, regardless of DEFAULT_ENDIAN; it always occupies 4 bytes.
13. A Parameter is written as id (ushort), length (ushort), then `length` value bytes; in the
    non-default endianness the value bytes are reversed as one block.

## Form template identifiers
EntityId_t → EntityId (key0/1/2 : UInt8, kind : UInt8);
addEntityId → addEntityId; entityIdBytes e id → byte list for endianness e;
Parameter_t → Parameter (pid, length, value : List UInt8);
addParameter → addParameter; paramValueWire h e p → the value block.
-/

namespace MoonDDS.CdrEntityIdParameter

-- § Re-declarations (standalone)

inductive Endianness where
  | big
  | little
  deriving DecidableEq

structure Host where
  native : Endianness
  dflt   : Endianness

def Host.consistent (h : Host) : Prop := h.native = h.dflt

def Endianness.swap : Endianness → Endianness
  | .big => .little
  | .little => .big

theorem Endianness.eq_swap_of_ne {a b : Endianness} (h : a ≠ b) : a = b.swap := by
  cases a <;> cases b <;> simp_all [Endianness.swap]

def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => (v % 256).toUInt8 :: leBytes n (v / 256)

def beBytes (n v : Nat) : List UInt8 := (leBytes n v).reverse

def encode : Endianness → Nat → Nat → List UInt8
  | .little, n, v => leBytes n v
  | .big, n, v => beBytes n v

theorem leBytes_length2 (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih]
theorem encode_length (e : Endianness) (n v : Nat) : (encode e n v).length = n := by
  cases e <;> simp [encode, beBytes, leBytes_length2]

theorem encode_swap (e : Endianness) (n v : Nat) :
    encode e.swap n v = (encode e n v).reverse := by
  cases e <;> simp [encode, Endianness.swap, beBytes]

structure Msg where
  buffer  : List UInt8
  maxSize : Nat
  endian  : Endianness

def Msg.wPos (m : Msg) : Nat := m.buffer.length

def addData (m : Msg) (data : List UInt8) : Option Msg :=
  if m.buffer.length + data.length ≤ m.maxSize then
    some { m with buffer := m.buffer ++ data }
  else none

theorem addData_ok (m : Msg) (d : List UInt8) (h : m.wPos + d.length ≤ m.maxSize) :
    addData m d = some { m with buffer := m.buffer ++ d } := by
  unfold addData; simp_all [Msg.wPos]

theorem addData_eq_none_iff (m : Msg) (d : List UInt8) :
    addData m d = none ↔ m.wPos + d.length > m.maxSize := by
  unfold addData Msg.wPos; split <;> simp <;> omega

theorem addData_wPos {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.wPos = m.wPos + d.length := by
  unfold addData at h; split at h <;> simp at h; subst h; simp [Msg.wPos]

theorem addData_endian {m m' : Msg} {d : List UInt8} (h : addData m d = some m') :
    m'.endian = m.endian := by
  unfold addData at h; split at h <;> simp at h; subst h; rfl

theorem addData_bind_addData (m : Msg) (a b : List UInt8) :
    (addData m a).bind (fun m' => addData m' b) = addData m (a ++ b) := by
  unfold addData
  by_cases h1 : m.buffer.length + a.length ≤ m.maxSize
  · by_cases h2 : m.buffer.length + a.length + b.length ≤ m.maxSize
    · simp [h1, List.append_assoc, Nat.add_assoc]
    · simp [h1, h2]; omega
  · have h3 : ¬ (m.buffer.length + (a ++ b).length ≤ m.maxSize) := by simp; omega
    simp [h1]; simp at h3; omega

theorem addData_bind (m : Msg) (a : List UInt8) (f : Msg → Option Msg) :
    (addData m a).bind f =
      if m.wPos + a.length ≤ m.maxSize then f { m with buffer := m.buffer ++ a } else none := by
  unfold addData Msg.wPos; split <;> rfl

def addDataReversed (m : Msg) (data : List UInt8) : Option Msg := addData m data.reverse

def addOctet (m : Msg) (o : UInt8) : Option Msg := addData m [o]

def addOctets (m : Msg) : List UInt8 → Option Msg
  | [] => some m
  | o :: os => (addOctet m o).bind (fun m' => addOctets m' os)

theorem addOctets_eq_addData (os : List UInt8) :
    ∀ m : Msg, m.wPos ≤ m.maxSize → addOctets m os = addData m os := by
  induction os with
  | nil =>
    intro m h; simp [addOctets, addData_ok m [] (by simpa using h)]
  | cons o os ih =>
    intro m h
    simp only [addOctets, addOctet]
    rw [addData_bind]
    split
    · rename_i h1
      rw [ih _ (by simp [Msg.wPos] at h1 ⊢; omega)]
      unfold addData
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.singleton_append]
      rw [show m.buffer.length + (0 + 1) + os.length = m.buffer.length + (os.length + 1) by omega]
    · rename_i h1
      symm; rw [addData_eq_none_iff]; simp [Msg.wPos] at h1 ⊢; omega

def addFixed (h : Host) (m : Msg) (n v : Nat) : Option Msg :=
  let o := encode h.native n v
  if m.endian = h.dflt then addData m o else addDataReversed m o

theorem addFixed_wire (h : Host) (hc : h.consistent) (m : Msg) (n v : Nat) :
    addFixed h m n v = addData m (encode m.endian n v) := by
  unfold addFixed Host.consistent at *
  split
  · rename_i he; rw [he, ← hc]
  · rename_i he; rw [← hc] at he; rw [Endianness.eq_swap_of_ne he, encode_swap]; rfl

def addUshort (h : Host) (m : Msg) (u : Nat) : Option Msg :=
  let o := encode h.native 2 u
  if m.endian = h.dflt then addData m o
  else (addData m [o.getD 1 0]).bind (fun m' => addData m' [o.getD 0 0])

theorem addUshort_eq_addFixed (h : Host) (m : Msg) (u : Nat) :
    addUshort h m u = addFixed h m 2 u := by
  unfold addUshort addFixed; split
  · rfl
  · rw [addData_bind_addData]
    cases h.native <;> simp [encode, beBytes, leBytes, addDataReversed]

theorem addUshort_wire (h : Host) (hc : h.consistent) (m : Msg) (u : Nat) :
    addUshort h m u = addData m (encode m.endian 2 u) := by
  rw [addUshort_eq_addFixed, addFixed_wire h hc]

theorem addUshort_endian {h : Host} {m m' : Msg} {u : Nat}
    (hok : addUshort h m u = some m') : m'.endian = m.endian := by
  rw [addUshort_eq_addFixed] at hok
  unfold addFixed at hok; split at hok <;> exact addData_endian hok

-- § EntityId

/-- `EntityId_t`. -/
structure EntityId where
  key0 : UInt8
  key1 : UInt8
  key2 : UInt8
  kind : UInt8

/-- The 4-byte wire image of an EntityId in byte order `e`. -/
def entityIdBytes : Endianness → EntityId → List UInt8
  | .big, e    => [e.key0, e.key1, e.key2, e.kind]
  | .little, e => [e.kind, e.key2, e.key1, e.key0]

/-- `addEntityId`: four `addOctet` calls ordered by the message endianness. -/
def addEntityId (m : Msg) (e : EntityId) : Option Msg :=
  addOctets m (entityIdBytes m.endian e)

/-- Semantics 12: big endian writes key0, key1, key2, kind. -/
theorem entityId_big (m : Msg) (e : EntityId) (he : m.endian = .big) (hw : m.wPos ≤ m.maxSize) :
    addEntityId m e = addData m [e.key0, e.key1, e.key2, e.kind] := by
  simp [addEntityId, he, entityIdBytes, addOctets_eq_addData _ m hw]

/-- Semantics 12: little endian writes kind, key2, key1, key0. -/
theorem entityId_little (m : Msg) (e : EntityId) (he : m.endian = .little) (hw : m.wPos ≤ m.maxSize) :
    addEntityId m e = addData m [e.kind, e.key2, e.key1, e.key0] := by
  simp [addEntityId, he, entityIdBytes, addOctets_eq_addData _ m hw]

/-- Semantics 12: little endian is the exact byte-reversal of big endian. -/
theorem entityId_little_reverse (e : EntityId) :
    entityIdBytes .little e = (entityIdBytes .big e).reverse := rfl

/-- Semantics 12: an EntityId always occupies 4 bytes, regardless of byte order. -/
theorem entityId_length (x : Endianness) (e : EntityId) :
    (entityIdBytes x e).length = 4 := by cases x <;> rfl

/-- Semantics 12: a successful `addEntityId` advances `wPos` by 4 bytes.
(Follows from entityId_big/entityId_little + addData_wPos + entityId_length.) -/
theorem addEntityId_wPos {m m' : Msg} {e : EntityId}
    (hbnd : m.wPos ≤ m.maxSize) (h : addEntityId m e = some m') :
    m'.wPos = m.wPos + 4 := by
  unfold addEntityId at h
  rw [addOctets_eq_addData _ m hbnd] at h
  rw [addData_wPos h, entityId_length]

-- § Parameter

/-- `Parameter_t`. -/
structure Parameter where
  pid    : Nat
  length : Nat
  value  : List UInt8

/-- The value block: forward in DEFAULT_ENDIAN, reversed otherwise. -/
def paramValueWire (h : Host) (e : Endianness) (p : Parameter) : List UInt8 :=
  if e = h.dflt then p.value.take p.length else (p.value.take p.length).reverse

/-- `addParameter`: pid (ushort), length (ushort), value bytes. -/
def addParameter (h : Host) (m : Msg) (p : Parameter) : Option Msg :=
  (addUshort h m p.pid).bind fun m1 =>
    (addUshort h m1 p.length).bind fun m2 =>
      if m2.endian = h.dflt then addData m2 (p.value.take p.length)
      else addDataReversed m2 (p.value.take p.length)

/-- Semantics 13: a parameter is id ++ length ++ value block in one append. -/
theorem addParameter_wire (h : Host) (hc : h.consistent) (m : Msg) (p : Parameter) :
    addParameter h m p =
      addData m (encode m.endian 2 p.pid ++ encode m.endian 2 p.length ++
        paramValueWire h m.endian p) := by
  unfold addParameter paramValueWire
  simp only [addUshort_wire h hc, addData_bind, Msg.wPos, encode_length, List.length_append]
  unfold addData addDataReversed
  by_cases he : m.endian = h.dflt <;>
    simp [he, List.append_assoc, encode_length, addData] <;>
    repeat' split
  all_goals first | rfl | omega | (simp_all; done) | (exfalso; simp_all; omega)

/-- Semantics 13: in the non-default endianness the value bytes are reversed as one block. -/
theorem paramValueWire_nondefault (h : Host) (e : Endianness) (p : Parameter)
    (he : e ≠ h.dflt) :
    paramValueWire h e p = (p.value.take p.length).reverse := by
  simp [paramValueWire, he]

/-- Semantics 13: the value block has `length` bytes when the value list is long enough. -/
theorem paramValueWire_length (h : Host) (e : Endianness) (p : Parameter)
    (hl : p.length ≤ p.value.length) :
    (paramValueWire h e p).length = p.length := by
  unfold paramValueWire; split <;> simp <;> omega

/-- Semantics 13: a successful `addParameter` advances `wPos` by 2+2+length bytes. -/
theorem addParameter_wPos (h : Host) (hc : h.consistent) {m m' : Msg} (p : Parameter)
    (hl : p.length ≤ p.value.length) (hok : addParameter h m p = some m') :
    m'.wPos = m.wPos + 2 + 2 + p.length := by
  rw [addParameter_wire h hc] at hok
  rw [addData_wPos hok]
  simp [encode_length, paramValueWire_length h m.endian p hl]
  omega

end MoonDDS.CdrEntityIdParameter
