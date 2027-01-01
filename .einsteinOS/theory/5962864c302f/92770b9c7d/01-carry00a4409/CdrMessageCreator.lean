/-!
# MODULE: cdr_message_creator
SOURCES: include/eprosimartps/CDRMessageCreator.h
Contract of the RTPS message creator: a full message is a header followed by one submessage;
each `createSubmessage*` appends one submessage to a buffer; failure means the buffer was too small.

## Source semantics
* `createHeader` / `createSubmessageHeader` append their encoding to the message.
* `createMessageX(msg, guidprefix, S)` = `createHeader` followed by `createSubmessageX(S)`
  for X in {Data, Heartbeat, Acknack, Gap}.
* Any step that does not fit makes the whole creation fail.

## Form template identifiers
CDRMessageCreator -> Creator ; createHeader -> createHeader ; createSubmessageHeader -> createSubmessageHeader ;
createMessageData/Heartbeat/Acknack/Gap -> createMessageData/Heartbeat/Acknack/Gap ;
createSubmessageData/Heartbeat/Acknack/Gap -> createSubmessageData/Heartbeat/Acknack/Gap ;
SubmsgData_t/SubmsgHeartbeat_t/SubmsgAcknack_t/SubmsgGap_t -> D / H / A / P (abstract payload types)
-/

namespace CdrMessageCreator

-- § buffer model
structure Msg where
  bytes : List Nat
  maxSize : Nat

/-- Append to the buffer if it fits. -/
def put (m : Msg) (d : List Nat) : Option Msg :=
  if m.bytes.length + d.length ≤ m.maxSize then some { m with bytes := m.bytes ++ d } else none

/-- Abstract serializers of the creator (the header file only fixes their composition). -/
structure Encoders (G D H A P : Type) where
  hdr : G → List Nat
  subHdr : Nat → List Nat
  data : D → List Nat
  hb : H → List Nat
  ack : A → List Nat
  gap : P → List Nat

/-- Message = header then one submessage. -/
def createMessage (encH encS : List Nat) (m : Msg) : Option Msg :=
  (put m encH).bind (fun m1 => put m1 encS)

variable {G D H A P : Type}

def createHeader (E : Encoders G D H A P) (m : Msg) (g : G) : Option Msg := put m (E.hdr g)
def createSubmessageHeader (E : Encoders G D H A P) (m : Msg) (size : Nat) : Option Msg :=
  put m (E.subHdr size)
def createSubmessageData (E : Encoders G D H A P) (m : Msg) (d : D) : Option Msg := put m (E.data d)
def createSubmessageHeartbeat (E : Encoders G D H A P) (m : Msg) (h : H) : Option Msg := put m (E.hb h)
def createSubmessageAcknack (E : Encoders G D H A P) (m : Msg) (a : A) : Option Msg := put m (E.ack a)
def createSubmessageGap (E : Encoders G D H A P) (m : Msg) (p : P) : Option Msg := put m (E.gap p)
def createMessageData (E : Encoders G D H A P) (m : Msg) (g : G) (d : D) : Option Msg :=
  createMessage (E.hdr g) (E.data d) m
def createMessageHeartbeat (E : Encoders G D H A P) (m : Msg) (g : G) (h : H) : Option Msg :=
  createMessage (E.hdr g) (E.hb h) m
def createMessageAcknack (E : Encoders G D H A P) (m : Msg) (g : G) (a : A) : Option Msg :=
  createMessage (E.hdr g) (E.ack a) m
def createMessageGap (E : Encoders G D H A P) (m : Msg) (g : G) (p : P) : Option Msg :=
  createMessage (E.hdr g) (E.gap p) m

-- § put
/-- A successful append adds the bytes at the end. -/
theorem put_bytes (m m' : Msg) (d : List Nat) (h : put m d = some m') :
    m'.bytes = m.bytes ++ d := by
  unfold put at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful append keeps the capacity. -/
theorem put_maxSize (m m' : Msg) (d : List Nat) (h : put m d = some m') :
    m'.maxSize = m.maxSize := by
  unfold put at h
  split at h
  · cases h
    rfl
  · cases h

/-- Append fails if the data does not fit. -/
theorem put_overflow (m : Msg) (d : List Nat) (h : ¬ (m.bytes.length + d.length ≤ m.maxSize)) :
    put m d = none := by
  unfold put
  rw [if_neg h]

-- § whole messages
/-- A created message is the old bytes, the header bytes, then the submessage bytes. -/
theorem createMessage_bytes (encH encS : List Nat) (m r : Msg)
    (H : createMessage encH encS m = some r) : r.bytes = m.bytes ++ encH ++ encS := by
  unfold createMessage at H
  cases hp : put m encH with
  | none =>
    rw [hp] at H
    simp at H
  | some m1 =>
    rw [hp] at H
    have h1 := put_bytes _ _ _ hp
    have h2 := put_bytes _ _ _ H
    rw [h2, h1]

/-- A created message has the summed length. -/
theorem createMessage_length (encH encS : List Nat) (m r : Msg)
    (H : createMessage encH encS m = some r) :
    r.bytes.length = m.bytes.length + encH.length + encS.length := by
  have := createMessage_bytes encH encS m r H
  rw [this]
  simp only [List.length_append]

/-- If the header does not fit, message creation fails. -/
theorem createMessage_fail_header (encH encS : List Nat) (m : Msg)
    (h : put m encH = none) : createMessage encH encS m = none := by
  unfold createMessage
  rw [h]
  rfl

/-- If the header fits but the submessage does not, message creation fails. -/
theorem createMessage_fail_sub (encH encS : List Nat) (m m1 : Msg)
    (h : put m encH = some m1) (h2 : put m1 encS = none) : createMessage encH encS m = none := by
  unfold createMessage
  rw [h]
  exact h2

/-- Creation never exceeds the capacity. -/
theorem createMessage_fits (encH encS : List Nat) (m r : Msg)
    (H : createMessage encH encS m = some r) : r.bytes.length ≤ r.maxSize := by
  unfold createMessage at H
  cases hp : put m encH with
  | none =>
    rw [hp] at H
    simp at H
  | some m1 =>
    rw [hp] at H
    have hm := put_maxSize _ _ _ H
    have hb := put_bytes _ _ _ H
    change put m1 encS = some r at H
    have hc : m1.bytes.length + encS.length ≤ m1.maxSize := by
      by_cases hc : m1.bytes.length + encS.length ≤ m1.maxSize
      · exact hc
      · have := put_overflow m1 encS hc
        rw [this] at H
        cases H
    rw [hb, hm]
    simpa using hc

-- § the four message kinds
/-- `createMessageData` is header followed by the Data submessage. -/
theorem createMessageData_def (E : Encoders G D H A P) (m : Msg) (g : G) (d : D) :
    createMessageData E m g d =
      (createHeader E m g).bind (fun m1 => createSubmessageData E m1 d) := rfl

/-- `createMessageHeartbeat` is header followed by the Heartbeat submessage. -/
theorem createMessageHeartbeat_def (E : Encoders G D H A P) (m : Msg) (g : G) (h : H) :
    createMessageHeartbeat E m g h =
      (createHeader E m g).bind (fun m1 => createSubmessageHeartbeat E m1 h) := rfl

/-- `createMessageAcknack` is header followed by the Acknack submessage. -/
theorem createMessageAcknack_def (E : Encoders G D H A P) (m : Msg) (g : G) (a : A) :
    createMessageAcknack E m g a =
      (createHeader E m g).bind (fun m1 => createSubmessageAcknack E m1 a) := rfl

/-- `createMessageGap` is header followed by the Gap submessage. -/
theorem createMessageGap_def (E : Encoders G D H A P) (m : Msg) (g : G) (p : P) :
    createMessageGap E m g p =
      (createHeader E m g).bind (fun m1 => createSubmessageGap E m1 p) := rfl

/-- The Data message bytes. -/
theorem createMessageData_bytes (E : Encoders G D H A P) (m r : Msg) (g : G) (d : D)
    (h : createMessageData E m g d = some r) : r.bytes = m.bytes ++ E.hdr g ++ E.data d :=
  createMessage_bytes _ _ m r h

/-- The Heartbeat message bytes. -/
theorem createMessageHeartbeat_bytes (E : Encoders G D H A P) (m r : Msg) (g : G) (x : H)
    (h : createMessageHeartbeat E m g x = some r) : r.bytes = m.bytes ++ E.hdr g ++ E.hb x :=
  createMessage_bytes _ _ m r h

/-- The Acknack message bytes. -/
theorem createMessageAcknack_bytes (E : Encoders G D H A P) (m r : Msg) (g : G) (a : A)
    (h : createMessageAcknack E m g a = some r) : r.bytes = m.bytes ++ E.hdr g ++ E.ack a :=
  createMessage_bytes _ _ m r h

/-- The Gap message bytes. -/
theorem createMessageGap_bytes (E : Encoders G D H A P) (m r : Msg) (g : G) (p : P)
    (h : createMessageGap E m g p = some r) : r.bytes = m.bytes ++ E.hdr g ++ E.gap p :=
  createMessage_bytes _ _ m r h

/-- A submessage alone is appended without a message header. -/
theorem createSubmessageData_bytes (E : Encoders G D H A P) (m r : Msg) (d : D)
    (h : createSubmessageData E m d = some r) : r.bytes = m.bytes ++ E.data d :=
  put_bytes _ _ _ h

/-- The submessage header alone is appended as such. -/
theorem createSubmessageHeader_bytes (E : Encoders G D H A P) (m r : Msg) (n : Nat)
    (h : createSubmessageHeader E m n = some r) : r.bytes = m.bytes ++ E.subHdr n :=
  put_bytes _ _ _ h

/-- The RTPS header alone is appended as such. -/
theorem createHeader_bytes (E : Encoders G D H A P) (m r : Msg) (g : G)
    (h : createHeader E m g = some r) : r.bytes = m.bytes ++ E.hdr g :=
  put_bytes _ _ _ h

end CdrMessageCreator