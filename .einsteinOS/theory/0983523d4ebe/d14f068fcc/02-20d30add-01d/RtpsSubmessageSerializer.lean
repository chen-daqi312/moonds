/-!
# MODULE: rtps_submessage_serializer
SOURCES: include/eprosimartps/CDRMessageCreator.h, include/eprosimartps/rtps_messages.h
Serialization of RTPS messages by `CDRMessageCreator`: the 20-octet message header,
the 4-octet submessage header, the composite fields (EntityId, SequenceNumber,
SequenceNumberSet, Parameter) and the DATA / HEARTBEAT / ACKNACK / GAP submessages,
each alone (`createSubmessage*`) or as a full message (`createMessage*`).

## Source semantics
Each sentence is followed by the theorem(s) proving it.
1. Integers are k octets in the message byte order and read back modulo 256^k.
   [bytesBE_length, enc_length, dec_enc]
2. `createHeader` writes "RTPS", the version (major, minor), the 2-octet vendor id and
   the 12-octet GUID prefix: 20 octets.
   [rtpsMagic_ascii, header_magic, header_version, header_vendor, header_prefix, header_length]
3. `createSubmessageHeader(msg, h, size)` writes the kind octet, the flags octet and
   `size` as an unsigned short: 4 octets.
   [subHeader_length, subHeader_id, subHeader_flags, subHeader_size]
4. `addEntityId` writes the 4 octets of the id as is (no byte order), and distinct ids
   give distinct octets. [entity_length, entity_injective]
5. `addSequenceNumber` writes high (signed 32) then low (unsigned 32): 8 octets that
   read back. [seqNum_length, seqNum_high_first, seqNum_high, seqNum_low]
6. `addSequenceNumberSet` writes the base, numBits and ⌈numBits/32⌉ bitmap words:
   12 + 4·⌈numBits/32⌉ octets, enough words for every bit.
   [snSet_length, flatten_words_length, numWords_examples, numWords_covers]
7. `addParameter` writes id and length then the value; the length field reads back.
   [param_length, param_len_field]
8. `createSubmessageX` = submessage header ++ body: the length field is the body length,
   the E flag is set exactly for little endian, the body follows the header.
   [submessage_length, submessage_size_field, submessage_eflag, submessage_body]
9. HEARTBEAT (id 0x07) body: reader, writer, firstSN, lastSN, count = 28 octets.
   [heartbeatBody_length, subHeartbeat_length, subHeartbeat_id]
10. ACKNACK (id 0x06) body: reader, writer, readerSNState, count.
    [acknackBody_length, subAcknack_id]
11. GAP (id 0x08) body: reader, writer, gapStart, gapList. [gapBody_length, subGap_id]
12. DATA (id 0x15) body: extraFlags(2), octetsToInlineQos(2) = 16, reader, writer,
    writerSN, inline QoS ending with PID_SENTINEL when Q is set, payload when D or K.
    [dataBody_min_length, dataBody_payload, octetsToInlineQos_correct, subData_id]
13. `createMessageX(msg, prefix, sub)` = header(prefix) ++ submessage.
    [fullMessage_length, fullMessage_magic, fullMessage_sub, msgHeartbeat_length,
    msgAcknack_length, msgGap_length, msgData_min_length]

## Form template identifiers
* `createHeader`            → `headerBytes`;  "RTPS" → `rtpsMagic`
* `createSubmessageHeader`  → `subHeaderBytes`
* `addEntityId` / `addSequenceNumber` / `addSequenceNumberSet` / `addParameter` →
  `entityBytes` / `seqNumBytes` / `snSetBytes` / `paramBytes`
* `createSubmessageData|Heartbeat|Acknack|Gap` → `subData|subHeartbeat|subAcknack|subGap`
* `createMessageData|Heartbeat|Acknack|Gap`    → `msgData|msgHeartbeat|msgAcknack|msgGap`
* `msg_endian`              → `Endianness` argument `e`
-/

namespace Moonds.Rtps.Serializer

-- § primitives (same contracts as cdr_message_buffer)

/-- Byte order. -/
inductive Endianness where
  | big
  | little
  deriving DecidableEq, Repr

/-- Big-endian `k` octets of `n`. -/
def bytesBE (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => bytesBE (n / 256) k ++ [n % 256]

/-- Read a big-endian octet list. -/
def decodeBE (l : List Nat) : Nat := l.foldl (fun acc b => acc * 256 + b) 0

/-- `k` octets of `n` in byte order `e`. -/
def enc (e : Endianness) (n k : Nat) : List Nat :=
  match e with
  | .big => bytesBE n k
  | .little => (bytesBE n k).reverse

/-- Decode in byte order `e`. -/
def dec (e : Endianness) (l : List Nat) : Nat :=
  match e with
  | .big => decodeBE l
  | .little => decodeBE l.reverse

/-- Encoding width. -/
theorem bytesBE_length (n k : Nat) : (bytesBE n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bytesBE, ih]

/-- Encoding width in either order. -/
theorem enc_length (e : Endianness) (n k : Nat) : (enc e n k).length = k := by
  cases e <;> simp [enc, bytesBE_length]

/-- Round trip of the encoding. -/
theorem dec_enc (e : Endianness) (n k : Nat) : dec e (enc e n k) = n % 256 ^ k := by
  have base : ∀ n, decodeBE (bytesBE n k) = n % 256 ^ k := by
    induction k with
    | zero => intro n; simp [bytesBE, decodeBE, Nat.mod_one]
    | succ k ih =>
      intro n
      have h1 : decodeBE (bytesBE (n / 256) k ++ [n % 256])
          = decodeBE (bytesBE (n / 256) k) * 256 + n % 256 := by
        simp [decodeBE, List.foldl_append]
      rw [bytesBE, h1, ih, Nat.pow_succ', Nat.mod_mul, Nat.mul_comm]; omega
  cases e <;> simp [dec, enc, base]

/-- Two's complement on 32 bits. -/
def twos32 (i : Int) : Nat := (i % (2 ^ 32 : Nat)).toNat

-- § message header

/-- The protocol identifier "RTPS". -/
def rtpsMagic : List Nat := [0x52, 0x54, 0x50, 0x53]

/-- `createHeader`: magic, version, vendor, GUID prefix. -/
def headerBytes (major minor : Nat) (vendor : Nat × Nat) (pfx : List Nat) : List Nat :=
  rtpsMagic ++ [major, minor] ++ [vendor.1, vendor.2] ++ pfx

/-- The magic spells "RTPS" in ASCII. -/
theorem rtpsMagic_ascii : rtpsMagic = "RTPS".toList.map Char.toNat := by decide

/-- With a 12-octet prefix the header is 20 octets. -/
theorem header_length (a b : Nat) (v : Nat × Nat) (p : List Nat) (hp : p.length = 12) :
    (headerBytes a b v p).length = 20 := by
  simp [headerBytes, rtpsMagic, hp]

/-- The header starts with "RTPS". -/
theorem header_magic (a b : Nat) (v : Nat × Nat) (p : List Nat) :
    (headerBytes a b v p).take 4 = rtpsMagic := by
  simp [headerBytes, rtpsMagic]

/-- The version follows the magic (octets 4 and 5). -/
theorem header_version (a b : Nat) (v : Nat × Nat) (p : List Nat) :
    ((headerBytes a b v p).drop 4).take 2 = [a, b] := by
  simp [headerBytes, rtpsMagic]

/-- The vendor id is at octets 6 and 7. -/
theorem header_vendor (a b : Nat) (v : Nat × Nat) (p : List Nat) :
    ((headerBytes a b v p).drop 6).take 2 = [v.1, v.2] := by
  simp [headerBytes, rtpsMagic]

/-- The GUID prefix is the tail from octet 8. -/
theorem header_prefix (a b : Nat) (v : Nat × Nat) (p : List Nat) :
    (headerBytes a b v p).drop 8 = p := by
  simp [headerBytes, rtpsMagic]

-- § submessage header

/-- `createSubmessageHeader`: id, flags octet, length (unsigned short). -/
def subHeaderBytes (e : Endianness) (kindId flags size : Nat) : List Nat :=
  [kindId, flags] ++ enc e size 2

/-- A submessage header is 4 octets. -/
theorem subHeader_length (e : Endianness) (k f s : Nat) :
    (subHeaderBytes e k f s).length = 4 := by
  simp [subHeaderBytes, enc_length]

/-- Octet 0 is the submessage id. -/
theorem subHeader_id (e : Endianness) (k f s : Nat) : (subHeaderBytes e k f s).head? = some k :=
  rfl

/-- Octet 1 is the flags octet. -/
theorem subHeader_flags (e : Endianness) (k f s : Nat) :
    ((subHeaderBytes e k f s).drop 1).head? = some f := rfl

/-- Octets 2–3 decode to the submessage size (when it fits in an unsigned short). -/
theorem subHeader_size (e : Endianness) (k f s : Nat) (hs : s < 65536) :
    dec e ((subHeaderBytes e k f s).drop 2) = s := by
  simp only [subHeaderBytes, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero]
  rw [dec_enc]; exact Nat.mod_eq_of_lt (by simpa using hs)

-- § composite fields

/-- `addEntityId`: four octets as given. -/
def entityBytes (id : Nat × Nat × Nat × Nat) : List Nat := [id.1, id.2.1, id.2.2.1, id.2.2.2]

/-- An entity id is 4 octets. -/
theorem entity_length (id : Nat × Nat × Nat × Nat) : (entityBytes id).length = 4 := rfl

/-- An entity id is written independently of the message byte order. -/
theorem entity_injective (a b : Nat × Nat × Nat × Nat) (h : entityBytes a = entityBytes b) :
    a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp [entityBytes] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4; rfl

/-- `addSequenceNumber`: high (two's complement) then low. -/
def seqNumBytes (e : Endianness) (high : Int) (low : Nat) : List Nat :=
  enc e (twos32 high) 4 ++ enc e low 4

/-- A sequence number is 8 octets. -/
theorem seqNum_length (e : Endianness) (h : Int) (l : Nat) : (seqNumBytes e h l).length = 8 := by
  simp [seqNumBytes, enc_length]

/-- The high word is written first. -/
theorem seqNum_high_first (e : Endianness) (h : Int) (l : Nat) :
    (seqNumBytes e h l).take 4 = enc e (twos32 h) 4 := by
  simp [seqNumBytes, List.take_append_eq_append_take, enc_length]

/-- The low word reads back from octets 4–7. -/
theorem seqNum_low (e : Endianness) (h : Int) (l : Nat) (hl : l < 2 ^ 32) :
    dec e ((seqNumBytes e h l).drop 4) = l := by
  have : (seqNumBytes e h l).drop 4 = enc e l 4 := by
    simp [seqNumBytes, List.drop_append_eq_append_drop, enc_length]
  rw [this, dec_enc]; exact Nat.mod_eq_of_lt (by simpa using hl)

/-- A non-negative high word below 2³² reads back from octets 0–3. -/
theorem seqNum_high (e : Endianness) (h : Nat) (l : Nat) (hh : h < 2 ^ 32) :
    dec e ((seqNumBytes e (h : Int) l).take 4) = h := by
  rw [seqNum_high_first, dec_enc]
  have : twos32 (h : Int) = h := by
    unfold twos32
    rw [Int.emod_eq_of_lt (Int.ofNat_nonneg h) (Int.ofNat_lt.mpr hh)]; rfl
  rw [this]; exact Nat.mod_eq_of_lt (by simpa using hh)

/-- Number of 32-bit bitmap words for `numBits` bits. -/
def numWords (numBits : Nat) : Nat := (numBits + 31) / 32

/-- Bitmap word `j`: member offsets `m` with `m / 32 = j` set bit `31 - m % 32`. -/
def bitmapWord (members : List Nat) (j : Nat) : Nat :=
  members.foldl (fun w m => if m / 32 = j then w ||| 2 ^ (31 - m % 32) else w) 0

/-- `addSequenceNumberSet`: base, numBits, bitmap words. -/
def snSetBytes (e : Endianness) (high : Int) (low numBits : Nat) (members : List Nat) :
    List Nat :=
  seqNumBytes e high low ++ enc e numBits 4 ++
    ((List.range (numWords numBits)).map (fun j => enc e (bitmapWord members j) 4)).flatten

/-- Length of a flattened list of 4-octet words. -/
theorem flatten_words_length (f : Nat → List Nat) (hf : ∀ j, (f j).length = 4) (n : Nat) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [hf]; omega

/-- A sequence-number set is 12 + 4·⌈numBits/32⌉ octets. -/
theorem snSet_length (e : Endianness) (h : Int) (l n : Nat) (ms : List Nat) :
    (snSetBytes e h l n ms).length = 12 + 4 * numWords n := by
  simp only [snSetBytes, List.length_append, seqNum_length, enc_length]
  rw [flatten_words_length _ (fun _ => enc_length _ _ _)]

/-- 32 bits fit in one word, 33 need two. -/
theorem numWords_examples : numWords 0 = 0 ∧ numWords 32 = 1 ∧ numWords 33 = 2 := by decide

/-- Enough words for every bit: 32·words ≥ numBits. -/
theorem numWords_covers (n : Nat) : n ≤ 32 * numWords n := by
  unfold numWords; omega

/-- `addParameter`: id, length, value. -/
def paramBytes (e : Endianness) (pid : Nat) (value : List Nat) : List Nat :=
  enc e pid 2 ++ enc e value.length 2 ++ value

/-- A parameter takes 4 octets plus its value. -/
theorem param_length (e : Endianness) (pid : Nat) (v : List Nat) :
    (paramBytes e pid v).length = 4 + v.length := by
  simp [paramBytes, enc_length]; omega

/-- The parameter's length field reads back as the value length. -/
theorem param_len_field (e : Endianness) (pid : Nat) (v : List Nat) (hv : v.length < 65536) :
    dec e (((paramBytes e pid v).drop 2).take 2) = v.length := by
  have : ((paramBytes e pid v).drop 2).take 2 = enc e v.length 2 := by
    simp [paramBytes, List.drop_append_eq_append_drop, List.take_append_eq_append_take,
      enc_length]
  rw [this, dec_enc]; exact Nat.mod_eq_of_lt (by simpa using hv)

-- § submessages

/-- Submessage ids used by the creator. -/
def idData : Nat := 0x15
/-- HEARTBEAT id. -/
def idHeartbeat : Nat := 0x07
/-- ACKNACK id. -/
def idAcknack : Nat := 0x06
/-- GAP id. -/
def idGap : Nat := 0x08

/-- E flag bit for byte order `e`. -/
def eBit : Endianness → Nat
  | .big => 0
  | .little => 1

/-- A submessage: header with the body's length, then the body. -/
def submessage (e : Endianness) (kindId extraFlags : Nat) (body : List Nat) : List Nat :=
  subHeaderBytes e kindId (eBit e + 2 * extraFlags) body.length ++ body

/-- A submessage is 4 octets plus its body. -/
theorem submessage_length (e : Endianness) (k x : Nat) (b : List Nat) :
    (submessage e k x b).length = 4 + b.length := by
  simp [submessage, subHeader_length]

/-- The length field of a created submessage equals the body length. -/
theorem submessage_size_field (e : Endianness) (k x : Nat) (b : List Nat)
    (hb : b.length < 65536) :
    dec e (((submessage e k x b).drop 2).take 2) = b.length := by
  have : ((submessage e k x b).drop 2).take 2 = enc e b.length 2 := by
    simp [submessage, subHeaderBytes, List.take_append_eq_append_take, enc_length]
  rw [this, dec_enc]; exact Nat.mod_eq_of_lt (by simpa using hb)

/-- The E flag of a created submessage is set exactly for little endian. -/
theorem submessage_eflag (e : Endianness) (k x : Nat) (b : List Nat) :
    Option.map (· % 2) ((submessage e k x b).drop 1).head? = some (eBit e) := by
  have h : ((submessage e k x b).drop 1).head? = some (eBit e + 2 * x) := rfl
  rw [h]; cases e <;> simp [eBit] <;> omega

/-- The body follows the 4-octet submessage header. -/
theorem submessage_body (e : Endianness) (k x : Nat) (b : List Nat) :
    (submessage e k x b).drop 4 = b := by
  simp [submessage, List.drop_append_eq_append_drop, subHeader_length]

/-- HEARTBEAT body: reader, writer, firstSN, lastSN, count. -/
def heartbeatBody (e : Endianness) (rd wr : Nat × Nat × Nat × Nat)
    (fH : Int) (fL : Nat) (lH : Int) (lL : Nat) (count : Nat) : List Nat :=
  entityBytes rd ++ entityBytes wr ++ seqNumBytes e fH fL ++ seqNumBytes e lH lL ++ enc e count 4

/-- `createSubmessageHeartbeat` (extra flags: final bit 1, liveliness bit 2). -/
def subHeartbeat (e : Endianness) (final liveliness : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (fH : Int) (fL : Nat) (lH : Int) (lL : Nat) (count : Nat) : List Nat :=
  submessage e idHeartbeat (final.toNat + 2 * liveliness.toNat)
    (heartbeatBody e rd wr fH fL lH lL count)

/-- A HEARTBEAT body is 28 octets. -/
theorem heartbeatBody_length (e : Endianness) (rd wr : Nat × Nat × Nat × Nat)
    (fH : Int) (fL : Nat) (lH : Int) (lL c : Nat) :
    (heartbeatBody e rd wr fH fL lH lL c).length = 28 := by
  simp [heartbeatBody, entity_length, seqNum_length, enc_length]

/-- A HEARTBEAT submessage is 32 octets. -/
theorem subHeartbeat_length (e : Endianness) (f l : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (fH : Int) (fL : Nat) (lH : Int) (lL c : Nat) :
    (subHeartbeat e f l rd wr fH fL lH lL c).length = 32 := by
  simp [subHeartbeat, submessage_length, heartbeatBody_length]

/-- A HEARTBEAT submessage starts with id 0x07. -/
theorem subHeartbeat_id (e : Endianness) (f l : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (fH : Int) (fL : Nat) (lH : Int) (lL c : Nat) :
    (subHeartbeat e f l rd wr fH fL lH lL c).head? = some 0x07 := rfl

/-- ACKNACK body: reader, writer, readerSNState, count. -/
def acknackBody (e : Endianness) (rd wr : Nat × Nat × Nat × Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) (count : Nat) : List Nat :=
  entityBytes rd ++ entityBytes wr ++ snSetBytes e bH bL n ms ++ enc e count 4

/-- `createSubmessageAcknack` (extra flag: final bit 1). -/
def subAcknack (e : Endianness) (final : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) (count : Nat) : List Nat :=
  submessage e idAcknack final.toNat (acknackBody e rd wr bH bL n ms count)

/-- An ACKNACK body is 24 + 4·⌈numBits/32⌉ octets. -/
theorem acknackBody_length (e : Endianness) (rd wr : Nat × Nat × Nat × Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) (c : Nat) :
    (acknackBody e rd wr bH bL n ms c).length = 24 + 4 * numWords n := by
  simp [acknackBody, entity_length, snSet_length, enc_length]; omega

/-- An ACKNACK submessage starts with id 0x06. -/
theorem subAcknack_id (e : Endianness) (f : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) (c : Nat) :
    (subAcknack e f rd wr bH bL n ms c).head? = some 0x06 := rfl

/-- GAP body: reader, writer, gapStart, gapList. -/
def gapBody (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) : List Nat :=
  entityBytes rd ++ entityBytes wr ++ seqNumBytes e sH sL ++ snSetBytes e bH bL n ms

/-- `createSubmessageGap` (no extra flags). -/
def subGap (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) : List Nat :=
  submessage e idGap 0 (gapBody e rd wr sH sL bH bL n ms)

/-- A GAP body is 28 + 4·⌈numBits/32⌉ octets. -/
theorem gapBody_length (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) :
    (gapBody e rd wr sH sL bH bL n ms).length = 28 + 4 * numWords n := by
  simp [gapBody, entity_length, seqNum_length, snSet_length]; omega

/-- A GAP submessage starts with id 0x08. -/
theorem subGap_id (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) :
    (subGap e rd wr sH sL bH bL n ms).head? = some 0x08 := rfl

/-- `PID_SENTINEL`, terminating an inline QoS list. -/
def sentinel (e : Endianness) : List Nat := enc e 0x0001 2 ++ enc e 0 2

/-- DATA body: extraFlags, octetsToInlineQos = 16, reader, writer, writerSN,
    QoS (if Q) terminated by the sentinel, payload (if D or K). -/
def dataBody (e : Endianness) (q dk : Bool) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (qos : List (Nat × List Nat)) (payload : List Nat) : List Nat :=
  [0, 0] ++ enc e 16 2 ++ entityBytes rd ++ entityBytes wr ++ seqNumBytes e sH sL ++
    (if q then (qos.map (fun p => paramBytes e p.1 p.2)).flatten ++ sentinel e else []) ++
    (if dk then payload else [])

/-- The fixed part of a DATA body is 20 octets: without QoS or payload that is all. -/
theorem dataBody_min_length (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int)
    (sL : Nat) (qos : List (Nat × List Nat)) (p : List Nat) :
    (dataBody e false false rd wr sH sL qos p).length = 20 := by
  simp [dataBody, enc_length, entity_length, seqNum_length]

/-- With data and no QoS the payload follows the 20 fixed octets. -/
theorem dataBody_payload (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int)
    (sL : Nat) (qos : List (Nat × List Nat)) (p : List Nat) :
    (dataBody e false true rd wr sH sL qos p).drop 20 = p := by
  have h : dataBody e false true rd wr sH sL qos p =
      ([0, 0] ++ enc e 16 2 ++ entityBytes rd ++ entityBytes wr ++ seqNumBytes e sH sL) ++ p := by
    simp [dataBody]
  rw [h]; apply List.drop_left'
  simp [enc_length, entity_length, seqNum_length]

/-- octetsToInlineQos counts the 16 octets from after that field to the QoS:
    reader (4) + writer (4) + writerSN (8). -/
theorem octetsToInlineQos_correct (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int)
    (sL : Nat) : (entityBytes rd ++ entityBytes wr ++ seqNumBytes e sH sL).length = 16 := by
  simp [entity_length, seqNum_length]

/-- `createSubmessageData` (extra flags: Q bit 1, D bit 2, K bit 3). -/
def subData (e : Endianness) (q d k : Bool) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (qos : List (Nat × List Nat)) (payload : List Nat) : List Nat :=
  submessage e idData (q.toNat + 2 * d.toNat + 4 * k.toNat)
    (dataBody e q (d || k) rd wr sH sL qos payload)

/-- A DATA submessage starts with id 0x15. -/
theorem subData_id (e : Endianness) (q d k : Bool) (rd wr : Nat × Nat × Nat × Nat) (sH : Int)
    (sL : Nat) (qos : List (Nat × List Nat)) (p : List Nat) :
    (subData e q d k rd wr sH sL qos p).head? = some 0x15 := rfl

-- § full messages

/-- `createMessageX`: header with the participant's GUID prefix, then the submessage. -/
def fullMessage (major minor : Nat) (vendor : Nat × Nat) (pfx sub : List Nat) : List Nat :=
  headerBytes major minor vendor pfx ++ sub

/-- A full message is 20 octets of header plus the submessage. -/
theorem fullMessage_length (a b : Nat) (v : Nat × Nat) (p s : List Nat) (hp : p.length = 12) :
    (fullMessage a b v p s).length = 20 + s.length := by
  simp [fullMessage, List.length_append, header_length a b v p hp]

/-- A full message starts with "RTPS". -/
theorem fullMessage_magic (a b : Nat) (v : Nat × Nat) (p s : List Nat) :
    (fullMessage a b v p s).take 4 = rtpsMagic := by
  simp [fullMessage, headerBytes, rtpsMagic]

/-- The submessage starts right after the 20-octet header. -/
theorem fullMessage_sub (a b : Nat) (v : Nat × Nat) (p s : List Nat) (hp : p.length = 12) :
    (fullMessage a b v p s).drop 20 = s := by
  have := header_length a b v p hp
  simp [fullMessage, List.drop_append_eq_append_drop, this]

/-- `createMessageHeartbeat` is 52 octets. -/
theorem msgHeartbeat_length (a b : Nat) (v : Nat × Nat) (p : List Nat) (hp : p.length = 12)
    (e : Endianness) (f l : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (fH : Int) (fL : Nat) (lH : Int) (lL c : Nat) :
    (fullMessage a b v p (subHeartbeat e f l rd wr fH fL lH lL c)).length = 52 := by
  rw [fullMessage_length _ _ _ _ _ hp, subHeartbeat_length]

/-- `createMessageAcknack` is 48 + 4·⌈numBits/32⌉ octets. -/
theorem msgAcknack_length (a b : Nat) (v : Nat × Nat) (p : List Nat) (hp : p.length = 12)
    (e : Endianness) (f : Bool) (rd wr : Nat × Nat × Nat × Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) (c : Nat) :
    (fullMessage a b v p (subAcknack e f rd wr bH bL n ms c)).length = 48 + 4 * numWords n := by
  rw [fullMessage_length _ _ _ _ _ hp, subAcknack, submessage_length, acknackBody_length]; omega

/-- `createMessageGap` is 52 + 4·⌈numBits/32⌉ octets. -/
theorem msgGap_length (a b : Nat) (v : Nat × Nat) (p : List Nat) (hp : p.length = 12)
    (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (bH : Int) (bL n : Nat) (ms : List Nat) :
    (fullMessage a b v p (subGap e rd wr sH sL bH bL n ms)).length = 52 + 4 * numWords n := by
  rw [fullMessage_length _ _ _ _ _ hp, subGap, submessage_length, gapBody_length]; omega

/-- `createMessageData` with neither QoS nor payload is 44 octets. -/
theorem msgData_min_length (a b : Nat) (v : Nat × Nat) (p : List Nat) (hp : p.length = 12)
    (e : Endianness) (rd wr : Nat × Nat × Nat × Nat) (sH : Int) (sL : Nat)
    (qos : List (Nat × List Nat)) (pl : List Nat) :
    (fullMessage a b v p (subData e false false false rd wr sH sL qos pl)).length = 44 := by
  rw [fullMessage_length _ _ _ _ _ hp, subData, submessage_length]
  simp [dataBody_min_length]

end Moonds.Rtps.Serializer
