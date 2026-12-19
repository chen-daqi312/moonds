/-!
# MODULE: rtps_submessage_kinds
SOURCES: include/eprosimartps/rtps_messages.h
The RTPS message `Header_t` (version, vendor, GUID prefix) and the `SubmessageKind`
enumeration with its fixed one-octet identifiers.

## Source semantics
Each sentence is followed by the theorem(s) proving it.
1. `Header_t` holds a protocol version, a vendor id and a GUID prefix.
   [header_fields]
2. Its constructor sets the version to `PROTOCOLVERSION` (macro from rtps_common.h).
   [header_default_version]
3. The constructor keeps the vendor id and GUID prefix it is given.
   [header_vendor, header_prefix]
4. `SubmessageKind` has thirteen kinds. [kind_mem_all, kind_count]
5. The ids are PAD 0x01, ACKNACK 0x06, HEARTBEAT 0x07, GAP 0x08, INFO_TS 0x09,
   INFO_SRC 0x0c, INFO_REPLY_IP4 0x0d, INFO_DST 0x0e, INFO_REPLY 0x0f, NACK_FRAG 0x12,
   HEARTBEAT_FRAG 0x13, DATA 0x15, DATA_FRAG 0x16. [id_pad … id_dataFrag]
6. The ids are pairwise distinct, so an id octet determines the kind.
   [ids_nodup, id_injective]
7. Every id fits in the one-octet submessageId field and none is zero.
   [id_lt_256, id_pos]
8. Decoding an id octet gives the kind with that id, and only that kind.
   [ofId_id, ofId_sound]
9. An octet that is no kind's id decodes to nothing. [ofId_unassigned, ofId_none_iff]

## Form template identifiers
* `Header_t` → `Header`; constructor → `Header.mk0`; `PROTOCOLVERSION` → `protocolVersion`
* `ProtocolVersion_t` → `ProtocolVersion`; `VendorId_t` → `Nat × Nat`; `GuidPrefix_t` → `List Nat`
* `SubmessageKind` → `Kind`; enumerator value → `Kind.id`; decoding → `Kind.ofId`
-/

namespace Moonds.Rtps.Kinds

-- § header

/-- `ProtocolVersion_t`. -/
structure ProtocolVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

/-- `Header_t`. -/
structure Header where
  version : ProtocolVersion
  vendorId : Nat × Nat
  guidPrefix : List Nat
  deriving Repr

/-- The constructor of `Header_t`: version := PROTOCOLVERSION. -/
def Header.mk0 (protocolVersion : ProtocolVersion) (vendor : Nat × Nat) (pfx : List Nat) :
    Header := { version := protocolVersion, vendorId := vendor, guidPrefix := pfx }

/-- A header is exactly its three fields: version, vendor id, GUID prefix. -/
theorem header_fields (h : Header) : h = ⟨h.version, h.vendorId, h.guidPrefix⟩ := rfl

/-- A constructed header carries the library's protocol version. -/
theorem header_default_version (pv : ProtocolVersion) (v : Nat × Nat) (p : List Nat) :
    (Header.mk0 pv v p).version = pv := rfl

/-- A constructed header keeps the vendor id it was given. -/
theorem header_vendor (pv : ProtocolVersion) (v : Nat × Nat) (p : List Nat) :
    (Header.mk0 pv v p).vendorId = v := rfl

/-- A constructed header keeps the GUID prefix it was given. -/
theorem header_prefix (pv : ProtocolVersion) (v : Nat × Nat) (p : List Nat) :
    (Header.mk0 pv v p).guidPrefix = p := rfl

-- § kinds

/-- `SubmessageKind`. -/
inductive Kind where
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4
  | infoDst | infoReply | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

/-- The id octet of each kind, as in the source. -/
def Kind.id : Kind → Nat
  | .pad => 0x01 | .acknack => 0x06 | .heartbeat => 0x07 | .gap => 0x08
  | .infoTs => 0x09 | .infoSrc => 0x0c | .infoReplyIp4 => 0x0d | .infoDst => 0x0e
  | .infoReply => 0x0f | .nackFrag => 0x12 | .heartbeatFrag => 0x13
  | .data => 0x15 | .dataFrag => 0x16

/-- All kinds, in source order. -/
def Kind.all : List Kind :=
  [.pad, .acknack, .heartbeat, .gap, .infoTs, .infoSrc, .infoReplyIp4, .infoDst,
   .infoReply, .nackFrag, .heartbeatFrag, .data, .dataFrag]

/-- Decode an id octet. -/
def Kind.ofId (n : Nat) : Option Kind := Kind.all.find? (fun k => k.id == n)

/-- Every kind is one of the listed thirteen. -/
theorem kind_mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> decide

/-- There are thirteen kinds. -/
theorem kind_count : Kind.all.length = 13 := rfl

/-- PAD = 0x01. -/
theorem id_pad : Kind.pad.id = 0x01 := rfl
/-- ACKNACK = 0x06. -/
theorem id_acknack : Kind.acknack.id = 0x06 := rfl
/-- HEARTBEAT = 0x07. -/
theorem id_heartbeat : Kind.heartbeat.id = 0x07 := rfl
/-- GAP = 0x08. -/
theorem id_gap : Kind.gap.id = 0x08 := rfl
/-- INFO_TS = 0x09. -/
theorem id_infoTs : Kind.infoTs.id = 0x09 := rfl
/-- INFO_SRC = 0x0c. -/
theorem id_infoSrc : Kind.infoSrc.id = 0x0c := rfl
/-- INFO_REPLY_IP4 = 0x0d. -/
theorem id_infoReplyIp4 : Kind.infoReplyIp4.id = 0x0d := rfl
/-- INFO_DST = 0x0e. -/
theorem id_infoDst : Kind.infoDst.id = 0x0e := rfl
/-- INFO_REPLY = 0x0f. -/
theorem id_infoReply : Kind.infoReply.id = 0x0f := rfl
/-- NACK_FRAG = 0x12. -/
theorem id_nackFrag : Kind.nackFrag.id = 0x12 := rfl
/-- HEARTBEAT_FRAG = 0x13. -/
theorem id_heartbeatFrag : Kind.heartbeatFrag.id = 0x13 := rfl
/-- DATA = 0x15. -/
theorem id_data : Kind.data.id = 0x15 := rfl
/-- DATA_FRAG = 0x16. -/
theorem id_dataFrag : Kind.dataFrag.id = 0x16 := rfl

/-- Ids are pairwise distinct. -/
theorem ids_nodup : (Kind.all.map Kind.id).Nodup := by decide

/-- The id determines the kind. -/
theorem id_injective (a b : Kind) (h : a.id = b.id) : a = b := by
  cases a <;> cases b <;> simp_all [Kind.id]

/-- Every id fits in one octet. -/
theorem id_lt_256 (k : Kind) : k.id < 256 := by cases k <;> decide

/-- No kind uses id 0. -/
theorem id_pos (k : Kind) : 0 < k.id := by cases k <;> decide

/-- Decoding the id of a kind gives that kind. -/
theorem ofId_id (k : Kind) : Kind.ofId k.id = some k := by cases k <;> decide

/-- Whatever an octet decodes to has that octet as its id. -/
theorem ofId_sound (n : Nat) (k : Kind) (h : Kind.ofId n = some k) : k.id = n := by
  have := List.find?_some h
  simpa using this

/-- An unassigned octet (e.g. 0x02) decodes to nothing. -/
theorem ofId_unassigned : Kind.ofId 0x02 = none := by decide

/-- An octet decodes to nothing exactly when no kind has it as id. -/
theorem ofId_none_iff (n : Nat) : Kind.ofId n = none ↔ ∀ k : Kind, k.id ≠ n := by
  constructor
  · intro h k hk
    rw [← hk, ofId_id] at h
    cases h
  · intro h
    cases hc : Kind.ofId n with
    | none => rfl
    | some k => exact absurd (ofId_sound n k hc) (h k)

end Moonds.Rtps.Kinds
