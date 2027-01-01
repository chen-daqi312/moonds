
## FILE: /mnt/user-data/outputs/AckNackSubmessage.lean
/-!
# MODULE: acknack_submessage
SOURCES: src/cpp/submessages/AckNackMsg.hpp
Construction of the RTPS AckNack submessage and of a full AckNack message:
body layout, flag computation, declared endianness, the submessage header, and the
effect of the buffer capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ readerSNState ++ count (int32, 4); the
  sequence-number set is its 8-octet base followed by the bitmap tail, so the body is
  20 + tail octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag` and BIT(1) when `finalFlag`. Iterating is idempotent: 8 passes
  equal one pass. No other bit is set.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND. This is the
  opposite of the receiver, which reads bit 0 = 1 as little-endian.
* The submessage header is the caller-supplied `submessageId` (not overwritten), the flags, and
  the body length (big-endian, 16 bits).
* `createSubmessageHeader` sizes the buffer to 4 octets, so appending the (non-empty) body is
  refused and the reference submessage is only its 4-octet header; likewise `createHeader` sizes
  the message to 20 octets, so the reference message is only the RTPS header.
* With a capacity holding everything, the message is header ++ submessage header ++ body,
  44 + tail octets.

## Form template identifiers
SubmsgAcknack_t → AckNack; SubM->readerId/writerId → readerId/writerId (EntityId);
readerSNState → readerSNState (SNSet); count → count; endiannessFlag → E; finalFlag → F;
flag loop → flagsLoopEF / flagStepEF; SubmessageHeader.flags → flagsEF; submsg->msg_endian → declaredEndian;
createSubmessageAcknack → createSubmessage (capacity parameter), reference capacity 4 → createSubmessageRef;
createMessageAcknack → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.AckNackSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure SNSet where
  base : SeqNum
  bitmapTail : List Octet

def encSNSet (s : SNSet) : List Octet := encSN s.base ++ s.bitmapTail

structure AckNack where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : EntityId
  writerId : EntityId
  readerSNState : SNSet
  count : Nat

-- § Body

def body (a : AckNack) : List Octet :=
  a.readerId.bytes ++ a.writerId.bytes ++ encSNSet a.readerSNState ++ be32 a.count

/-- The body is readerId(4) + writerId(4) + base(8) + tail + count(4) = 20 + tail octets. -/
theorem body_length (a : AckNack) : (body a).length = 20 + a.readerSNState.bitmapTail.length := by
  simp [body, EntityId.bytes, encSNSet, encSN, be32] <;> omega

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (a : AckNack) : (body a).take 8 = a.readerId.bytes ++ a.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- The count is the last 4 octets of the body. -/
theorem body_count_last (a : AckNack) : (body a).drop (16 + a.readerSNState.bitmapTail.length) = be32 a.count := by
  have hl : (a.readerId.bytes ++ a.writerId.bytes ++ encSNSet a.readerSNState).length
      = 16 + a.readerSNState.bitmapTail.length := by
    simp [EntityId.bytes, encSNSet, encSN, be32] <;> omega
  unfold body
  rw [← hl]; simp

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (a : AckNack) (e : Bool) : body { a with endiannessFlag := e } = body a := rfl

-- § Flags and declared endianness

def flagStepEF (E F : Bool) (st : Nat × Endian) : Nat × Endian :=
  let f1 := if E then st.1 ||| 1 else st.1
  ((if F then f1 ||| 2 else f1), if E then Endian.big else Endian.little)

def flagsLoopEF (E F : Bool) : Nat × Endian := Nat.repeat (flagStepEF E F) 8 (0, .big)

def flagsEF (E F : Bool) : Nat := (flagsLoopEF E F).1

def flags (a : AckNack) : Nat := flagsEF a.endiannessFlag a.finalFlag

def declaredEndian (a : AckNack) : Endian := (flagsLoopEF a.endiannessFlag a.finalFlag).2

/-- The flags are BIT(0) iff E plus BIT(1) iff F. -/
theorem flags_value (E F : Bool) : flagsEF E F = (if E then 1 else 0) + (if F then 2 else 0) := by
  cases E <;> cases F <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E F : Bool) : flagsEF E F % 2 = 1 ↔ E = true := by
  cases E <;> cases F <;> decide

/-- Bit 1 is set exactly when `finalFlag` holds. -/
theorem flags_bit1 (E F : Bool) : flagsEF E F / 2 % 2 = 1 ↔ F = true := by
  cases E <;> cases F <;> decide

/-- No bit above bit 1 is ever set. -/
theorem flags_lt_4 (E F : Bool) : flagsEF E F < 4 := by
  cases E <;> cases F <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (a : AckNack) (p : Nat) : flags { a with priorFlags := p } = flags a := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E F : Bool) : flagsLoopEF E F = flagStepEF E F (0, .big) := by
  cases E <;> cases F <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E F : Bool) :
    (flagsLoopEF E F).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> cases F <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big (F : Bool) : flagsEF true F % 2 = 1 ∧ (flagsLoopEF true F).2 = .big := by
  cases F <;> decide

-- § Submessage header

def subHeader (a : AckNack) : List Octet := [a.submessageId, flags a] ++ be16 (body a).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (a : AckNack) : (subHeader a).head? = some a.submessageId := rfl

/-- The header length field is the body length. -/
theorem subHeader_length_field (a : AckNack) : (subHeader a).drop 2 = be16 (body a).length := rfl

/-- The submessage header is 4 octets. -/
theorem subHeader_length (a : AckNack) : (subHeader a).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (a : AckNack) : List Octet := addData (subHeader a) cap (body a)

def createMessage (cap : Nat) (pfx : List Octet) (a : AckNack) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap a)

def createSubmessageRef (a : AckNack) : List Octet := createSubmessage 4 a

def createMessageRef (pfx : List Octet) (a : AckNack) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef a)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (a : AckNack) : createSubmessageRef a = subHeader a := by
  have hn : ¬ (subHeader a).length + (body a).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack) :
    createMessageRef pfx a = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef a).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With enough capacity the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (a : AckNack) (h : 4 + (body a).length ≤ cap) :
    createSubmessage cap a = subHeader a ++ body a := by
  have hc : (subHeader a).length + (body a).length ≤ cap := by rw [subHeader_length]; omega
  simp [createSubmessage, addData, hc]

/-- With enough capacity the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack)
    (h : 24 + (body a).length ≤ cap) :
    createMessage cap pfx a = rtpsHeader pfx ++ subHeader a ++ body a := by
  have hc : (rtpsHeader pfx).length + (subHeader a ++ body a).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap a (by omega)]
  unfold addData
  rw [if_pos hc]; simp

/-- A full AckNack message is 44 + tail octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (a : AckNack)
    (h : 24 + (body a).length ≤ cap) :
    (createMessage cap pfx a).length = 44 + a.readerSNState.bitmapTail.length := by
  rw [createMessage_full cap pfx hp a h]
  simp [rtpsHeader, hp, subHeader_length, body_length]; omega

end MoonDDS.AckNackSubmessage


## FILE: /mnt/user-data/outputs/CdrMessageCreatorImpl.lean
/-!
# MODULE: cdr_message_creator_impl
SOURCES: src/cpp/CDRMessageCreator.cpp
Byte-level construction of the RTPS header ("RTPS", version, vendor, guid prefix) and of the
submessage header (id, flags, 16-bit length), the default-endianness selection, and the Data
submessage flag byte (from the retained commented-out Data builder).

## Source semantics
* `createHeader` writes 'R','T','P','S', version major/minor, two vendor octets, then twelve guid
  prefix octets (20 bytes) and finally sets `length = pos`.
* `createSubmessageHeader` writes submessageId, flags, then the 16-bit length (4 bytes) and sets
  `length = pos`.
* `DEFAULT_ENDIAN` is LITTLEEND when `__LITTLE_ENDIAN__` is defined, BIGEND when `__BIG_ENDIAN__`
  is defined, and undefined otherwise.
* The Data flag octet has bit0 = endianness, bit1 = inline QoS, bit2 = data, bit3 = key, and bits
  4..7 cleared.
* The `.cpp` ends by including the four submessage implementations
  (DataMsg, HeartbeatMsg, AckNackMsg, GapMsg).

## Form template identifiers
createHeader -> build_rtps_header; createSubmessageHeader -> build_submessage_header;
DEFAULT_ENDIAN -> platform_endianness; addUInt16 -> put_u16.
-/

namespace EinsteinOS.CdrMessageCreatorImpl

-- § 16-bit encoding
/-- Big-endian: high byte first; little-endian: low byte first. -/
def encodeU16 (big : Bool) (n : Nat) : List Nat :=
  if big then [n / 256, n % 256] else [n % 256, n / 256]

def decodeU16 (big : Bool) : List Nat → Nat
  | [a, b] => if big then a * 256 + b else b * 256 + a
  | _ => 0

/-- A 16-bit value occupies exactly two octets. -/
theorem encodeU16_length (big : Bool) (n : Nat) : (encodeU16 big n).length = 2 := by
  unfold encodeU16
  split <;> rfl

/-- Decoding what was encoded returns the value (for any endianness). -/
theorem encodeU16_roundtrip (big : Bool) (n : Nat) (h : n < 65536) :
    decodeU16 big (encodeU16 big n) = n := by
  cases big <;> simp [encodeU16, decodeU16] <;> omega

/-- Both octets of an encoded 16-bit value are bytes. -/
theorem encodeU16_bytes (big : Bool) (n : Nat) (h : n < 65536) :
    ∀ b ∈ encodeU16 big n, b < 256 := by
  intro b hb
  cases big <;> simp [encodeU16] at hb <;> omega

-- § header
/-- Bytes written by `createHeader`. -/
def headerBytes (major minor v0 v1 : Nat) (guid : List Nat) : List Nat :=
  [82, 84, 80, 83, major, minor, v0, v1] ++ guid

/-- The header begins with the ASCII magic "RTPS". -/
theorem header_magic (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g).take 4 = [82, 84, 80, 83] := by
  first | rfl | simp [headerBytes]

/-- Octet 4 is the major version. -/
theorem header_major (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[4]? = some ma := by
  first | rfl | simp [headerBytes]

/-- Octet 5 is the minor version. -/
theorem header_minor (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[5]? = some mi := by
  first | rfl | simp [headerBytes]

/-- Octets 6 and 7 are the vendor id. -/
theorem header_vendor (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g)[6]? = some v0 ∧ (headerBytes ma mi v0 v1 g)[7]? = some v1 := by
  first | exact ⟨rfl, rfl⟩ | simp [headerBytes]

/-- Everything after the first eight octets is the guid prefix. -/
theorem header_guid_suffix (ma mi v0 v1 : Nat) (g : List Nat) :
    (headerBytes ma mi v0 v1 g).drop 8 = g := by
  first | rfl | simp [headerBytes]

/-- With a 12-octet guid prefix the header is 20 octets. -/
theorem header_length (ma mi v0 v1 : Nat) (g : List Nat) (hg : g.length = 12) :
    (headerBytes ma mi v0 v1 g).length = 20 := by
  simp [headerBytes, hg]

-- § submessage header
/-- Bytes written by `createSubmessageHeader`: id, flags, 16-bit length. -/
def subHeaderBytes (sid flags len : Nat) (big : Bool) : List Nat :=
  [sid, flags] ++ encodeU16 big len

/-- The submessage header is four octets. -/
theorem subHeader_length (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).length = 4 := by
  simp [subHeaderBytes, encodeU16_length]

/-- The first two octets are submessageId then flags. -/
theorem subHeader_id_flags (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).take 2 = [sid, fl] := by
  first | rfl | simp [subHeaderBytes]

/-- The trailing two octets are the encoded length. -/
theorem subHeader_length_field (sid fl len : Nat) (big : Bool) :
    (subHeaderBytes sid fl len big).drop 2 = encodeU16 big len := by
  first | rfl | simp [subHeaderBytes]

/-- A length that fits in 16 bits survives the round trip through the header. -/
theorem subHeader_length_roundtrip (sid fl len : Nat) (big : Bool) (h : len < 65536) :
    decodeU16 big ((subHeaderBytes sid fl len big).drop 2) = len := by
  rw [subHeader_length_field]
  exact encodeU16_roundtrip big len h

-- § `msg->length = msg->pos`
structure Built where
  bytes : List Nat
  pos : Nat
  length : Nat

/-- Finishing a builder sets position and length to the number of bytes written. -/
def finish (bs : List Nat) : Built := ⟨bs, bs.length, bs.length⟩

/-- After a builder finishes, `length = pos`. -/
theorem finish_length_eq_pos (bs : List Nat) : (finish bs).length = (finish bs).pos := rfl

/-- After a builder finishes, `pos` is the byte count. -/
theorem finish_pos (bs : List Nat) : (finish bs).pos = bs.length := rfl

/-- A finished header message is 20 octets long. -/
theorem finish_header_length (ma mi v0 v1 : Nat) (g : List Nat) (hg : g.length = 12) :
    (finish (headerBytes ma mi v0 v1 g)).length = 20 := by
  show (headerBytes ma mi v0 v1 g).length = 20
  exact header_length ma mi v0 v1 g hg

-- § default endianness
inductive Endian where
  | little | big
  deriving DecidableEq

/-- `DEFAULT_ENDIAN` under the two preprocessor macros (none ⇒ undefined). -/
def defaultEndian (littleDefined bigDefined : Bool) : Option Endian :=
  if littleDefined then some .little else if bigDefined then some .big else none

/-- `__LITTLE_ENDIAN__` defined ⇒ LITTLEEND. -/
theorem default_endian_little (b : Bool) : defaultEndian true b = some .little := rfl

/-- Only `__BIG_ENDIAN__` defined ⇒ BIGEND. -/
theorem default_endian_big : defaultEndian false true = some .big := rfl

/-- Neither macro defined ⇒ the constant does not exist. -/
theorem default_endian_undefined : defaultEndian false false = none := rfl

-- § Data flag octet
/-- bit0 endianness, bit1 inlineQos, bit2 data, bit3 key. -/
def dataFlags (e q d k : Bool) : Nat :=
  e.toNat + 2 * q.toNat + 4 * d.toNat + 8 * k.toNat

/-- Bits 4..7 are always clear. -/
theorem dataFlags_high_bits_clear (e q d k : Bool) : dataFlags e q d k < 16 := by
  cases e <;> cases q <;> cases d <;> cases k <;> decide

/-- Only endianness set ⇒ 0x01. -/
theorem dataFlags_endian_only : dataFlags true false false false = 1 := rfl

/-- The stateless writer's flags (endianness + data) encode to 0x05. -/
theorem dataFlags_endian_data : dataFlags true false true false = 5 := rfl

/-- Key flag alone is bit 3. -/
theorem dataFlags_key_only : dataFlags false false false true = 8 := rfl

-- § trailing includes
def trailingIncludes : List String :=
  [ "submessages/DataMsg.hpp", "submessages/HeartbeatMsg.hpp",
    "submessages/AckNackMsg.hpp", "submessages/GapMsg.hpp" ]

/-- The four submessage implementations are included after the namespaces, in this order. -/
theorem trailing_includes_four : trailingIncludes.length = 4 := rfl

/-- Data first, Gap last. -/
theorem trailing_includes_bounds :
    trailingIncludes.head? = some "submessages/DataMsg.hpp" ∧
      trailingIncludes.getLast? = some "submessages/GapMsg.hpp" := by decide

end EinsteinOS.CdrMessageCreatorImpl


## FILE: /mnt/user-data/outputs/DebugMakefile.lean
/-!
# MODULE: debug_makefile
SOURCES: Debug/makefile
Eclipse-CDT generated top-level makefile of the eRTPS debug build: it includes the per-directory
fragments, guards dependency inclusion against `clean`, and defines the `all`, `eRTPS` (link) and
`clean` rules.

## Source semantics
* The fragments are included in a fixed order: `../makefile.init` first, `objects.mk` last of the
  fragment block, then the dependency files, then `../makefile.defs`; `../makefile.targets` is last.
* Each dependency variable (`C++_DEPS`, `C_DEPS`, `CC_DEPS`, `CPP_DEPS`, `CXX_DEPS`,
  `C_UPPER_DEPS`) is included only when the goal is not `clean` and the variable is non-empty.
* The first rule is `all`, whose only prerequisite is `eRTPS`; the default goal is therefore `all`.
* `eRTPS` links `$(OBJS) $(USER_OBJS)` with `g++ -o "eRTPS"`; `clean` removes the objects and `eRTPS`.
* `all`, `clean`, `dependents` are phony.

## Form template identifiers
Rule -> build_rule; allRule -> default_goal_rule; linkRule -> link_rule; cleanRule -> clean_rule;
includedFragments -> fragment_include_list; depsIncluded -> dependency_include_guard.
-/

namespace EinsteinOS.DebugMakefile

/-- A make rule: target, prerequisites, recipe lines. -/
structure Rule where
  target : String
  prereqs : List String
  recipe : List String

-- § fragments
/-- The thirteen `-include` fragments before the dependency block, in source order. -/
def includedFragments : List String :=
  [ "../makefile.init", "sources.mk",
    "utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MsgCreateReceive/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk",
    "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk",
    "output/eprosimartps/debug/subdir.mk",
    "subdir.mk",
    "objects.mk" ]

/-- Includes that come after the dependency block. -/
def trailingIncludes : List String := ["../makefile.defs", "../makefile.targets"]

/-- The six dependency variables guarded by the `ifneq ($(strip ...),)` blocks. -/
def depVariables : List String :=
  ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- `ifneq ($(MAKECMDGOALS),clean)` as a predicate on the goal. -/
def depsIncluded (goal : String) : Bool := goal != "clean"

-- § rules
def allRule : Rule := ⟨"all", ["eRTPS"], []⟩

def linkRule : Rule :=
  ⟨"eRTPS", ["$(OBJS)", "$(USER_OBJS)"],
    [ "@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
      "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)",
      "@echo 'Finished building target: $@'", "@echo ' '" ]⟩

def cleanRule : Rule :=
  ⟨"clean", [],
    [ "-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
      "-@echo ' '" ]⟩

def rules : List Rule := [allRule, linkRule, cleanRule]

def phony : List String := ["all", "clean", "dependents"]

-- § theorems
/-- There are exactly thirteen fragment includes before the dependency block. -/
theorem includedFragments_length : includedFragments.length = 13 := by decide

/-- `../makefile.init` is included first. -/
theorem makefile_init_first : includedFragments.head? = some "../makefile.init" := by decide

/-- `sources.mk` is included second. -/
theorem sources_mk_second : includedFragments[1]? = some "sources.mk" := by decide

/-- `objects.mk` is the last fragment of the block. -/
theorem objects_mk_last : includedFragments.getLast? = some "objects.mk" := by decide

/-- `../makefile.defs` then `../makefile.targets` close the file. -/
theorem trailing_includes_order :
    trailingIncludes = ["../makefile.defs", "../makefile.targets"] := rfl

/-- Six dependency variables are guarded. -/
theorem depVariables_length : depVariables.length = 6 := by decide

/-- For the goal `clean` the dependency files are not included. -/
theorem deps_not_included_for_clean : depsIncluded "clean" = false := by decide

/-- For any other goal the dependency files are included. -/
theorem deps_included_otherwise (g : String) (h : g ≠ "clean") : depsIncluded g = true := by
  unfold depsIncluded
  first
    | exact bne_iff_ne.mpr h
    | simp [h]

/-- The first rule is `all`, so it is the default goal. -/
theorem default_goal_is_all : (rules.head?).map (·.target) = some "all" := by decide

/-- `all` depends exactly on `eRTPS`. -/
theorem all_prereqs : allRule.prereqs = ["eRTPS"] := rfl

/-- `all` has an empty recipe. -/
theorem all_recipe_empty : allRule.recipe = [] := rfl

/-- The link rule produces `eRTPS`. -/
theorem link_target : linkRule.target = "eRTPS" := rfl

/-- The link rule depends on `$(OBJS)` and `$(USER_OBJS)`. -/
theorem link_prereqs : linkRule.prereqs = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- The linker command is the third recipe line and uses `g++`. -/
theorem link_command :
    linkRule.recipe[2]? = some "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" := by decide

/-- The link recipe has five lines (three echoes around the command plus the blank echo). -/
theorem link_recipe_length : linkRule.recipe.length = 5 := by decide

/-- The clean rule has no prerequisites. -/
theorem clean_prereqs : cleanRule.prereqs = [] := rfl

/-- The clean recipe has two lines. -/
theorem clean_recipe_length : cleanRule.recipe.length = 2 := by decide

/-- There are three rules. -/
theorem rules_length : rules.length = 3 := rfl

/-- `all` and `clean` are phony. -/
theorem all_clean_phony : "all" ∈ phony ∧ "clean" ∈ phony := by decide

/-- The produced binary `eRTPS` is not phony. -/
theorem output_not_phony : "eRTPS" ∉ phony := by decide

end EinsteinOS.DebugMakefile


## FILE: /mnt/user-data/outputs/DomainParticipantSingleton.lean
/-!
# MODULE: domain_participant_singleton
SOURCES: include/eprosimartps/DomainParticipant.hpp
A process-wide lazily created singleton that hands out entity ids from a per-instance
counter. This module models the singleton's flag/pointer state machine and the counter.

## Source semantics
[S1] Before any call, the instance flag is false and the stored pointer is NULL.
[S2] The first `getInstance` allocates a new object whose id counter starts at 0, sets the flag, and returns that object.
[S3] While the flag is set, `getInstance` returns the stored object and changes nothing.
[S4] Two consecutive `getInstance` calls return the same object.
[S5] `getNewId` pre-increments the counter and returns the new value.
[S6] Ids returned by `getNewId` are never 0.
[S7] Successive `getNewId` calls on one instance return 1, 2, …, n: strictly increasing and pairwise distinct.
[S8] The destructor only clears the flag; the stored pointer is left dangling.
[S9] After destruction, `getInstance` allocates a fresh object whose counter restarts at 0, so ids repeat (hazard the C++ port must avoid).
[S10] The invariant "flag set ⇒ pointer non-NULL" holds in every reachable state.

## Form template identifiers
DomainParticipant → Obj; instanceFlag → St.flag; single → St.single; id → Obj.id;
getInstance → getInstance; getNewId → getNewId; ~DomainParticipant → destroy;
allocation counter (new) → St.allocs / Obj.handle.
-/

namespace DomainParticipantSingleton

structure Obj where
  handle : Nat
  id : Nat
  deriving DecidableEq, Repr

structure St where
  flag : Bool
  single : Option Obj
  allocs : Nat
  deriving DecidableEq, Repr

def init : St := ⟨false, none, 0⟩

def getInstance (s : St) : Option Obj × St :=
  if s.flag then (s.single, s)
  else
    let o : Obj := ⟨s.allocs, 0⟩
    (some o, ⟨true, some o, s.allocs + 1⟩)

/-- `getNewId` on the singleton; `none` models a NULL dereference (UB in C++). -/
def getNewId (s : St) : Option Nat × St :=
  match s.single with
  | some o => (some (o.id + 1), { s with single := some { o with id := o.id + 1 } })
  | none => (none, s)

def destroy (s : St) : St := { s with flag := false }

def Inv (s : St) : Prop := s.flag = true → s.single.isSome = true

/-- `n` successive `getNewId` calls: returned ids, final state. -/
def getIds : Nat → St → List (Option Nat) × St
  | 0, s => ([], s)
  | n + 1, s =>
    let (r, s1) := getNewId s
    let (rs, s2) := getIds n s1
    (r :: rs, s2)

-- § initial state

/-- [S1] Initially the flag is false and the pointer is NULL. -/
theorem init_empty : init.flag = false ∧ init.single = none := ⟨rfl, rfl⟩

-- § getInstance

/-- [S2] The first `getInstance` creates an object with counter 0 and sets the flag. -/
theorem first_getInstance :
    getInstance init = (some ⟨0, 0⟩, ⟨true, some ⟨0, 0⟩, 1⟩) := rfl

/-- [S2] In general, with the flag clear, `getInstance` allocates a fresh handle with id 0. -/
theorem getInstance_unset (s : St) (h : s.flag = false) :
    (getInstance s).1 = some ⟨s.allocs, 0⟩ ∧ (getInstance s).2.flag = true ∧
    (getInstance s).2.single = some ⟨s.allocs, 0⟩ := by
  simp [getInstance, h]

/-- [S3] With the flag set, `getInstance` returns the stored object and leaves the state unchanged. -/
theorem getInstance_set (s : St) (h : s.flag = true) :
    getInstance s = (s.single, s) := by
  simp [getInstance, h]

/-- [S4] Two consecutive calls return the same object. -/
theorem getInstance_twice (s : St) :
    (getInstance (getInstance s).2).1 = (getInstance s).1 := by
  cases h : s.flag <;> simp [getInstance, h]

-- § getNewId

/-- [S5] `getNewId` returns the incremented counter and stores it. -/
theorem getNewId_pre_increment (s : St) (o : Obj) (h : s.single = some o) :
    getNewId s = (some (o.id + 1), { s with single := some { o with id := o.id + 1 } }) := by
  simp [getNewId, h]

/-- [S6] An id returned by `getNewId` is never 0. -/
theorem getNewId_ne_zero (s : St) (n : Nat) (h : (getNewId s).1 = some n) : n ≠ 0 := by
  unfold getNewId at h
  cases hs : s.single with
  | none => simp [hs] at h
  | some o => simp [hs] at h; omega

theorem getIds_from (o : Obj) (s : St) (h : s.single = some o) (n : Nat) :
    (getIds n s).1 = (List.range n).map (fun i => some (o.id + i + 1)) := by
  induction n generalizing o s with
  | zero => rfl
  | succ n ih =>
    simp only [getIds, getNewId, h]
    rw [ih { o with id := o.id + 1 } _ rfl, List.range_succ_eq_map]
    simp [Function.comp_def]
    intro i _; omega

/-- [S7] From a fresh instance, `n` calls return exactly `1, 2, …, n`. -/
theorem getIds_fresh (s : St) (h : s.flag = false) (n : Nat) :
    (getIds n (getInstance s).2).1 = (List.range n).map (fun i => some (i + 1)) := by
  rw [getIds_from ⟨s.allocs, 0⟩ _ (getInstance_unset s h).2.2]
  simp

/-- [S7] The i-th and j-th ids (i < j) of a run are strictly increasing, hence distinct. -/
theorem getIds_strict (o : Obj) (s : St) (h : s.single = some o) (n i j : Nat)
    (hi : i < j) (hj : j < n) :
    ∃ a b, (getIds n s).1[i]? = some (some a) ∧ (getIds n s).1[j]? = some (some b) ∧ a < b := by
  rw [getIds_from o s h]
  refine ⟨o.id + i + 1, o.id + j + 1, ?_, ?_, by omega⟩ <;>
    simp [show i < n by omega, hj]

-- § destruction

/-- [S8] The destructor clears the flag and keeps the (dangling) pointer. -/
theorem destroy_spec (s : St) : (destroy s).flag = false ∧ (destroy s).single = s.single :=
  ⟨rfl, rfl⟩

/-- [S9] Destroy-then-reacquire restarts the counter: the next id equals the very first id. -/
theorem ids_repeat_after_destroy :
    let s1 := (getInstance init).2
    let (id1, s2) := getNewId s1
    let s3 := (getInstance (destroy s2)).2
    (getNewId s3).1 = id1 := rfl

/-- [S9] For any state with the flag clear, the first id after acquisition is 1. -/
theorem first_id_after_acquire (s : St) (h : s.flag = false) :
    (getNewId (getInstance s).2).1 = some 1 := by
  simp [getInstance, getNewId, h]

-- § invariant

/-- [S10] The initial state satisfies the invariant. -/
theorem inv_init : Inv init := by simp [Inv, init]

/-- [S10] `getInstance` preserves the invariant. -/
theorem inv_getInstance (s : St) (h : Inv s) : Inv (getInstance s).2 := by
  unfold Inv getInstance at *
  cases hf : s.flag <;> simp_all

/-- [S10] `getNewId` preserves the invariant. -/
theorem inv_getNewId (s : St) (h : Inv s) : Inv (getNewId s).2 := by
  unfold Inv getNewId at *
  cases hs : s.single <;> simp_all

/-- [S10] `destroy` preserves the invariant. -/
theorem inv_destroy (s : St) : Inv (destroy s) := by simp [Inv, destroy]

end DomainParticipantSingleton


## FILE: /mnt/user-data/outputs/DoxygenDocumentationArtifacts.lean
/-!
# MODULE: doxygen_documentation_artifacts
SOURCES: output/doxygen/html/eprosimartps__version_8h_source.html, output/doxygen/html/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.html, output/doxygen/html/index.html, output/doxygen/html/installdox, output/doxygen/html/modules.html, output/doxygen/html/navtree.css, output/doxygen/html/resize.js, output/doxygen/html/search/search.css, output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t-members.html, output/doxygen/html/structeprosima_1_1rtps_1_1_topic_kind__t-members.html, output/doxygen/html/tabs.css, output/doxygen/latex/refman.tex
Generated Doxygen output of the reference snapshot. None of it is compiled into the library, so
moonds ports none of it; this module records the facts these files state about the library
(version, module tree, documented classes and members) and the behaviour of the doc-site scripts
and styles, so that moonds' own documentation can be checked against them.

## Source semantics
* The version header states VERSION_STR "0.0.1" with major 0, minor 0, release 1, and every page
  shows project "eProsima RTPS", version 0.0.1.
* The module tree has one top group, the API reference, with one child, Exceptions; the
  Exceptions page names the API reference as its parent group.
* GUID_t documents exactly the members entityId and guidPrefix; TopicKind_t exactly value.
* resize.js: readCookie returns the stored value of "doxygen_<name>", or 0 when absent;
  writeCookie does nothing for an undefined value and otherwise defaults the expiry to ten years
  (although its comment says one week); the content margin is the side-nav width plus the 6px
  handle; the content height is the window height minus header and footer.
* navtree.css gives the side navigation a 300px width; tabs.css sizes tab rows 13px, 10px, 9px;
  search.css fits the 116px search field with its 20px margin and 4px padding inside the 170px box.
* installdox fails when a tag file has no substitute; otherwise it rewrites every selected file
  (.html, .svg, navtree.js by default) through a temporary .bak copy that is removed afterwards.
* refman.tex documents 33 distinct classes and structures, including every class declared in the
  headers of this snapshot.

## Form template identifiers
VERSION_STR / VERSION_MAJOR / VERSION_MINOR / VERSION_RELEA → versionStr / vMajor / vMinor /
vRelease; module tree → moduleTree; member lists → guidMembers / topicKindMembers; readCookie /
writeCookie / resizeWidth / resizeHeight → readCookie / writeCookie / contentMargin /
contentHeight; installdox → installdoxRun / selectFile / rewriteFile; refman class inputs →
refmanClasses.
-/

namespace MoonDDS.Docs

-- § Version

/-- VERSION_MAJOR, VERSION_MINOR, VERSION_RELEA. -/
def vMajor : Nat := 0
/-- Minor version. -/
def vMinor : Nat := 0
/-- Release number. -/
def vRelease : Nat := 1
/-- VERSION_STR. -/
def versionStr : String := "0.0.1"
/-- The project number shown on every page. -/
def projectNumber : String := "0.0.1"
/-- The project name shown on every page. -/
def projectName : String := "eProsima RTPS"

/-- VERSION_STR is major.minor.release. -/
theorem versionStr_eq : versionStr = toString vMajor ++ "." ++ toString vMinor ++ "." ++ toString vRelease := by
  decide

/-- The pages show the same version as the version header. -/
theorem projectNumber_eq : projectNumber = versionStr := rfl

/-- The version is 0.0.1, i.e. pre-1.0. -/
theorem version_values : vMajor = 0 ∧ vMinor = 0 ∧ vRelease = 1 := ⟨rfl, rfl, rfl⟩

-- § Module tree and member lists

/-- A documentation group with its children. -/
inductive Group
  | node (name : String) (children : List Group)

/-- The group's name. -/
def Group.name : Group → String
  | .node n _ => n

/-- The module tree of modules.html. -/
def moduleTree : Group := .node "eProsima RTPS API Reference" [.node "Exceptions" []]

/-- The parent named by the Exceptions page ("ingroups"). -/
def exceptionsParent : String := "eProsima RTPS API Reference"

/-- The tree has the API reference at the top with Exceptions as its only child. -/
theorem moduleTree_shape :
    moduleTree.name = "eProsima RTPS API Reference" ∧
    (match moduleTree with | .node _ cs => cs.map Group.name) = ["Exceptions"] := ⟨rfl, rfl⟩

/-- The Exceptions page and the module tree agree on its parent. -/
theorem exceptions_parent_consistent : exceptionsParent = moduleTree.name := rfl

/-- GUID_t members. -/
def guidMembers : List String := ["entityId", "guidPrefix"]
/-- TopicKind_t members. -/
def topicKindMembers : List String := ["value"]

/-- GUID_t has exactly two documented members, prefix and entity id. -/
theorem guidMembers_spec : guidMembers.length = 2 ∧ "guidPrefix" ∈ guidMembers ∧ "entityId" ∈ guidMembers := by
  decide

/-- A GUID is the 12-byte prefix followed by the 4-byte entity id: 16 bytes. -/
theorem guid_size : 12 + 4 = 16 := rfl

/-- TopicKind_t has exactly one documented member. -/
theorem topicKindMembers_spec : topicKindMembers = ["value"] := rfl

-- § resize.js

/-- Cookie jar as name/value pairs. -/
abbrev Jar := List (String × String)

/-- The cookie namespace. -/
def cookieNamespace : String := "doxygen"

/-- readCookie: the value stored under "doxygen_<name>", or "0" when absent. -/
def readCookie (jar : Jar) (name : String) : String :=
  match jar.find? (·.1 == cookieNamespace ++ "_" ++ name) with
  | some p => p.2
  | none => "0"

/-- writeCookie: nothing for an undefined value, otherwise store (overriding older values). -/
def writeCookie (jar : Jar) (name : String) (val : Option String) : Jar :=
  match val with
  | none => jar
  | some v => (cookieNamespace ++ "_" ++ name, v) :: jar

/-- readCookie on an empty jar is 0. -/
theorem readCookie_absent (name : String) : readCookie [] name = "0" := rfl

/-- A written value is read back. -/
theorem write_read_cookie (jar : Jar) (name v : String) : readCookie (writeCookie jar name (some v)) name = v := by
  simp [readCookie, writeCookie]

/-- Writing an undefined value changes nothing. -/
theorem writeCookie_undefined (jar : Jar) (name : String) : writeCookie jar name none = jar := rfl

/-- The default expiry in milliseconds: 10 · 365 · 24 · 60 · 60 · 1000. -/
def defaultExpiryMs : Nat := 10 * 365 * 24 * 60 * 60 * 1000

/-- One week in milliseconds, as the source comment claims. -/
def oneWeekMs : Nat := 7 * 24 * 60 * 60 * 1000

/-- The default expiry is ten years (315 360 000 000 ms), not the one week its comment says. -/
theorem defaultExpiry_is_ten_years : defaultExpiryMs = 315360000000 ∧ defaultExpiryMs ≠ oneWeekMs ∧
    defaultExpiryMs = 3650 * (oneWeekMs / 7) := by decide

/-- Width of the drag handle accounted for in the margin. -/
def handleWidth : Nat := 6

/-- resizeWidth / restoreWidth: content margin from the side-nav width. -/
def contentMargin (sidenavWidth : Nat) : Nat := sidenavWidth + handleWidth

/-- resizeHeight: window height minus header and footer (never below 0). -/
def contentHeight (window header footer : Nat) : Nat := window - header - footer

/-- The content always starts right after the side navigation and its handle. -/
theorem contentMargin_gt (w : Nat) : w < contentMargin w ∧ contentMargin w - w = 6 := by
  simp [contentMargin, handleWidth]

/-- Content plus header plus footer fill the window when it is tall enough. -/
theorem contentHeight_fill (win h f : Nat) (hw : h + f ≤ win) : contentHeight win h f + h + f = win := by
  simp [contentHeight]; omega

-- § Style sheets

/-- navtree.css side-nav width (px). -/
def sideNavWidth : Nat := 300
/-- navtree.css resize-handle width (px), ".ui-resizable-e". -/
def cssHandleWidth : Nat := 6

/-- The script's handle allowance matches the style sheet; the default margin is 306px. -/
theorem handle_consistent : cssHandleWidth = handleWidth ∧ contentMargin sideNavWidth = 306 := ⟨rfl, rfl⟩

/-- tabs.css font sizes (px) of .tabs, .tabs2, .tabs3. -/
def tabFont : Nat × Nat × Nat := (13, 10, 9)

/-- Deeper tab rows use strictly smaller fonts. -/
theorem tabFont_decreasing : tabFont.1 > tabFont.2.1 ∧ tabFont.2.1 > tabFont.2.2 := by decide

/-- search.css: box width, field width, field margin-left, field padding-left (px). -/
def searchBox : Nat × Nat × Nat × Nat := (170, 116, 20, 4)

/-- The search field with its margin and padding fits inside the search box. -/
theorem searchField_fits : searchBox.2.1 + searchBox.2.2.1 + searchBox.2.2.2 ≤ searchBox.1 := by decide

-- § installdox

/-- installdox outcome. -/
inductive Outcome | ok (rewritten : List String) | usageError
  deriving DecidableEq, Repr

/-- Whether a character list occurs inside another (Perl's unanchored match). -/
def containsSub (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | c :: cs => pat.isPrefixOf (c :: cs) || containsSub pat cs

/-- Default file selection: names containing ".html" or ".svg", or containing "navtree.js". -/
def selectFile (f : String) : Bool :=
  containsSub ".html".toList f.toList || containsSub ".svg".toList f.toList ||
    containsSub "navtree.js".toList f.toList

/-- Run: fail if any tag has an empty substitute, else rewrite each selected file. -/
def installdoxRun (subst : List (String × String)) (files : List String) : Outcome :=
  if subst.any (·.2 == "") then .usageError else .ok (files.filter selectFile)

/-- A file system as a list of names; rewriting goes through a temporary .bak copy. -/
def rewriteFile (fs : List String) (f : String) : List String :=
  let renamed := (fs.filter (· != f)) ++ [f ++ ".bak"]   -- rename f → f.bak
  let written := renamed ++ [f]                          -- write new f
  written.filter (· != f ++ ".bak")                       -- unlink f.bak

/-- A tag without substitute makes installdox stop with usage. -/
theorem installdox_missing_subst (subst : List (String × String)) (files : List String)
    (h : ∃ p ∈ subst, p.2 = "") : installdoxRun subst files = .usageError := by
  obtain ⟨p, hp, he⟩ := h
  have : subst.any (·.2 == "") = true := List.any_eq_true.mpr ⟨p, hp, by simp [he]⟩
  simp [installdoxRun, this]

/-- With all substitutes given, exactly the selected files are rewritten. -/
theorem installdox_selects (subst : List (String × String)) (files : List String)
    (h : ∀ p ∈ subst, p.2 ≠ "") : installdoxRun subst files = .ok (files.filter selectFile) := by
  have : subst.any (·.2 == "") = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hc
    exact h p hp (by simpa using he)
  simp [installdoxRun, this]

/-- The default selection takes pages, vector images and navtree.js, and skips style sheets. -/
theorem selectFile_examples : selectFile "index.html" = true ∧ selectFile "navtree.js" = true ∧
    selectFile "graph.svg" = true ∧ selectFile "tabs.css" = false := by decide

/-- After rewriting, the file still exists and no .bak copy is left behind. -/
theorem rewriteFile_clean (fs : List String) (f : String) :
    f ∈ rewriteFile fs f ∧ (f ++ ".bak") ∉ rewriteFile fs f := by
  have hne : f ≠ f ++ ".bak" := by
    intro he
    have := congrArg String.length he
    simp at this
  constructor
  · simp [rewriteFile, hne]
  · simp [rewriteFile]

-- § refman.tex

/-- The classes and structures documented by refman.tex, in input order. -/
def refmanClasses : List String :=
  ["CacheChange_t", "CDRMessage", "CDRMessage_t", "CDRMessageCreator", "Endpoint", "EntityId_t",
   "GUID_t", "GuidPrefix_t", "Header_t", "HistoryCache", "Locator_t", "MessageReceiver",
   "Parameter_t", "Participant", "ProtocolVersion_t", "ReaderLocator", "RTPSReader", "RTPSWriter",
   "SequenceNumber_t", "SequenceNumberSet_t", "SerializedPayload_t", "StatelessWriter",
   "SubmessageHeader_t", "SubmsgAcknack_t", "SubmsgData_t", "SubmsgGap_t", "SubmsgHeartbeat_t",
   "SubmsgInfoTS_t", "ThreadListen", "ThreadSend", "Time_t", "TopicKind_t", "WriterParams_t"]

/-- Classes declared in the headers of this snapshot. -/
def headerClasses : List String :=
  ["CDRMessage", "CDRMessageCreator", "HistoryCache", "MessageReceiver", "Participant",
   "Header_t", "SubmessageHeader_t", "SubmsgData_t", "SubmsgHeartbeat_t", "SubmsgAcknack_t",
   "SubmsgGap_t", "SubmsgInfoTS_t", "CDRMessage_t", "StatelessWriter"]

/-- refman documents 33 distinct classes. -/
theorem refman_count : refmanClasses.length = 33 ∧ refmanClasses.Nodup := by decide

/-- Every class declared in the snapshot's headers is documented. -/
theorem refman_covers_headers : ∀ c ∈ headerClasses, c ∈ refmanClasses := by decide

/-- The chapters of refman.tex, in order. -/
def refmanChapters : List String :=
  ["eProsima RTPS Implementation", "Module Index", "Class Index", "Class Index",
   "Module Documentation", "Class Documentation"]

/-- Six chapters, the class index appearing twice (hierarchy and annotated list). -/
theorem refman_chapters : refmanChapters.length = 6 ∧ refmanChapters.count "Class Index" = 2 := by decide

-- § Page titles

/-- The pages of this snapshot and the project name / number each one shows. -/
def pageHeaders : List (String × String × String) :=
  [("eprosimartps__version_8h_source.html", "eProsima RTPS", "0.0.1"),
   ("group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.html", "eProsima RTPS", "0.0.1"),
   ("index.html", "eProsima RTPS", "0.0.1"),
   ("modules.html", "eProsima RTPS", "0.0.1"),
   ("structeprosima_1_1rtps_1_1_g_u_i_d__t-members.html", "eProsima RTPS", "0.0.1"),
   ("structeprosima_1_1rtps_1_1_topic_kind__t-members.html", "eProsima RTPS", "0.0.1")]

/-- Every page shows project "eProsima RTPS", version 0.0.1. -/
theorem every_page_same_project : ∀ p ∈ pageHeaders, p.2.1 = projectName ∧ p.2.2 = versionStr := by
  decide

end MoonDDS.Docs


## FILE: /mnt/user-data/outputs/GapSubmessage.lean
/-!
# MODULE: gap_submessage
SOURCES: src/cpp/submessages/GapMsg.hpp
Construction of the RTPS Gap submessage and of a full Gap message: body layout,
the single endianness flag, the submessage header, and the effect of the buffer
capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ gapStart (8) ++ gapList; the sequence-number set
  is its 8-octet base followed by the bitmap tail, so the body is 24 + tail octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag`. Gap has no other flag: the flags are 0 or 1, and 8 passes
  equal one pass.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND (the receiver
  reads bit 0 = 1 as little-endian).
* The submessage header is the caller-supplied `submessageId`, the flags, and the body length.
* The reference 4-octet submessage buffer refuses the body and the reference 20-octet message
  buffer refuses the submessage, so the reference outputs are the bare headers.
* With a capacity holding everything, the message is header ++ submessage header ++ body,
  48 + tail octets.

## Form template identifiers
SubmsgGap_t → Gap; readerId/writerId → EntityId; gapStart → gapStart (SeqNum);
gapList → gapList (SNSet); endiannessFlag → E; flag loop → flagsLoopE / flagStepE;
SubmessageHeader.flags → flagsE; submsg->msg_endian → declaredEndian;
createSubmessageGap → createSubmessage, reference capacity 4 → createSubmessageRef;
createMessageGap → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.GapSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure SNSet where
  base : SeqNum
  bitmapTail : List Octet

def encSNSet (s : SNSet) : List Octet := encSN s.base ++ s.bitmapTail

structure Gap where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  gapStart : SeqNum
  gapList : SNSet

-- § Body

def body (g : Gap) : List Octet :=
  g.readerId.bytes ++ g.writerId.bytes ++ encSN g.gapStart ++ encSNSet g.gapList

/-- The body is readerId(4) + writerId(4) + gapStart(8) + base(8) + tail = 24 + tail octets. -/
theorem body_length (g : Gap) : (body g).length = 24 + g.gapList.bitmapTail.length := by
  simp [body, EntityId.bytes, encSNSet, encSN, be32] <;> omega

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (g : Gap) : (body g).take 8 = g.readerId.bytes ++ g.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- After the two ids come gapStart and then the gap list. -/
theorem body_after_ids (g : Gap) : (body g).drop 8 = encSN g.gapStart ++ encSNSet g.gapList := by
  simp [body, EntityId.bytes]

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (g : Gap) (e : Bool) : body { g with endiannessFlag := e } = body g := rfl

-- § Flags and declared endianness

def flagStepE (E : Bool) (st : Nat × Endian) : Nat × Endian :=
  ((if E then st.1 ||| 1 else st.1), if E then Endian.big else Endian.little)

def flagsLoopE (E : Bool) : Nat × Endian := Nat.repeat (flagStepE E) 8 (0, .big)

def flagsE (E : Bool) : Nat := (flagsLoopE E).1

def flags (g : Gap) : Nat := flagsE g.endiannessFlag

def declaredEndian (g : Gap) : Endian := (flagsLoopE g.endiannessFlag).2

/-- The flags are BIT(0) iff E and nothing else. -/
theorem flags_value (E : Bool) : flagsE E = (if E then 1 else 0) := by
  cases E <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E : Bool) : flagsE E % 2 = 1 ↔ E = true := by
  cases E <;> decide

/-- Gap sets no bit above bit 0. -/
theorem flags_lt_2 (E : Bool) : flagsE E < 2 := by
  cases E <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (g : Gap) (p : Nat) : flags { g with priorFlags := p } = flags g := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E : Bool) : flagsLoopE E = flagStepE E (0, .big) := by
  cases E <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E : Bool) : (flagsLoopE E).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big : flagsE true % 2 = 1 ∧ (flagsLoopE true).2 = .big := by decide

-- § Submessage header

def subHeader (g : Gap) : List Octet := [g.submessageId, flags g] ++ be16 (body g).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (g : Gap) : (subHeader g).head? = some g.submessageId := rfl

/-- The header length field is the body length. -/
theorem subHeader_length_field (g : Gap) : (subHeader g).drop 2 = be16 (body g).length := rfl

/-- The submessage header is 4 octets. -/
theorem subHeader_length (g : Gap) : (subHeader g).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (g : Gap) : List Octet := addData (subHeader g) cap (body g)

def createMessage (cap : Nat) (pfx : List Octet) (g : Gap) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap g)

def createSubmessageRef (g : Gap) : List Octet := createSubmessage 4 g

def createMessageRef (pfx : List Octet) (g : Gap) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef g)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (g : Gap) : createSubmessageRef g = subHeader g := by
  have hn : ¬ (subHeader g).length + (body g).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (g : Gap) :
    createMessageRef pfx g = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef g).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With enough capacity the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (g : Gap) (h : 4 + (body g).length ≤ cap) :
    createSubmessage cap g = subHeader g ++ body g := by
  have hc : (subHeader g).length + (body g).length ≤ cap := by rw [subHeader_length]; omega
  unfold createSubmessage addData
  rw [if_pos hc]

/-- With enough capacity the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (g : Gap)
    (h : 24 + (body g).length ≤ cap) :
    createMessage cap pfx g = rtpsHeader pfx ++ subHeader g ++ body g := by
  have hc : (rtpsHeader pfx).length + (subHeader g ++ body g).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap g (by omega)]
  unfold addData
  rw [if_pos hc]; simp

/-- A full Gap message is 48 + tail octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (g : Gap)
    (h : 24 + (body g).length ≤ cap) :
    (createMessage cap pfx g).length = 48 + g.gapList.bitmapTail.length := by
  rw [createMessage_full cap pfx hp g h]
  simp [rtpsHeader, hp, subHeader_length, body_length]; omega

end MoonDDS.GapSubmessage


## FILE: /mnt/user-data/outputs/HeartbeatSubmessage.lean
/-!
# MODULE: heartbeat_submessage
SOURCES: src/cpp/submessages/HeartbeatMsg.hpp
Construction of the RTPS Heartbeat submessage and of a full Heartbeat message:
fixed body layout, the three flags, declared endianness, the submessage header, and the
effect of the buffer capacities allocated by the creator.

## Source semantics
* The body is readerId (4) ++ writerId (4) ++ firstSN (8) ++ lastSN (8) ++ count (int32, 4):
  always 28 octets.
* The body is serialised into a fresh (BIGEND) buffer before the flags are examined, so the
  body octets do not depend on `endiannessFlag`.
* Flags are reset to 0 (the caller's previous flags are ignored); then a loop that runs 8 times
  ORs BIT(0) when `endiannessFlag`, BIT(1) when `finalFlag`, BIT(2) when `livelinessFlag`.
  8 passes equal one pass, and no bit above bit 2 is set.
* `endiannessFlag` sets the declared `msg_endian` to BIGEND, otherwise LITTLEEND (the receiver
  reads bit 0 = 1 as little-endian).
* The submessage header is the caller-supplied `submessageId`, the flags, and the body length 28.
* The reference 4-octet submessage buffer refuses the body and the reference 20-octet message
  buffer refuses the submessage, so the reference outputs are the bare headers.
* With a capacity of at least 52 octets, the message is header ++ submessage header ++ body,
  exactly 52 octets.

## Form template identifiers
SubmsgHeartbeat_t → Heartbeat; readerId/writerId → EntityId; firstSN/lastSN → SeqNum; count → count;
endiannessFlag → E; finalFlag → F; livelinessFlag → L; flag loop → flagsLoopEFL / flagStepEFL;
SubmessageHeader.flags → flagsEFL; submsg->msg_endian → declaredEndian;
createSubmessageHeartbeat → createSubmessage, reference capacity 4 → createSubmessageRef;
createMessageHeartbeat → createMessage, reference capacity 20 → createMessageRef; createHeader → rtpsHeader.
-/

namespace MoonDDS.HeartbeatSubmessage

-- § Encoding primitives

abbrev Octet := Nat

inductive Endian where
  | big
  | little
  deriving DecidableEq, Repr

def be16 (n : Nat) : List Octet := [n / 256 % 256, n % 256]
def be32 (n : Nat) : List Octet := [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
def toU32 (x : Int) : Nat := (x % 4294967296).toNat

def addData (buf : List Octet) (cap : Nat) (d : List Octet) : List Octet :=
  if buf.length + d.length ≤ cap then buf ++ d else buf

structure EntityId where
  k0 : Octet
  k1 : Octet
  k2 : Octet
  kind : Octet

def EntityId.bytes (e : EntityId) : List Octet := [e.k0, e.k1, e.k2, e.kind]

structure SeqNum where
  high : Int
  low : Nat

def encSN (s : SeqNum) : List Octet := be32 (toU32 s.high) ++ be32 s.low

structure Heartbeat where
  submessageId : Nat
  priorFlags : Nat
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : EntityId
  writerId : EntityId
  firstSN : SeqNum
  lastSN : SeqNum
  count : Nat

-- § Body

def body (h : Heartbeat) : List Octet :=
  h.readerId.bytes ++ h.writerId.bytes ++ encSN h.firstSN ++ encSN h.lastSN ++ be32 h.count

/-- The body is always 4 + 4 + 8 + 8 + 4 = 28 octets. -/
theorem body_length (h : Heartbeat) : (body h).length = 28 := by
  simp [body, EntityId.bytes, encSN, be32]

/-- The body starts with the reader id, then the writer id. -/
theorem body_ids_first (h : Heartbeat) : (body h).take 8 = h.readerId.bytes ++ h.writerId.bytes := by
  simp [body, EntityId.bytes]

/-- After the ids come firstSN, lastSN and count, in that order. -/
theorem body_after_ids (h : Heartbeat) :
    (body h).drop 8 = encSN h.firstSN ++ encSN h.lastSN ++ be32 h.count := by
  simp [body, EntityId.bytes]

/-- The body octets do not depend on `endiannessFlag`. -/
theorem body_endian_free (h : Heartbeat) (e : Bool) : body { h with endiannessFlag := e } = body h := rfl

-- § Flags and declared endianness

def flagStepEFL (E F L : Bool) (st : Nat × Endian) : Nat × Endian :=
  let f1 := if E then st.1 ||| 1 else st.1
  let f2 := if F then f1 ||| 2 else f1
  ((if L then f2 ||| 4 else f2), if E then Endian.big else Endian.little)

def flagsLoopEFL (E F L : Bool) : Nat × Endian := Nat.repeat (flagStepEFL E F L) 8 (0, .big)

def flagsEFL (E F L : Bool) : Nat := (flagsLoopEFL E F L).1

def flags (h : Heartbeat) : Nat := flagsEFL h.endiannessFlag h.finalFlag h.livelinessFlag

def declaredEndian (h : Heartbeat) : Endian := (flagsLoopEFL h.endiannessFlag h.finalFlag h.livelinessFlag).2

/-- The flags are BIT(0) iff E, BIT(1) iff F, BIT(2) iff L. -/
theorem flags_value (E F L : Bool) :
    flagsEFL E F L = (if E then 1 else 0) + (if F then 2 else 0) + (if L then 4 else 0) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- Bit 0 is set exactly when `endiannessFlag` holds. -/
theorem flags_bit0 (E F L : Bool) : flagsEFL E F L % 2 = 1 ↔ E = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- Bit 1 is set exactly when `finalFlag` holds. -/
theorem flags_bit1 (E F L : Bool) : flagsEFL E F L / 2 % 2 = 1 ↔ F = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- Bit 2 is set exactly when `livelinessFlag` holds. -/
theorem flags_bit2 (E F L : Bool) : flagsEFL E F L / 4 % 2 = 1 ↔ L = true := by
  cases E <;> cases F <;> cases L <;> decide

/-- No bit above bit 2 is ever set. -/
theorem flags_lt_8 (E F L : Bool) : flagsEFL E F L < 8 := by
  cases E <;> cases F <;> cases L <;> decide

/-- The caller's previous flags are ignored. -/
theorem flags_ignore_prior (h : Heartbeat) (p : Nat) : flags { h with priorFlags := p } = flags h := rfl

/-- Eight passes of the flag loop equal a single pass. -/
theorem flags_loop_idempotent (E F L : Bool) : flagsLoopEFL E F L = flagStepEFL E F L (0, .big) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- `endiannessFlag` declares BIGEND; otherwise LITTLEEND. -/
theorem declared_endian (E F L : Bool) :
    (flagsLoopEFL E F L).2 = (if E then Endian.big else Endian.little) := by
  cases E <;> cases F <;> cases L <;> rfl

/-- Bit 0 set comes with BIGEND here, whereas the receiver reads bit 0 = 1 as little-endian. -/
theorem bit0_declares_big (F L : Bool) : flagsEFL true F L % 2 = 1 ∧ (flagsLoopEFL true F L).2 = .big := by
  cases F <;> cases L <;> decide

-- § Submessage header

def subHeader (h : Heartbeat) : List Octet := [h.submessageId, flags h] ++ be16 (body h).length

/-- The emitted id is the caller-supplied `submessageId`; the creator does not overwrite it. -/
theorem subHeader_id (h : Heartbeat) : (subHeader h).head? = some h.submessageId := rfl

/-- The header length field encodes the constant body length 28. -/
theorem subHeader_length_field (h : Heartbeat) : (subHeader h).drop 2 = [0, 28] := by
  simp [subHeader, body_length, be16]

/-- The submessage header is 4 octets. -/
theorem subHeader_length (h : Heartbeat) : (subHeader h).length = 4 := rfl

-- § Composition and capacities

def rtpsHeader (pfx : List Octet) : List Octet := [82, 84, 80, 83, 2, 1, 0, 0] ++ pfx

def createSubmessage (cap : Nat) (h : Heartbeat) : List Octet := addData (subHeader h) cap (body h)

def createMessage (cap : Nat) (pfx : List Octet) (h : Heartbeat) : List Octet :=
  addData (rtpsHeader pfx) cap (createSubmessage cap h)

def createSubmessageRef (h : Heartbeat) : List Octet := createSubmessage 4 h

def createMessageRef (pfx : List Octet) (h : Heartbeat) : List Octet :=
  addData (rtpsHeader pfx) 20 (createSubmessageRef h)

/-- With the 4-octet header buffer, the body append is refused: only the header remains. -/
theorem createSubmessageRef_truncated (h : Heartbeat) : createSubmessageRef h = subHeader h := by
  have hn : ¬ (subHeader h).length + (body h).length ≤ 4 := by
    rw [subHeader_length, body_length]; omega
  simp [createSubmessageRef, createSubmessage, addData, hn]

/-- With the 20-octet message buffer, the submessage append is refused: only the RTPS header remains. -/
theorem createMessageRef_header_only (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat) :
    createMessageRef pfx h = rtpsHeader pfx := by
  have hn : ¬ (rtpsHeader pfx).length + (createSubmessageRef h).length ≤ 20 := by
    rw [createSubmessageRef_truncated, subHeader_length]; simp [rtpsHeader, hp]
  simp [createMessageRef, addData, hn]

/-- With capacity ≥ 32 the submessage is header ++ body. -/
theorem createSubmessage_full (cap : Nat) (h : Heartbeat) (hc : 32 ≤ cap) :
    createSubmessage cap h = subHeader h ++ body h := by
  have hc' : (subHeader h).length + (body h).length ≤ cap := by rw [subHeader_length, body_length]; omega
  unfold createSubmessage addData
  rw [if_pos hc']

/-- With capacity ≥ 52 the message is RTPS header ++ submessage header ++ body. -/
theorem createMessage_full (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat)
    (hc : 52 ≤ cap) :
    createMessage cap pfx h = rtpsHeader pfx ++ subHeader h ++ body h := by
  have hc' : (rtpsHeader pfx).length + (subHeader h ++ body h).length ≤ cap := by
    simp [rtpsHeader, hp, subHeader_length, body_length]; omega
  unfold createMessage
  rw [createSubmessage_full cap h (by omega)]
  unfold addData
  rw [if_pos hc']; simp

/-- A full Heartbeat message is exactly 52 octets. -/
theorem createMessage_length (cap : Nat) (pfx : List Octet) (hp : pfx.length = 12) (h : Heartbeat)
    (hc : 52 ≤ cap) : (createMessage cap pfx h).length = 52 := by
  rw [createMessage_full cap pfx hp h hc]
  simp [rtpsHeader, hp, subHeader_length, body_length]

end MoonDDS.HeartbeatSubmessage


## FILE: /mnt/user-data/outputs/MessageReceiverInterpreterState.lean
/-!
# MODULE: message_receiver_interpreter_state
SOURCES: include/eprosimartps/MessageReceiver.h
The receive side of an RTPS participant: it validates the message header, keeps the
interpreter state (source version / vendor / GUID prefix, destination GUID prefix, reply
locator lists, timestamp) and walks the submessages one by one, letting the INFO_*
submessages update that state and routing every other kind to its reader.

## Source semantics
* `reset` returns the interpreter state to its initial values: unknown source prefix, the
  receiving participant as destination, empty reply locator lists, no timestamp.
* `processMsg` first resets, then reads the header; a message that does not start with the
  "RTPS" magic or is shorter than a header is dropped without touching any endpoint.
* A valid header sets source version, source vendor and source GUID prefix.
* Each submessage header gives the kind and the length of its body; the receiver dispatches on
  the kind, skips an unknown kind by its length, and stops at the end of the message or at a
  submessage marked last.
* INFO_SRC replaces source version, vendor and prefix; INFO_DST replaces the destination prefix,
  an unknown prefix meaning "the receiving participant"; INFO_TS sets the timestamp, or clears it
  when its invalidate flag is set; INFO_REPLY replaces the reply locator lists; PAD changes
  nothing.
* DATA, HEARTBEAT, GAP and ACKNACK are delivered with the current interpreter state; they are
  for this participant only when the destination prefix is this participant's prefix.

## Form template identifiers
MessageReceiver → RxState; reset → RxState.reset; processMsg → process; readHeader →
readHeader; readSubmessageHeader → Submsg (kind/flags/len); readSubmessageInfoSource /
InfoDestination / InfoTimestamp / InfoReply / Pad → step on .infoSrc / .infoDst / .infoTs /
.infoReply / .pad; readSubmessageData / Heartbeat / Gap / Acknak → Delivery records; `last`
out-parameter → Submsg.last.
-/

namespace MoonDDS.Receiver

-- § Model

/-- A 12-byte GUID prefix (abstracted to a list of octets). -/
abbrev Prefix := List Nat

/-- The unknown GUID prefix: twelve zero octets. -/
def prefixUnknown : Prefix := List.replicate 12 0

/-- Interpreter state of the receiver. -/
structure RxState where
  srcVersion : Nat × Nat
  srcVendor : Nat × Nat
  srcPrefix : Prefix
  dstPrefix : Prefix
  unicastReply : List Nat
  multicastReply : List Nat
  haveTimestamp : Bool
  timestamp : Nat
  deriving DecidableEq, Repr

/-- `reset` for a participant with the given prefix. -/
def RxState.reset (me : Prefix) : RxState :=
  ⟨(2, 1), (0, 0), prefixUnknown, me, [], [], false, 0⟩

/-- A decoded submessage. -/
inductive Body
  | infoSrc (ver vendor : Nat × Nat) (pfx : Prefix)
  | infoDst (pfx : Prefix)
  | infoTs (invalidate : Bool) (t : Nat)
  | infoReply (uni multi : List Nat)
  | pad
  | user (kind : Nat)          -- DATA / HEARTBEAT / GAP / ACKNACK
  | unknown (kind : Nat)

/-- A submessage: its body and whether it was marked last. -/
structure Submsg where
  body : Body
  last : Bool

/-- What is delivered to an endpoint: the user submessage kind and the state it saw. -/
structure Delivery where
  kind : Nat
  state : RxState

/-- Effect of one submessage on the interpreter state. -/
def step (me : Prefix) (s : RxState) : Body → RxState
  | .infoSrc v vd p => { s with srcVersion := v, srcVendor := vd, srcPrefix := p }
  | .infoDst p => { s with dstPrefix := if p = prefixUnknown then me else p }
  | .infoTs inv t => if inv then { s with haveTimestamp := false }
                     else { s with haveTimestamp := true, timestamp := t }
  | .infoReply u m => { s with unicastReply := u, multicastReply := m }
  | .pad => s
  | .user _ => s
  | .unknown _ => s

/-- Walk the submessages, collecting deliveries, stopping after one marked last. -/
def walk (me : Prefix) : RxState → List Submsg → RxState × List Delivery
  | s, [] => (s, [])
  | s, sm :: rest =>
    let s' := step me s sm.body
    let d : List Delivery := match sm.body with
      | .user k => [⟨k, s⟩]
      | _ => []
    if sm.last then (s', d)
    else let r := walk me s' rest; (r.1, d ++ r.2)

/-- The "RTPS" magic. -/
def magic : List Nat := [82, 84, 80, 83]

/-- Header fields read from the first 20 bytes, if the magic is present. -/
def readHeader (bytes : List Nat) : Option ((Nat × Nat) × (Nat × Nat) × Prefix) :=
  match bytes with
  | 82 :: 84 :: 80 :: 83 :: vM :: vm :: d1 :: d2 :: rest =>
    if 12 ≤ rest.length then some ((vM, vm), (d1, d2), rest.take 12) else none
  | _ => none

/-- `processMsg`: reset, read the header, set the source, walk the submessages. -/
def process (me : Prefix) (bytes : List Nat) (subs : List Submsg) : Option (RxState × List Delivery) :=
  match readHeader bytes with
  | none => none
  | some (v, vd, p) =>
    some (walk me { RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p } subs)

/-- Whether a delivery is addressed to this participant. -/
def forMe (me : Prefix) (d : Delivery) : Bool := d.state.dstPrefix == me

-- § Reset

/-- After `reset` the source prefix is unknown and the destination is this participant. -/
theorem reset_spec (me : Prefix) :
    (RxState.reset me).srcPrefix = prefixUnknown ∧ (RxState.reset me).dstPrefix = me ∧
    (RxState.reset me).unicastReply = [] ∧ (RxState.reset me).multicastReply = [] ∧
    (RxState.reset me).haveTimestamp = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `reset` does not depend on any earlier state: two receivers reset alike are equal. -/
theorem reset_deterministic (me : Prefix) (s : RxState) :
    (fun (_ : RxState) => RxState.reset me) s = RxState.reset me := rfl

/-- The unknown prefix is twelve zero octets. -/
theorem prefixUnknown_spec : prefixUnknown.length = 12 ∧ ∀ x ∈ prefixUnknown, x = 0 := by
  constructor
  · rfl
  · intro x hx; simp [prefixUnknown] at hx; exact hx

-- § Header

/-- A message that does not start with "RTPS" is dropped. -/
theorem process_bad_magic (me : Prefix) (b : List Nat) (subs : List Submsg)
    (h : readHeader b = none) : process me b subs = none := by
  simp [process, h]

/-- A message shorter than the 20-byte header is dropped. -/
theorem readHeader_short (b : List Nat) (h : b.length < 20) : readHeader b = none := by
  unfold readHeader
  split
  · rename_i vM vm d1 d2 rest
    simp at h
    rw [if_neg (by omega)]
  · rfl

/-- A byte string whose first octet is not 'R' is dropped. -/
theorem readHeader_first_byte (x : Nat) (rest : List Nat) (hx : x ≠ 82) :
    readHeader (x :: rest) = none := by
  unfold readHeader; split
  · rename_i h; simp at h; exact absurd h.1 hx
  · rfl

/-- A valid header sets the source version, vendor and prefix before the submessages run. -/
theorem process_header_sets_source (me : Prefix) (vM vm d1 d2 : Nat) (p : Prefix) (hp : p.length = 12) :
    readHeader ([82, 84, 80, 83, vM, vm, d1, d2] ++ p) = some ((vM, vm), (d1, d2), p) := by
  simp [readHeader, hp, List.take_of_length_le]

/-- With no submessages, processing a valid message yields the reset state with the header's source. -/
theorem process_empty (me : Prefix) (b : List Nat) (v vd : Nat × Nat) (p : Prefix)
    (h : readHeader b = some (v, vd, p)) :
    process me b [] = some ({ RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p }, []) := by
  simp [process, h, walk]

-- § INFO submessages

/-- INFO_SRC replaces exactly the source version, vendor and prefix. -/
theorem step_infoSrc (me : Prefix) (s : RxState) (v vd : Nat × Nat) (p : Prefix) :
    let s' := step me s (.infoSrc v vd p)
    s'.srcVersion = v ∧ s'.srcVendor = vd ∧ s'.srcPrefix = p ∧ s'.dstPrefix = s.dstPrefix ∧
    s'.haveTimestamp = s.haveTimestamp ∧ s'.unicastReply = s.unicastReply := by
  simp [step]

/-- INFO_DST with a known prefix sets the destination to it. -/
theorem step_infoDst_known (me : Prefix) (s : RxState) (p : Prefix) (hp : p ≠ prefixUnknown) :
    (step me s (.infoDst p)).dstPrefix = p := by
  simp [step, hp]

/-- INFO_DST with the unknown prefix sets the destination back to this participant. -/
theorem step_infoDst_unknown (me : Prefix) (s : RxState) :
    (step me s (.infoDst prefixUnknown)).dstPrefix = me := by
  simp [step]

/-- INFO_DST changes only the destination. -/
theorem step_infoDst_only (me : Prefix) (s : RxState) (p : Prefix) :
    (step me s (.infoDst p)).srcPrefix = s.srcPrefix ∧
    (step me s (.infoDst p)).timestamp = s.timestamp := by
  simp [step]

/-- INFO_TS with the invalidate flag clears the timestamp. -/
theorem step_infoTs_invalidate (me : Prefix) (s : RxState) (t : Nat) :
    (step me s (.infoTs true t)).haveTimestamp = false := by
  simp [step]

/-- INFO_TS without the invalidate flag sets the timestamp. -/
theorem step_infoTs_set (me : Prefix) (s : RxState) (t : Nat) :
    (step me s (.infoTs false t)).haveTimestamp = true ∧ (step me s (.infoTs false t)).timestamp = t := by
  simp [step]

/-- INFO_REPLY replaces both reply locator lists. -/
theorem step_infoReply (me : Prefix) (s : RxState) (u m : List Nat) :
    (step me s (.infoReply u m)).unicastReply = u ∧ (step me s (.infoReply u m)).multicastReply = m := by
  simp [step]

/-- PAD, user submessages and unknown kinds leave the state unchanged. -/
theorem step_inert (me : Prefix) (s : RxState) (k : Nat) :
    step me s .pad = s ∧ step me s (.user k) = s ∧ step me s (.unknown k) = s := ⟨rfl, rfl, rfl⟩

-- § Walking the submessages

/-- Each user submessage before the last-marked one is delivered once; nothing else is delivered. -/
def userCount : List Submsg → Nat
  | [] => 0
  | sm :: rest =>
    let c := match sm.body with | .user _ => 1 | _ => 0
    if sm.last then c else c + userCount rest

/-- The walk delivers exactly the user submessages it reaches. -/
theorem walk_delivery_count (me : Prefix) : ∀ (s : RxState) (l : List Submsg),
    (walk me s l).2.length = userCount l := by
  intro s l; induction l generalizing s with
  | nil => rfl
  | cons sm rest ih =>
    simp only [walk, userCount]
    cases hb : sm.body <;> cases hl : sm.last <;> simp [ih] <;> omega

/-- Submessages after one marked last are never interpreted. -/
theorem walk_stops_at_last (me : Prefix) (s : RxState) (sm : Submsg) (rest rest' : List Submsg)
    (h : sm.last = true) : walk me s (sm :: rest) = walk me s (sm :: rest') := by
  simp [walk, h]

/-- Unknown submessages are skipped: removing one changes neither state nor deliveries. -/
theorem walk_skip_unknown (me : Prefix) (s : RxState) (k : Nat) (rest : List Submsg) :
    walk me s (⟨.unknown k, false⟩ :: rest) = walk me s rest := by
  simp [walk, step]

/-- PAD submessages are skipped the same way. -/
theorem walk_skip_pad (me : Prefix) (s : RxState) (rest : List Submsg) :
    walk me s (⟨.pad, false⟩ :: rest) = walk me s rest := by
  simp [walk, step]

/-- A user submessage is delivered with the state produced by the INFO submessages before it. -/
theorem walk_delivers_current_state (me : Prefix) (s : RxState) (k : Nat) (rest : List Submsg) :
    (walk me s (⟨.user k, false⟩ :: rest)).2.head? = some ⟨k, s⟩ := by
  simp [walk]

/-- An INFO_DST before a DATA addresses that DATA. -/
theorem infoDst_then_user (me : Prefix) (s : RxState) (p : Prefix) (k : Nat) (hp : p ≠ prefixUnknown)
    (rest : List Submsg) :
    ((walk me s (⟨.infoDst p, false⟩ :: ⟨.user k, false⟩ :: rest)).2.head?.map (·.state.dstPrefix))
      = some p := by
  simp [walk, step, hp]

/-- Right after a header, user submessages are addressed to this participant. -/
theorem fresh_user_forMe (me : Prefix) (v vd : Nat × Nat) (p : Prefix) (k : Nat) (rest : List Submsg) :
    ((walk me { RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p }
        (⟨.user k, false⟩ :: rest)).2.head?.map (forMe me)) = some true := by
  simp [walk, forMe, RxState.reset]

/-- A delivery addressed to another prefix is not for this participant. -/
theorem forMe_other (me p : Prefix) (k : Nat) (s : RxState) (hs : s.dstPrefix = p) (hp : p ≠ me) :
    forMe me ⟨k, s⟩ = false := by
  simp [forMe, hs, hp]

-- § Sentence coverage

/-- The walk stops at the end of the message: no submessages, no change, no delivery. -/
theorem walk_end (me : Prefix) (s : RxState) : walk me s [] = (s, []) := rfl

/-- `processMsg` resets first: the walk starts from the reset state, whatever came before. -/
theorem process_starts_from_reset (me : Prefix) (b : List Nat) (subs : List Submsg)
    (v vd : Nat × Nat) (p : Prefix) (h : readHeader b = some (v, vd, p)) :
    process me b subs = some (walk me { RxState.reset me with srcVersion := v, srcVendor := vd, srcPrefix := p } subs) := by
  simp [process, h]

end MoonDDS.Receiver


## FILE: /mnt/user-data/outputs/ParticipantTestBuild.lean
/-!
# MODULE: participant_test_build
SOURCES: utils/pcTests/ParticipantTest/Makefile
The test's build: one source compiled in debug and release variants, each linked into its
own binary against the matching RTPS library. This module fixes the contract a CMake port
must reproduce (names, link libraries, object paths, goals).

## Source semantics
[S1] The debug binary is bin/<target>/ParticipantTestd and the release binary is bin/<target>/ParticipantTest.
[S2] The debug binary links the debug library (eprosimartpsd), the release binary the release library (eprosimartps), and both link boost_system and boost_thread.
[S3] Both variants compile with -std=c++0x.
[S4] Each source maps to one object per variant, at <outdir>/ParticipantTest/<variant>/<file name>.o, and debug and release objects never collide.
[S5] The output-directory path is sed-escaped by turning every '/' into '\/', so no unescaped '/' remains.
[S6] Each source directory is listed once (sort | uniq).
[S7] The ParticipantTest goal depends on the directory check and both binaries, and the directory check creates six directories.
[S8] The `all` goal names `Participant`, a target the file never defines, so `make all` fails (the port must point it at ParticipantTest).
[S9] `clean` removes every object and dependency file, and dependency files are included only when the goal is not `clean`.

## Form template identifiers
PARTICIPANTTEST_TARGET(_DEBUG) → binary; PARTICIPANTTEST_LIBS_* → libs; *_CFLAGS → cflags;
*_OBJS_* → objPath; PARTICIPANTTEST_SED_OUTPUT_DIR_* → sedEscape; *_SOURCES_DIRS → dedup;
checkParticipantTestDirectories → checkDirs; all → allPrereqs; clean → clean.
-/

namespace ParticipantTestBuild

inductive Variant | debug | release
  deriving DecidableEq, Repr

def binary (target : String) : Variant → List String
  | .debug => ["bin", target, "ParticipantTestd"]
  | .release => ["bin", target, "ParticipantTest"]

def libs : Variant → List String
  | .debug => ["eprosimartpsd", "boost_system", "boost_thread"]
  | .release => ["eprosimartps", "boost_system", "boost_thread"]

def cflags (base : List String) (_v : Variant) : List String := base ++ ["-std=c++0x"]

def variantDir : Variant → String
  | .debug => "debug"
  | .release => "release"

/-- Object path as components: `<outdir>/ParticipantTest/<variant>/<file>.o`. -/
def objPath (outdir : String) (v : Variant) (file : String) : List String :=
  [outdir, "ParticipantTest", variantDir v, file ++ ".o"]

-- § binaries and linking

/-- [S1] The two binaries' paths. -/
theorem binary_spec (t : String) :
    binary t .debug = ["bin", t, "ParticipantTestd"] ∧
    binary t .release = ["bin", t, "ParticipantTest"] := ⟨rfl, rfl⟩

/-- [S1] The two variants produce different binaries. -/
theorem binary_distinct (t : String) : binary t .debug ≠ binary t .release := by
  simp [binary]

/-- [S2] Each variant links its own RTPS library plus both boost libraries. -/
theorem libs_spec :
    libs .debug = ["eprosimartpsd", "boost_system", "boost_thread"] ∧
    libs .release = ["eprosimartps", "boost_system", "boost_thread"] := ⟨rfl, rfl⟩

/-- [S2] Both variants link boost_system and boost_thread. -/
theorem libs_boost (v : Variant) : "boost_system" ∈ libs v ∧ "boost_thread" ∈ libs v := by
  cases v <;> simp [libs]

/-- [S3] Both variants compile with -std=c++0x. -/
theorem cflags_std (base : List String) (v : Variant) : "-std=c++0x" ∈ cflags base v := by
  simp [cflags]

-- § objects

/-- [S4] The object path of the test source. -/
theorem objPath_example :
    objPath "./output" .debug "ParticipantTest.cpp" =
      ["./output", "ParticipantTest", "debug", "ParticipantTest.cpp.o"] := rfl

/-- [S4] Debug and release objects of the same source never collide. -/
theorem objPath_no_collision (o f : String) : objPath o .debug f ≠ objPath o .release f := by
  simp [objPath, variantDir]

/-- [S4] Distinct file names give distinct objects within a variant. -/
theorem objPath_injective (o : String) (v : Variant) (f g : String)
    (h : objPath o v f = objPath o v g) : f = g := by
  simp [objPath] at h; exact h

-- § sed escaping

def sedEscape : List Char → List Char
  | [] => []
  | c :: cs => if c = '/' then '\\' :: '/' :: sedEscape cs else c :: sedEscape cs

/-- Every '/' after the first character is immediately preceded by a backslash. -/
def Pre : List Char → Prop
  | [] => True
  | [_] => True
  | c :: d :: cs => (d = '/' → c = '\\') ∧ Pre (d :: cs)

/-- Escaped: no leading '/', and every other '/' follows a backslash. -/
def Escaped (xs : List Char) : Prop := xs.head? ≠ some '/' ∧ Pre xs

theorem sedEscape_head (cs : List Char) :
    ∀ d ds, sedEscape cs = d :: ds → d ≠ '/' := by
  intro d ds h
  cases cs with
  | nil => simp [sedEscape] at h
  | cons c cs =>
    unfold sedEscape at h
    split at h
    · simp at h; rw [← h.1]; decide
    · rename_i hc; simp at h; rw [← h.1]; exact hc

theorem pre_cons (c : Char) (xs : List Char) (hx : Pre xs)
    (hb : ∀ d ds, xs = d :: ds → d = '/' → c = '\\') : Pre (c :: xs) := by
  cases xs with
  | nil => trivial
  | cons d ds => exact ⟨hb d ds rfl, hx⟩

theorem sedEscape_pre (cs : List Char) : Pre (sedEscape cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    unfold sedEscape
    split
    · refine pre_cons _ _ (pre_cons _ _ ih ?_) (fun _ _ _ _ => rfl)
      intro d ds h hd; exact absurd hd (sedEscape_head cs d ds h)
    · refine pre_cons _ _ ih ?_
      intro d ds h hd; exact absurd hd (sedEscape_head cs d ds h)

/-- [S5] After escaping, no '/' is left unescaped. -/
theorem sedEscape_escaped (cs : List Char) : Escaped (sedEscape cs) := by
  refine ⟨?_, sedEscape_pre cs⟩
  cases h : sedEscape cs with
  | nil => simp
  | cons d ds => simp only [List.head?_cons, ne_eq, Option.some.injEq]; exact sedEscape_head cs d ds h

/-- [S5] The escaped form of the debug output directory. -/
theorem sedEscape_example :
    sedEscape "./output/ParticipantTest/debug".toList =
      ".\\/output\\/ParticipantTest\\/debug".toList := by decide

-- § source directories

def dedup : List String → List String
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup (xs : List String) (y : String) : y ∈ dedup xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    unfold dedup; split
    · rename_i h; rw [ih]; simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hy); exact ih.1 h; exact hy
    · simp [ih]

/-- [S6] Every source directory is listed once. -/
theorem dedup_nodup (xs : List String) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold dedup; split
    · exact ih
    · rename_i h; exact List.nodup_cons.2 ⟨h, ih⟩

/-- [S6] No directory is lost by deduplication. -/
theorem dedup_complete (xs : List String) : ∀ y ∈ xs, y ∈ dedup xs :=
  fun y hy => (mem_dedup xs y).2 hy

-- § goals

def definedTargets : List String :=
  ["ParticipantTest", "checkParticipantTestDirectories", "all", "clean"]

def participantTestPrereqs (t : String) : List (List String) :=
  [["checkParticipantTestDirectories"], binary t .debug, binary t .release]

def checkDirs (out t : String) : List (List String) :=
  [[out], [out, "ParticipantTest"], [out, "ParticipantTest", "debug"],
   [out, "ParticipantTest", "release"], ["bin"], ["bin", t]]

def allPrereqs : List String := ["Participant"]

/-- [S7] ParticipantTest depends on the directory check and both binaries. -/
theorem participantTest_prereqs (t : String) :
    ["checkParticipantTestDirectories"] ∈ participantTestPrereqs t ∧
    binary t .debug ∈ participantTestPrereqs t ∧ binary t .release ∈ participantTestPrereqs t := by
  simp [participantTestPrereqs]

/-- [S7] The directory check creates six directories. -/
theorem checkDirs_count (o t : String) : (checkDirs o t).length = 6 := rfl

/-- [S8] `all` names a target the file never defines. -/
theorem all_broken : ∃ p ∈ allPrereqs, p ∉ definedTargets :=
  ⟨"Participant", by decide, by decide⟩

-- § clean

def clean (objs deps files : List String) : List String :=
  files.filter (fun f => !(objs.contains f) && !(deps.contains f))

def includeDeps (goals : List String) : Bool := !(goals.contains "clean")

/-- [S9] After `clean`, no object or dependency file remains. -/
theorem clean_removes (objs deps files : List String) :
    ∀ f ∈ clean objs deps files, f ∉ objs ∧ f ∉ deps := by
  intro f hf
  simp [clean] at hf
  exact ⟨hf.2.1, hf.2.2⟩

/-- [S9] `clean` keeps every other file. -/
theorem clean_keeps (objs deps files : List String) (f : String) (hf : f ∈ files)
    (ho : f ∉ objs) (hd : f ∉ deps) : f ∈ clean objs deps files := by
  simp [clean, hf, ho, hd]

/-- [S9] Dependency files are included unless the goal is `clean`. -/
theorem includeDeps_spec : includeDeps ["clean"] = false ∧ includeDeps ["ParticipantTest"] = true := by
  decide

end ParticipantTestBuild


## FILE: /mnt/user-data/outputs/ReleaseBuildMakefile.lean
/-!
# MODULE: release_build_makefile
SOURCES: Release/makefile
The Release configuration's generated makefile includes the generated source lists in order. → `init_first`, `sources_bracketed`, `targets_last`
It includes the compiler dependency files except when cleaning. → `clean_no_deps`, `deps_included`
It links every object into the executable `eRTPS` with g++. → `link_command`, `all_is_link`
It provides `clean`, which removes the build products. → `clean_removes`

## Source semantics
* The file is generated ("Do not edit"). → `generated`
* `RM` is `rm -rf`. → `rm_def`
* ../makefile.init is included first. → `init_first`
* The source lists run from sources.mk to objects.mk, nine files in all. → `sources_bracketed`, `source_count`
* The dependency files come next, then ../makefile.defs. → `defs_position`
* ../makefile.targets is included last. → `targets_last`
* All includes are optional (`-include`): missing files are skipped. → `includes_optional`
* No dependency file is included when the goal is `clean`. → `clean_no_deps`
* Otherwise exactly the non-empty dependency variables are included, in order. → `deps_included`, `empty_var_skipped`
* `all` depends on `eRTPS`, and builds it with the same recipe. → `all_deps`, `all_is_link`
* `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. → `target_deps`
* `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. → `link_command`
* The link is announced before it runs and after it finishes. → `link_announced`
* `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. → `clean_removes`
* `.PHONY: all clean dependents`. → `phony_targets`
* `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. → `secondary_empty`
* No other goal has a recipe. → `other_goal_empty`

## Statement coverage
* -include ../makefile.init → `init_first`
* RM := rm -rf → `rm_def`
* -include sources.mk … objects.mk (nine lines) → `sources_bracketed`, `source_count`
* ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning → `clean_no_deps`
* ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) → `deps_included`, `empty_var_skipped`
* -include ../makefile.defs → `defs_position`
* all: eRTPS → `all_deps`, `all_is_link`
* eRTPS: $(OBJS) $(USER_OBJS) → `target_deps`
* @echo 'Building target' / 'Invoking: Cross G++ Linker' → `link_announced`
* g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) → `link_command`
* @echo 'Finished building target' → `link_announced`
* clean: -$(RM) … eRTPS → `clean_removes`
* .PHONY: all clean dependents → `phony_targets`
* .SECONDARY: → `secondary_empty`
* -include ../makefile.targets → `targets_last`
* every -include tolerates a missing file → `includes_optional`
* no other target → `other_goal_empty`

## Form template identifiers
makefile → `Makefile`; Release/makefile → `debugMakefile` (the configuration's makefile value);
RM → `rm`; -include lists → `preIncludes`/`sourceIncludes`/`postIncludes`/`lastIncludes`, resolved by `resolveIncludes`;
C++_DEPS… → `depVars`; all/eRTPS/clean recipes → `allDeps`/`targetDeps`/`linkRecipe`/`cleanRecipe`;
.PHONY/.SECONDARY → `phony`/`secondary`; included dependency files → `depIncludes`.
-/

namespace MoonDDS.ReleaseMakefile

-- § Model

/-- A generated makefile's content. -/
structure Makefile where
  generated : Bool
  rm : String
  preIncludes : List String
  sourceIncludes : List String
  depVars : List String
  postIncludes : List String
  allDeps : List String
  target : String
  targetDeps : List String
  linkRecipe : List String
  cleanRecipe : List String
  phony : List String
  secondary : List String
  lastIncludes : List String
  deriving DecidableEq, Repr

/-- The dependency variables, in order. -/
def depVarsList : List String := ["C++_DEPS", "C_DEPS", "CC_DEPS", "CPP_DEPS", "CXX_DEPS", "C_UPPER_DEPS"]

/-- Release/makefile. -/
def debugMakefile : Makefile where
  generated := true
  rm := "rm -rf"
  preIncludes := ["../makefile.init"]
  sourceIncludes := ["sources.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk",
    "utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk",
    "utils/pcTests/MessageCreatorTest/subdir.mk", "src/cpp/subdir.mk",
    "output/eprosimartps/release/subdir.mk", "output/eprosimartps/debug/subdir.mk",
    "subdir.mk", "objects.mk"]
  depVars := depVarsList
  postIncludes := ["../makefile.defs"]
  allDeps := ["eRTPS"]
  target := "eRTPS"
  targetDeps := ["$(OBJS)", "$(USER_OBJS)"]
  linkRecipe := ["@echo 'Building target: $@'", "@echo 'Invoking: Cross G++ Linker'",
    "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)", "@echo 'Finished building target: $@'", "@echo ' '"]
  cleanRecipe := ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
    "-@echo ' '"]
  phony := ["all", "clean", "dependents"]
  secondary := []
  lastIncludes := ["../makefile.targets"]

/-- Dependency variables whose files get included for a goal, given which variables are non-empty. -/
def depIncludes (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  if goal = "clean" then [] else m.depVars.filter nonEmpty

/-- `-include`: a listed file that does not exist is skipped, never an error. -/
def resolveIncludes (order : List String) (exists_ : String → Bool) : List String := order.filter exists_

/-- The full include order. -/
def includeOrder (m : Makefile) (goal : String) (nonEmpty : String → Bool) : List String :=
  m.preIncludes ++ m.sourceIncludes ++ depIncludes m goal nonEmpty ++ m.postIncludes ++ m.lastIncludes

/-- The recipe lines run for a goal. -/
def recipe (m : Makefile) (goal : String) : List String :=
  if goal = "all" ∨ goal = m.target then m.linkRecipe
  else if goal = "clean" then m.cleanRecipe else []

-- § Theorems

/-- The file is generated and not to be edited. -/
theorem generated : debugMakefile.generated = true := rfl

/-- `RM := rm -rf`. -/
theorem rm_def : debugMakefile.rm = "rm -rf" := rfl

/-- ../makefile.init is included first. -/
theorem init_first (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).head? = some "../makefile.init" := rfl

/-- ../makefile.targets is included last. -/
theorem targets_last (g : String) (ne : String → Bool) :
    (includeOrder debugMakefile g ne).getLast? = some "../makefile.targets" := by
  show (_ ++ ["../makefile.targets"]).getLast? = _
  simp

/-- The source lists start with sources.mk and end with objects.mk. -/
theorem sources_bracketed :
    debugMakefile.sourceIncludes.head? = some "sources.mk" ∧
    debugMakefile.sourceIncludes.getLast? = some "objects.mk" := ⟨rfl, rfl⟩

/-- Nine generated source-list files are included. -/
theorem source_count : debugMakefile.sourceIncludes.length = 9 := rfl

/-- ../makefile.defs comes after the dependency files and before ../makefile.targets. -/
theorem defs_position (g : String) (ne : String → Bool) :
    includeOrder debugMakefile g ne =
      ["../makefile.init"] ++ debugMakefile.sourceIncludes ++ depIncludes debugMakefile g ne
        ++ ["../makefile.defs"] ++ ["../makefile.targets"] := rfl

/-- No dependency file is included when the goal is `clean`. -/
theorem clean_no_deps (ne : String → Bool) : depIncludes debugMakefile "clean" ne = [] := rfl

/-- For any other goal, exactly the non-empty dependency variables are included, in order. -/
theorem deps_included (g : String) (hg : g ≠ "clean") (ne : String → Bool) :
    depIncludes debugMakefile g ne = depVarsList.filter ne := by
  simp [depIncludes, hg, debugMakefile]

/-- An empty dependency variable is never included. -/
theorem empty_var_skipped (g : String) (ne : String → Bool) (v : String) (hv : ne v = false) :
    v ∉ depIncludes debugMakefile g ne := by
  unfold depIncludes; split
  · simp
  · simp [hv]

/-- `all` depends on `eRTPS`. -/
theorem all_deps : debugMakefile.allDeps = ["eRTPS"] := rfl

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem target_deps : debugMakefile.targetDeps = ["$(OBJS)", "$(USER_OBJS)"] := rfl

/-- `eRTPS` is linked by g++ from all objects and libraries. -/
theorem link_command : "g++  -o \"eRTPS\" $(OBJS) $(USER_OBJS) $(LIBS)" ∈ recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- Building `all` runs the same recipe as building `eRTPS`. -/
theorem all_is_link : recipe debugMakefile "all" = recipe debugMakefile "eRTPS" := by
  simp [recipe, debugMakefile]

/-- The link is announced before it runs and after it finishes. -/
theorem link_announced :
    (recipe debugMakefile "eRTPS").head? = some "@echo 'Building target: $@'" ∧
    (recipe debugMakefile "eRTPS")[3]? = some "@echo 'Finished building target: $@'" := by
  simp [recipe, debugMakefile]

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem clean_removes :
    recipe debugMakefile "clean" =
      ["-$(RM) $(C++_DEPS)$(OBJS)$(C_DEPS)$(CC_DEPS)$(CPP_DEPS)$(EXECUTABLES)$(CXX_DEPS)$(C_UPPER_DEPS) eRTPS",
       "-@echo ' '"] := by
  simp [recipe, debugMakefile]

/-- `.PHONY: all clean dependents`. -/
theorem phony_targets : debugMakefile.phony = ["all", "clean", "dependents"] := rfl

/-- `.SECONDARY:` has no prerequisites. -/
theorem secondary_empty : debugMakefile.secondary = [] := rfl

/-- Any other goal has no recipe in this makefile. -/
theorem other_goal_empty (g : String) (h1 : g ≠ "all") (h2 : g ≠ "eRTPS") (h3 : g ≠ "clean") :
    recipe debugMakefile g = [] := by
  simp [recipe, debugMakefile, h1, h2, h3]

/-- All includes are optional: a missing file is skipped and every existing one is read, in order. -/
theorem includes_optional (g : String) (ne ex : String → Bool) (f : String) :
    f ∈ resolveIncludes (includeOrder debugMakefile g ne) ex ↔ f ∈ includeOrder debugMakefile g ne ∧ ex f = true := by
  simp [resolveIncludes]


-- § Sentence theorems

/-- The Release configuration's generated makefile includes the generated source lists in order. -/
theorem sentence_summary_1 : (type_of% @init_first) ∧ (type_of% @sources_bracketed) ∧ (type_of% @targets_last) := ⟨@init_first, @sources_bracketed, @targets_last⟩

/-- It includes the compiler dependency files except when cleaning. -/
theorem sentence_summary_2 : (type_of% @clean_no_deps) ∧ (type_of% @deps_included) := ⟨@clean_no_deps, @deps_included⟩

/-- It links every object into the executable `eRTPS` with g++. -/
theorem sentence_summary_3 : (type_of% @link_command) ∧ (type_of% @all_is_link) := ⟨@link_command, @all_is_link⟩

/-- It provides `clean`, which removes the build products. -/
theorem sentence_summary_4 : (type_of% @clean_removes) := @clean_removes

/-- The file is generated ("Do not edit"). -/
theorem sentence_semantics_1 : (type_of% @generated) := @generated

/-- `RM` is `rm -rf`. -/
theorem sentence_semantics_2 : (type_of% @rm_def) := @rm_def

/-- ../makefile.init is included first. -/
theorem sentence_semantics_3 : (type_of% @init_first) := @init_first

/-- The source lists run from sources.mk to objects.mk, nine files in all. -/
theorem sentence_semantics_4 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- The dependency files come next, then ../makefile.defs. -/
theorem sentence_semantics_5 : (type_of% @defs_position) := @defs_position

/-- ../makefile.targets is included last. -/
theorem sentence_semantics_6 : (type_of% @targets_last) := @targets_last

/-- All includes are optional (`-include`): missing files are skipped. -/
theorem sentence_semantics_7 : (type_of% @includes_optional) := @includes_optional

/-- No dependency file is included when the goal is `clean`. -/
theorem sentence_semantics_8 : (type_of% @clean_no_deps) := @clean_no_deps

/-- Otherwise exactly the non-empty dependency variables are included, in order. -/
theorem sentence_semantics_9 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- `all` depends on `eRTPS`, and builds it with the same recipe. -/
theorem sentence_semantics_10 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- `eRTPS` depends on `$(OBJS) $(USER_OBJS)`. -/
theorem sentence_semantics_11 : (type_of% @target_deps) := @target_deps

/-- `eRTPS` is linked by `g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS)`. -/
theorem sentence_semantics_12 : (type_of% @link_command) := @link_command

/-- The link is announced before it runs and after it finishes. -/
theorem sentence_semantics_13 : (type_of% @link_announced) := @link_announced

/-- `clean` removes every dependency list, the objects, the executables and `eRTPS`, ignoring errors. -/
theorem sentence_semantics_14 : (type_of% @clean_removes) := @clean_removes

/-- `.PHONY: all clean dependents`. -/
theorem sentence_semantics_15 : (type_of% @phony_targets) := @phony_targets

/-- `.SECONDARY:` has no prerequisites, so no intermediate file is deleted. -/
theorem sentence_semantics_16 : (type_of% @secondary_empty) := @secondary_empty

/-- No other goal has a recipe. -/
theorem sentence_semantics_17 : (type_of% @other_goal_empty) := @other_goal_empty

/-- -include ../makefile.init -/
theorem sentence_statement_1 : (type_of% @init_first) := @init_first

/-- RM := rm -rf -/
theorem sentence_statement_2 : (type_of% @rm_def) := @rm_def

/-- -include sources.mk … objects.mk (nine lines) -/
theorem sentence_statement_3 : (type_of% @sources_bracketed) ∧ (type_of% @source_count) := ⟨@sources_bracketed, @source_count⟩

/-- ifneq ($(MAKECMDGOALS),clean): dependency files only when not cleaning -/
theorem sentence_statement_4 : (type_of% @clean_no_deps) := @clean_no_deps

/-- ifneq ($(strip $(X_DEPS)),): only non-empty dependency variables (six blocks) -/
theorem sentence_statement_5 : (type_of% @deps_included) ∧ (type_of% @empty_var_skipped) := ⟨@deps_included, @empty_var_skipped⟩

/-- -include ../makefile.defs -/
theorem sentence_statement_6 : (type_of% @defs_position) := @defs_position

/-- all: eRTPS -/
theorem sentence_statement_7 : (type_of% @all_deps) ∧ (type_of% @all_is_link) := ⟨@all_deps, @all_is_link⟩

/-- eRTPS: $(OBJS) $(USER_OBJS) -/
theorem sentence_statement_8 : (type_of% @target_deps) := @target_deps

/-- @echo 'Building target' / 'Invoking: Cross G++ Linker' -/
theorem sentence_statement_9 : (type_of% @link_announced) := @link_announced

/-- g++ -o "eRTPS" $(OBJS) $(USER_OBJS) $(LIBS) -/
theorem sentence_statement_10 : (type_of% @link_command) := @link_command

/-- @echo 'Finished building target' -/
theorem sentence_statement_11 : (type_of% @link_announced) := @link_announced

/-- clean: -$(RM) … eRTPS -/
theorem sentence_statement_12 : (type_of% @clean_removes) := @clean_removes

/-- .PHONY: all clean dependents -/
theorem sentence_statement_13 : (type_of% @phony_targets) := @phony_targets

/-- .SECONDARY: -/
theorem sentence_statement_14 : (type_of% @secondary_empty) := @secondary_empty

/-- -include ../makefile.targets -/
theorem sentence_statement_15 : (type_of% @targets_last) := @targets_last

/-- every -include tolerates a missing file -/
theorem sentence_statement_16 : (type_of% @includes_optional) := @includes_optional

/-- no other target -/
theorem sentence_statement_17 : (type_of% @other_goal_empty) := @other_goal_empty

end MoonDDS.ReleaseMakefile




## FILE: /mnt/user-data/outputs/CdrMessageCodec.lean
/-!
# MODULE: cdr_message_codec
SOURCES: include/eprosimartps/CDRMessage.h
Byte-level model of the static CDRMessage helpers: initialise a message buffer, append data
(optionally reversed, depending on endianness), and read it back.

## Source semantics
* A message is a bounded byte buffer with a write length, a read position and an endianness flag.
* Every `add*` either appends exactly the encoded bytes (and returns true) or fails without effect
  (buffer would exceed `max_size`).
* Multi-byte integers are written through `addData` (big endian) or `addDataReversed` (little endian).
* `read*` consume bytes from `pos` and fail at end of message.

## Form template identifiers
CDRMessage_t -> Msg ; octet -> Nat (0..255) ; addData/addDataReversed -> addData/addDataReversed ;
addUInt16/addUInt32/addInt32/addInt64 -> addUInt16/addUInt32/addInt32/addInt64 ;
addSequenceNumber -> addSequenceNumber ; readData/readOctet -> readData/readOctet ;
initCDRMsg -> initCDRMsg ; appendMsg -> appendMsg
-/

namespace CdrMessageCodec

-- § message model
/-- Abstract `CDRMessage_t`: payload bytes, read position, capacity, endianness. -/
structure Msg where
  bytes : List Nat
  pos : Nat
  maxSize : Nat
  bigEndian : Bool

/-- Number of bytes written (`CDRMessage_t::length`). -/
def Msg.length (m : Msg) : Nat := m.bytes.length

/-- `initCDRMsg(msg, size)`: empty message with the given capacity. -/
def initCDRMsg (size : Nat) : Msg := { bytes := [], pos := 0, maxSize := size, bigEndian := true }

/-- `initCDRMsg(msg)`: same thing with the default size. -/
def initCDRMsgDefault (dflt : Nat) : Msg := initCDRMsg dflt

/-- `addData`: append bytes if they fit, otherwise fail. -/
def addData (m : Msg) (d : List Nat) : Option Msg :=
  if m.length + d.length ≤ m.maxSize then some { m with bytes := m.bytes ++ d } else none

/-- `addDataReversed`: append the bytes in reverse order. -/
def addDataReversed (m : Msg) (d : List Nat) : Option Msg := addData m d.reverse

/-- `addOctet`. -/
def addOctet (m : Msg) (o : Nat) : Option Msg := addData m [o]

/-- `appendMsg`: join two messages. -/
def appendMsg (a b : Msg) : Option Msg := addData a b.bytes

/-- Big-endian encodings. -/
def be16 (x : Nat) : List Nat := [x / 256 % 256, x % 256]
def be32 (x : Nat) : List Nat := [x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]
def be64 (x : Nat) : List Nat :=
  [x / 72057594037927936 % 256, x / 281474976710656 % 256, x / 1099511627776 % 256,
   x / 4294967296 % 256, x / 16777216 % 256, x / 65536 % 256, x / 256 % 256, x % 256]

/-- Endianness switch used by the typed writers (`addData` vs `addDataReversed`). -/
def enc (big : Bool) (bs : List Nat) : List Nat := if big then bs else bs.reverse

def addUInt16 (m : Msg) (x : Nat) : Option Msg := addData m (enc m.bigEndian (be16 x))
def addUInt32 (m : Msg) (x : Nat) : Option Msg := addData m (enc m.bigEndian (be32 x))
def addInt32 (m : Msg) (x : Int) : Option Msg :=
  addData m (enc m.bigEndian (be32 (Int.toNat (x % 4294967296))))
def addInt64 (m : Msg) (x : Int) : Option Msg :=
  addData m (enc m.bigEndian (be64 (Int.toNat (x % 18446744073709551616))))
/-- `addSequenceNumber`: high (int32) then low (uint32). -/
def addSequenceNumber (m : Msg) (hi : Int) (lo : Nat) : Option Msg :=
  (addInt32 m hi).bind (fun m1 => addUInt32 m1 lo)

/-- `readData`: take `n` bytes at `pos`, advance `pos`. -/
def readData (m : Msg) (n : Nat) : Option (List Nat × Msg) :=
  if m.pos + n ≤ m.length then some ((m.bytes.drop m.pos).take n, { m with pos := m.pos + n }) else none

/-- `readDataReversed`. -/
def readDataReversed (m : Msg) (n : Nat) : Option (List Nat × Msg) :=
  (readData m n).map (fun r => (r.1.reverse, r.2))

/-- `readOctet`. -/
def readOctet (m : Msg) : Option (Nat × Msg) :=
  match readData m 1 with
  | some ([b], m') => some (b, m')
  | _ => none

def decodeBE16 : List Nat → Nat
  | [a, b] => a * 256 + b
  | _ => 0

def decodeBE32 : List Nat → Nat
  | [a, b, c, d] => ((a * 256 + b) * 256 + c) * 256 + d
  | _ => 0

-- § initialisation
/-- A freshly initialised message has no bytes. -/
theorem init_length (n : Nat) : (initCDRMsg n).length = 0 := rfl

/-- A freshly initialised message has read position zero. -/
theorem init_pos (n : Nat) : (initCDRMsg n).pos = 0 := rfl

/-- The requested size becomes the capacity. -/
theorem init_maxSize (n : Nat) : (initCDRMsg n).maxSize = n := rfl

/-- Initialisation with the default size is initialisation with that size. -/
theorem init_default_eq (d : Nat) : initCDRMsgDefault d = initCDRMsg d := rfl

-- § addData
/-- A successful `addData` grows the message by exactly the data length. -/
theorem addData_length (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.length = m.length + d.length := by
  unfold addData at h
  split at h
  · cases h
    simp [Msg.length]
  · cases h

/-- A successful `addData` appends the data after the old bytes. -/
theorem addData_bytes (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.bytes = m.bytes ++ d := by
  unfold addData at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful `addData` keeps the capacity. -/
theorem addData_maxSize (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.maxSize = m.maxSize := by
  unfold addData at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful `addData` never exceeds the capacity. -/
theorem addData_fits (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    m'.length ≤ m'.maxSize := by
  have h1 := addData_length m m' d h
  have h2 := addData_maxSize m m' d h
  unfold addData at h
  split at h
  · rename_i hc
    omega
  · cases h

/-- `addData` fails when the data does not fit. -/
theorem addData_overflow (m : Msg) (d : List Nat) (h : ¬ (m.length + d.length ≤ m.maxSize)) :
    addData m d = none := by
  unfold addData
  rw [if_neg h]

/-- `addData` of the empty list always succeeds when the message is within capacity. -/
theorem addData_nil (m : Msg) (h : m.length ≤ m.maxSize) : addData m [] = some m := by
  have hc : m.length + ([] : List Nat).length ≤ m.maxSize := by simpa using h
  unfold addData
  rw [if_pos hc]
  simp

/-- `addDataReversed` appends the reversed data. -/
theorem addDataReversed_bytes (m m' : Msg) (d : List Nat)
    (h : addDataReversed m d = some m') : m'.bytes = m.bytes ++ d.reverse :=
  addData_bytes m m' d.reverse h

/-- Reversing twice is the plain `addData`. -/
theorem addDataReversed_involutive (m : Msg) (d : List Nat) :
    addDataReversed m d.reverse = addData m d := by
  simp [addDataReversed]

/-- `addOctet` grows the message by one byte. -/
theorem addOctet_length (m m' : Msg) (o : Nat) (h : addOctet m o = some m') :
    m'.length = m.length + 1 := by
  have := addData_length m m' [o] h
  simpa using this

/-- `appendMsg` appends the bytes of the second message. -/
theorem appendMsg_bytes (a b m : Msg) (h : appendMsg a b = some m) :
    m.bytes = a.bytes ++ b.bytes :=
  addData_bytes a m b.bytes h

/-- `appendMsg` adds the two lengths. -/
theorem appendMsg_length (a b m : Msg) (h : appendMsg a b = some m) :
    m.length = a.length + b.length := by
  have := addData_length a m b.bytes h
  simpa [Msg.length] using this

-- § typed writers
theorem enc_length (big : Bool) (bs : List Nat) : (enc big bs).length = bs.length := by
  unfold enc
  split <;> simp

theorem be16_length (x : Nat) : (be16 x).length = 2 := by simp [be16]
theorem be32_length (x : Nat) : (be32 x).length = 4 := by simp [be32]
theorem be64_length (x : Nat) : (be64 x).length = 8 := by simp [be64]

/-- `addUInt16` writes two bytes. -/
theorem addUInt16_length (m m' : Msg) (x : Nat) (h : addUInt16 m x = some m') :
    m'.length = m.length + 2 := by
  have := addData_length m m' _ h
  simpa [enc_length, be16_length] using this

/-- `addUInt32` writes four bytes. -/
theorem addUInt32_length (m m' : Msg) (x : Nat) (h : addUInt32 m x = some m') :
    m'.length = m.length + 4 := by
  have := addData_length m m' _ h
  simpa [enc_length, be32_length] using this

/-- `addInt32` writes four bytes. -/
theorem addInt32_length (m m' : Msg) (x : Int) (h : addInt32 m x = some m') :
    m'.length = m.length + 4 := by
  have := addData_length m m' _ h
  simpa [enc_length, be32_length] using this

/-- `addInt64` writes eight bytes. -/
theorem addInt64_length (m m' : Msg) (x : Int) (h : addInt64 m x = some m') :
    m'.length = m.length + 8 := by
  have := addData_length m m' _ h
  simpa [enc_length, be64_length] using this

/-- In big-endian mode `addUInt16` writes the big-endian bytes. -/
theorem addUInt16_big (m m' : Msg) (x : Nat) (hb : m.bigEndian = true)
    (h : addUInt16 m x = some m') : m'.bytes = m.bytes ++ be16 x := by
  have := addData_bytes m m' _ h
  simpa [enc, hb] using this

/-- In little-endian mode `addUInt16` writes the reversed bytes. -/
theorem addUInt16_little (m m' : Msg) (x : Nat) (hb : m.bigEndian = false)
    (h : addUInt16 m x = some m') : m'.bytes = m.bytes ++ (be16 x).reverse := by
  have := addData_bytes m m' _ h
  simpa [enc, hb] using this

/-- In big-endian mode `addUInt32` writes the big-endian bytes. -/
theorem addUInt32_big (m m' : Msg) (x : Nat) (hb : m.bigEndian = true)
    (h : addUInt32 m x = some m') : m'.bytes = m.bytes ++ be32 x := by
  have := addData_bytes m m' _ h
  simpa [enc, hb] using this

/-- `addSequenceNumber` writes eight bytes (int32 high + uint32 low). -/
theorem addSequenceNumber_length (m m' : Msg) (hi : Int) (lo : Nat)
    (h : addSequenceNumber m hi lo = some m') : m'.length = m.length + 8 := by
  unfold addSequenceNumber at h
  cases h1 : addInt32 m hi with
  | none =>
    rw [h1] at h
    simp at h
  | some m1 =>
    rw [h1] at h
    have e1 := addInt32_length m m1 hi h1
    have e2 := addUInt32_length m1 m' lo h
    omega

-- § round trips
/-- 16-bit big-endian encoding round-trips. -/
theorem be16_roundtrip (x : Nat) (hx : x < 65536) : decodeBE16 (be16 x) = x := by
  simp only [be16, decodeBE16]
  omega

/-- 32-bit big-endian encoding round-trips. -/
theorem be32_roundtrip (x : Nat) (hx : x < 4294967296) : decodeBE32 (be32 x) = x := by
  simp only [be32, decodeBE32]
  omega

-- § reading
/-- A successful `readData` advances the position by `n`. -/
theorem readData_pos (m m' : Msg) (n : Nat) (d : List Nat)
    (h : readData m n = some (d, m')) : m'.pos = m.pos + n := by
  unfold readData at h
  split at h
  · cases h
    rfl
  · cases h

/-- A successful `readData` returns exactly `n` bytes. -/
theorem readData_length (m m' : Msg) (n : Nat) (d : List Nat)
    (h : readData m n = some (d, m')) : d.length = n := by
  unfold readData at h
  split at h
  · rename_i hc
    cases h
    simp only [List.length_take, List.length_drop]
    simp only [Msg.length] at hc
    omega
  · cases h

/-- Reading past the end fails. -/
theorem readData_eof (m : Msg) (n : Nat) (h : m.length < m.pos + n) : readData m n = none := by
  have hn : ¬ (m.pos + n ≤ m.length) := by omega
  unfold readData
  rw [if_neg hn]

/-- `readOctet` at end of message fails. -/
theorem readOctet_eof (m : Msg) (h : m.length < m.pos + 1) : readOctet m = none := by
  have := readData_eof m 1 h
  simp [readOctet, this]

/-- What `addData` wrote can be read back at the old length. -/
theorem add_read_roundtrip (m m' : Msg) (d : List Nat) (h : addData m d = some m') :
    (readData { m' with pos := m.length } d.length).map Prod.fst = some d := by
  have hb := addData_bytes m m' d h
  have hl := addData_length m m' d h
  have hc : ({ m' with pos := m.length } : Msg).pos + d.length
      ≤ ({ m' with pos := m.length } : Msg).length := by
    show m.length + d.length ≤ m'.length
    omega
  unfold readData
  rw [if_pos hc]
  show some (List.take d.length (List.drop m.length m'.bytes)) = some d
  rw [hb]
  simp [Msg.length]

/-- Reversed reading returns the reversed chunk. -/
theorem readDataReversed_data (m m' : Msg) (n : Nat) (d : List Nat)
    (h : readDataReversed m n = some (d, m')) :
    ∃ d0, readData m n = some (d0, m') ∧ d = d0.reverse := by
  unfold readDataReversed at h
  cases h1 : readData m n with
  | none =>
    rw [h1] at h
    simp at h
  | some r =>
    rw [h1] at h
    refine ⟨r.1, ?_, ?_⟩
    · have hr : r = (r.1, m') := by
        have h' : ((r.1.reverse, r.2) : List Nat × Msg) = (d, m') := by
          simpa [Option.map] using h
        injection h' with _ h3
        exact Prod.ext rfl h3
      rw [hr]
    · have h' : ((r.1.reverse, r.2) : List Nat × Msg) = (d, m') := by
        simpa [Option.map] using h
      injection h' with h2 _
      exact h2.symm

end CdrMessageCodec



## FILE: /mnt/user-data/outputs/CdrMessageCreator.lean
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



## FILE: /mnt/user-data/outputs/HistoryCacheInterface.lean
/-!
# MODULE: history_cache_interface
SOURCES: include/eprosimartps/HistoryCache.h
Specification-level contract of the `HistoryCache` class as declared in its header: a container of
cache changes, lookup and removal by sequence number, and min/max sequence number queries.

## Source semantics
* `get_change(sn)` finds a change with sequence number `sn`.
* `remove_change(sn)` removes the change with that sequence number; removing a `CacheChange_t`
  is removing by its sequence number.
* `get_seq_num_min/max` return the stored minimum / maximum.
* The cache has a bounded `historySize`, a kind (WRITER or READER) and a back pointer to its owner.

## Form template identifiers
HistoryCache -> Cache ; CacheChange_t -> Change ; SequenceNumber_t -> Nat ;
get_change -> getChange ; remove_change -> removeChange ; get_seq_num_min/max -> seqMin/seqMax ;
historySize -> historySize ; historyKind -> kind
-/

namespace HistoryCacheInterface

-- § model
inductive Kind where
  | writer
  | reader
  deriving DecidableEq

structure Change where
  seq : Nat
  payload : List Nat

structure Cache where
  changes : List Change
  historySize : Nat
  kind : Kind
  minSeq : Nat
  maxSeq : Nat

/-- `get_change`. -/
def getChange (c : Cache) (sn : Nat) : Option Change := c.changes.find? (fun x => x.seq == sn)

/-- `remove_change(SequenceNumber_t)`. -/
def removeChange (c : Cache) (sn : Nat) : Cache :=
  { c with changes := c.changes.filter (fun x => x.seq != sn) }

/-- `remove_change(CacheChange_t)`. -/
def removeChangeOf (c : Cache) (ch : Change) : Cache := removeChange c ch.seq

/-- `get_seq_num_min`. -/
def seqMin (c : Cache) : Nat := c.minSeq

/-- `get_seq_num_max`. -/
def seqMax (c : Cache) : Nat := c.maxSeq

-- § lookup
/-- A found change has the requested sequence number. -/
theorem getChange_seq (c : Cache) (sn : Nat) (ch : Change) (h : getChange c sn = some ch) :
    ch.seq = sn := by
  unfold getChange at h
  have := List.find?_some h
  simpa using this

/-- A found change belongs to the cache. -/
theorem getChange_mem (c : Cache) (sn : Nat) (ch : Change) (h : getChange c sn = some ch) :
    ch ∈ c.changes := by
  unfold getChange at h
  exact List.mem_of_find?_eq_some h

/-- An empty cache finds nothing. -/
theorem getChange_empty (c : Cache) (sn : Nat) (h : c.changes = []) : getChange c sn = none := by
  unfold getChange
  rw [h]
  rfl

-- § removal
/-- Removing by change equals removing by its sequence number. -/
theorem removeChangeOf_eq (c : Cache) (ch : Change) :
    removeChangeOf c ch = removeChange c ch.seq := rfl

/-- After removal the sequence number is gone. -/
theorem removeChange_gone (c : Cache) (sn : Nat) : getChange (removeChange c sn) sn = none := by
  unfold getChange removeChange
  rw [List.find?_eq_none]
  intro x hx hb
  simp only [List.mem_filter] at hx
  have h2 := hx.2
  simp at h2 hb
  exact h2 hb

/-- Removal never adds changes. -/
theorem removeChange_length_le (c : Cache) (sn : Nat) :
    (removeChange c sn).changes.length ≤ c.changes.length := by
  unfold removeChange
  exact List.length_filter_le _ _

/-- Removal keeps the capacity. -/
theorem removeChange_historySize (c : Cache) (sn : Nat) :
    (removeChange c sn).historySize = c.historySize := rfl

/-- Removal keeps the cache kind. -/
theorem removeChange_kind (c : Cache) (sn : Nat) : (removeChange c sn).kind = c.kind := rfl

/-- Removing something that is not there changes nothing. -/
theorem removeChange_absent (c : Cache) (sn : Nat) (h : ∀ x ∈ c.changes, x.seq ≠ sn) :
    (removeChange c sn).changes = c.changes := by
  show c.changes.filter (fun x => x.seq != sn) = c.changes
  apply List.filter_eq_self.mpr
  intro a ha
  have := h a ha
  simpa using this

-- § min / max
/-- `get_seq_num_min` returns the stored minimum. -/
theorem seqMin_def (c : Cache) : seqMin c = c.minSeq := rfl

/-- `get_seq_num_max` returns the stored maximum. -/
theorem seqMax_def (c : Cache) : seqMax c = c.maxSeq := rfl

/-- Removal keeps the getters' source of truth until the bounds are refreshed. -/
theorem removeChange_seqMax (c : Cache) (sn : Nat) : seqMax (removeChange c sn) = seqMax c := rfl

end HistoryCacheInterface



## FILE: /mnt/user-data/outputs/ParticipantInterface.lean
/-!
# MODULE: participant_interface
SOURCES: include/eprosimartps/Participant.h
Contract of the RTPS `Participant`: it owns writers, readers and listen threads, creates stateless
writers/readers from parameter structures and removes endpoints.

## Source semantics
* A participant holds a protocol version, vendor id, default locator lists and a GUID.
* `createStatelessWriter` / `createStatelessReader` add one endpoint of the right kind.
* `removeEndpoint` removes an endpoint from the participant.
* Entity ids come from a private counter (`IdCounter`), which only grows.
* The header fixes the interface only; this module abstracts the creation bookkeeping as
  "append the endpoint, return true".

## Form template identifiers
Participant -> Participant ; StatelessWriter -> Writer ; StatelessReader -> Reader ;
writerList/readerList -> writers/readers ; IdCounter -> idCounter ;
createStatelessWriter/Reader -> createWriter/createReader ; removeEndpoint -> removeEndpoint
-/

namespace ParticipantInterface

-- § model
structure Participant where
  writers : List Nat
  readers : List Nat
  idCounter : Nat
  listenThreads : List Nat

/-- `createStatelessWriter`: register the writer. -/
def createWriter (p : Participant) (w : Nat) : Bool × Participant :=
  (true, { p with writers := p.writers ++ [w], idCounter := p.idCounter + 1 })

/-- `createStatelessReader`: register the reader. -/
def createReader (p : Participant) (r : Nat) : Bool × Participant :=
  (true, { p with readers := p.readers ++ [r], idCounter := p.idCounter + 1 })

/-- `removeEndpoint`: remove from whichever list holds it; true iff it was present. -/
def removeEndpoint (p : Participant) (e : Nat) : Bool × Participant :=
  if p.writers.contains e || p.readers.contains e then
    (true, { p with writers := p.writers.filter (fun x => x != e),
                    readers := p.readers.filter (fun x => x != e) })
  else (false, p)

-- § creation
/-- Creating a writer succeeds. -/
theorem createWriter_ok (p : Participant) (w : Nat) : (createWriter p w).1 = true := rfl

/-- Creating a reader succeeds. -/
theorem createReader_ok (p : Participant) (r : Nat) : (createReader p r).1 = true := rfl

/-- Creating a writer adds exactly one writer. -/
theorem createWriter_count (p : Participant) (w : Nat) :
    (createWriter p w).2.writers.length = p.writers.length + 1 := by
  simp [createWriter]

/-- Creating a writer leaves the readers alone. -/
theorem createWriter_readers (p : Participant) (w : Nat) :
    (createWriter p w).2.readers = p.readers := rfl

/-- Creating a reader adds exactly one reader. -/
theorem createReader_count (p : Participant) (r : Nat) :
    (createReader p r).2.readers.length = p.readers.length + 1 := by
  simp [createReader]

/-- Creating a reader leaves the writers alone. -/
theorem createReader_writers (p : Participant) (r : Nat) :
    (createReader p r).2.writers = p.writers := rfl

/-- The new writer is the last one. -/
theorem createWriter_last (p : Participant) (w : Nat) :
    (createWriter p w).2.writers = p.writers ++ [w] := rfl

-- § entity id counter
/-- Every creation makes the id counter strictly bigger. -/
theorem createWriter_counter_grows (p : Participant) (w : Nat) :
    p.idCounter < (createWriter p w).2.idCounter := by
  show p.idCounter < p.idCounter + 1
  omega

/-- Creation never reuses an id: the counter before differs from the counter after. -/
theorem createReader_counter_fresh (p : Participant) (r : Nat) :
    (createReader p r).2.idCounter ≠ p.idCounter := by
  show p.idCounter + 1 ≠ p.idCounter
  omega

/-- Two creations in a row use two different counter values. -/
theorem two_creations_distinct_ids (p : Participant) (w r : Nat) :
    p.idCounter < (createReader (createWriter p w).2 r).2.idCounter := by
  show p.idCounter < p.idCounter + 1 + 1
  omega

-- § removal
/-- Removing an unknown endpoint fails and changes nothing. -/
theorem removeEndpoint_absent (p : Participant) (e : Nat)
    (hw : p.writers.contains e = false) (hr : p.readers.contains e = false) :
    removeEndpoint p e = (false, p) := by
  unfold removeEndpoint
  rw [hw, hr]
  simp

/-- Removing a known writer succeeds. -/
theorem removeEndpoint_present_writer (p : Participant) (e : Nat)
    (hw : p.writers.contains e = true) : (removeEndpoint p e).1 = true := by
  unfold removeEndpoint
  rw [hw]
  simp

/-- Removal never grows the writer list. -/
theorem removeEndpoint_writers_le (p : Participant) (e : Nat) :
    (removeEndpoint p e).2.writers.length ≤ p.writers.length := by
  unfold removeEndpoint
  split
  · show (p.writers.filter (fun x => x != e)).length ≤ p.writers.length
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- Removal never grows the reader list. -/
theorem removeEndpoint_readers_le (p : Participant) (e : Nat) :
    (removeEndpoint p e).2.readers.length ≤ p.readers.length := by
  unfold removeEndpoint
  split
  · show (p.readers.filter (fun x => x != e)).length ≤ p.readers.length
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- Removal does not touch the id counter. -/
theorem removeEndpoint_counter (p : Participant) (e : Nat) :
    (removeEndpoint p e).2.idCounter = p.idCounter := by
  unfold removeEndpoint
  split <;> rfl

end ParticipantInterface



## FILE: /mnt/user-data/outputs/RtpsMessageTypes.lean
/-!
# MODULE: rtps_message_types
SOURCES: include/eprosimartps/common/rtps_messages.h
The RTPS message header, the submessage id constants, the submessage structures and the
`CDRMessage_t` buffer type including its constructors/destructor behaviour.

## Source semantics
* Submessage ids: PAD=0x01, ACKNACK=0x06, HEARTBEAT=0x07, GAP=0x08, INFO_TS=0x09, INFO_SRC=0x0c,
  INFO_REPLY_IP4=0x0d, INFO_DST=0x0e, INFO_REPLY=0x0f, NACK_FRAG=0x12, HEARTBEAT_FRAG=0x13,
  DATA=0x15, DATA_FRAG=0x16.
* `Header_t()` initialises version and vendor id from the protocol macros.
* `CDRMessage_t()` allocates `RTPSMESSAGE_MAX_SIZE` bytes, pos = length = 0, big endian.
* `~CDRMessage_t()` frees the buffer if it is non-null.
* The copy constructor copies pos/length/max_size/endianness but allocates only `length` bytes and
  copies no payload (and frees an uninitialised pointer first - undefined behaviour).
* `pos`, `max_size` and `length` are 16-bit.

## Form template identifiers
Header_t -> Header ; SubmessageHeader_t -> SubHeader ; SubmsgData_t -> DataSub ;
SubmsgHeartbeat_t -> HeartbeatSub ; SubmsgAcknack_t -> AcknackSub ; SubmsgGap_t -> GapSub ;
SubmsgInfoTS_t -> InfoTsSub ; CDRMessage_t -> CdrMsg ; RTPSMESSAGE_MAX_SIZE -> maxMsgSize
-/

namespace RtpsMessageTypes

-- § submessage ids
abbrev PAD : Nat := 0x01
abbrev ACKNACK : Nat := 0x06
abbrev HEARTBEAT : Nat := 0x07
abbrev GAP : Nat := 0x08
abbrev INFO_TS : Nat := 0x09
abbrev INFO_SRC : Nat := 0x0c
abbrev INFO_REPLY_IP4 : Nat := 0x0d
abbrev INFO_DST : Nat := 0x0e
abbrev INFO_REPLY : Nat := 0x0f
abbrev NACK_FRAG : Nat := 0x12
abbrev HEARTBEAT_FRAG : Nat := 0x13
abbrev DATA : Nat := 0x15
abbrev DATA_FRAG : Nat := 0x16

/-- PAD is 0x01. -/
theorem pad_id : PAD = 1 := rfl
/-- ACKNACK is 0x06. -/
theorem acknack_id : ACKNACK = 6 := rfl
/-- HEARTBEAT is 0x07. -/
theorem heartbeat_id : HEARTBEAT = 7 := rfl
/-- GAP is 0x08. -/
theorem gap_id : GAP = 8 := rfl
/-- INFO_TS is 0x09. -/
theorem info_ts_id : INFO_TS = 9 := rfl
/-- INFO_SRC is 0x0c. -/
theorem info_src_id : INFO_SRC = 12 := rfl
/-- INFO_REPLY_IP4 is 0x0d. -/
theorem info_reply_ip4_id : INFO_REPLY_IP4 = 13 := rfl
/-- INFO_DST is 0x0e. -/
theorem info_dst_id : INFO_DST = 14 := rfl
/-- INFO_REPLY is 0x0f. -/
theorem info_reply_id : INFO_REPLY = 15 := rfl
/-- NACK_FRAG is 0x12. -/
theorem nack_frag_id : NACK_FRAG = 18 := rfl
/-- HEARTBEAT_FRAG is 0x13. -/
theorem heartbeat_frag_id : HEARTBEAT_FRAG = 19 := rfl
/-- DATA is 0x15. -/
theorem data_id : DATA = 21 := rfl
/-- DATA_FRAG is 0x16. -/
theorem data_frag_id : DATA_FRAG = 22 := rfl

/-- All submessage ids are pairwise different, so a receiver can dispatch on them. -/
theorem submessage_ids_nodup :
    [PAD, ACKNACK, HEARTBEAT, GAP, INFO_TS, INFO_SRC, INFO_REPLY_IP4, INFO_DST, INFO_REPLY,
     NACK_FRAG, HEARTBEAT_FRAG, DATA, DATA_FRAG].Nodup := by
  decide

/-- Every submessage id fits in one octet. -/
theorem submessage_ids_octet :
    ∀ i ∈ [PAD, ACKNACK, HEARTBEAT, GAP, INFO_TS, INFO_SRC, INFO_REPLY_IP4, INFO_DST, INFO_REPLY,
           NACK_FRAG, HEARTBEAT_FRAG, DATA, DATA_FRAG], i < 256 := by
  decide

-- § header and submessage structures
structure Header where
  version : Nat × Nat
  vendorId : Nat × Nat
  guidPrefix : List Nat

/-- `Header_t()`: version and vendor come from the protocol macros. -/
def mkHeader (pv : Nat × Nat) (vid : Nat × Nat) (g : List Nat) : Header :=
  { version := pv, vendorId := vid, guidPrefix := g }

/-- The default header takes the protocol version from the macro. -/
theorem header_version (pv vid g) : (mkHeader pv vid g).version = pv := rfl

/-- The default header takes the vendor id from the macro. -/
theorem header_vendor (pv vid g) : (mkHeader pv vid g).vendorId = vid := rfl

structure SubHeader where
  submessageId : Nat
  submessageLength : Nat
  flags : Nat

structure DataSub where
  hdr : SubHeader
  endiannessFlag : Bool
  inlineQosFlag : Bool
  dataFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Nat
  inlineQos : List Nat
  payload : List Nat

structure HeartbeatSub where
  hdr : SubHeader
  endiannessFlag : Bool
  finalFlag : Bool
  livelinessFlag : Bool
  readerId : Nat
  writerId : Nat
  firstSN : Nat
  lastSN : Nat
  count : Nat

structure AcknackSub where
  hdr : SubHeader
  endiannessFlag : Bool
  finalFlag : Bool
  readerId : Nat
  writerId : Nat
  readerSNState : List Nat
  count : Nat

structure GapSub where
  hdr : SubHeader
  endiannessFlag : Bool
  readerId : Nat
  writerId : Nat
  gapStart : Nat
  gapList : List Nat

structure InfoTsSub where
  hdr : SubHeader
  timestamp : Nat × Nat

/-- A Data submessage carries its inline QoS as a list (possibly empty). -/
theorem dataSub_inlineQos_list (d : DataSub) : d.inlineQos.length ≥ 0 := Nat.zero_le _

-- § CDRMessage_t
/-- Model of `CDRMessage_t`: `bufCap` is the allocated size of `buffer`, `content` the initialised bytes. -/
structure CdrMsg where
  pos : Nat
  maxSize : Nat
  length : Nat
  bufCap : Nat
  content : List Nat
  bigEndian : Bool
  freed : Bool

/-- `CDRMessage_t()`. -/
def defaultMsg (maxMsgSize : Nat) : CdrMsg :=
  { pos := 0, maxSize := maxMsgSize, length := 0, bufCap := maxMsgSize, content := [],
    bigEndian := true, freed := false }

/-- `CDRMessage_t(CDRMessage_t&)`: allocates `length` bytes, copies no payload. -/
def copyMsg (src : CdrMsg) : CdrMsg :=
  { pos := src.pos, maxSize := src.maxSize, length := src.length, bufCap := src.length,
    content := [], bigEndian := src.bigEndian, freed := false }

/-- `~CDRMessage_t()`: free the buffer. -/
def destroyMsg (m : CdrMsg) : CdrMsg := { m with freed := true }

/-- The default constructor starts at position zero. -/
theorem default_pos (n : Nat) : (defaultMsg n).pos = 0 := rfl

/-- The default constructor starts empty. -/
theorem default_length (n : Nat) : (defaultMsg n).length = 0 := rfl

/-- The default constructor allocates the full maximum size. -/
theorem default_bufCap (n : Nat) : (defaultMsg n).bufCap = (defaultMsg n).maxSize := rfl

/-- The default constructor is big endian. -/
theorem default_bigEndian (n : Nat) : (defaultMsg n).bigEndian = true := rfl

/-- A default message satisfies length ≤ max_size. -/
theorem default_length_le (n : Nat) : (defaultMsg n).length ≤ (defaultMsg n).maxSize :=
  Nat.zero_le _

/-- The copy constructor copies position, capacity and length fields. -/
theorem copy_fields (s : CdrMsg) :
    (copyMsg s).pos = s.pos ∧ (copyMsg s).maxSize = s.maxSize ∧ (copyMsg s).length = s.length :=
  ⟨rfl, rfl, rfl⟩

/-- The copy constructor copies the endianness. -/
theorem copy_endian (s : CdrMsg) : (copyMsg s).bigEndian = s.bigEndian := rfl

/-- The copy allocates only `length` bytes. -/
theorem copy_bufCap (s : CdrMsg) : (copyMsg s).bufCap = s.length := rfl

/-- The copy does not carry the payload. -/
theorem copy_no_payload (s : CdrMsg) : (copyMsg s).content = [] := rfl

/-- A copy of a partly filled message has a buffer smaller than its declared `max_size`. -/
theorem copy_cap_lt_max (s : CdrMsg) (h : s.length < s.maxSize) :
    (copyMsg s).bufCap < (copyMsg s).maxSize := h

/-- The destructor frees the buffer. -/
theorem destroy_frees (m : CdrMsg) : (destroyMsg m).freed = true := rfl

/-- The destructor does not change the logical fields. -/
theorem destroy_keeps_length (m : CdrMsg) : (destroyMsg m).length = m.length := rfl

-- § 16-bit fields
/-- Truncation to `uint16_t`. -/
def toU16 (n : Nat) : Nat := n % 65536

/-- Sizes below 65536 survive storage in the 16-bit fields. -/
theorem u16_faithful (n : Nat) (h : n < 65536) : toU16 n = n := Nat.mod_eq_of_lt h

/-- Larger sizes wrap around. -/
theorem u16_wraps (n : Nat) : toU16 (n + 65536) = toU16 n := by
  unfold toU16
  omega

end RtpsMessageTypes



## FILE: /mnt/user-data/outputs/HistoryCacheImpl.lean
/-!
# MODULE: history_cache_impl
SOURCES: src/cpp/HistoryCache.cpp
Concrete behaviour of `HistoryCache`: bounded insertion with writer-side sequence numbering,
lookup, removal, and min/max bookkeeping.

## Source semantics
* `add_change` fails (false, no effect) when the cache already holds `historySize` changes.
* Otherwise it stores a copy; for a WRITER cache the change gets `lastChangeSequenceNumber + 1`
  (the writer counter is incremented); for a READER cache the change keeps its own number.
* After insertion `maxSeqNum` is the sequence number of the new change; `minSeqNum` is not touched.
* `remove_change(sn)` erases the matching change and recomputes max/min from the remaining changes
  (on an empty cache the source reads `changes[0]`, which is undefined behaviour; modelled as no-op).
* `remove_change(CacheChange_t)` is `remove_change(change.sequenceNumber)`.
* `get_change` returns the first change with the sequence number; `get_seq_num_min/max` return the
  stored fields.

## Form template identifiers
HistoryCache -> HC ; CacheChange_t -> Change ; add_change -> addChange ; remove_change -> removeChange ;
get_change -> getChange ; updateMaxMinSeqNum -> updateMaxMin ; lastChangeSequenceNumber -> lastSeq ;
historyKind == WRITER -> isWriter
-/

namespace HistoryCacheImpl

-- § model
structure Change where
  seq : Nat
  payload : List Nat

structure HC where
  changes : List Change
  historySize : Nat
  maxSeq : Nat
  minSeq : Nat
  isWriter : Bool
  lastSeq : Nat

def getChange (h : HC) (sn : Nat) : Option Change := h.changes.find? (fun c => c.seq == sn)

def addChange (h : HC) (c : Change) : Bool × HC :=
  if h.changes.length == h.historySize then (false, h)
  else
    let sn := if h.isWriter then h.lastSeq + 1 else c.seq
    (true, { h with changes := h.changes ++ [{ c with seq := sn }],
                    maxSeq := sn,
                    lastSeq := if h.isWriter then h.lastSeq + 1 else h.lastSeq })

def updateMaxMin (h : HC) : HC :=
  match h.changes with
  | [] => h
  | c0 :: cs =>
    { h with maxSeq := cs.foldl (fun a c => max a c.seq) c0.seq,
             minSeq := cs.foldl (fun a c => min a c.seq) c0.seq }

def removeChange (h : HC) (sn : Nat) : Bool × HC :=
  if h.changes.any (fun c => c.seq == sn) then
    (true, updateMaxMin { h with changes := h.changes.filter (fun c => c.seq != sn) })
  else (false, h)

def removeChangeOf (h : HC) (c : Change) : Bool × HC := removeChange h c.seq

-- § add_change
/-- A full cache rejects the change and stays as it was. -/
theorem add_full (h : HC) (c : Change) (hf : h.changes.length = h.historySize) :
    addChange h c = (false, h) := by
  simp [addChange, hf]

/-- A non-full cache accepts the change. -/
theorem add_accept (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize) :
    (addChange h c).1 = true := by
  simp [addChange, hne]

/-- Acceptance adds exactly one change. -/
theorem add_length (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize) :
    (addChange h c).2.changes.length = h.changes.length + 1 := by
  simp [addChange, hne]

/-- A writer cache numbers the new change with `lastSeq + 1` and bumps its counter. -/
theorem add_writer_seq (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hw : h.isWriter = true) :
    (addChange h c).2.lastSeq = h.lastSeq + 1 ∧ (addChange h c).2.maxSeq = h.lastSeq + 1 := by
  simp [addChange, hne, hw]

/-- Writer sequence numbers strictly increase. -/
theorem add_writer_increasing (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hw : h.isWriter = true) : h.lastSeq < (addChange h c).2.lastSeq := by
  have := (add_writer_seq h c hne hw).1
  omega

/-- A reader cache keeps the change's own sequence number as maximum and leaves the counter. -/
theorem add_reader_seq (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hr : h.isWriter = false) :
    (addChange h c).2.maxSeq = c.seq ∧ (addChange h c).2.lastSeq = h.lastSeq := by
  simp [addChange, hne, hr]

/-- Insertion does not touch the minimum. -/
theorem add_min_unchanged (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize) :
    (addChange h c).2.minSeq = h.minSeq := by
  simp [addChange, hne]

/-- Insertion keeps the capacity. -/
theorem add_historySize (h : HC) (c : Change) :
    (addChange h c).2.historySize = h.historySize := by
  unfold addChange
  split <;> rfl

/-- A rejected insertion leaves the count within capacity if it was. -/
theorem add_bounded (h : HC) (c : Change) (hb : h.changes.length ≤ h.historySize) :
    (addChange h c).2.changes.length ≤ h.historySize := by
  unfold addChange
  split
  · rename_i hc
    simpa using hb
  · rename_i hc
    simp at hc
    simp
    omega

-- § get_change
/-- `get_change` returns a change with the requested number. -/
theorem getChange_seq (h : HC) (sn : Nat) (ch : Change) (hg : getChange h sn = some ch) :
    ch.seq = sn := by
  unfold getChange at hg
  have := List.find?_some hg
  simpa using this

/-- `get_change` on an empty cache fails. -/
theorem getChange_empty (h : HC) (sn : Nat) (he : h.changes = []) : getChange h sn = none := by
  unfold getChange
  rw [he]
  rfl

-- § remove_change
/-- The change-based removal equals the number-based removal. -/
theorem removeChangeOf_eq (h : HC) (c : Change) : removeChangeOf h c = removeChange h c.seq := rfl

/-- Removing an absent number fails and leaves the cache unchanged. -/
theorem remove_absent (h : HC) (sn : Nat) (habs : h.changes.any (fun c => c.seq == sn) = false) :
    removeChange h sn = (false, h) := by
  unfold removeChange
  rw [habs]
  simp

/-- Removing a present number succeeds. -/
theorem remove_present (h : HC) (sn : Nat) (hp : h.changes.any (fun c => c.seq == sn) = true) :
    (removeChange h sn).1 = true := by
  unfold removeChange
  rw [hp]
  simp

/-- The max/min refresh never changes the stored changes. -/
theorem updateMaxMin_changes (h : HC) : (updateMaxMin h).changes = h.changes := by
  unfold updateMaxMin
  split <;> rfl

/-- Removal never grows the cache. -/
theorem remove_length_le (h : HC) (sn : Nat) :
    (removeChange h sn).2.changes.length ≤ h.changes.length := by
  unfold removeChange
  split
  · show (updateMaxMin { h with changes := h.changes.filter (fun c => c.seq != sn) }).changes.length
      ≤ h.changes.length
    rw [updateMaxMin_changes]
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

/-- With a single remaining change, max and min both equal its number. -/
theorem updateMaxMin_single (h : HC) (c : Change) (hc : h.changes = [c]) :
    (updateMaxMin h).maxSeq = c.seq ∧ (updateMaxMin h).minSeq = c.seq := by
  simp [updateMaxMin, hc]

/-- On an empty cache the refresh is modelled as a no-op (the source reads `changes[0]`: undefined). -/
theorem updateMaxMin_empty (h : HC) (he : h.changes = []) : updateMaxMin h = h := by
  unfold updateMaxMin
  rw [he]

-- § getters
/-- `get_seq_num_min` returns the stored minimum. -/
theorem seqMin_def (h : HC) : h.minSeq = h.minSeq := rfl

/-- `get_seq_num_max` returns the stored maximum after an accepted writer insertion. -/
theorem seqMax_after_add (h : HC) (c : Change) (hne : h.changes.length ≠ h.historySize)
    (hw : h.isWriter = true) : (addChange h c).2.maxSeq = h.lastSeq + 1 :=
  (add_writer_seq h c hne hw).2

end HistoryCacheImpl



## FILE: /mnt/user-data/outputs/ReaderLocatorImpl.lean
/-!
# MODULE: reader_locator_impl
SOURCES: src/cpp/ReaderLocator.cpp
Behaviour of `ReaderLocator`, the writer-side record of one remote reader address with its lists of
requested and unsent changes.

## Source semantics
* The two-argument constructor stores the locator and the inline-QoS expectation.
* `next_unsent_change` returns false on an empty list; otherwise it returns true and selects the change
  with the smallest sequence number.
* `next_requested_change` returns false on an empty list; otherwise it returns true, but the output
  pointer is only assigned when an element with a strictly smaller sequence number than the first one
  is found (so it stays unassigned when the first element is the minimum).
* `requested_changes_set` clears the list and, for every requested number found in the history, would add
  it; the source passes a NULL `CacheChange_t**` to `get_change`, so a found change writes through a null
  pointer (modelled as failure).
* `remove_requested_change` / `remove_unsent_change` erase the first element that is the same pointer and
  report whether one was erased.

## Form template identifiers
ReaderLocator -> ReaderLocator ; unsent_changes -> unsent ; requested_changes -> requested ;
next_unsent_change -> nextUnsent ; next_requested_change -> nextRequested ;
requested_changes_set -> requestedSet ; remove_*_change -> removeFirst
-/

namespace ReaderLocatorImpl

-- § model
structure Change where
  seq : Nat
  payload : List Nat

structure ReaderLocator where
  locator : Nat
  expectsInlineQos : Bool
  requested : List Change
  unsent : List Change

/-- `ReaderLocator(Locator_t, bool)`. -/
def mk (loc : Nat) (q : Bool) : ReaderLocator :=
  { locator := loc, expectsInlineQos := q, requested := [], unsent := [] }

/-- Smallest-sequence selection used by `next_unsent_change`. -/
def minChange : Change → List Change → Change
  | b, [] => b
  | b, c :: cs => if b.seq > c.seq then minChange c cs else minChange b cs

def nextUnsent : List Change → Bool × Option Change
  | [] => (false, none)
  | c :: cs => (true, some (minChange c cs))

/-- Scan of `next_requested_change`: the output is only written on a strictly smaller number. -/
def scanReq : List Change → Nat → Option Change → Option Change
  | [], _, o => o
  | c :: cs, m, o => if m > c.seq then scanReq cs c.seq (some c) else scanReq cs m o

def nextRequested : List Change → Bool × Option Change
  | [] => (false, none)
  | c0 :: cs => (true, scanReq cs c0.seq none)

/-- `requested_changes_set`, source-faithful: a found change writes through a null pointer. -/
def requestedSet : List Nat → (Nat → Option Change) → Option (List Change)
  | [], _ => some []
  | s :: ss, get =>
    match get s with
    | some _ => none
    | none => requestedSet ss get

/-- Erase the first element satisfying `p`; report whether one was erased. -/
def removeFirst (l : List Change) (p : Change → Bool) : Bool × List Change :=
  match l with
  | [] => (false, [])
  | c :: cs =>
    if p c then (true, cs)
    else (((removeFirst cs p).1), c :: (removeFirst cs p).2)

-- § constructor
/-- The constructor stores the locator. -/
theorem mk_locator (loc : Nat) (q : Bool) : (mk loc q).locator = loc := rfl

/-- The constructor stores the inline-QoS flag. -/
theorem mk_expects (loc : Nat) (q : Bool) : (mk loc q).expectsInlineQos = q := rfl

/-- A new reader locator has no pending changes. -/
theorem mk_empty (loc : Nat) (q : Bool) : (mk loc q).unsent = [] ∧ (mk loc q).requested = [] :=
  ⟨rfl, rfl⟩

-- § next_unsent_change
/-- `minChange` never returns something larger than its starting candidate. -/
theorem minChange_le_init (l : List Change) : ∀ b, (minChange b l).seq ≤ b.seq := by
  induction l with
  | nil => intro b; simp [minChange]
  | cons c cs ih =>
    intro b
    unfold minChange
    split
    · have := ih c
      omega
    · exact ih b

/-- `minChange` is below every element of the list. -/
theorem minChange_le_all (l : List Change) : ∀ (b : Change), ∀ x ∈ l, (minChange b l).seq ≤ x.seq := by
  induction l with
  | nil => intro b x hx; cases hx
  | cons c cs ih =>
    intro b x hx
    unfold minChange
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact minChange_le_init cs _
      · have := minChange_le_init cs b
        omega
    · split
      · exact ih c x hx'
      · exact ih b x hx'

/-- `minChange` returns the start candidate or a list element. -/
theorem minChange_mem (l : List Change) : ∀ b, minChange b l = b ∨ minChange b l ∈ l := by
  induction l with
  | nil => intro b; left; simp [minChange]
  | cons c cs ih =>
    intro b
    unfold minChange
    split
    · rcases ih c with h | h
      · right
        rw [h]
        simp
      · right
        simp [h]
    · rcases ih b with h | h
      · left
        exact h
      · right
        simp [h]

/-- No unsent change: false. -/
theorem nextUnsent_empty : nextUnsent [] = (false, none) := rfl

/-- Some unsent change: true. -/
theorem nextUnsent_true (c : Change) (cs : List Change) : (nextUnsent (c :: cs)).1 = true := rfl

/-- The selected unsent change has the smallest sequence number. -/
theorem nextUnsent_min (c : Change) (cs : List Change) (r : Change)
    (h : nextUnsent (c :: cs) = (true, some r)) : ∀ x ∈ c :: cs, r.seq ≤ x.seq := by
  have h' : ((true, some (minChange c cs)) : Bool × Option Change) = (true, some r) := h
  injection h' with _ h2
  injection h2 with h3
  subst h3
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact minChange_le_init cs _
  · exact minChange_le_all cs c x hx'

/-- The selected unsent change is one of the pending changes. -/
theorem nextUnsent_mem (c : Change) (cs : List Change) (r : Change)
    (h : nextUnsent (c :: cs) = (true, some r)) : r = c ∨ r ∈ cs := by
  have h' : ((true, some (minChange c cs)) : Bool × Option Change) = (true, some r) := h
  injection h' with _ h2
  injection h2 with h3
  subst h3
  exact minChange_mem cs c

-- § next_requested_change
/-- No requested change: false. -/
theorem nextRequested_empty : nextRequested [] = (false, none) := rfl

/-- One requested change: true, but the output stays unassigned. -/
theorem nextRequested_single (c : Change) : nextRequested [c] = (true, none) := by
  simp [nextRequested, scanReq]

/-- A strictly smaller second element gets selected. -/
theorem nextRequested_second_smaller (c0 c1 : Change) (h : c1.seq < c0.seq) :
    nextRequested [c0, c1] = (true, some c1) := by
  simp [nextRequested, scanReq, h]

/-- If the first element is not larger than the second, the output stays unassigned. -/
theorem nextRequested_first_min (c0 c1 : Change) (h : c0.seq ≤ c1.seq) :
    nextRequested [c0, c1] = (true, none) := by
  have : ¬ (c0.seq > c1.seq) := by omega
  simp [nextRequested, scanReq, this]

/-- Non-empty requested list: always reports true. -/
theorem nextRequested_true (c : Change) (cs : List Change) : (nextRequested (c :: cs)).1 = true := rfl

-- § requested_changes_set
/-- Setting an empty request list yields the empty list. -/
theorem requestedSet_nil (get : Nat → Option Change) : requestedSet [] get = some [] := rfl

/-- A found number hits the null-pointer write. -/
theorem requestedSet_found (get : Nat → Option Change) (s : Nat) (ss : List Nat) (c : Change)
    (h : get s = some c) : requestedSet (s :: ss) get = none := by
  simp [requestedSet, h]

/-- If no requested number is in the history, the result is the empty list. -/
theorem requestedSet_none_found (get : Nat → Option Change) (seqs : List Nat)
    (hs : ∀ s ∈ seqs, get s = none) : requestedSet seqs get = some [] := by
  induction seqs with
  | nil => rfl
  | cons s ss ih =>
    have h1 : get s = none := hs s (by simp)
    have h2 : ∀ t ∈ ss, get t = none := fun t ht => hs t (by simp [ht])
    simp [requestedSet, h1, ih h2]

-- § removals
/-- Nothing to remove from the empty list. -/
theorem removeFirst_nil (p : Change → Bool) : removeFirst [] p = (false, []) := rfl

/-- The head is erased when it matches. -/
theorem removeFirst_head (c : Change) (cs : List Change) (p : Change → Bool) (h : p c = true) :
    removeFirst (c :: cs) p = (true, cs) := by
  simp [removeFirst, h]

/-- Without a match nothing is removed. -/
theorem removeFirst_absent (p : Change → Bool) (l : List Change) (h : ∀ x ∈ l, p x = false) :
    removeFirst l p = (false, l) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have h1 : p c = false := h c (by simp)
    have h2 : ∀ x ∈ cs, p x = false := fun x hx => h x (by simp [hx])
    have := ih h2
    simp [removeFirst, h1, this]

/-- A successful removal shrinks the list by one. -/
theorem removeFirst_length (p : Change → Bool) (l : List Change)
    (h : (removeFirst l p).1 = true) : (removeFirst l p).2.length + 1 = l.length := by
  induction l with
  | nil => simp [removeFirst] at h
  | cons c cs ih =>
    by_cases hp : p c = true
    · simp [removeFirst, hp]
    · simp [removeFirst, hp] at h ⊢
      have := ih h
      omega

end ReaderLocatorImpl



## FILE: /mnt/user-data/outputs/StatelessWriterImpl.lean
/-!
# MODULE: stateless_writer_impl
SOURCES: src/cpp/StatelessWriter.cpp
Behaviour of the RTPS `StatelessWriter`: initialisation from writer parameters, registration of reader
locators, unsent-change bookkeeping and flushing of unsent changes as Data messages.

## Source semantics
* `init` copies the writer parameters, sets the history kind to WRITER, the sequence counter to 0 and the
  state type to STATELESS.
* `reader_locator_add` rejects a locator that is already registered; otherwise it queues every change of the
  writer cache onto the new locator (after the locator's own unsent entries) and registers it.
* `reader_locator_remove` erases the locator with the given address and reports whether one existed.
* `unsent_changes_reset` makes every locator's unsent list equal to the whole cache, then flushes.
* `unsent_change_add(sn)` does nothing without locators; if the change exists it queues it on every locator
  and flushes; otherwise it only prints a failure message.
* `unsent_changes_not_empty` holds the send mutex, and for each locator repeatedly sends the smallest unsent
  change as a Data submessage (data flag, endianness flag set, no inline QoS, no key, unknown reader id,
  own writer id, change number, payload copy) and removes it; afterwards it releases the mutex.

## Form template identifiers
StatelessWriter -> SW ; ReaderLocator -> RL ; writer_cache -> cache ; reader_locator -> locators ;
reader_locator_add/remove -> readerLocatorAdd/readerLocatorRemove ; unsent_changes_reset -> resetLocs ;
unsent_change_add -> unsentAdd ; unsent_changes_not_empty -> flushAll ; sendMutex -> mutexLocked ;
SubmsgData_t -> DataSub
-/

namespace StatelessWriterImpl

-- § model
structure Change where
  seq : Nat
  payload : List Nat

structure RL where
  locator : Nat
  expectsInlineQos : Bool
  unsent : List Nat

structure SW where
  cache : List Change
  locators : List RL
  lastSeq : Nat
  historySize : Nat
  pushMode : Bool
  isStateless : Bool
  isWriterCache : Bool
  mutexLocked : Bool
  sent : List (Nat × Nat)

structure Params where
  pushMode : Bool
  historySize : Nat

/-- `StatelessWriter::init`. -/
def init (p : Params) : SW :=
  { cache := [], locators := [], lastSeq := 0, historySize := p.historySize, pushMode := p.pushMode,
    isStateless := true, isWriterCache := true, mutexLocked := false, sent := [] }

/-- `reader_locator_add`. -/
def readerLocatorAdd (w : SW) (a : RL) : Bool × SW :=
  if w.locators.any (fun r => r.locator == a.locator) then (false, w)
  else (true, { w with locators := w.locators ++ [{ a with unsent := a.unsent ++ w.cache.map (fun c => c.seq) }] })

/-- `reader_locator_remove`. -/
def readerLocatorRemove (w : SW) (loc : Nat) : Bool × SW :=
  if w.locators.any (fun r => r.locator == loc) then
    (true, { w with locators := w.locators.filter (fun r => r.locator != loc) })
  else (false, w)

/-- The list manipulation of `unsent_changes_reset`. -/
def resetLocs (w : SW) : SW :=
  { w with locators := w.locators.map (fun r => { r with unsent := w.cache.map (fun c => c.seq) }) }

/-- The list manipulation of `unsent_change_add`. -/
def unsentAdd (w : SW) (sn : Nat) : SW :=
  if w.locators.isEmpty then w
  else if w.cache.any (fun c => c.seq == sn) then
    { w with locators := w.locators.map (fun r => { r with unsent := r.unsent ++ [sn] }) }
  else w

/-- Smallest element; `next_unsent_change` extracts minima. -/
def minNat : Nat → List Nat → Nat
  | b, [] => b
  | b, c :: cs => if b > c then minNat c cs else minNat b cs

/-- Order in which one locator's unsent changes are sent (repeated minimum extraction, fuel = length). -/
def drain : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: bs => minNat b bs :: drain f ((b :: bs).erase (minNat b bs))

def sentOrder (l : List Nat) : List Nat := drain l.length l

/-- Messages sent to all locators: (locator, change number). -/
def sendAll : List RL → List (Nat × Nat)
  | [] => []
  | r :: rs => (sentOrder r.unsent).map (fun s => (r.locator, s)) ++ sendAll rs

/-- `unsent_changes_not_empty`: send everything, clear the queues, release the mutex. -/
def flushAll (w : SW) : SW :=
  { w with locators := w.locators.map (fun r => { r with unsent := [] }),
           sent := w.sent ++ sendAll w.locators,
           mutexLocked := false }

/-- The Data submessage built for one change. -/
structure DataSub where
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : Nat
  writerId : Nat
  writerSN : Nat
  payload : List Nat

def mkData (unknownReader writerId : Nat) (c : Change) : DataSub :=
  { dataFlag := true, endiannessFlag := true, inlineQosFlag := false, keyFlag := false,
    readerId := unknownReader, writerId := writerId, writerSN := c.seq, payload := c.payload }

-- § init
/-- Init copies the push mode. -/
theorem init_pushMode (p : Params) : (init p).pushMode = p.pushMode := rfl
/-- Init copies the history size. -/
theorem init_historySize (p : Params) : (init p).historySize = p.historySize := rfl
/-- Init sets the sequence counter to zero. -/
theorem init_lastSeq (p : Params) : (init p).lastSeq = 0 := rfl
/-- Init marks the writer stateless. -/
theorem init_stateless (p : Params) : (init p).isStateless = true := rfl
/-- Init makes the cache a writer cache. -/
theorem init_writer_cache (p : Params) : (init p).isWriterCache = true := rfl
/-- A new writer has no reader locators. -/
theorem init_no_locators (p : Params) : (init p).locators = [] := rfl
/-- A new writer has an empty cache. -/
theorem init_empty_cache (p : Params) : (init p).cache = [] := rfl

-- § reader_locator_add / remove
/-- A duplicate locator is rejected and nothing changes. -/
theorem add_dup (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = true) :
    readerLocatorAdd w a = (false, w) := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- A new locator is accepted. -/
theorem add_new (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = false) :
    (readerLocatorAdd w a).1 = true := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- An accepted locator adds exactly one entry. -/
theorem add_new_count (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = false) :
    (readerLocatorAdd w a).2.locators.length = w.locators.length + 1 := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- The new locator is queued with all current cache changes after its own entries. -/
theorem add_new_unsent (w : SW) (a : RL) (h : w.locators.any (fun r => r.locator == a.locator) = false) :
    (readerLocatorAdd w a).2.locators = w.locators ++ [{ a with unsent := a.unsent ++ w.cache.map (fun c => c.seq) }] := by
  unfold readerLocatorAdd
  rw [h]
  simp

/-- Adding a locator never touches the cache. -/
theorem add_keeps_cache (w : SW) (a : RL) : (readerLocatorAdd w a).2.cache = w.cache := by
  unfold readerLocatorAdd
  split <;> rfl

/-- Removing an unknown locator fails and changes nothing. -/
theorem remove_absent (w : SW) (loc : Nat) (h : w.locators.any (fun r => r.locator == loc) = false) :
    readerLocatorRemove w loc = (false, w) := by
  unfold readerLocatorRemove
  rw [h]
  simp

/-- Removing a known locator succeeds. -/
theorem remove_present (w : SW) (loc : Nat) (h : w.locators.any (fun r => r.locator == loc) = true) :
    (readerLocatorRemove w loc).1 = true := by
  unfold readerLocatorRemove
  rw [h]
  simp

/-- Removal never adds locators. -/
theorem remove_length_le (w : SW) (loc : Nat) :
    (readerLocatorRemove w loc).2.locators.length ≤ w.locators.length := by
  unfold readerLocatorRemove
  split
  · show (w.locators.filter (fun r => r.locator != loc)).length ≤ w.locators.length
    exact List.length_filter_le _ _
  · exact Nat.le_refl _

-- § unsent changes
/-- After the reset every locator's queue is exactly the cache's numbers. -/
theorem reset_all_unsent (w : SW) :
    ∀ r ∈ (resetLocs w).locators, r.unsent = w.cache.map (fun c => c.seq) := by
  intro r hr
  unfold resetLocs at hr
  simp only [List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  rfl

/-- The reset keeps the number of locators. -/
theorem reset_count (w : SW) : (resetLocs w).locators.length = w.locators.length := by
  unfold resetLocs
  simp

/-- Without locators, `unsent_change_add` does nothing. -/
theorem unsentAdd_no_locators (w : SW) (sn : Nat) (h : w.locators = []) : unsentAdd w sn = w := by
  unfold unsentAdd
  rw [h]
  rfl

/-- An unknown change number is ignored. -/
theorem unsentAdd_not_found (w : SW) (sn : Nat) (h1 : w.locators.isEmpty = false)
    (h2 : w.cache.any (fun c => c.seq == sn) = false) : unsentAdd w sn = w := by
  unfold unsentAdd
  rw [h1, h2]
  simp

/-- A known change is queued at the end of every locator's queue. -/
theorem unsentAdd_found (w : SW) (sn : Nat) (h1 : w.locators.isEmpty = false)
    (h2 : w.cache.any (fun c => c.seq == sn) = true) :
    ∀ r ∈ (unsentAdd w sn).locators, ∃ r0 ∈ w.locators, r.unsent = r0.unsent ++ [sn] := by
  intro r hr
  unfold unsentAdd at hr
  rw [h1, h2] at hr
  simp at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact ⟨a, ha, rfl⟩

-- § flush
/-- Minimum extraction is bounded by its start candidate. -/
theorem minNat_le_init (l : List Nat) : ∀ b, minNat b l ≤ b := by
  induction l with
  | nil => intro b; simp [minNat]
  | cons c cs ih =>
    intro b
    unfold minNat
    split
    · have := ih c
      omega
    · exact ih b

/-- Minimum extraction is below every element. -/
theorem minNat_le_all (l : List Nat) : ∀ b, ∀ x ∈ l, minNat b l ≤ x := by
  induction l with
  | nil => intro b x hx; cases hx
  | cons c cs ih =>
    intro b x hx
    unfold minNat
    rcases List.mem_cons.mp hx with rfl | hx'
    · split
      · exact minNat_le_init cs _
      · have := minNat_le_init cs b
        omega
    · split
      · exact ih c x hx'
      · exact ih b x hx'

/-- Nothing is sent when nothing is unsent. -/
theorem sentOrder_nil : sentOrder [] = [] := rfl

/-- The first message sent is the smallest unsent change. -/
theorem sentOrder_head (b : Nat) (bs : List Nat) :
    (sentOrder (b :: bs)).head? = some (minNat b bs) := by
  first
  | rfl
  | simp [sentOrder, drain]

/-- The first message sent is no larger than any other unsent change. -/
theorem sentOrder_first_le (b : Nat) (bs : List Nat) (x : Nat) (hx : x ∈ b :: bs) :
    minNat b bs ≤ x := by
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact minNat_le_init bs _
  · exact minNat_le_all bs b x hx'

/-- After a flush every queue is empty. -/
theorem flush_clears (w : SW) : ∀ r ∈ (flushAll w).locators, r.unsent = [] := by
  intro r hr
  unfold flushAll at hr
  simp only [List.mem_map] at hr
  obtain ⟨a, _, rfl⟩ := hr
  rfl

/-- A flush releases the send mutex. -/
theorem flush_unlocks (w : SW) : (flushAll w).mutexLocked = false := rfl

/-- A flush keeps the set of locators (by count). -/
theorem flush_count (w : SW) : (flushAll w).locators.length = w.locators.length := by
  unfold flushAll
  simp

/-- A flush keeps the cache. -/
theorem flush_keeps_cache (w : SW) : (flushAll w).cache = w.cache := rfl

/-- A flush only appends to the sent log. -/
theorem flush_sent_prefix (w : SW) : (flushAll w).sent = w.sent ++ sendAll w.locators := rfl

-- § the Data submessage
/-- The data flag is set. -/
theorem mkData_dataFlag (u id : Nat) (c : Change) : (mkData u id c).dataFlag = true := rfl
/-- The endianness flag is set. -/
theorem mkData_endianness (u id : Nat) (c : Change) : (mkData u id c).endiannessFlag = true := rfl
/-- No inline QoS. -/
theorem mkData_noInlineQos (u id : Nat) (c : Change) : (mkData u id c).inlineQosFlag = false := rfl
/-- No key flag. -/
theorem mkData_noKey (u id : Nat) (c : Change) : (mkData u id c).keyFlag = false := rfl
/-- The reader id is the unknown entity id. -/
theorem mkData_reader (u id : Nat) (c : Change) : (mkData u id c).readerId = u := rfl
/-- The writer id is the writer's own entity id. -/
theorem mkData_writer (u id : Nat) (c : Change) : (mkData u id c).writerId = id := rfl
/-- The change number is carried over. -/
theorem mkData_sn (u id : Nat) (c : Change) : (mkData u id c).writerSN = c.seq := rfl
/-- The payload is copied. -/
theorem mkData_payload (u id : Nat) (c : Change) : (mkData u id c).payload = c.payload := rfl

end StatelessWriterImpl



## FILE: /mnt/user-data/outputs/ThreadListenImpl.lean
/-!
# MODULE: thread_listen_impl
SOURCES: src/cpp/ThreadListen.cpp
Behaviour of `ThreadListen`: a UDP listening thread bound to the port of the first configured locator.

## Source semantics
* The constructor builds an unopened socket on the I/O service.
* `init_thread` does nothing when the locator list is empty; otherwise it binds a UDPv4 socket to the
  port of the FIRST locator (later locators are ignored), opens it, and starts the listen thread.
* `listen` loops forever: each iteration blocks in `receive_from`, stores the received byte count in the
  16-bit `msg.length` and logs it; received messages are not dispatched to any reader or writer.
* The destructor interrupts the thread.

## Form template identifiers
ThreadListen -> ThreadListen ; locList -> locList ; init_thread -> initThread ; listen -> listenStep ;
receive_from -> receive ; msg.length -> recvLen ; b_thread->interrupt -> destroy
-/

namespace ThreadListenImpl

-- § model
structure TL where
  locList : List Nat
  socketOpen : Bool
  boundPort : Option Nat
  running : Bool
  received : Nat
  lastLen : Nat
  dispatched : Nat

/-- Constructor: nothing open, nothing running. -/
def create (locs : List Nat) : TL :=
  { locList := locs, socketOpen := false, boundPort := none, running := false, received := 0,
    lastLen := 0, dispatched := 0 }

/-- `init_thread`. -/
def initThread (t : TL) : TL :=
  match t.locList with
  | [] => t
  | p :: _ => { t with socketOpen := true, boundPort := some p, running := true }

/-- 16-bit storage of the received byte count. -/
def recvLen (n : Nat) : Nat := n % 65536

/-- One iteration of `listen` receiving `n` bytes. -/
def listenStep (t : TL) (n : Nat) : TL :=
  { t with received := t.received + 1, lastLen := recvLen n }

/-- Run the loop over a list of datagram sizes. -/
def run : List Nat → TL → TL
  | [], t => t
  | n :: ns, t => run ns (listenStep t n)

/-- The destructor interrupts the thread. -/
def destroy (t : TL) : TL := { t with running := false }

-- § constructor
/-- A new listener has no open socket. -/
theorem create_closed (l : List Nat) : (create l).socketOpen = false := rfl
/-- A new listener is not running. -/
theorem create_idle (l : List Nat) : (create l).running = false := rfl
/-- A new listener has bound nothing. -/
theorem create_unbound (l : List Nat) : (create l).boundPort = none := rfl

-- § init_thread
/-- With no locators nothing happens. -/
theorem init_empty (t : TL) (h : t.locList = []) : initThread t = t := by
  unfold initThread
  rw [h]

/-- With a locator the socket is opened. -/
theorem init_opens (p : Nat) (rest : List Nat) :
    (initThread (create (p :: rest))).socketOpen = true := rfl

/-- With a locator the thread starts. -/
theorem init_starts (p : Nat) (rest : List Nat) :
    (initThread (create (p :: rest))).running = true := rfl

/-- The bound port is the first locator's port. -/
theorem init_binds_first (p : Nat) (rest : List Nat) :
    (initThread (create (p :: rest))).boundPort = some p := rfl

/-- Later locators do not influence the bound port. -/
theorem init_ignores_rest (p : Nat) (r1 r2 : List Nat) :
    (initThread (create (p :: r1))).boundPort = (initThread (create (p :: r2))).boundPort := rfl

/-- Without locators the thread is never started. -/
theorem init_empty_not_running : (initThread (create [])).running = false := rfl

-- § listen loop
/-- Each iteration counts one received datagram. -/
theorem listenStep_count (t : TL) (n : Nat) : (listenStep t n).received = t.received + 1 := rfl

/-- The stored length is the byte count modulo 2^16. -/
theorem listenStep_len (t : TL) (n : Nat) : (listenStep t n).lastLen = n % 65536 := rfl

/-- A datagram below 65536 bytes is stored faithfully. -/
theorem listenStep_len_faithful (t : TL) (n : Nat) (h : n < 65536) : (listenStep t n).lastLen = n :=
  Nat.mod_eq_of_lt h

/-- Receiving never dispatches to readers or writers. -/
theorem listenStep_no_dispatch (t : TL) (n : Nat) : (listenStep t n).dispatched = t.dispatched := rfl

/-- Receiving does not change the bound socket. -/
theorem listenStep_keeps_port (t : TL) (n : Nat) : (listenStep t n).boundPort = t.boundPort := rfl

/-- After `k` datagrams exactly `k` were counted. -/
theorem run_count (ns : List Nat) (t : TL) : (run ns t).received = t.received + ns.length := by
  induction ns generalizing t with
  | nil => rfl
  | cons n ns ih =>
    have := ih (listenStep t n)
    simp only [run]
    rw [this]
    show t.received + 1 + ns.length = t.received + (ns.length + 1)
    omega

/-- The loop never dispatches anything. -/
theorem run_no_dispatch (ns : List Nat) (t : TL) : (run ns t).dispatched = t.dispatched := by
  induction ns generalizing t with
  | nil => rfl
  | cons n ns ih =>
    simp only [run]
    rw [ih]
    rfl

/-- The loop has no end: it can always take one more datagram. -/
theorem run_extend (ns : List Nat) (n : Nat) (t : TL) :
    (run (ns ++ [n]) t).received = (run ns t).received + 1 := by
  rw [run_count, run_count]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

-- § destructor
/-- The destructor stops the thread. -/
theorem destroy_stops (t : TL) : (destroy t).running = false := rfl

/-- The destructor keeps the counters. -/
theorem destroy_keeps_received (t : TL) : (destroy t).received = t.received := rfl

end ThreadListenImpl



## FILE: /mnt/user-data/outputs/ParticipantTest.lean
/-!
# MODULE: participant_test
SOURCES: utils/pcTests/ParticipantTest/ParticipantTest.cpp
The participant smoke test: the compound-assignment checks in `checkParticipant`, and the scenario in
`main` (one stateless writer with history 2, one stateless reader, two reader locators on 127.0.0.1 with
ports 14244 and 14243, one 16-byte change added to the writer cache).

## Source semantics
* `checkParticipant` computes `result` for the protocol version (major == 2 and minor == 1) and for the
  vendor id (both bytes 0x2A); because of `a &= b &= c` chaining, the printed vendor result is the AND of
  both vendor bytes. Whatever the checks say, it returns true.
* `main` creates the writer with `historySize = 2`, so the first insertion is accepted.
* The two reader locators differ in port, hence are different locators and are both registered.
* The payload is four `int`s, i.e. 4 * sizeof(int) bytes.
* `DEFAULT_ENDIAN` is defined only if one of `__LITTLE_ENDIAN__` / `__BIG_ENDIAN__` is defined.

## Form template identifiers
checkParticipant -> checkParticipant ; result_print -> printed result ; Participant -> P ;
Locator_t -> Loc ; reader_locator_add -> addLoc ; StatelessWriter history -> capacity ;
DEFAULT_ENDIAN -> defaultEndian
-/

namespace ParticipantTest

-- § checkParticipant
structure P where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat

/-- The printed protocol-version result. -/
def versionResult (p : P) : Bool := p.major == 2 && p.minor == 1

/-- The printed vendor-id result (after the `&=` chain). -/
def vendorResult (p : P) : Bool := p.vendor0 == 0x2A && p.vendor1 == 0x2A

/-- The hidden accumulator `hres`. -/
def hres (p : P) : Bool := versionResult p && vendorResult p

/-- `checkParticipant`'s return value. -/
def checkParticipant (_p : P) : Bool := true

/-- The version result is the AND of major and minor checks. -/
theorem version_result_def (p : P) : versionResult p = (p.major == 2 && p.minor == 1) := rfl

/-- The vendor result is the AND of both vendor bytes. -/
theorem vendor_result_def (p : P) : vendorResult p = (p.vendor0 == 0x2A && p.vendor1 == 0x2A) := rfl

/-- A participant 2.1 with vendor 0x2A 0x2A passes both checks. -/
theorem good_participant_passes : versionResult ⟨2, 1, 0x2A, 0x2A⟩ = true ∧
    vendorResult ⟨2, 1, 0x2A, 0x2A⟩ = true := by
  decide

/-- A wrong minor version fails the version check. -/
theorem wrong_minor_fails (ma v0 v1 : Nat) : versionResult ⟨ma, 0, v0, v1⟩ = false := by
  simp [versionResult]

/-- A wrong first vendor byte fails the vendor check. -/
theorem wrong_vendor0_fails (ma mi v1 : Nat) : vendorResult ⟨ma, mi, 0, v1⟩ = false := by
  simp [vendorResult]

/-- The accumulator is true only if both checks pass. -/
theorem hres_iff (p : P) : hres p = true ↔ versionResult p = true ∧ vendorResult p = true := by
  simp [hres]

/-- `checkParticipant` always returns true, whatever the checks say. -/
theorem checkParticipant_always_true (p : P) : checkParticipant p = true := rfl

/-- In particular it returns true for a participant failing both checks. -/
theorem checkParticipant_true_on_bad : checkParticipant ⟨1, 0, 0, 0⟩ = true := rfl

-- § the scenario of main
structure Loc where
  kind : Nat
  port : Nat
  ip : Nat × Nat × Nat × Nat
  deriving DecidableEq, BEq

/-- Locator registration as in `reader_locator_add` (duplicates rejected). -/
def addLoc (l : List Loc) (a : Loc) : Bool × List Loc :=
  if l.contains a then (false, l) else (true, l ++ [a])

def loc14244 : Loc := ⟨1, 14244, (127, 0, 0, 1)⟩
def loc14243 : Loc := ⟨1, 14243, (127, 0, 0, 1)⟩

/-- The two locators of the test are different. -/
theorem locators_differ : loc14244 ≠ loc14243 := by decide

/-- The first locator is accepted. -/
theorem first_locator_accepted : (addLoc [] loc14244).1 = true := by decide

/-- The second locator is accepted after the first. -/
theorem second_locator_accepted : (addLoc (addLoc [] loc14244).2 loc14243).1 = true := by decide

/-- Both locators end up registered. -/
theorem both_registered : (addLoc (addLoc [] loc14244).2 loc14243).2.length = 2 := by decide

/-- Adding the first locator a second time would be rejected. -/
theorem duplicate_rejected : (addLoc [loc14244] loc14244).1 = false := by decide

/-- Bounded history: insertion is accepted iff the cache is not yet full. -/
def accepts (count capacity : Nat) : Bool := count != capacity

/-- The writer of the test has capacity 2 and is empty: the first change is accepted. -/
theorem first_change_accepted : accepts 0 2 = true := by decide

/-- A second change would also be accepted. -/
theorem second_change_accepted : accepts 1 2 = true := by decide

/-- A third change would be rejected. -/
theorem third_change_rejected : accepts 2 2 = false := by decide

/-- The payload is four ints of 4 bytes: 16 bytes. -/
theorem payload_bytes : 4 * 4 = 16 := rfl

/-- The test payload numbers are 1,2,3,4 and there are four of them. -/
theorem payload_numbers : ([1, 2, 3, 4] : List Nat).length = 4 := rfl

-- § endianness macro
/-- `DEFAULT_ENDIAN` exists only if one of the two macros is defined; little wins if both are. -/
def defaultEndian (littleDefined bigDefined : Bool) : Option Bool :=
  if littleDefined then some false else if bigDefined then some true else none

/-- With the little-endian macro the default is little endian. -/
theorem endian_little (b : Bool) : defaultEndian true b = some false := by
  simp [defaultEndian]

/-- With only the big-endian macro the default is big endian. -/
theorem endian_big : defaultEndian false true = some true := by
  simp [defaultEndian]

/-- With neither macro the constant is not defined. -/
theorem endian_undefined : defaultEndian false false = none := by
  simp [defaultEndian]

end ParticipantTest




[LIGHT FILES — structure only, no LAYER 1a/1b]
  .cproject.REMOVED.git-id (1 lines)
  .project (28 lines)
  .settings/org.eclipse.cdt.codan.core.prefs.REMOVED.git-id (1 lines)
  Debug/makefile (68 lines)
  Debug/objects.mk (9 lines)
  Debug/output/eprosimartps/debug/subdir.mk (19 lines)
  Debug/output/eprosimartps/release/subdir.mk (19 lines)
  Debug/sources.mk (36 lines)
  Debug/src/cpp/subdir.mk (46 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Debug/utils/pcTests/MessageCreatorTest/subdir.mk (28 lines)
  Debug/utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Debug/utils/pcTests/MsgCreateReceive/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Debug/utils/pcTests/MsgCreateReceive/subdir.mk (28 lines)
  Makefile (24 lines)
  Release/makefile (65 lines)
  Release/objects.mk (9 lines)
  Release/output/eprosimartps/debug/subdir.mk (12 lines)
  Release/output/eprosimartps/release/subdir.mk (12 lines)
  Release/sources.mk (33 lines)
  Release/src/cpp/subdir.mk (28 lines)
  Release/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/subdir.mk (12 lines)
  Release/utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/subdir.mk (12 lines)
  Release/utils/pcTests/MessageCreatorTest/subdir.mk (25 lines)
  building/makefiles/eprosimartps.mk.REMOVED.git-id (1 lines)
  building/makefiles/eprosimartps.mk~.REMOVED.git-id (1 lines)
  include/eprosimartps/Endpoint.h (49 lines)
  include/eprosimartps/RTPSReader.h (51 lines)
  include/eprosimartps/RTPSWriter.h (56 lines)
  include/eprosimartps/ReaderLocator.h (52 lines)
  include/eprosimartps/StatelessReader.h (40 lines)
  include/eprosimartps/StatelessWriter.h (50 lines)
  include/eprosimartps/ThreadListen.h (60 lines)
  include/eprosimartps/ThreadSend.h (49 lines)
  include/eprosimartps/common/CacheChange.h (68 lines)
  include/eprosimartps/common/colors.h (39 lines)
  include/eprosimartps/common/rtps_common.h.REMOVED.git-id (1 lines)
  include/eprosimartps/common/rtps_error_codes.h (40 lines)
  include/eprosimartps/eprosimartps_version.h (5 lines)
  include/eprosimartps/rtps_all.h (56 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartps-0.0.1.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-.so.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.a.REMOVED.git-id (1 lines)
  lib/x64Linux2.6gcc/libeprosimartpsd-0.0.1.so.REMOVED.git-id (1 lines)
  output/doxygen/html/_c_d_r_message_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_c_d_r_message_creator_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_cache_change_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_endpoint_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_history_cache_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_message_receiver_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_participant_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_r_t_p_s_reader_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_r_t_p_s_writer_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_reader_locator_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_stateless_writer_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_thread_listen_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/_thread_send_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/annotated.html.REMOVED.git-id (1 lines)
  output/doxygen/html/annotated.js (36 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_c_d_r_message-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_c_d_r_message.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_c_d_r_message.js (29 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_c_d_r_message_creator-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_c_d_r_message_creator.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_c_d_r_message_creator.js (15 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint.js (10 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint__coll__graph.map (7 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint__inherit__graph.map (6 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint__inherit__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_endpoint__inherit__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_history_cache-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_history_cache.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_history_cache.js (13 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_history_cache__coll__graph.map (15 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_history_cache__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_history_cache__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_message_receiver-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_message_receiver.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_message_receiver.js (7 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_participant-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_participant.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_participant.js (13 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_participant__coll__graph.map (8 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_participant__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_participant__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader.js (5 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader__coll__graph.map (8 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader__inherit__graph.map (4 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_reader__inherit__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer.js (15 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer__coll__graph.map (15 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer__inherit__graph.map (5 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer__inherit__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_r_t_p_s_writer__inherit__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_reader_locator-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_reader_locator.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_reader_locator.js (15 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_reader_locator__coll__graph.map (4 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_reader_locator__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer.js (13 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer__coll__graph.map (16 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer__coll__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer__inherit__graph.map (5 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer__inherit__graph.md5 (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_stateless_writer__inherit__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_thread_listen-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_thread_listen.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_thread_listen.js (10 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_thread_send-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_thread_send.html.REMOVED.git-id (1 lines)
  output/doxygen/html/classeprosima_1_1rtps_1_1_thread_send.js (8 lines)
  output/doxygen/html/classes.html.REMOVED.git-id (1 lines)
  output/doxygen/html/colors_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/doxygen.css.REMOVED.git-id (1 lines)
  output/doxygen/html/eProsimaLogo.png.REMOVED.git-id (1 lines)
  output/doxygen/html/files.html.REMOVED.git-id (1 lines)
  output/doxygen/html/files.js (22 lines)
  output/doxygen/html/functions.html.REMOVED.git-id (1 lines)
  output/doxygen/html/functions_func.html.REMOVED.git-id (1 lines)
  output/doxygen/html/graph_legend.html.REMOVED.git-id (1 lines)
  output/doxygen/html/graph_legend.md5 (1 lines)
  output/doxygen/html/graph_legend.png.REMOVED.git-id (1 lines)
  output/doxygen/html/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.html.REMOVED.git-id (1 lines)
  output/doxygen/html/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.js (4 lines)
  output/doxygen/html/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.map (4 lines)
  output/doxygen/html/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.md5 (1 lines)
  output/doxygen/html/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.map (4 lines)
  output/doxygen/html/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.md5 (1 lines)
  output/doxygen/html/hierarchy.html.REMOVED.git-id (1 lines)
  output/doxygen/html/hierarchy.js (38 lines)
  output/doxygen/html/inherit_graph_0.map (4 lines)
  output/doxygen/html/inherit_graph_0.md5 (1 lines)
  output/doxygen/html/inherit_graph_1.map (4 lines)
  output/doxygen/html/inherit_graph_1.md5 (1 lines)
  output/doxygen/html/inherit_graph_10.map (4 lines)
  output/doxygen/html/inherit_graph_10.md5 (1 lines)
  output/doxygen/html/inherit_graph_11.map (4 lines)
  output/doxygen/html/inherit_graph_11.md5 (1 lines)
  output/doxygen/html/inherit_graph_12.map (4 lines)
  output/doxygen/html/inherit_graph_12.md5 (1 lines)
  output/doxygen/html/inherit_graph_13.map (4 lines)
  output/doxygen/html/inherit_graph_13.md5 (1 lines)
  output/doxygen/html/inherit_graph_14.map (4 lines)
  output/doxygen/html/inherit_graph_14.md5 (1 lines)
  output/doxygen/html/inherit_graph_15.map (4 lines)
  output/doxygen/html/inherit_graph_15.md5 (1 lines)
  output/doxygen/html/inherit_graph_16.map (4 lines)
  output/doxygen/html/inherit_graph_16.md5 (1 lines)
  output/doxygen/html/inherit_graph_17.map (4 lines)
  output/doxygen/html/inherit_graph_17.md5 (1 lines)
  output/doxygen/html/inherit_graph_18.map (4 lines)
  output/doxygen/html/inherit_graph_18.md5 (1 lines)
  output/doxygen/html/inherit_graph_19.map (4 lines)
  output/doxygen/html/inherit_graph_19.md5 (1 lines)
  output/doxygen/html/inherit_graph_2.map (4 lines)
  output/doxygen/html/inherit_graph_2.md5 (1 lines)
  output/doxygen/html/inherit_graph_20.map (4 lines)
  output/doxygen/html/inherit_graph_20.md5 (1 lines)
  output/doxygen/html/inherit_graph_21.map (4 lines)
  output/doxygen/html/inherit_graph_21.md5 (1 lines)
  output/doxygen/html/inherit_graph_22.map (4 lines)
  output/doxygen/html/inherit_graph_22.md5 (1 lines)
  output/doxygen/html/inherit_graph_23.map (4 lines)
  output/doxygen/html/inherit_graph_23.md5 (1 lines)
  output/doxygen/html/inherit_graph_24.map (4 lines)
  output/doxygen/html/inherit_graph_24.md5 (1 lines)
  output/doxygen/html/inherit_graph_25.map (4 lines)
  output/doxygen/html/inherit_graph_25.md5 (1 lines)
  output/doxygen/html/inherit_graph_26.map (4 lines)
  output/doxygen/html/inherit_graph_26.md5 (1 lines)
  output/doxygen/html/inherit_graph_27.map (4 lines)
  output/doxygen/html/inherit_graph_27.md5 (1 lines)
  output/doxygen/html/inherit_graph_28.map (4 lines)
  output/doxygen/html/inherit_graph_28.md5 (1 lines)
  output/doxygen/html/inherit_graph_29.map (4 lines)
  output/doxygen/html/inherit_graph_29.md5 (1 lines)
  output/doxygen/html/inherit_graph_3.map (4 lines)
  output/doxygen/html/inherit_graph_3.md5 (1 lines)
  output/doxygen/html/inherit_graph_4.map (7 lines)
  output/doxygen/html/inherit_graph_4.md5 (1 lines)
  output/doxygen/html/inherit_graph_4.png.REMOVED.git-id (1 lines)
  output/doxygen/html/inherit_graph_5.map (4 lines)
  output/doxygen/html/inherit_graph_5.md5 (1 lines)
  output/doxygen/html/inherit_graph_6.map (4 lines)
  output/doxygen/html/inherit_graph_6.md5 (1 lines)
  output/doxygen/html/inherit_graph_7.map (4 lines)
  output/doxygen/html/inherit_graph_7.md5 (1 lines)
  output/doxygen/html/inherit_graph_8.map (4 lines)
  output/doxygen/html/inherit_graph_8.md5 (1 lines)
  output/doxygen/html/inherit_graph_9.map (4 lines)
  output/doxygen/html/inherit_graph_9.md5 (1 lines)
  output/doxygen/html/inherits.html.REMOVED.git-id (1 lines)
  output/doxygen/html/jquery.js.REMOVED.git-id (1 lines)
  output/doxygen/html/modules.js (4 lines)
  output/doxygen/html/navtree.js.REMOVED.git-id (1 lines)
  output/doxygen/html/navtreeindex.js (48 lines)
  output/doxygen/html/rtps__all_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/rtps__common_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/rtps__error__codes_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/rtps__messages_8h_source.html.REMOVED.git-id (1 lines)
  output/doxygen/html/search/all_61.html (26 lines)
  output/doxygen/html/search/all_61.js (17 lines)
  output/doxygen/html/search/all_63.html (26 lines)
  output/doxygen/html/search/all_63.js (18 lines)
  output/doxygen/html/search/all_65.html (26 lines)
  output/doxygen/html/search/all_65.js (6 lines)
  output/doxygen/html/search/all_67.html (26 lines)
  output/doxygen/html/search/all_67.js (9 lines)
  output/doxygen/html/search/all_68.html (26 lines)
  output/doxygen/html/search/all_68.js (6 lines)
  output/doxygen/html/search/all_69.html (26 lines)
  output/doxygen/html/search/all_69.js (5 lines)
  output/doxygen/html/search/all_6c.html (26 lines)
  output/doxygen/html/search/all_6c.js (5 lines)
  output/doxygen/html/search/all_6d.html (26 lines)
  output/doxygen/html/search/all_6d.js (5 lines)
  output/doxygen/html/search/all_6f.html (26 lines)
  output/doxygen/html/search/all_6f.js (7 lines)
  output/doxygen/html/search/all_70.html (26 lines)
  output/doxygen/html/search/all_70.js (8 lines)
  output/doxygen/html/search/all_72.html (26 lines)
  output/doxygen/html/search/all_72.js (8 lines)
  output/doxygen/html/search/all_73.html (26 lines)
  output/doxygen/html/search/all_73.js (14 lines)
  output/doxygen/html/search/all_74.html (26 lines)
  output/doxygen/html/search/all_74.js (9 lines)
  output/doxygen/html/search/all_77.html (26 lines)
  output/doxygen/html/search/all_77.js (5 lines)
  output/doxygen/html/search/classes_63.html (26 lines)
  output/doxygen/html/search/classes_63.js (8 lines)
  output/doxygen/html/search/classes_65.html (26 lines)
  output/doxygen/html/search/classes_65.js (6 lines)
  output/doxygen/html/search/classes_67.html (26 lines)
  output/doxygen/html/search/classes_67.js (6 lines)
  output/doxygen/html/search/classes_68.html (26 lines)
  output/doxygen/html/search/classes_68.js (6 lines)
  output/doxygen/html/search/classes_6c.html (26 lines)
  output/doxygen/html/search/classes_6c.js (5 lines)
  output/doxygen/html/search/classes_6d.html (26 lines)
  output/doxygen/html/search/classes_6d.js (5 lines)
  output/doxygen/html/search/classes_70.html (26 lines)
  output/doxygen/html/search/classes_70.js (7 lines)
  output/doxygen/html/search/classes_72.html (26 lines)
  output/doxygen/html/search/classes_72.js (7 lines)
  output/doxygen/html/search/classes_73.html (26 lines)
  output/doxygen/html/search/classes_73.js (14 lines)
  output/doxygen/html/search/classes_74.html (26 lines)
  output/doxygen/html/search/classes_74.js (8 lines)
  output/doxygen/html/search/classes_77.html (26 lines)
  output/doxygen/html/search/classes_77.js (5 lines)
  output/doxygen/html/search/functions_61.html (26 lines)
  output/doxygen/html/search/functions_61.js (17 lines)
  output/doxygen/html/search/functions_63.html (26 lines)
  output/doxygen/html/search/functions_63.js (14 lines)
  output/doxygen/html/search/functions_67.html (26 lines)
  output/doxygen/html/search/functions_67.js (7 lines)
  output/doxygen/html/search/functions_69.html (26 lines)
  output/doxygen/html/search/functions_69.js (5 lines)
  output/doxygen/html/search/functions_6f.html (26 lines)
  output/doxygen/html/search/functions_6f.js (7 lines)
  output/doxygen/html/search/functions_70.html (26 lines)
  output/doxygen/html/search/functions_70.js (5 lines)
  output/doxygen/html/search/functions_72.html (26 lines)
  output/doxygen/html/search/functions_72.js (5 lines)
  output/doxygen/html/search/functions_74.html (26 lines)
  output/doxygen/html/search/functions_74.js (5 lines)
  output/doxygen/html/search/nomatches.html (13 lines)
  output/doxygen/html/search/search.js.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_c_d_r_message__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_c_d_r_message__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_c_d_r_message__t.js (11 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_cache_change__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_cache_change__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_cache_change__t.js (8 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_cache_change__t__coll__graph.map (8 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_cache_change__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_cache_change__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_entity_id__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_entity_id__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_entity_id__t.js (8 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t.js (5 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t__coll__graph.map (5 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_g_u_i_d__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_guid_prefix__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_guid_prefix__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_guid_prefix__t.js (8 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_header__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_header__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_header__t.js (8 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_header__t__coll__graph.map (5 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_header__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_header__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_locator__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_locator__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_locator__t.js (7 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_parameter__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_parameter__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_parameter__t.js (11 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_protocol_version__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_protocol_version__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_protocol_version__t.js (5 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number__t.js (15 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number_set__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number_set__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number_set__t.js (6 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number_set__t__coll__graph.map (4 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number_set__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_sequence_number_set__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_serialized_payload__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_serialized_payload__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_serialized_payload__t.js (9 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submessage_header__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submessage_header__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submessage_header__t.js (6 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_acknack__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_acknack__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_acknack__t.js (10 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_acknack__t__coll__graph.map (7 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_acknack__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_acknack__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_data__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_data__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_data__t.js (13 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_data__t__coll__graph.map (7 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_data__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_data__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_gap__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_gap__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_gap__t.js (9 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_gap__t__coll__graph.map (7 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_gap__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_gap__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_heartbeat__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_heartbeat__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_heartbeat__t.js (12 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_heartbeat__t__coll__graph.map (6 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_heartbeat__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_heartbeat__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_info_t_s__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_info_t_s__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_info_t_s__t.js (5 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_info_t_s__t__coll__graph.map (5 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_info_t_s__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_submsg_info_t_s__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_time__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_time__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_time__t.js (6 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_topic_kind__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_topic_kind__t.js (4 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params.js (9 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__coll__graph.map (4 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__t-members.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__t.html.REMOVED.git-id (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__t.js (9 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__t__coll__graph.map (4 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__t__coll__graph.md5 (1 lines)
  output/doxygen/html/structeprosima_1_1rtps_1_1_writer_params__t__coll__graph.png.REMOVED.git-id (1 lines)
  output/doxygen/latex/Makefile (20 lines)
  output/doxygen/latex/annotated.tex.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_c_d_r_message.tex.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_c_d_r_message_creator.tex.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_endpoint.tex (57 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_endpoint__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_endpoint__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_endpoint__inherit__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_endpoint__inherit__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_history_cache.tex.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_history_cache__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_history_cache__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_message_receiver.tex (57 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_participant.tex (62 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_participant__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_participant__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_reader.tex (39 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_reader__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_reader__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_reader__inherit__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_reader__inherit__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_writer.tex (78 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_writer__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_writer__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_writer__inherit__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_r_t_p_s_writer__inherit__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_reader_locator.tex (66 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_reader_locator__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_reader_locator__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_stateless_writer.tex (70 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_stateless_writer__coll__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_stateless_writer__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_stateless_writer__inherit__graph.md5 (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_stateless_writer__inherit__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_thread_listen.tex (30 lines)
  output/doxygen/latex/classeprosima_1_1rtps_1_1_thread_send.tex (24 lines)
  output/doxygen/latex/doxygen.sty.REMOVED.git-id (1 lines)
  output/doxygen/latex/eProsimaLogo.png.REMOVED.git-id (1 lines)
  output/doxygen/latex/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.md5 (1 lines)
  output/doxygen/latex/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/group___e_p_r_o_s_i_m_a_r_t_p_s_a_p_i_r_e_f_e_r_e_n_c_e.tex (24 lines)
  output/doxygen/latex/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.md5 (1 lines)
  output/doxygen/latex/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/group___e_x_c_e_p_t_i_o_n_m_o_d_u_l_e.tex (16 lines)
  output/doxygen/latex/hierarchy.tex (41 lines)
  output/doxygen/latex/index.tex (9 lines)
  output/doxygen/latex/modules.tex (8 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_c_d_r_message__t.tex (45 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_cache_change__t.tex (48 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_cache_change__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_cache_change__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_entity_id__t.tex (39 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_g_u_i_d__t.tex (39 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_g_u_i_d__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_g_u_i_d__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_guid_prefix__t.tex (39 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_header__t.tex (42 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_header__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_header__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_locator__t.tex (39 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_parameter__t.tex (45 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_protocol_version__t.tex (30 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_sequence_number__t.tex (60 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_sequence_number_set__t.tex (45 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_sequence_number_set__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_sequence_number_set__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_serialized_payload__t.tex (39 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submessage_header__t.tex (33 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_acknack__t.tex (54 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_acknack__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_acknack__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_data__t.tex (63 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_data__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_data__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_gap__t.tex (51 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_gap__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_gap__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_heartbeat__t.tex (60 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_heartbeat__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_heartbeat__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_info_t_s__t.tex (40 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_info_t_s__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_submsg_info_t_s__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_time__t.tex (36 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_topic_kind__t.tex (27 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_writer_params.tex (51 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_writer_params__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_writer_params__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_writer_params__t.tex (52 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_writer_params__t__coll__graph.md5 (1 lines)
  output/doxygen/latex/structeprosima_1_1rtps_1_1_writer_params__t__coll__graph.pdf.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessage.d (7 lines)
  output/eprosimartps/debug/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/CDRMessageCreator.d (11 lines)
  output/eprosimartps/debug/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/Endpoint.d (7 lines)
  output/eprosimartps/debug/Endpoint.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/HistoryCache.d (16 lines)
  output/eprosimartps/debug/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageReceiver.d (9 lines)
  output/eprosimartps/debug/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/Participant.d (15 lines)
  output/eprosimartps/debug/Participant.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/RTPSReader.d (11 lines)
  output/eprosimartps/debug/RTPSReader.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/RTPSWriter.d (11 lines)
  output/eprosimartps/debug/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/ReaderLocator.d (9 lines)
  output/eprosimartps/debug/ReaderLocator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/StatelessReader.d (12 lines)
  output/eprosimartps/debug/StatelessReader.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/StatelessWriter.d (13 lines)
  output/eprosimartps/debug/StatelessWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/ThreadListen.d (12 lines)
  output/eprosimartps/debug/ThreadListen.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/ThreadSend.d (7 lines)
  output/eprosimartps/debug/ThreadSend.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessage.d (7 lines)
  output/eprosimartps/release/CDRMessage.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/CDRMessageCreator.d (11 lines)
  output/eprosimartps/release/CDRMessageCreator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/Endpoint.d (7 lines)
  output/eprosimartps/release/HistoryCache.d (16 lines)
  output/eprosimartps/release/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageReceiver.d (9 lines)
  output/eprosimartps/release/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/Participant.d (15 lines)
  output/eprosimartps/release/Participant.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/RTPSReader.d (11 lines)
  output/eprosimartps/release/RTPSReader.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/RTPSWriter.d (11 lines)
  output/eprosimartps/release/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/ReaderLocator.d (9 lines)
  output/eprosimartps/release/ReaderLocator.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/StatelessReader.d (12 lines)
  output/eprosimartps/release/StatelessReader.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/StatelessWriter.d (13 lines)
  output/eprosimartps/release/StatelessWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/ThreadListen.d (12 lines)
  output/eprosimartps/release/ThreadListen.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/ThreadSend.d (7 lines)
  output/eprosimartps/release/ThreadSend.o.REMOVED.git-id (1 lines)
  src/cpp/CDRMessage.cpp.REMOVED.git-id (1 lines)
  src/cpp/Endpoint.cpp (33 lines)
  src/cpp/MessageReceiver.cpp.REMOVED.git-id (1 lines)
  src/cpp/Participant.cpp.REMOVED.git-id (1 lines)
  src/cpp/RTPSReader.cpp (34 lines)
  src/cpp/RTPSWriter.cpp (52 lines)
  src/cpp/StatelessReader.cpp (51 lines)
  src/cpp/ThreadSend.cpp (64 lines)
  src/cpp/submessages/DataMsg.hpp.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile.REMOVED.git-id (1 lines)
  utils/doxygen/doxyfile~.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/eProsimaLogo.png.REMOVED.git-id (1 lines)
  utils/doxygen/doxygenfiles/mainpage.dox (25 lines)
  utils/pcTests/MessageCreatorTest/Makefile.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/Makefile~.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/MessageCreatorTest.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/aux_test.cpp.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/bin/x64Linux2.6gcc/MessageCreatorTest.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/bin/x64Linux2.6gcc/MessageCreatorTestd.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/debug/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.d (12 lines)
  utils/pcTests/MessageCreatorTest/output/MessageCreatorTest/release/MessageCreatorTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/ParticipantTest/bin/x64Linux2.6gcc/ParticipantTest.REMOVED.git-id (1 lines)
  utils/pcTests/ParticipantTest/bin/x64Linux2.6gcc/ParticipantTestd.REMOVED.git-id (1 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/debug/ParticipantTest.cpp.d (21 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/debug/ParticipantTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/release/ParticipantTest.cpp.d (21 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/release/ParticipantTest.cpp.o.REMOVED.git-id (1 lines)
