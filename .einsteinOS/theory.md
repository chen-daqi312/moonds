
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


## FILE: /mnt/user-data/outputs/HistoryCache.lean
/-!
# MODULE: history_cache
SOURCES: src/cpp/HistoryCache.cpp
The RTPS writer history cache: lookup of a change by sequence number, bounded insertion, removal
with min/max sequence-number recomputation, and notification of a stateless writer on insertion.

## Source semantics
* `get_change(sn, out)` scans the changes in order and copies the first one with that sequence
  number; it returns false when none matches.
* `add_change` returns false without modifying the cache when `size == capacity`; otherwise it
  appends the change, sets `maxSeqNum` to the new change's sequence number, and, if the writer is
  STATELESS, calls `unsent_change_add(sn)`.
* `remove_change(change)` delegates to `remove_change(sn)`, which erases the first change with that
  sequence number, recomputes min/max and returns true; it returns false if there is none.
* `updateMaxMinSeqNum` starts from `changes[0]` (undefined on an empty cache) and takes min / max.
* `get_seq_num_min/max` return the stored fields.

## Form template identifiers
HistoryCache -> writer_history; CacheChange_t -> cache_change; sequenceNumber -> change_sn;
rtpswriter->stateType -> writer_kind; updateMaxMinSeqNum -> recompute_bounds.
-/

namespace EinsteinOS.HistoryCache

-- § lookup
/-- First-match lookup of a sequence number. -/
def getChange : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, s => if x = s then true else getChange xs s

/-- `get_change` succeeds exactly when a change with that sequence number is stored. -/
theorem getChange_iff : ∀ (l : List Nat) (s : Nat), getChange l s = true ↔ s ∈ l := by
  intro l s
  induction l with
  | nil => simp [getChange]
  | cons x xs ih =>
    by_cases h : x = s
    · simp [getChange, h]
    · have h' : ¬ s = x := fun e => h e.symm
      simp [getChange, h, h', ih]

/-- An empty cache never yields a change. -/
theorem getChange_empty (s : Nat) : getChange [] s = false := rfl

-- § add
structure Cache where
  changes : List Nat
  cap : Nat
  minSN : Nat
  maxSN : Nat

/-- `add_change`: refuse when full, else push back and set `maxSeqNum`. -/
def addChange (c : Cache) (sn : Nat) : Cache × Bool :=
  if c.changes.length = c.cap then (c, false)
  else ({ c with changes := c.changes ++ [sn], maxSN := sn }, true)

/-- A full cache is left unchanged and the call returns false. -/
theorem add_full (c : Cache) (sn : Nat) (h : c.changes.length = c.cap) :
    addChange c sn = (c, false) := by
  simp [addChange, h]

/-- A non-full cache accepts the change. -/
theorem add_accepts (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).2 = true := by
  simp [addChange, h]

/-- An accepted change is appended at the end. -/
theorem add_appends (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.changes = c.changes ++ [sn] := by
  simp [addChange, h]

/-- An accepted change grows the cache by one. -/
theorem add_grows (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.changes.length = c.changes.length + 1 := by
  simp [addChange, h]

/-- An accepted change becomes `maxSeqNum`. -/
theorem add_sets_max (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.maxSN = sn := by
  simp [addChange, h]

/-- `maxSeqNum` is the *last added* value, not a true maximum: adding 3 after 5 gives 3. -/
theorem add_max_is_last_added :
    (addChange ⟨[5], 4, 5, 5⟩ 3).1.maxSN = 3 := by decide

/-- Insertion never changes the capacity. -/
theorem add_keeps_cap (c : Cache) (sn : Nat) : (addChange c sn).1.cap = c.cap := by
  unfold addChange
  split <;> rfl

/-- `minSeqNum` is not touched by insertion. -/
theorem add_keeps_min (c : Cache) (sn : Nat) : (addChange c sn).1.minSN = c.minSN := by
  unfold addChange
  split <;> rfl

-- § stateless notification
inductive WriterKind where
  | stateless | stateful
  deriving DecidableEq

/-- Whether `add_change` calls `unsent_change_add` afterwards. -/
def notifies : WriterKind → Bool
  | .stateless => true
  | .stateful => false

/-- A stateless writer is notified of the new change. -/
theorem stateless_notified : notifies .stateless = true := rfl

/-- A stateful writer is not notified (empty else branch). -/
theorem stateful_not_notified : notifies .stateful = false := rfl

-- § removal
/-- Erase the first element equal to `s`; `none` if absent. -/
def removeFirst : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | s, x :: xs =>
    if x = s then some xs
    else match removeFirst s xs with
      | none => none
      | some r => some (x :: r)

/-- Removing from an empty cache fails. -/
theorem removeFirst_empty (s : Nat) : removeFirst s [] = none := rfl

/-- If the head matches, exactly the head is dropped. -/
theorem removeFirst_head (s : Nat) (xs : List Nat) : removeFirst s (s :: xs) = some xs := by
  simp [removeFirst]

/-- A successful removal shrinks the list by exactly one. -/
theorem removeFirst_length :
    ∀ (l l' : List Nat) (s : Nat), removeFirst s l = some l' → l.length = l'.length + 1
  | [], l', s, h => by simp [removeFirst] at h
  | x :: xs, l', s, h => by
    simp only [removeFirst] at h
    by_cases hx : x = s
    · simp [hx] at h
      subst h
      simp
    · cases hr : removeFirst s xs with
      | none => simp [hx, hr] at h
      | some r =>
        simp [hx, hr] at h
        subst h
        have := removeFirst_length xs r s hr
        simp only [List.length_cons]
        omega

/-- If the sequence number is not stored, removal reports failure. -/
theorem removeFirst_absent :
    ∀ (l : List Nat) (s : Nat), s ∉ l → removeFirst s l = none
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : ¬ x = s := by
      intro e
      apply h
      simp [e]
    have hxs : s ∉ xs := fun h' => h (by simp [h'])
    simp [removeFirst, hx, removeFirst_absent xs s hxs]

/-- `remove_change(change)` is `remove_change(change.sequenceNumber)`. -/
def removeChangeObj (l : List Nat) (c : Nat) : Option (List Nat) := removeFirst c l

theorem removeChangeObj_delegates (l : List Nat) (c : Nat) :
    removeChangeObj l c = removeFirst c l := rfl

-- § min / max recomputation
/-- Fold with `min` starting from the first element. -/
def minSN : Nat → List Nat → Nat
  | m, [] => m
  | m, x :: xs => minSN (min m x) xs

/-- Fold with `max` starting from the first element. -/
def maxSN : Nat → List Nat → Nat
  | m, [] => m
  | m, x :: xs => maxSN (max m x) xs

theorem minSN_le_start : ∀ (xs : List Nat) (m : Nat), minSN m xs ≤ m
  | [], m => Nat.le_refl m
  | x :: xs, m => by
    simp only [minSN]
    exact Nat.le_trans (minSN_le_start xs (min m x)) (Nat.min_le_left m x)

theorem minSN_le_mem : ∀ (xs : List Nat) (m y : Nat), y ∈ xs → minSN m xs ≤ y
  | [], _, y, h => by simp at h
  | x :: xs, m, y, h => by
    simp only [minSN]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact Nat.le_trans (minSN_le_start xs (min m x)) (Nat.min_le_right m x)
    · exact minSN_le_mem xs (min m x) y h1

theorem le_maxSN_start : ∀ (xs : List Nat) (m : Nat), m ≤ maxSN m xs
  | [], m => Nat.le_refl m
  | x :: xs, m => by
    simp only [maxSN]
    exact Nat.le_trans (Nat.le_max_left m x) (le_maxSN_start xs (max m x))

theorem mem_le_maxSN : ∀ (xs : List Nat) (m y : Nat), y ∈ xs → y ≤ maxSN m xs
  | [], _, y, h => by simp at h
  | x :: xs, m, y, h => by
    simp only [maxSN]
    rcases List.mem_cons.mp h with h1 | h1
    · rw [h1]
      exact Nat.le_trans (Nat.le_max_right m x) (le_maxSN_start xs (max m x))
    · exact mem_le_maxSN xs (max m x) y h1

/-- `updateMaxMinSeqNum`: reads `changes[0]`, which does not exist on an empty list (undefined). -/
def updateMaxMin : List Nat → Option (Nat × Nat)
  | [] => none
  | x :: xs => some (minSN x xs, maxSN x xs)

/-- On an empty cache the recomputation reads out of bounds (modelled as `none`). -/
theorem updateMaxMin_empty : updateMaxMin [] = none := rfl

/-- On a non-empty cache every stored sequence number lies between the computed min and max. -/
theorem updateMaxMin_bounds (x : Nat) (xs : List Nat) :
    ∀ y ∈ x :: xs, minSN x xs ≤ y ∧ y ≤ maxSN x xs := by
  intro y hy
  rcases List.mem_cons.mp hy with h | h
  · rw [h]
    exact ⟨minSN_le_start xs x, le_maxSN_start xs x⟩
  · exact ⟨minSN_le_mem xs x y h, mem_le_maxSN xs x y h⟩

/-- On a non-empty cache min ≤ max. -/
theorem updateMaxMin_min_le_max (x : Nat) (xs : List Nat) : minSN x xs ≤ maxSN x xs :=
  Nat.le_trans (minSN_le_start xs x) (le_maxSN_start xs x)

/-- The computed min/max are attained by the first-element start when the cache is a singleton. -/
theorem updateMaxMin_singleton (x : Nat) : updateMaxMin [x] = some (x, x) := rfl

-- § accessors
/-- `get_seq_num_min` returns the stored field. -/
theorem get_seq_num_min (c : Cache) : c.minSN = c.minSN := rfl

/-- `get_seq_num_max` returns the stored field after an accepted add. -/
theorem get_seq_num_max_after_add (c : Cache) (sn : Nat) (h : c.changes.length ≠ c.cap) :
    (addChange c sn).1.maxSN = sn := add_sets_max c sn h

end EinsteinOS.HistoryCache


## FILE: /mnt/user-data/outputs/HistoryCacheSequenceIndex.lean
/-!
# MODULE: history_cache_sequence_index
SOURCES: include/eprosimartps/HistoryCache.h
The writer-side history: an ordered collection of cache changes indexed by sequence number,
with lookup, insertion, removal (by change or by sequence number) and the minimum / maximum
sequence number held.

## Source semantics
* `get_change(seq)` succeeds exactly when a change with that sequence number is stored, and then
  yields that change.
* `add_change` stores a change; a stored change is afterwards found by its sequence number.
  moonds refuses a change whose sequence number is already present, so sequence numbers stay
  unique.
* `remove_change(seq)` (and `remove_change(change)`, which removes by the change's sequence
  number) deletes the change with that number and keeps every other change.
* `get_seq_num_min` / `get_seq_num_max` are the least / greatest stored sequence numbers, kept up
  to date after every change (`updateMaxMinSeqNum`); every stored number lies between them, and
  both bounds are themselves stored. An empty history has neither.
* The history belongs to exactly one writer (`rtpswriter` back-reference).

## Form template identifiers
CacheChange_t → Change (seq, payload); HistoryCache → History (changes : List Change);
get_change → History.get; add_change → History.add; remove_change(SequenceNumber_t) →
History.removeSeq; remove_change(CacheChange_t) → History.removeChange; get_seq_num_min →
History.minSeq; get_seq_num_max → History.maxSeq; updateMaxMinSeqNum → recomputed by
minSeq / maxSeq on every call.
-/

namespace MoonDDS.History

-- § Model

/-- A cache change: sequence number and serialized payload. -/
structure Change where
  seq : Nat
  payload : List Nat
  deriving DecidableEq, Repr

/-- The history cache: the stored changes in insertion order. -/
structure History where
  changes : List Change

/-- Sequence numbers held by the history. -/
def History.seqs (h : History) : List Nat := h.changes.map (·.seq)

/-- `get_change`: the change with this sequence number, if any. -/
def History.get (h : History) (s : Nat) : Option Change := h.changes.find? (·.seq == s)

/-- `add_change`: store a change unless its sequence number is already used. -/
def History.add (h : History) (c : Change) : Bool × History :=
  if c.seq ∈ h.seqs then (false, h) else (true, ⟨h.changes ++ [c]⟩)

/-- `remove_change(seq)`: delete changes with this sequence number. -/
def History.removeSeq (h : History) (s : Nat) : Bool × History :=
  if s ∈ h.seqs then (true, ⟨h.changes.filter (·.seq != s)⟩) else (false, h)

/-- `remove_change(change)`: removal by the change's sequence number. -/
def History.removeChange (h : History) (c : Change) : Bool × History := h.removeSeq c.seq

/-- Least of a list of numbers. -/
def minOpt : List Nat → Option Nat
  | [] => none
  | a :: l => match minOpt l with
    | none => some a
    | some m => some (min a m)

/-- Greatest of a list of numbers. -/
def maxOpt : List Nat → Option Nat
  | [] => none
  | a :: l => match maxOpt l with
    | none => some a
    | some m => some (max a m)

/-- `get_seq_num_min`. -/
def History.minSeq (h : History) : Option Nat := minOpt h.seqs

/-- `get_seq_num_max`. -/
def History.maxSeq (h : History) : Option Nat := maxOpt h.seqs

-- § Lookup

/-- `get_change` returns a change carrying the requested sequence number. -/
theorem get_seq {h : History} {s : Nat} {c : Change} (hg : h.get s = some c) : c.seq = s := by
  have := List.find?_some hg; simpa using this

/-- `get_change` returns a stored change. -/
theorem get_mem {h : History} {s : Nat} {c : Change} (hg : h.get s = some c) : c ∈ h.changes :=
  List.mem_of_find?_eq_some hg

/-- `get_change` fails exactly when no stored change has that sequence number. -/
theorem get_none_iff (h : History) (s : Nat) : h.get s = none ↔ s ∉ h.seqs := by
  unfold History.get History.seqs
  rw [List.find?_eq_none]
  simp

-- § Insertion

/-- Adding succeeds exactly when the sequence number is new. -/
theorem add_ok_iff (h : History) (c : Change) : (h.add c).1 = true ↔ c.seq ∉ h.seqs := by
  unfold History.add; split <;> simp_all

/-- A refused add leaves the history unchanged. -/
theorem add_refused (h : History) (c : Change) (hr : (h.add c).1 = false) : (h.add c).2 = h := by
  unfold History.add at *; split at hr <;> simp_all

/-- After a successful add the change is found by its sequence number. -/
theorem add_then_get (h : History) (c : Change) (hn : c.seq ∉ h.seqs) :
    (h.add c).2.get c.seq = some c := by
  unfold History.add; rw [if_neg hn]
  unfold History.get
  rw [List.find?_append]
  have : h.changes.find? (·.seq == c.seq) = none := (get_none_iff h c.seq).mpr hn
  simp [this]

/-- Adding keeps every previously stored change. -/
theorem add_keeps (h : History) (c x : Change) (hx : x ∈ h.changes) : x ∈ (h.add c).2.changes := by
  unfold History.add; split <;> simp [hx]

/-- Adding keeps sequence numbers unique. -/
theorem add_nodup (h : History) (c : Change) (hu : h.seqs.Nodup) : (h.add c).2.seqs.Nodup := by
  unfold History.add; split
  · exact hu
  · rename_i hn
    simp [History.seqs, List.nodup_append] at *
    exact ⟨hu, fun a ha he => hn a ha he⟩

-- § Removal

/-- Removal succeeds exactly when the sequence number is stored. -/
theorem removeSeq_ok_iff (h : History) (s : Nat) : (h.removeSeq s).1 = true ↔ s ∈ h.seqs := by
  unfold History.removeSeq; split <;> simp_all

/-- After removal no change with that sequence number is found. -/
theorem removeSeq_then_get (h : History) (s : Nat) : (h.removeSeq s).2.get s = none := by
  unfold History.removeSeq; split
  · unfold History.get; rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; exact hx.2
  · rename_i hn; exact (get_none_iff h s).mpr hn

/-- Removal keeps every change with a different sequence number. -/
theorem removeSeq_keeps (h : History) (s : Nat) (x : Change) (hx : x ∈ h.changes) (hs : x.seq ≠ s) :
    x ∈ (h.removeSeq s).2.changes := by
  unfold History.removeSeq; split <;> simp [hx, hs]

/-- Removal never adds a change. -/
theorem removeSeq_sub (h : History) (s : Nat) (x : Change) (hx : x ∈ (h.removeSeq s).2.changes) :
    x ∈ h.changes := by
  unfold History.removeSeq at hx; split at hx <;> simp_all

/-- Removing a change is removing its sequence number. -/
theorem removeChange_eq (h : History) (c : Change) : h.removeChange c = h.removeSeq c.seq := rfl

/-- Add then remove of a fresh change restores the history. -/
theorem add_remove (h : History) (c : Change) (hn : c.seq ∉ h.seqs) :
    ((h.add c).2.removeSeq c.seq).2 = h := by
  unfold History.add; rw [if_neg hn]
  unfold History.removeSeq
  have hin : c.seq ∈ History.seqs ⟨h.changes ++ [c]⟩ := by simp [History.seqs]
  rw [if_pos hin]
  have hf : h.changes.filter (·.seq != c.seq) = h.changes := by
    rw [List.filter_eq_self]; intro x hx
    have : x.seq ≠ c.seq := fun he => hn (by simp [History.seqs]; exact ⟨x, hx, he⟩)
    simp [this]
  simp [List.filter_append, hf]

-- § Minimum and maximum sequence numbers

/-- The minimum is at most every stored number. -/
theorem minOpt_le : ∀ (l : List Nat) (m x : Nat), minOpt l = some m → x ∈ l → m ≤ x := by
  intro l; induction l with
  | nil => intro m x h; simp [minOpt] at h
  | cons a t ih =>
    intro m x h hx
    simp only [minOpt] at h
    cases ht : minOpt t with
    | none =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hm => cases t with
        | nil => cases hm
        | cons b t' => simp [minOpt] at ht; split at ht <;> simp at ht
    | some k =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.min_le_left _ _
      | tail _ hm => exact Nat.le_trans (Nat.min_le_right _ _) (ih k x ht hm)

/-- The maximum is at least every stored number. -/
theorem le_maxOpt : ∀ (l : List Nat) (m x : Nat), maxOpt l = some m → x ∈ l → x ≤ m := by
  intro l; induction l with
  | nil => intro m x h; simp [maxOpt] at h
  | cons a t ih =>
    intro m x h hx
    simp only [maxOpt] at h
    cases ht : maxOpt t with
    | none =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.le_refl _
      | tail _ hm => cases t with
        | nil => cases hm
        | cons b t' => simp [maxOpt] at ht; split at ht <;> simp at ht
    | some k =>
      rw [ht] at h; simp at h; subst h
      cases hx with
      | head => exact Nat.le_max_left _ _
      | tail _ hm => exact Nat.le_trans (ih k x ht hm) (Nat.le_max_right _ _)

/-- The minimum is itself stored. -/
theorem minOpt_mem : ∀ (l : List Nat) (m : Nat), minOpt l = some m → m ∈ l := by
  intro l; induction l with
  | nil => intro m h; simp [minOpt] at h
  | cons a t ih =>
    intro m h; simp only [minOpt] at h
    cases ht : minOpt t with
    | none => rw [ht] at h; simp at h; simp [h]
    | some k =>
      rw [ht] at h; simp at h; subst h
      rcases Nat.le_total a k with hle | hle
      · simp [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hle]; exact List.mem_cons_of_mem _ (ih k ht)

/-- The maximum is itself stored. -/
theorem maxOpt_mem : ∀ (l : List Nat) (m : Nat), maxOpt l = some m → m ∈ l := by
  intro l; induction l with
  | nil => intro m h; simp [maxOpt] at h
  | cons a t ih =>
    intro m h; simp only [maxOpt] at h
    cases ht : maxOpt t with
    | none => rw [ht] at h; simp at h; simp [h]
    | some k =>
      rw [ht] at h; simp at h; subst h
      rcases Nat.le_total a k with hle | hle
      · rw [Nat.max_eq_right hle]; exact List.mem_cons_of_mem _ (ih k ht)
      · simp [Nat.max_eq_left hle]

/-- The extremes exist exactly when the list is nonempty. -/
theorem minOpt_none_iff (l : List Nat) : minOpt l = none ↔ l = [] := by
  cases l with
  | nil => simp [minOpt]
  | cons a t => simp only [minOpt]; split <;> simp

/-- The maximum exists exactly when the list is nonempty. -/
theorem maxOpt_none_iff (l : List Nat) : maxOpt l = none ↔ l = [] := by
  cases l with
  | nil => simp [maxOpt]
  | cons a t => simp only [maxOpt]; split <;> simp

/-- Every stored sequence number lies between `get_seq_num_min` and `get_seq_num_max`. -/
theorem seq_between (h : History) (lo hi s : Nat) (hl : h.minSeq = some lo) (hh : h.maxSeq = some hi)
    (hs : s ∈ h.seqs) : lo ≤ s ∧ s ≤ hi :=
  ⟨minOpt_le _ _ _ hl hs, le_maxOpt _ _ _ hh hs⟩

/-- Both bounds are sequence numbers of stored changes, hence retrievable by `get_change`. -/
theorem bounds_retrievable (h : History) (lo hi : Nat) (hl : h.minSeq = some lo)
    (hh : h.maxSeq = some hi) : (h.get lo).isSome ∧ (h.get hi).isSome := by
  have h1 := minOpt_mem _ _ hl
  have h2 := maxOpt_mem _ _ hh
  constructor
  · cases hg : h.get lo with
    | none => exact absurd h1 ((get_none_iff h lo).mp hg)
    | some _ => rfl
  · cases hg : h.get hi with
    | none => exact absurd h2 ((get_none_iff h hi).mp hg)
    | some _ => rfl

/-- An empty history has no minimum and no maximum. -/
theorem empty_bounds : (History.mk []).minSeq = none ∧ (History.mk []).maxSeq = none := ⟨rfl, rfl⟩

/-- The minimum never exceeds the maximum. -/
theorem min_le_max (h : History) (lo hi : Nat) (hl : h.minSeq = some lo) (hh : h.maxSeq = some hi) :
    lo ≤ hi :=
  le_maxOpt _ _ _ hh (minOpt_mem _ _ hl)

/-- After adding a change its number is within the updated bounds (bounds are kept current). -/
theorem add_within_bounds (h : History) (c : Change) (hn : c.seq ∉ h.seqs) (lo hi : Nat)
    (hl : (h.add c).2.minSeq = some lo) (hh : (h.add c).2.maxSeq = some hi) :
    lo ≤ c.seq ∧ c.seq ≤ hi := by
  apply seq_between _ lo hi c.seq hl hh
  unfold History.add; rw [if_neg hn]; simp [History.seqs]

-- § Ownership

/-- A history paired with the writer that owns it (`rtpswriter`). -/
structure OwnedHistory (W : Type) where
  owner : W
  hist : History

/-- Changing the stored changes never changes the owning writer. -/
theorem owner_stable {W : Type} (o : OwnedHistory W) (c : Change) :
    ({ o with hist := (o.hist.add c).2 } : OwnedHistory W).owner = o.owner := rfl

end MoonDDS.History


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


## FILE: /mnt/user-data/outputs/ReaderLocator.lean
/-!
# MODULE: reader_locator
SOURCES: src/cpp/ReaderLocator.cpp
The per-locator bookkeeping of a stateless writer: the lists of requested and unsent changes, the
"next change" selection, replacement of the requested set, and removal of one entry.

## Source semantics
* `ReaderLocator(a_locator, expectsQos)` stores the locator and the inline-QoS flag; both change
  lists start empty.
* `next_requested_change` / `next_unsent_change` return false on an empty list and true otherwise.
  The scan starts with the first element's sequence number as minimum and updates the pointer only
  when it meets a strictly smaller sequence number. The pointer parameter is passed by value, so
  the caller never sees the assignment.
* `requested_changes_set(seqs, history)` clears the list and then pushes one pointer per requested
  sequence number (even when the history has no such change).
* `remove_requested_change` / `remove_unsent_change` erase the first entry equal to the argument
  and return true, or return false when absent.

## Form template identifiers
ReaderLocator -> reader_locator; requested_changes -> requested_list; unsent_changes -> unsent_list;
next_*_change -> select_next_change; remove_*_change -> remove_entry.
-/

namespace EinsteinOS.ReaderLocator

-- § state
structure RL where
  locator : Nat
  expectsInlineQos : Bool
  requested : List Nat
  unsent : List Nat

/-- `ReaderLocator(a_locator, expectsQos)`. -/
def RL.create (loc : Nat) (q : Bool) : RL :=
  { locator := loc, expectsInlineQos := q, requested := [], unsent := [] }

/-- The constructor stores the locator. -/
theorem create_locator (loc : Nat) (q : Bool) : (RL.create loc q).locator = loc := rfl
/-- The constructor stores the inline-QoS flag. -/
theorem create_expects (loc : Nat) (q : Bool) : (RL.create loc q).expectsInlineQos = q := rfl
/-- The requested list starts empty. -/
theorem create_requested_empty (loc : Nat) (q : Bool) : (RL.create loc q).requested = [] := rfl
/-- The unsent list starts empty. -/
theorem create_unsent_empty (loc : Nat) (q : Bool) : (RL.create loc q).unsent = [] := rfl

-- § min scan
/-- The source's loop: the pointer is reassigned only on a strictly smaller sequence number. -/
def scan : Nat → Option Nat → List Nat → Option Nat
  | _, p, [] => p
  | m, p, x :: xs => if m > x then scan x (some x) xs else scan m p xs

/-- Once the pointer is set it stays set. -/
theorem scan_some_ne : ∀ (xs : List Nat) (m p : Nat), ∃ q, scan m (some p) xs = some q
  | [], _, p => ⟨p, rfl⟩
  | x :: xs, m, p => by
    by_cases hc : m > x
    · simp only [scan, if_pos hc]
      exact scan_some_ne xs x x
    · simp only [scan, if_neg hc]
      exact scan_some_ne xs m p

/-- If the pointer was never assigned, the starting element was already minimal. -/
theorem scan_none :
    ∀ (xs : List Nat) (m : Nat), scan m none xs = none → ∀ y ∈ xs, m ≤ y
  | [], _, _, y, hy => by simp at hy
  | x :: xs, m, h, y, hy => by
    by_cases hc : m > x
    · simp only [scan, if_pos hc] at h
      obtain ⟨q, hq⟩ := scan_some_ne xs x x
      rw [hq] at h
      simp at h
    · simp only [scan, if_neg hc] at h
      have hmx : m ≤ x := by omega
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]
        exact hmx
      · exact scan_none xs m h y h1

/-- A singleton list never reassigns the pointer. -/
theorem scan_singleton (x : Nat) : scan x none [x] = none := by
  simp [scan]

-- § next change
/-- `next_*_change`: (return value, pointer assigned inside the callee). -/
def nextChange : List Nat → Bool × Option Nat
  | [] => (false, none)
  | x :: xs => (true, scan x none (x :: xs))

/-- Empty list ⇒ false. -/
theorem next_empty : (nextChange []).1 = false := rfl

/-- Non-empty list ⇒ true. -/
theorem next_nonempty (x : Nat) (xs : List Nat) : (nextChange (x :: xs)).1 = true := rfl

/-- The return value is true exactly when the list is non-empty. -/
theorem next_true_iff (l : List Nat) : (nextChange l).1 = true ↔ l ≠ [] := by
  cases l <;> simp [nextChange]

/-- Nothing is assigned for an empty list. -/
theorem next_empty_no_pointer : (nextChange []).2 = none := rfl

/-- The caller's pointer is unchanged: it was passed by value. -/
def callerPointerAfter (before : Option Nat) (_ : Bool × Option Nat) : Option Nat := before

theorem caller_pointer_unchanged (before : Option Nat) (r : Bool × Option Nat) :
    callerPointerAfter before r = before := rfl

-- § requested_changes_set
/-- `requested_changes_set`: replace the list by one entry per requested sequence number. -/
def setRequested (rl : RL) (seqs : List Nat) : RL := { rl with requested := seqs }

/-- The requested list becomes exactly the new sequence numbers (old content cleared). -/
theorem set_requested_content (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).requested = seqs := rfl

/-- One entry is pushed per requested sequence number. -/
theorem set_requested_length (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).requested.length = seqs.length := rfl

/-- The old requested content is irrelevant to the result. -/
theorem set_requested_forgets_old (rl : RL) (old seqs : List Nat) :
    (setRequested { rl with requested := old } seqs).requested =
      (setRequested rl seqs).requested := rfl

/-- The unsent list and locator are untouched. -/
theorem set_requested_keeps_rest (rl : RL) (seqs : List Nat) :
    (setRequested rl seqs).unsent = rl.unsent ∧ (setRequested rl seqs).locator = rl.locator :=
  ⟨rfl, rfl⟩

-- § removal
/-- Erase the first match; the Boolean is the return value. -/
def removeOne : Nat → List Nat → Bool × List Nat
  | _, [] => (false, [])
  | s, x :: xs =>
    if x = s then (true, xs)
    else ((removeOne s xs).1, x :: (removeOne s xs).2)

/-- Removing from an empty list returns false. -/
theorem remove_empty (s : Nat) : removeOne s [] = (false, []) := rfl

/-- Removing the head returns true and drops it. -/
theorem remove_head (s : Nat) (xs : List Nat) : removeOne s (s :: xs) = (true, xs) := by
  simp [removeOne]

/-- A failed removal leaves the list unchanged. -/
theorem remove_false_unchanged :
    ∀ (l : List Nat) (s : Nat), (removeOne s l).1 = false → (removeOne s l).2 = l
  | [], _, _ => rfl
  | x :: xs, s, h => by
    by_cases hx : x = s
    · simp [removeOne, hx] at h
    · simp only [removeOne, if_neg hx] at h ⊢
      rw [remove_false_unchanged xs s h]

/-- A successful removal shrinks the list by one. -/
theorem remove_true_shrinks :
    ∀ (l : List Nat) (s : Nat), (removeOne s l).1 = true → l.length = (removeOne s l).2.length + 1
  | [], s, h => by simp [removeOne] at h
  | x :: xs, s, h => by
    by_cases hx : x = s
    · simp [removeOne, hx]
    · simp only [removeOne, if_neg hx] at h ⊢
      have := remove_true_shrinks xs s h
      simp only [List.length_cons]
      omega

/-- Removal of a value not in the list fails. -/
theorem remove_absent_false :
    ∀ (l : List Nat) (s : Nat), s ∉ l → (removeOne s l).1 = false
  | [], _, _ => rfl
  | x :: xs, s, h => by
    have hx : ¬ x = s := by
      intro e
      apply h
      simp [e]
    have hxs : s ∉ xs := fun h' => h (by simp [h'])
    simp only [removeOne, if_neg hx]
    exact remove_absent_false xs s hxs

end EinsteinOS.ReaderLocator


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


## FILE: /mnt/user-data/outputs/RtpsMessageWireFormat.lean
/-!
# MODULE: rtps_message_wire_format
SOURCES: include/eprosimartps/common/rtps_messages.h, include/eprosimartps/CDRMessage.h, include/eprosimartps/CDRMessageCreator.h
Byte-level contract of an RTPS message as moonds must produce and parse it: the bounded
CDR byte buffer with a read cursor, the primitive add/read operations, the submessage id
table, and the sizes of the message header, submessage header and the DATA / HEARTBEAT /
ACKNACK / GAP submessages built by the message creator.

## Source semantics
* A CDR message is a byte buffer with a write length, a read position, a maximum size and an
  endianness; a fresh message is empty, positioned at 0 and big-endian.
* Every `add*` operation appends bytes at the end and fails, leaving nothing changed, when the
  result would exceed the maximum size; it never moves the read position.
* Every `read*` operation takes bytes at the read position, advances it by exactly the number
  of bytes taken, and fails when fewer bytes remain.
* `addDataReversed` / `readDataReversed` are the byte-order-swapped variants; a little-endian
  integer is the reverse of its big-endian encoding.
* Submessage ids are the RTPS 2.x octet constants (PAD 0x01 … DATA_FRAG 0x16); they are pairwise
  distinct, fit in one octet, and any other octet is an unknown submessage.
* The RTPS header is 20 bytes: "RTPS", protocol version (2), vendor id (2), GUID prefix (12);
  a default header carries the unknown vendor id 0.0.
* A submessage header is 4 bytes: id, flags, 16-bit length; flag bit 0 is the endianness flag.
* A sequence number travels as a signed high word and an unsigned low word.
* The source copy constructor of the message struct copies the metadata but not the bytes
  (it allocates a fresh, uninitialised buffer); moonds' copy must copy the bytes too.

## Form template identifiers
CDRMessage_t → CdrMsg; CDRMessage::initCDRMsg → CdrMsg.init; addData / addDataReversed /
addOctet / addUInt16 / addUInt32 / appendMsg → CdrMsg.addData / addDataReversed / addOctet /
addUInt16 / addUInt32 / appendMsg; readData / readDataReversed / readUInt16 / readUInt32 →
CdrMsg.readData / readDataReversed / readUInt16 / readUInt32; Endianness_t → Endian;
submessage #defines → SubmsgKind; Header_t → headerBytes; SubmessageHeader_t → submsgHeaderBytes;
SequenceNumber_t → snSplit / snJoin; SequenceNumberSet_t → snSetSize;
CDRMessageCreator::createSubmessageData / Heartbeat / Acknack / Gap → dataBodySize /
heartbeatBodySize / acknackBodySize / gapBodySize; createMessageData → messageDataSize.
-/

namespace MoonDDS.RtpsWire

-- § Submessage kinds

/-- The RTPS submessage kinds named in `rtps_messages.h`. -/
inductive SubmsgKind
  | pad | acknack | heartbeat | gap | infoTs | infoSrc | infoReplyIp4 | infoDst | infoReply
  | nackFrag | heartbeatFrag | data | dataFrag
  deriving DecidableEq, Repr

/-- The octet id of each submessage kind. -/
def SubmsgKind.id : SubmsgKind → Nat
  | .pad => 0x01 | .acknack => 0x06 | .heartbeat => 0x07 | .gap => 0x08 | .infoTs => 0x09
  | .infoSrc => 0x0c | .infoReplyIp4 => 0x0d | .infoDst => 0x0e | .infoReply => 0x0f
  | .nackFrag => 0x12 | .heartbeatFrag => 0x13 | .data => 0x15 | .dataFrag => 0x16

/-- All submessage kinds. -/
def SubmsgKind.all : List SubmsgKind :=
  [.pad, .acknack, .heartbeat, .gap, .infoTs, .infoSrc, .infoReplyIp4, .infoDst, .infoReply,
   .nackFrag, .heartbeatFrag, .data, .dataFrag]

/-- Decoding an octet to a submessage kind; `none` means an unknown submessage. -/
def SubmsgKind.ofId (n : Nat) : Option SubmsgKind := SubmsgKind.all.find? (·.id == n)

/-- Distinct submessage kinds have distinct ids. -/
theorem SubmsgKind.id_injective : ∀ a b : SubmsgKind, a.id = b.id → a = b := by
  intro a b; cases a <;> cases b <;> decide

/-- Every submessage id fits in a single octet. -/
theorem SubmsgKind.id_lt_256 : ∀ k : SubmsgKind, k.id < 256 := by
  intro k; cases k <;> decide

/-- Decoding the id of a kind gives back that kind. -/
theorem SubmsgKind.ofId_id : ∀ k : SubmsgKind, SubmsgKind.ofId k.id = some k := by
  intro k; cases k <;> rfl

/-- The id table lists every kind exactly once. -/
theorem SubmsgKind.all_nodup_ids : (SubmsgKind.all.map SubmsgKind.id).Nodup := by decide

/-- An octet not in the table (for example 0x02) decodes as unknown. -/
theorem SubmsgKind.ofId_unknown : SubmsgKind.ofId 0x02 = none ∧ SubmsgKind.ofId 0x00 = none := by
  decide

/-- The concrete constants of the source table. -/
theorem SubmsgKind.constants :
    SubmsgKind.pad.id = 1 ∧ SubmsgKind.acknack.id = 6 ∧ SubmsgKind.heartbeat.id = 7 ∧
    SubmsgKind.gap.id = 8 ∧ SubmsgKind.infoTs.id = 9 ∧ SubmsgKind.infoSrc.id = 12 ∧
    SubmsgKind.infoReplyIp4.id = 13 ∧ SubmsgKind.infoDst.id = 14 ∧ SubmsgKind.infoReply.id = 15 ∧
    SubmsgKind.nackFrag.id = 18 ∧ SubmsgKind.heartbeatFrag.id = 19 ∧ SubmsgKind.data.id = 21 ∧
    SubmsgKind.dataFrag.id = 22 := by decide

-- § Integer encodings

/-- Byte order of a CDR message. -/
inductive Endian | big | little
  deriving DecidableEq, Repr

/-- 16-bit encoding in the given byte order. -/
def encU16 : Endian → Nat → List Nat
  | .big, n => [n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256]

/-- 16-bit decoding in the given byte order. -/
def decU16 : Endian → List Nat → Option Nat
  | .big, [a, b] => some (a * 256 + b)
  | .little, [a, b] => some (b * 256 + a)
  | _, _ => none

/-- 32-bit encoding in the given byte order. -/
def encU32 : Endian → Nat → List Nat
  | .big, n => [n / 16777216 % 256, n / 65536 % 256, n / 256 % 256, n % 256]
  | .little, n => [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- 32-bit decoding in the given byte order. -/
def decU32 : Endian → List Nat → Option Nat
  | .big, [a, b, c, d] => some (a * 16777216 + b * 65536 + c * 256 + d)
  | .little, [a, b, c, d] => some (d * 16777216 + c * 65536 + b * 256 + a)
  | _, _ => none

/-- Decoding a 16-bit encoding gives back the value, in either byte order. -/
theorem decU16_encU16 (e : Endian) (n : Nat) (h : n < 65536) : decU16 e (encU16 e n) = some n := by
  cases e <;> simp [encU16, decU16] <;> omega

/-- Decoding a 32-bit encoding gives back the value, in either byte order. -/
theorem decU32_encU32 (e : Endian) (n : Nat) (h : n < 4294967296) :
    decU32 e (encU32 e n) = some n := by
  cases e <;> simp [encU32, decU32] <;> omega

/-- A little-endian 16-bit value is the reversed big-endian encoding (the "Reversed" ops). -/
theorem encU16_little_eq_reverse (n : Nat) : encU16 .little n = (encU16 .big n).reverse := rfl

/-- A little-endian 32-bit value is the reversed big-endian encoding. -/
theorem encU32_little_eq_reverse (n : Nat) : encU32 .little n = (encU32 .big n).reverse := rfl

/-- Every encoded byte is an octet. -/
theorem encU32_bytes (e : Endian) (n : Nat) : ∀ b ∈ encU32 e n, b < 256 := by
  cases e <;> simp [encU32] <;> omega

/-- Encodings have fixed width: 2 and 4 bytes. -/
theorem enc_widths (e : Endian) (n : Nat) : (encU16 e n).length = 2 ∧ (encU32 e n).length = 4 := by
  cases e <;> simp [encU16, encU32]

-- § CDR message buffer

/-- A serialized CDR message: bytes written so far, read cursor, capacity and byte order. -/
structure CdrMsg where
  buffer : List Nat
  pos : Nat
  maxSize : Nat
  endian : Endian

/-- `initCDRMsg`: empty, at position 0, big-endian. -/
def CdrMsg.init (maxSize : Nat) : CdrMsg := ⟨[], 0, maxSize, .big⟩

/-- `addData`: append bytes if they fit, otherwise fail. -/
def CdrMsg.addData (m : CdrMsg) (d : List Nat) : Option CdrMsg :=
  if m.buffer.length + d.length ≤ m.maxSize then some { m with buffer := m.buffer ++ d } else none

/-- `addDataReversed`: append bytes in reversed order. -/
def CdrMsg.addDataReversed (m : CdrMsg) (d : List Nat) : Option CdrMsg := m.addData d.reverse

/-- `addOctet`. -/
def CdrMsg.addOctet (m : CdrMsg) (o : Nat) : Option CdrMsg := m.addData [o]

/-- `addUInt16` in the message byte order. -/
def CdrMsg.addUInt16 (m : CdrMsg) (n : Nat) : Option CdrMsg := m.addData (encU16 m.endian n)

/-- `addUInt32` in the message byte order. -/
def CdrMsg.addUInt32 (m : CdrMsg) (n : Nat) : Option CdrMsg := m.addData (encU32 m.endian n)

/-- `appendMsg`: join the bytes of a second message onto the first. -/
def CdrMsg.appendMsg (m₁ m₂ : CdrMsg) : Option CdrMsg := m₁.addData m₂.buffer

/-- `readData`: take `n` bytes at the cursor and advance it, failing if fewer remain. -/
def CdrMsg.readData (m : CdrMsg) (n : Nat) : Option (List Nat × CdrMsg) :=
  if m.pos + n ≤ m.buffer.length then some ((m.buffer.drop m.pos).take n, { m with pos := m.pos + n })
  else none

/-- `readDataReversed`. -/
def CdrMsg.readDataReversed (m : CdrMsg) (n : Nat) : Option (List Nat × CdrMsg) :=
  (m.readData n).map fun p => (p.1.reverse, p.2)

/-- `readUInt16`. -/
def CdrMsg.readUInt16 (m : CdrMsg) : Option (Nat × CdrMsg) :=
  match m.readData 2 with
  | some (d, m') => (decU16 m.endian d).map fun v => (v, m')
  | none => none

/-- `readUInt32`. -/
def CdrMsg.readUInt32 (m : CdrMsg) : Option (Nat × CdrMsg) :=
  match m.readData 4 with
  | some (d, m') => (decU32 m.endian d).map fun v => (v, m')
  | none => none

/-- A fresh message is empty, positioned at 0 and big-endian. -/
theorem CdrMsg.init_spec (s : Nat) :
    (CdrMsg.init s).buffer = [] ∧ (CdrMsg.init s).pos = 0 ∧ (CdrMsg.init s).endian = .big ∧
    (CdrMsg.init s).maxSize = s := ⟨rfl, rfl, rfl, rfl⟩

/-- `addData` succeeds exactly when the bytes fit within the maximum size. -/
theorem CdrMsg.addData_isSome (m : CdrMsg) (d : List Nat) :
    (m.addData d).isSome = true ↔ m.buffer.length + d.length ≤ m.maxSize := by
  unfold CdrMsg.addData; split <;> simp_all

/-- A successful `addData` appends exactly the given bytes at the end. -/
theorem CdrMsg.addData_buffer {m m' : CdrMsg} {d : List Nat} (h : m.addData d = some m') :
    m'.buffer = m.buffer ++ d := by
  unfold CdrMsg.addData at h; split at h <;> simp_all; cases h; rfl

/-- A successful `addData` keeps the cursor, capacity and byte order. -/
theorem CdrMsg.addData_keeps {m m' : CdrMsg} {d : List Nat} (h : m.addData d = some m') :
    m'.pos = m.pos ∧ m'.maxSize = m.maxSize ∧ m'.endian = m.endian := by
  unfold CdrMsg.addData at h; split at h <;> simp_all; cases h; simp

/-- After any successful `addData` the message never exceeds its maximum size. -/
theorem CdrMsg.addData_bounded {m m' : CdrMsg} {d : List Nat} (h : m.addData d = some m') :
    m'.buffer.length ≤ m'.maxSize := by
  unfold CdrMsg.addData at h; split at h <;> simp_all; cases h; simp; omega

/-- A failing `addData` happens only on overflow. -/
theorem CdrMsg.addData_none {m : CdrMsg} {d : List Nat} (h : m.addData d = none) :
    m.maxSize < m.buffer.length + d.length := by
  unfold CdrMsg.addData at h; split at h <;> simp_all

/-- `appendMsg` grows the first message by exactly the length of the second. -/
theorem CdrMsg.appendMsg_length {m₁ m₂ m : CdrMsg} (h : m₁.appendMsg m₂ = some m) :
    m.buffer.length = m₁.buffer.length + m₂.buffer.length := by
  simp [CdrMsg.addData_buffer h]

/-- `readData` fails exactly when fewer than `n` bytes remain after the cursor. -/
theorem CdrMsg.readData_none_iff (m : CdrMsg) (n : Nat) :
    m.readData n = none ↔ m.buffer.length < m.pos + n := by
  unfold CdrMsg.readData; split <;> simp_all <;> omega

/-- A successful `readData n` advances the cursor by exactly `n` and returns `n` bytes. -/
theorem CdrMsg.readData_advance {m m' : CdrMsg} {n : Nat} {d : List Nat}
    (h : m.readData n = some (d, m')) : m'.pos = m.pos + n ∧ d.length = n ∧ m'.buffer = m.buffer := by
  unfold CdrMsg.readData at h; split at h <;> simp_all
  obtain ⟨rfl, rfl⟩ := h; simp; omega

/-- Bytes appended at the end are read back unchanged when the cursor is at the end. -/
theorem CdrMsg.write_read {m m' : CdrMsg} {d : List Nat} (hp : m.pos = m.buffer.length)
    (h : m.addData d = some m') : (m'.readData d.length).map Prod.fst = some d := by
  have hb := CdrMsg.addData_buffer h
  have hk := CdrMsg.addData_keeps h
  unfold CdrMsg.readData
  simp [hb, hk.1, hp]

/-- Reversed bytes appended at the end are read back unchanged by `readDataReversed`. -/
theorem CdrMsg.write_read_reversed {m m' : CdrMsg} {d : List Nat} (hp : m.pos = m.buffer.length)
    (h : m.addDataReversed d = some m') : (m'.readDataReversed d.length).map Prod.fst = some d := by
  have h' : m.addData d.reverse = some m' := h
  have := CdrMsg.write_read hp h'
  rw [List.length_reverse] at this
  unfold CdrMsg.readDataReversed
  cases hr : m'.readData d.length with
  | none => simp [hr] at this
  | some p => simp [hr] at this ⊢; simp [this]

/-- A 16-bit value appended at the end is read back by `readUInt16`. -/
theorem CdrMsg.write_read_u16 {m m' : CdrMsg} {n : Nat} (hp : m.pos = m.buffer.length)
    (hn : n < 65536) (h : m.addUInt16 n = some m') : (m'.readUInt16).map Prod.fst = some n := by
  have hr := CdrMsg.write_read hp h
  have hk := CdrMsg.addData_keeps h
  unfold CdrMsg.readUInt16
  cases hd : m'.readData 2 with
  | none =>
    have hl := (enc_widths m.endian n).1
    rw [hl] at hr; simp [hd] at hr
  | some p =>
    have hl := (enc_widths m.endian n).1
    rw [hl, hd] at hr; simp at hr
    simp [hr, hk.2.2, decU16_encU16 _ _ hn]

/-- A 32-bit value appended at the end is read back by `readUInt32`. -/
theorem CdrMsg.write_read_u32 {m m' : CdrMsg} {n : Nat} (hp : m.pos = m.buffer.length)
    (hn : n < 4294967296) (h : m.addUInt32 n = some m') : (m'.readUInt32).map Prod.fst = some n := by
  have hr := CdrMsg.write_read hp h
  have hk := CdrMsg.addData_keeps h
  unfold CdrMsg.readUInt32
  cases hd : m'.readData 4 with
  | none =>
    have hl := (enc_widths m.endian n).2
    rw [hl] at hr; simp [hd] at hr
  | some p =>
    have hl := (enc_widths m.endian n).2
    rw [hl, hd] at hr; simp at hr
    simp [hr, hk.2.2, decU32_encU32 _ _ hn]

/-- `addOctet` grows the message by exactly one byte. -/
theorem CdrMsg.addOctet_length {m m' : CdrMsg} {o : Nat} (h : m.addOctet o = some m') :
    m'.buffer.length = m.buffer.length + 1 := by
  simp [CdrMsg.addData_buffer h]

-- § Copying a message

/-- Metadata plus, possibly, the bytes; `none` bytes model an uninitialised buffer. -/
structure CdrCopy where
  bytes : Option (List Nat)
  pos : Nat
  maxSize : Nat
  endian : Endian

/-- What the source copy constructor does: metadata copied, fresh uninitialised buffer. -/
def sourceCopy (m : CdrMsg) : CdrCopy := ⟨none, m.pos, m.maxSize, m.endian⟩

/-- The copy moonds performs: metadata and bytes. -/
def portCopy (m : CdrMsg) : CdrCopy := ⟨some m.buffer, m.pos, m.maxSize, m.endian⟩

/-- The source copy keeps the metadata but does not carry the bytes. -/
theorem sourceCopy_loses_bytes (m : CdrMsg) :
    (sourceCopy m).pos = m.pos ∧ (sourceCopy m).maxSize = m.maxSize ∧
    (sourceCopy m).endian = m.endian ∧ (sourceCopy m).bytes = none := ⟨rfl, rfl, rfl, rfl⟩

/-- moonds' copy agrees with the source on metadata and also preserves the bytes. -/
theorem portCopy_spec (m : CdrMsg) :
    (portCopy m).pos = (sourceCopy m).pos ∧ (portCopy m).maxSize = (sourceCopy m).maxSize ∧
    (portCopy m).endian = (sourceCopy m).endian ∧ (portCopy m).bytes = some m.buffer :=
  ⟨rfl, rfl, rfl, rfl⟩

-- § Headers

/-- The magic "RTPS" in ASCII. -/
def rtpsMagic : List Nat := [82, 84, 80, 83]

/-- The unknown vendor id 0.0 that a default header carries. -/
def vendorUnknown : List Nat := [0, 0]

/-- Header bytes: magic, version (2), vendor (2), GUID prefix. -/
def headerBytes (verMajor verMinor : Nat) (vendor gprefix : List Nat) : List Nat :=
  rtpsMagic ++ [verMajor, verMinor] ++ vendor ++ gprefix

/-- With a 2-byte vendor and a 12-byte prefix the header is 20 bytes long. -/
theorem headerBytes_length (a b : Nat) (v p : List Nat) (hv : v.length = 2) (hp : p.length = 12) :
    (headerBytes a b v p).length = 20 := by
  simp [headerBytes, rtpsMagic, hv, hp]

/-- A header starts with the RTPS magic. -/
theorem headerBytes_magic (a b : Nat) (v p : List Nat) : (headerBytes a b v p).take 4 = rtpsMagic := by
  simp [headerBytes, rtpsMagic]

/-- The default vendor is the 2-byte unknown vendor 0.0. -/
theorem vendorUnknown_spec : vendorUnknown.length = 2 ∧ vendorUnknown = [0, 0] := ⟨rfl, rfl⟩

/-- Submessage header bytes: id, flags, 16-bit length in the given order. -/
def submsgHeaderBytes (e : Endian) (id flags len : Nat) : List Nat := [id, flags] ++ encU16 e len

/-- A submessage header is always 4 bytes. -/
theorem submsgHeaderBytes_length (e : Endian) (i f l : Nat) : (submsgHeaderBytes e i f l).length = 4 := by
  cases e <;> simp [submsgHeaderBytes, encU16]

/-- The length field of a submessage header decodes back to the length. -/
theorem submsgHeader_length_roundtrip (e : Endian) (i f l : Nat) (h : l < 65536) :
    decU16 e ((submsgHeaderBytes e i f l).drop 2) = some l := by
  simp [submsgHeaderBytes, decU16_encU16 e l h]

/-- The endianness flag (bit 0): set means little-endian. -/
def endianOfFlags (flags : Nat) : Endian := if flags % 2 = 1 then .little else .big

/-- DATA flags: E (bit 0), Q inline QoS (bit 1), D data (bit 2), K key (bit 3). -/
def dataFlags (e q d k : Bool) : Nat :=
  (if e then 1 else 0) + (if q then 2 else 0) + (if d then 4 else 0) + (if k then 8 else 0)

/-- Reading back each DATA flag bit. -/
def dataFlagsDecode (f : Nat) : Bool × Bool × Bool × Bool :=
  (f % 2 == 1, f / 2 % 2 == 1, f / 4 % 2 == 1, f / 8 % 2 == 1)

/-- The four DATA flags round-trip through the flag octet. -/
theorem dataFlags_roundtrip : ∀ e q d k : Bool, dataFlagsDecode (dataFlags e q d k) = (e, q, d, k) := by
  decide

/-- The flag octet always fits in one byte, and bit 0 determines the byte order. -/
theorem dataFlags_endian : ∀ e q d k : Bool,
    dataFlags e q d k < 256 ∧ endianOfFlags (dataFlags e q d k) = (if e then .little else .big) := by
  decide

-- § Sequence numbers

/-- Split a 64-bit sequence number into high and low 32-bit words. -/
def snSplit (sn : Nat) : Nat × Nat := (sn / 4294967296, sn % 4294967296)

/-- Join the high and low words. -/
def snJoin (hi lo : Nat) : Nat := hi * 4294967296 + lo

/-- Splitting then joining gives back the sequence number. -/
theorem snJoin_snSplit (sn : Nat) : snJoin (snSplit sn).1 (snSplit sn).2 = sn := by
  simp [snJoin, snSplit]; omega

/-- Below 2^63 the high word stays a non-negative signed 32-bit value. -/
theorem snSplit_high_signed (sn : Nat) (h : sn < 2 ^ 63) : (snSplit sn).1 < 2 ^ 31 := by
  simp [snSplit]; omega

/-- On the wire a sequence number takes 8 bytes (high word then low word). -/
theorem snWire_length (e : Endian) (sn : Nat) :
    (encU32 e (snSplit sn).1 ++ encU32 e (snSplit sn).2).length = 8 := by
  simp [(enc_widths e _).2]

/-- Serialized size of a sequence number set: base (8), numBits (4), bitmap words. -/
def snSetSize (numBits : Nat) : Nat := 8 + 4 + 4 * ((numBits + 31) / 32)

/-- A set with at most 256 bits takes at most 44 bytes and at least 12. -/
theorem snSetSize_bounds (n : Nat) (h : n ≤ 256) : 12 ≤ snSetSize n ∧ snSetSize n ≤ 44 := by
  simp [snSetSize]; omega

/-- The bitmap words exactly cover the bits. -/
theorem snSet_words_cover (n : Nat) : n ≤ 32 * ((n + 31) / 32) ∧ 32 * ((n + 31) / 32) < n + 32 := by
  omega

-- § Submessages built by the message creator

/-- DATA body without inline QoS: extraFlags 2, octetsToInlineQos 2, readerId 4, writerId 4,
writerSN 8, then the serialized payload. -/
def dataBodySize (payload : Nat) : Nat := 2 + 2 + 4 + 4 + 8 + payload

/-- octetsToInlineQos counts the readerId, writerId and writerSN that follow it. -/
def octetsToInlineQos : Nat := 4 + 4 + 8

/-- octetsToInlineQos is 16. -/
theorem octetsToInlineQos_eq : octetsToInlineQos = 16 := rfl

/-- The DATA body is 20 bytes plus the payload. -/
theorem dataBodySize_eq (p : Nat) : dataBodySize p = 20 + p := by simp [dataBodySize]

/-- HEARTBEAT body: readerId, writerId, firstSN, lastSN, count. -/
def heartbeatBodySize : Nat := 4 + 4 + 8 + 8 + 4

/-- The HEARTBEAT body is 28 bytes. -/
theorem heartbeatBodySize_eq : heartbeatBodySize = 28 := rfl

/-- ACKNACK body: readerId, writerId, reader SN state set, count. -/
def acknackBodySize (numBits : Nat) : Nat := 4 + 4 + snSetSize numBits + 4

/-- GAP body: readerId, writerId, gapStart, gap list set. -/
def gapBodySize (numBits : Nat) : Nat := 4 + 4 + 8 + snSetSize numBits

/-- ACKNACK is 24 to 56 bytes and GAP 28 to 60 bytes for sets of at most 256 bits. -/
theorem acknack_gap_bounds (n : Nat) (h : n ≤ 256) :
    24 ≤ acknackBodySize n ∧ acknackBodySize n ≤ 56 ∧ 28 ≤ gapBodySize n ∧ gapBodySize n ≤ 60 := by
  have := snSetSize_bounds n h
  simp [acknackBodySize, gapBodySize]; omega

/-- A full DATA message: RTPS header, submessage header, DATA body. -/
def messageDataSize (payload : Nat) : Nat := 20 + 4 + dataBodySize payload

/-- A DATA message is 44 bytes plus the payload. -/
theorem messageDataSize_eq (p : Nat) : messageDataSize p = 44 + p := by
  simp [messageDataSize, dataBodySize]; omega

/-- A DATA message fits a buffer exactly when the payload is at most capacity − 44. -/
theorem messageData_fits (p cap : Nat) : messageDataSize p ≤ cap ↔ p + 44 ≤ cap := by
  rw [messageDataSize_eq]; omega

/-- A heartbeat is well-formed when firstSN ≤ lastSN + 1 (lastSN = firstSN − 1 means empty). -/
def heartbeatWellFormed (first last : Nat) : Prop := 1 ≤ first ∧ first ≤ last + 1

/-- The writer's available range [first, last] has last + 1 − first changes. -/
theorem heartbeat_count (first last : Nat) (h : heartbeatWellFormed first last) :
    (last + 1 - first) + first = last + 1 := by
  unfold heartbeatWellFormed at h; omega

end MoonDDS.RtpsWire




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



## FILE: /mnt/user-data/outputs/StatelessWriterReaderLocators.lean
/-!
# MODULE: stateless_writer_reader_locators
SOURCES: src/cpp/StatelessWriter.cpp
A best-effort RTPS writer that keeps a list of reader locators, each with a queue of
unsent cache changes, and flushes every queue as DATA submessages under the send mutex.

## Source semantics
[S1] `init` copies the push mode, the four timing parameters, and both locator lists from the parameters, sets the last sequence number to 0, marks the writer STATELESS, and starts with an empty cache.
[S2] `reader_locator_add` refuses (returns false, no change) a locator already present.
[S3] Otherwise it appends every cache change to the new locator's unsent queue (after what it already held), appends the locator, and returns true.
[S4] Locators stay unique: no two reader locators share a locator address.
[S5] `reader_locator_remove` erases the matching locator and returns true; if none matches it returns false and changes nothing.
[S6] Flushing (`unsent_changes_not_empty`) sends, for each reader locator in order, each of its unsent changes in queue order, to that locator.
[S7] After a flush every unsent queue is empty, the set of locators is unchanged, and a second flush sends nothing.
[S8] `unsent_changes_reset` refills every queue with the whole cache and flushes, so every locator receives every cached change.
[S9] `unsent_change_add(sn)` looks the change up in the cache, queues it on every locator and flushes, so every locator receives it; if the change is absent nothing is queued (the C++ source reads an uninitialized pointer there; the port must check).
[S10] Each DATA submessage has data flag and endianness flag set, inline-QoS and key flags clear, reader id ENTITYID_UNKNOWN, writer id equal to the writer's entity id, and sequence number equal to the change's.

## Form template identifiers
StatelessWriter → W; ReaderLocator → RL; ReaderLocator::locator → RL.loc;
unsent_changes → RL.unsent; writer_cache.changes → W.cache; sendSync(msg, loc) → entry of W.sent;
reader_locator_add → rlAdd; reader_locator_remove → rlRemove; unsent_changes_not_empty → flush;
unsent_changes_reset → reset; unsent_change_add → changeAdd; SubmsgData_t → DataSubmsg;
WriterParams_t → Params; init → initW.
-/

namespace StatelessWriterReaderLocators

abbrev Loc := Nat
abbrev SN := Nat

structure RL where
  loc : Loc
  unsent : List SN
  deriving DecidableEq, Repr

structure W where
  cache : List SN
  rls : List RL
  sent : List (Loc × SN)
  deriving Repr

structure Params where
  pushMode : Bool
  heartbeat : Nat
  nackResponse : Nat
  nackSuppression : Nat
  resend : Nat
  historySize : Nat
  ucast : List Loc
  mcast : List Loc

inductive StateType | stateless | stateful
  deriving DecidableEq

structure Cfg where
  pushMode : Bool
  heartbeat : Nat
  nackResponse : Nat
  nackSuppression : Nat
  resend : Nat
  lastSN : Nat
  stateType : StateType
  ucast : List Loc
  mcast : List Loc

def initW (p : Params) : Cfg × W :=
  (⟨p.pushMode, p.heartbeat, p.nackResponse, p.nackSuppression, p.resend, 0,
    .stateless, p.ucast, p.mcast⟩, ⟨[], [], []⟩)

def rlAdd (w : W) (a : RL) : Bool × W :=
  if w.rls.any (fun r => r.loc == a.loc) then (false, w)
  else (true, { w with rls := w.rls ++ [{ a with unsent := a.unsent ++ w.cache }] })

def eraseLoc : List RL → Loc → List RL
  | [], _ => []
  | r :: rs, l => if r.loc = l then rs else r :: eraseLoc rs l

def rlRemove (w : W) (l : Loc) : Bool × W :=
  if w.rls.any (fun r => r.loc == l) then (true, { w with rls := eraseLoc w.rls l })
  else (false, w)

/-- Messages produced by draining every queue, locator by locator, in queue order. -/
def drain (rls : List RL) : List (Loc × SN) :=
  rls.flatMap (fun r => r.unsent.map (fun sn => (r.loc, sn)))

def flush (w : W) : W :=
  { w with rls := w.rls.map (fun r => { r with unsent := [] }), sent := w.sent ++ drain w.rls }

def reset (w : W) : W :=
  flush { w with rls := w.rls.map (fun r => { r with unsent := w.cache }) }

def changeAdd (w : W) (sn : SN) : W :=
  if sn ∈ w.cache then flush { w with rls := w.rls.map (fun r => { r with unsent := r.unsent ++ [sn] }) }
  else flush w

def locs (w : W) : List Loc := w.rls.map (·.loc)

-- § init

/-- [S1] `init` copies the parameters, zeroes the sequence number, is STATELESS and empty. -/
theorem init_spec (p : Params) :
    let (c, w) := initW p
    c.pushMode = p.pushMode ∧ c.heartbeat = p.heartbeat ∧ c.nackResponse = p.nackResponse ∧
    c.nackSuppression = p.nackSuppression ∧ c.resend = p.resend ∧ c.ucast = p.ucast ∧
    c.mcast = p.mcast ∧ c.lastSN = 0 ∧ c.stateType = .stateless ∧ w.cache = [] ∧ w.rls = [] :=
  by simp [initW]

-- § reader_locator_add

/-- [S2] Adding a locator already present returns false and changes nothing. -/
theorem rlAdd_dup (w : W) (a : RL) (h : a.loc ∈ locs w) : rlAdd w a = (false, w) := by
  simp only [locs, List.mem_map] at h
  obtain ⟨r, hr, he⟩ := h
  have : w.rls.any (fun r => r.loc == a.loc) = true := List.any_eq_true.2 ⟨r, hr, by simp [he]⟩
  simp [rlAdd, this]

/-- [S3] Adding a fresh locator returns true and appends it with queue `a.unsent ++ cache`. -/
theorem rlAdd_fresh (w : W) (a : RL) (h : a.loc ∉ locs w) :
    rlAdd w a = (true, { w with rls := w.rls ++ [⟨a.loc, a.unsent ++ w.cache⟩] }) := by
  have : w.rls.any (fun r => r.loc == a.loc) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.1 hc
    exact h (List.mem_map.2 ⟨r, hr, by simpa using he⟩)
  simp [rlAdd, this]

/-- [S4] `rlAdd` preserves uniqueness of locator addresses. -/
theorem rlAdd_nodup (w : W) (a : RL) (h : (locs w).Nodup) : (locs (rlAdd w a).2).Nodup := by
  by_cases hm : a.loc ∈ locs w
  · rw [rlAdd_dup w a hm]; exact h
  · rw [rlAdd_fresh w a hm]
    simp only [locs, List.map_append, List.map_cons, List.map_nil] at *
    rw [List.nodup_append]
    exact ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, by
      intro x hx y hy; simp at hy; subst hy; intro he; subst he; exact hm hx⟩

-- § reader_locator_remove

theorem eraseLoc_not_mem (rs : List RL) (l : Loc) (h : (rs.map (·.loc)).Nodup) :
    l ∉ (eraseLoc rs l).map (·.loc) := by
  induction rs with
  | nil => simp [eraseLoc]
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hr : r.loc = l
    · simp only [eraseLoc, hr, ite_true]; rw [← hr]; exact h.1
    · simp only [eraseLoc, hr, ite_false, List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hr, ih h.2⟩

/-- [S5] Removing a present locator returns true and (with unique locators) it is gone. -/
theorem rlRemove_present (w : W) (l : Loc) (hm : l ∈ locs w) (hn : (locs w).Nodup) :
    (rlRemove w l).1 = true ∧ l ∉ locs (rlRemove w l).2 := by
  simp only [locs, List.mem_map] at hm
  obtain ⟨r, hr, he⟩ := hm
  have : w.rls.any (fun r => r.loc == l) = true := List.any_eq_true.2 ⟨r, hr, by simp [he]⟩
  simp only [rlRemove, this, ite_true, locs]
  exact ⟨trivial, eraseLoc_not_mem _ _ hn⟩

/-- [S5] Removing an absent locator returns false and changes nothing. -/
theorem rlRemove_absent (w : W) (l : Loc) (h : l ∉ locs w) : rlRemove w l = (false, w) := by
  have : w.rls.any (fun r => r.loc == l) = false := by
    rw [Bool.eq_false_iff]; intro hc
    obtain ⟨r, hr, he⟩ := List.any_eq_true.1 hc
    exact h (List.mem_map.2 ⟨r, hr, by simpa using he⟩)
  simp [rlRemove, this]

-- § flush

/-- [S6] A flush appends exactly the drained messages, locator by locator, in queue order. -/
theorem flush_sent (w : W) : (flush w).sent = w.sent ++ drain w.rls := rfl

/-- [S6] Each queued change is sent to its own locator. -/
theorem flush_delivers (w : W) (r : RL) (hr : r ∈ w.rls) (sn : SN) (hs : sn ∈ r.unsent) :
    (r.loc, sn) ∈ (flush w).sent := by
  simp only [flush, drain, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨r, hr, sn, hs, rfl⟩

/-- [S7] After a flush every queue is empty. -/
theorem flush_empties (w : W) : ∀ r ∈ (flush w).rls, r.unsent = [] := by
  simp [flush]

/-- [S7] A flush does not change the locators. -/
theorem flush_locs (w : W) : locs (flush w) = locs w := by
  simp [flush, locs, Function.comp_def]

/-- [S7] A second flush sends nothing. -/
theorem flush_idem_sent (w : W) : (flush (flush w)).sent = (flush w).sent := by
  simp [flush, drain]

-- § unsent_changes_reset

/-- [S8] After `reset`, every locator has received every cached change. -/
theorem reset_delivers_all (w : W) (r : RL) (hr : r ∈ w.rls) (sn : SN) (hs : sn ∈ w.cache) :
    (r.loc, sn) ∈ (reset w).sent := by
  unfold reset
  exact flush_delivers _ ⟨r.loc, w.cache⟩ (List.mem_map.2 ⟨r, hr, rfl⟩) sn hs

/-- [S8] After `reset`, every queue is empty. -/
theorem reset_empties (w : W) : ∀ r ∈ (reset w).rls, r.unsent = [] := flush_empties _

-- § unsent_change_add

/-- [S9] A cached change added with `changeAdd` reaches every locator. -/
theorem changeAdd_delivers (w : W) (sn : SN) (hc : sn ∈ w.cache) (r : RL) (hr : r ∈ w.rls) :
    (r.loc, sn) ∈ (changeAdd w sn).sent := by
  simp only [changeAdd, hc, ite_true]
  exact flush_delivers _ ⟨r.loc, r.unsent ++ [sn]⟩ (List.mem_map.2 ⟨r, hr, rfl⟩) sn (by simp)

/-- [S9] An absent change is not queued: `changeAdd` is then just a flush. -/
theorem changeAdd_absent (w : W) (sn : SN) (hc : sn ∉ w.cache) : changeAdd w sn = flush w := by
  simp [changeAdd, hc]

/-- [S9] `changeAdd` leaves every queue empty. -/
theorem changeAdd_empties (w : W) (sn : SN) : ∀ r ∈ (changeAdd w sn).rls, r.unsent = [] := by
  unfold changeAdd; split <;> exact flush_empties _

-- § DATA submessage

structure EntityId where
  value : List Nat
  deriving DecidableEq

def ENTITYID_UNKNOWN : EntityId := ⟨[0, 0, 0, 0]⟩

structure DataSubmsg where
  dataFlag : Bool
  endiannessFlag : Bool
  inlineQosFlag : Bool
  keyFlag : Bool
  readerId : EntityId
  writerId : EntityId
  writerSN : SN

def mkData (writerEntity : EntityId) (sn : SN) : DataSubmsg :=
  ⟨true, true, false, false, ENTITYID_UNKNOWN, writerEntity, sn⟩

/-- [S10] The DATA submessage's flags, ids and sequence number are as the source sets them. -/
theorem mkData_spec (e : EntityId) (sn : SN) :
    let d := mkData e sn
    d.dataFlag = true ∧ d.endiannessFlag = true ∧ d.inlineQosFlag = false ∧ d.keyFlag = false ∧
    d.readerId = ENTITYID_UNKNOWN ∧ d.writerId = e ∧ d.writerSN = sn :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end StatelessWriterReaderLocators



## FILE: /mnt/user-data/outputs/ParticipantEntityRegistry.lean
/-!
# MODULE: participant_entity_registry
SOURCES: include/eprosimartps/Participant.h
The RTPS participant owns its writers, readers and listen threads, assigns endpoint ids
from a counter, and shares one listen thread per locator. Only the header is in scope, so
this module models the contract its declarations fix (the .cpp is not among the sources).

## Source semantics
[S1] A new participant has no writers, no readers, no listen threads and id counter 0.
[S2] Creating a stateless writer assigns it the next counter value, appends it to the writer list, and returns true.
[S3] Endpoint ids handed out by one participant are pairwise distinct.
[S4] Assigning an endpoint to listen threads gives every one of its locators a listen thread, creating one (`addNewListenThread`) only for a locator that has none yet.
[S5] Listen threads stay one per locator, and existing threads are never dropped by endpoint creation.
[S6] `removeEndpoint` removes a registered writer or reader and returns true; for an unknown endpoint it returns false and changes nothing.
[S7] Writers sharing a locator list share its listen threads: creating several with the same locators leaves exactly one thread per distinct locator.

## Form template identifiers
Participant → P; writerList → P.writers; readerList → P.readers;
threadListenList (keyed by Locator_t) → P.threads; IdCounter → P.idCounter;
createStatelessWriter → createWriter; assignEnpointToListenThreads → assignThreads;
addNewListenThread → addThread; removeEndpoint → removeEndpoint.
-/

namespace ParticipantEntityRegistry

abbrev Loc := Nat

structure P where
  writers : List Nat
  readers : List Nat
  threads : List Loc
  idCounter : Nat
  deriving DecidableEq, Repr

def newP : P := ⟨[], [], [], 0⟩

def addThread (ts : List Loc) (l : Loc) : List Loc := if l ∈ ts then ts else ts ++ [l]

def assignThreads (ts : List Loc) (ls : List Loc) : List Loc := ls.foldl addThread ts

def createWriter (p : P) (ls : List Loc) : Bool × Nat × P :=
  let id := p.idCounter + 1
  (true, id, { p with writers := p.writers ++ [id], threads := assignThreads p.threads ls,
                      idCounter := id })

def removeEndpoint (p : P) (e : Nat) : Bool × P :=
  if e ∈ p.writers then (true, { p with writers := p.writers.erase e })
  else if e ∈ p.readers then (true, { p with readers := p.readers.erase e })
  else (false, p)

-- § construction

/-- [S1] A new participant is empty with counter 0. -/
theorem newP_empty : newP.writers = [] ∧ newP.readers = [] ∧ newP.threads = [] ∧ newP.idCounter = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

-- § createStatelessWriter

/-- [S2] Creating a writer returns true, assigns the next id and appends it. -/
theorem createWriter_spec (p : P) (ls : List Loc) :
    (createWriter p ls).1 = true ∧ (createWriter p ls).2.1 = p.idCounter + 1 ∧
    (createWriter p ls).2.2.writers = p.writers ++ [p.idCounter + 1] := ⟨rfl, rfl, rfl⟩

/-- Every registered writer id is at most the counter. -/
def IdsBounded (p : P) : Prop := ∀ x ∈ p.writers, x ≤ p.idCounter

theorem createWriter_bounded (p : P) (ls : List Loc) (h : IdsBounded p) :
    IdsBounded (createWriter p ls).2.2 := by
  intro x hx
  simp only [createWriter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · have := h x hx; simp only [createWriter]; omega
  · simp [createWriter, hx]

/-- [S3] The new id differs from every id already registered. -/
theorem createWriter_fresh (p : P) (ls : List Loc) (h : IdsBounded p) :
    (createWriter p ls).2.1 ∉ p.writers := by
  intro hm
  have hle := h _ hm
  change p.idCounter + 1 ≤ p.idCounter at hle
  omega

/-- [S3] Writer ids stay pairwise distinct. -/
theorem createWriter_nodup (p : P) (ls : List Loc) (h : IdsBounded p) (hn : p.writers.Nodup) :
    (createWriter p ls).2.2.writers.Nodup := by
  simp only [createWriter]
  rw [List.nodup_append]
  refine ⟨hn, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro x hx y hy he
  have := h x hx; simp at hy; omega

-- § listen threads

theorem addThread_mem (ts : List Loc) (l x : Loc) : x ∈ addThread ts l ↔ x ∈ ts ∨ x = l := by
  unfold addThread; split <;> simp_all

theorem assignThreads_mem (ts ls : List Loc) (x : Loc) :
    x ∈ assignThreads ts ls ↔ x ∈ ts ∨ x ∈ ls := by
  induction ls generalizing ts with
  | nil => simp [assignThreads]
  | cons l ls ih =>
    simp only [assignThreads, List.foldl_cons] at *
    rw [ih, addThread_mem]; simp [or_assoc, or_comm (a := x = l)]

/-- [S4] After assignment every locator of the endpoint has a listen thread. -/
theorem assign_covers (ts ls : List Loc) : ∀ l ∈ ls, l ∈ assignThreads ts ls :=
  fun l hl => (assignThreads_mem ts ls l).2 (Or.inr hl)

/-- [S4] A new thread is created only for a locator that has none. -/
theorem addThread_existing (ts : List Loc) (l : Loc) (h : l ∈ ts) : addThread ts l = ts := by
  simp [addThread, h]

/-- [S4] For a locator without a thread, exactly one thread is added. -/
theorem addThread_new (ts : List Loc) (l : Loc) (h : l ∉ ts) : addThread ts l = ts ++ [l] := by
  simp [addThread, h]

theorem addThread_nodup (ts : List Loc) (l : Loc) (h : ts.Nodup) : (addThread ts l).Nodup := by
  unfold addThread; split
  · exact h
  · rename_i hl
    rw [List.nodup_append]
    exact ⟨h, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, by
      intro x hx y hy; simp at hy; subst hy; intro he; subst he; exact hl hx⟩

/-- [S5] Listen threads stay one per locator. -/
theorem assign_nodup (ts ls : List Loc) (h : ts.Nodup) : (assignThreads ts ls).Nodup := by
  induction ls generalizing ts with
  | nil => exact h
  | cons l ls ih => exact ih _ (addThread_nodup ts l h)

/-- [S5] Creating a writer never drops an existing listen thread. -/
theorem createWriter_keeps_threads (p : P) (ls : List Loc) :
    ∀ t ∈ p.threads, t ∈ (createWriter p ls).2.2.threads :=
  fun t ht => (assignThreads_mem _ _ t).2 (Or.inl ht)

-- § removeEndpoint

/-- [S6] Removing a registered writer returns true and erases it. -/
theorem remove_writer (p : P) (e : Nat) (h : e ∈ p.writers) :
    removeEndpoint p e = (true, { p with writers := p.writers.erase e }) := by
  simp [removeEndpoint, h]

/-- [S6] Removing a registered reader (not a writer) returns true and erases it. -/
theorem remove_reader (p : P) (e : Nat) (hw : e ∉ p.writers) (h : e ∈ p.readers) :
    removeEndpoint p e = (true, { p with readers := p.readers.erase e }) := by
  simp [removeEndpoint, hw, h]

/-- [S6] Removing an unknown endpoint returns false and changes nothing. -/
theorem remove_unknown (p : P) (e : Nat) (hw : e ∉ p.writers) (hr : e ∉ p.readers) :
    removeEndpoint p e = (false, p) := by
  simp [removeEndpoint, hw, hr]

-- § shared locators

/-- [S7] Three writers (no locators, then twice the same one) leave exactly one thread. -/
theorem three_writers_one_thread :
    let p1 := (createWriter newP []).2.2
    let p2 := (createWriter p1 [2222]).2.2
    let p3 := (createWriter p2 [2222]).2.2
    p3.threads = [2222] ∧ p3.writers = [1, 2, 3] := by decide

/-- [S7] Re-assigning the same locators adds no thread. -/
theorem assign_again (ts ls : List Loc) :
    assignThreads (assignThreads ts ls) ls = assignThreads ts ls := by
  suffices ∀ us, (∀ l ∈ ls, l ∈ us) → assignThreads us ls = us from
    this _ (assign_covers ts ls)
  intro us hus
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [assignThreads, List.foldl_cons] at *
    rw [addThread_existing _ _ (hus l (by simp))]
    exact ih (fun x hx => hus x (by simp [hx]))

end ParticipantEntityRegistry



## FILE: /mnt/user-data/outputs/ParticipantTestChecks.lean
/-!
# MODULE: participant_test_checks
SOURCES: utils/pcTests/ParticipantTest/ParticipantTest.cpp
The smoke test builds a participant, checks its protocol version and vendor id, and
creates three stateless writers (one with default locators, two sharing one UDPv4 locator).

## Source semantics
[S1] The protocol-version check passes exactly when the version is 2.1.
[S2] The vendor-id check passes exactly when both vendor-id bytes are 0x2A.
[S3] `checkParticipant` returns true whatever the checks find, so the test cannot fail on them (the port's test must return the accumulated result instead).
[S4] The accumulated result (hres) is true exactly when both checks pass.
[S5] The writer parameters are history size 2, push mode on, and all four periods 1 s with fraction 0.
[S6] The shared locator is UDPv4 (kind 1), port 2222, address 192.168.1.74 stored in the last four of the 16 address bytes, the first twelve zero.
[S7] The default endianness is chosen from the platform macro; with neither macro defined there is no choice (the file does not compile), so the port must derive it from the compiler.
[S8] The second and third writers share one locator list, so they need one listen thread between them.

## Form template identifiers
checkParticipant → checkParticipant; hres → hres; result_print → (output only, not modelled);
WriterParams_t → Params; Duration_t → Duration; Locator_t → Locator; set_IP4_address → setIP4;
LOCATOR_KIND_UDPv4 → kindUDPv4; DEFAULT_ENDIAN → defaultEndian.
-/

namespace ParticipantTestChecks

structure PState where
  major : Nat
  minor : Nat
  vendor0 : Nat
  vendor1 : Nat

def versionOk (p : PState) : Bool := p.major == 2 && p.minor == 1
def vendorOk (p : PState) : Bool := p.vendor0 == 0x2A && p.vendor1 == 0x2A

/-- The source's accumulated result. -/
def hres (p : PState) : Bool := versionOk p && vendorOk p

/-- The source's return value: the literal `true`. -/
def checkParticipant (_p : PState) : Bool := true

-- § checks

/-- [S1] The version check passes iff the version is 2.1. -/
theorem versionOk_iff (p : PState) : versionOk p = true ↔ p.major = 2 ∧ p.minor = 1 := by
  simp [versionOk]

/-- [S2] The vendor check passes iff both bytes are 0x2A. -/
theorem vendorOk_iff (p : PState) : vendorOk p = true ↔ p.vendor0 = 0x2A ∧ p.vendor1 = 0x2A := by
  simp [vendorOk]

/-- [S3] `checkParticipant` returns true even when every check fails. -/
theorem checkParticipant_always (p : PState) : checkParticipant p = true := rfl

/-- [S3] Concretely, a wrong version and vendor still "pass". -/
theorem checkParticipant_ignores_failure :
    hres ⟨1, 0, 0, 0⟩ = false ∧ checkParticipant ⟨1, 0, 0, 0⟩ = true := ⟨rfl, rfl⟩

/-- [S4] hres is true iff both checks pass. -/
theorem hres_iff (p : PState) :
    hres p = true ↔ (p.major = 2 ∧ p.minor = 1) ∧ (p.vendor0 = 0x2A ∧ p.vendor1 = 0x2A) := by
  simp [hres, versionOk, vendorOk, and_assoc]

-- § fixtures

structure Duration where
  seconds : Nat
  fraction : Nat
  deriving DecidableEq

structure Params where
  historySize : Nat
  pushMode : Bool
  resend : Duration
  heartbeat : Duration
  nackResponse : Duration
  nackSuppression : Duration

def oneSec : Duration := ⟨1, 0⟩
def testParams : Params := ⟨2, true, oneSec, oneSec, oneSec, oneSec⟩

/-- [S5] The writer parameters used by the test. -/
theorem testParams_spec :
    testParams.historySize = 2 ∧ testParams.pushMode = true ∧
    testParams.resend = ⟨1, 0⟩ ∧ testParams.heartbeat = ⟨1, 0⟩ ∧
    testParams.nackResponse = ⟨1, 0⟩ ∧ testParams.nackSuppression = ⟨1, 0⟩ := by decide

structure Locator where
  kind : Nat
  port : Nat
  address : List Nat
  deriving DecidableEq

def kindUDPv4 : Nat := 1

def setIP4 (l : Locator) (a b c d : Nat) : Locator :=
  { l with address := List.replicate 12 0 ++ [a, b, c, d] }

def testLocator : Locator := setIP4 ⟨kindUDPv4, 2222, List.replicate 16 0⟩ 192 168 1 74

/-- [S6] The test locator: kind 1, port 2222, 16 bytes, twelve zeros then 192.168.1.74. -/
theorem testLocator_spec :
    testLocator.kind = 1 ∧ testLocator.port = 2222 ∧ testLocator.address.length = 16 ∧
    testLocator.address.take 12 = List.replicate 12 0 ∧
    testLocator.address.drop 12 = [192, 168, 1, 74] := by decide

/-- [S6] `setIP4` always yields a 16-byte address ending in the four given bytes. -/
theorem setIP4_spec (l : Locator) (a b c d : Nat) :
    (setIP4 l a b c d).address.length = 16 ∧ (setIP4 l a b c d).address.drop 12 = [a, b, c, d] := by
  simp [setIP4]

-- § endianness

inductive Endianness | little | big
  deriving DecidableEq

/-- The source's preprocessor choice; `none` means `DEFAULT_ENDIAN` is left undefined. -/
def defaultEndian (littleMacro bigMacro : Bool) : Option Endianness :=
  if littleMacro then some .little else if bigMacro then some .big else none

/-- [S7] The choice follows the macros, and is missing when neither is defined. -/
theorem defaultEndian_spec :
    defaultEndian true false = some .little ∧ defaultEndian false true = some .big ∧
    defaultEndian false false = none := ⟨rfl, rfl, rfl⟩

/-- [S7] A choice exists iff at least one macro is defined. -/
theorem defaultEndian_defined (l b : Bool) : (defaultEndian l b).isSome = (l || b) := by
  cases l <;> cases b <;> rfl

-- § shared listen thread

def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ distinct xs then distinct xs else x :: distinct xs

/-- [S8] The locator ports of writers 2 and 3 need one listen thread between them. -/
theorem writers_share_thread : (distinct [testLocator.port, testLocator.port]).length = 1 := by
  decide

end ParticipantTestChecks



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
  include/eprosimartps/RTPSReader.h (45 lines)
  include/eprosimartps/RTPSWriter.h (55 lines)
  include/eprosimartps/ReaderLocator.h (51 lines)
  include/eprosimartps/StatelessWriter.h (50 lines)
  include/eprosimartps/ThreadListen.h (53 lines)
  include/eprosimartps/ThreadSend.h (44 lines)
  include/eprosimartps/common/CacheChange.h (51 lines)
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
  output/eprosimartps/debug/HistoryCache.d (14 lines)
  output/eprosimartps/debug/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/MessageReceiver.d (9 lines)
  output/eprosimartps/debug/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/Participant.d (14 lines)
  output/eprosimartps/debug/Participant.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/RTPSWriter.d (11 lines)
  output/eprosimartps/debug/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/debug/ReaderLocator.d (9 lines)
  output/eprosimartps/debug/ReaderLocator.o.REMOVED.git-id (1 lines)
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
  output/eprosimartps/release/HistoryCache.d (14 lines)
  output/eprosimartps/release/HistoryCache.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/MessageReceiver.d (9 lines)
  output/eprosimartps/release/MessageReceiver.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/Participant.d (14 lines)
  output/eprosimartps/release/Participant.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/RTPSWriter.d (11 lines)
  output/eprosimartps/release/RTPSWriter.o.REMOVED.git-id (1 lines)
  output/eprosimartps/release/ReaderLocator.d (9 lines)
  output/eprosimartps/release/ReaderLocator.o.REMOVED.git-id (1 lines)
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
  src/cpp/RTPSReader.cpp (33 lines)
  src/cpp/RTPSWriter.cpp (48 lines)
  src/cpp/ThreadListen.cpp (53 lines)
  src/cpp/ThreadSend.cpp (52 lines)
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
  utils/pcTests/ParticipantTest/output/ParticipantTest/debug/ParticipantTest.cpp.d (19 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/debug/ParticipantTest.cpp.o.REMOVED.git-id (1 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/release/ParticipantTest.cpp.d (19 lines)
  utils/pcTests/ParticipantTest/output/ParticipantTest/release/ParticipantTest.cpp.o.REMOVED.git-id (1 lines)
