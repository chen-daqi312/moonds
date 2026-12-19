/-!
# MODULE: rtps_submessage_kind
SOURCES: include/eprosimartps/rtps_messages.h
Formalises the `SubmessageKind` enumeration: the thirteen RTPS submessage
identifiers and their one-byte wire codes.  Proves code injectivity
(no two kinds share a byte), that every code is nonzero, and that the
smallest is PAD = 0x01 and the largest is DATA_FRAG = 0x16.

## Source semantics
- Thirteen distinct submessage kinds, each with a fixed one-byte wire code.
- Codes are non-zero; the smallest is PAD = 0x01, the largest DATA_FRAG = 0x16.
- DATA (0x15) carries user payload; HEARTBEAT (0x07) encodes liveliness.
- ACKNACK (0x06) carries cumulative acknowledgement; GAP (0x08) marks gaps.
- The code function is injective: distinct kinds map to distinct bytes.

## Form template identifiers
- SubmessageKind → SubmessageKind
- PAD            → SubmessageKind.PAD
- ACKNACK        → SubmessageKind.ACKNACK
- HEARTBEAT      → SubmessageKind.HEARTBEAT
- GAP            → SubmessageKind.GAP
- INFO_TS        → SubmessageKind.INFO_TS
- INFO_SRC       → SubmessageKind.INFO_SRC
- INFO_REPLY_IP4 → SubmessageKind.INFO_REPLY_IP4
- INFO_DST       → SubmessageKind.INFO_DST
- INFO_REPLY     → SubmessageKind.INFO_REPLY
- NACK_FRAG      → SubmessageKind.NACK_FRAG
- HEARTBEAT_FRAG → SubmessageKind.HEARTBEAT_FRAG
- DATA           → SubmessageKind.DATA
- DATA_FRAG      → SubmessageKind.DATA_FRAG
- submessageId   → SubmsgHeader.submessageId
-/

namespace EinsteinOS.Rtps

-- § Type definition

/-- Lean 4 counterpart of the C++ `SubmessageKind` enumeration.
    Each constructor names one RTPS submessage type as listed in the source. -/
inductive SubmessageKind where
  | PAD            -- 0x01
  | ACKNACK        -- 0x06
  | HEARTBEAT      -- 0x07
  | GAP            -- 0x08
  | INFO_TS        -- 0x09
  | INFO_SRC       -- 0x0c
  | INFO_REPLY_IP4 -- 0x0d
  | INFO_DST       -- 0x0e
  | INFO_REPLY     -- 0x0f
  | NACK_FRAG      -- 0x12
  | HEARTBEAT_FRAG -- 0x13
  | DATA           -- 0x15
  | DATA_FRAG      -- 0x16
  deriving DecidableEq, Repr, BEq

-- § Wire codes

/-- Wire encoding: each kind maps to its RTPS-specified byte code. -/
def SubmessageKind.code : SubmessageKind → UInt8
  | .PAD            => 0x01
  | .ACKNACK        => 0x06
  | .HEARTBEAT      => 0x07
  | .GAP            => 0x08
  | .INFO_TS        => 0x09
  | .INFO_SRC       => 0x0c
  | .INFO_REPLY_IP4 => 0x0d
  | .INFO_DST       => 0x0e
  | .INFO_REPLY     => 0x0f
  | .NACK_FRAG      => 0x12
  | .HEARTBEAT_FRAG => 0x13
  | .DATA           => 0x15
  | .DATA_FRAG      => 0x16

-- § Per-kind code theorems (one theorem per C++ enum line)

/-- PAD submessage wire code is 0x01. -/
theorem pad_code_eq : SubmessageKind.PAD.code = 0x01 := by decide

/-- ACKNACK submessage wire code is 0x06. -/
theorem acknack_code_eq : SubmessageKind.ACKNACK.code = 0x06 := by decide

/-- HEARTBEAT submessage wire code is 0x07. -/
theorem heartbeat_code_eq : SubmessageKind.HEARTBEAT.code = 0x07 := by decide

/-- GAP submessage wire code is 0x08. -/
theorem gap_code_eq : SubmessageKind.GAP.code = 0x08 := by decide

/-- INFO_TS submessage wire code is 0x09. -/
theorem info_ts_code_eq : SubmessageKind.INFO_TS.code = 0x09 := by decide

/-- INFO_SRC submessage wire code is 0x0c. -/
theorem info_src_code_eq : SubmessageKind.INFO_SRC.code = 0x0c := by decide

/-- INFO_REPLY_IP4 submessage wire code is 0x0d. -/
theorem info_reply_ip4_code_eq : SubmessageKind.INFO_REPLY_IP4.code = 0x0d := by decide

/-- INFO_DST submessage wire code is 0x0e. -/
theorem info_dst_code_eq : SubmessageKind.INFO_DST.code = 0x0e := by decide

/-- INFO_REPLY submessage wire code is 0x0f. -/
theorem info_reply_code_eq : SubmessageKind.INFO_REPLY.code = 0x0f := by decide

/-- NACK_FRAG submessage wire code is 0x12. -/
theorem nack_frag_code_eq : SubmessageKind.NACK_FRAG.code = 0x12 := by decide

/-- HEARTBEAT_FRAG submessage wire code is 0x13. -/
theorem heartbeat_frag_code_eq : SubmessageKind.HEARTBEAT_FRAG.code = 0x13 := by decide

/-- DATA submessage wire code is 0x15. -/
theorem data_code_eq : SubmessageKind.DATA.code = 0x15 := by decide

/-- DATA_FRAG submessage wire code is 0x16. -/
theorem data_frag_code_eq : SubmessageKind.DATA_FRAG.code = 0x16 := by decide

-- § Code-range properties

/-- Every submessage code is nonzero: PAD = 0x01 is the smallest. -/
theorem code_nonzero (k : SubmessageKind) : k.code ≠ 0 := by
  cases k <;> decide

/-- Every submessage code is at least 0x01 (PAD is the minimum). -/
theorem code_ge_pad (k : SubmessageKind) : 0x01 ≤ k.code.toNat := by
  cases k <;> decide

/-- Every submessage code is at most 0x16 (DATA_FRAG is the maximum). -/
theorem code_le_data_frag (k : SubmessageKind) : k.code.toNat ≤ 0x16 := by
  cases k <;> decide

/-- All codes fit in a single byte (< 256). -/
theorem code_lt_256 (k : SubmessageKind) : k.code.toNat < 256 := by
  cases k <;> decide

-- § Injectivity

/-- The wire encoding is injective: distinct kinds have distinct codes.
    This is the key safety property: a receiver can unambiguously identify
    the submessage type from the first byte. -/
theorem code_injective : Function.Injective SubmessageKind.code := by
  intro a b h
  cases a <;> cases b <;>
    first | rfl |
    (simp only [SubmessageKind.code] at h; exact absurd h (by decide))

/-- Contrapositive: if two kinds differ, their codes differ. -/
theorem code_ne_of_ne {a b : SubmessageKind} (h : a ≠ b) :
    a.code ≠ b.code :=
  fun heq => h (code_injective heq)

-- § Selected semantic relationships

/-- DATA and DATA_FRAG have adjacent codes (differ by 1). -/
theorem data_frag_code_succ_data :
    SubmessageKind.DATA_FRAG.code.toNat =
    SubmessageKind.DATA.code.toNat + 1 := by decide

/-- HEARTBEAT and HEARTBEAT_FRAG are distinct kinds
    (fragmented heartbeat has a different code). -/
theorem heartbeat_ne_heartbeat_frag :
    SubmessageKind.HEARTBEAT ≠ SubmessageKind.HEARTBEAT_FRAG := by
  decide

/-- ACKNACK comes before HEARTBEAT in code order. -/
theorem acknack_code_lt_heartbeat_code :
    SubmessageKind.ACKNACK.code.toNat <
    SubmessageKind.HEARTBEAT.code.toNat := by decide

end EinsteinOS.Rtps
