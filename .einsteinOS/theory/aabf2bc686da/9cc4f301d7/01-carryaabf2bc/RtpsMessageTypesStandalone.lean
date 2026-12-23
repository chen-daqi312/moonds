-- RtpsMessageTypes standalone: submessage codes are pairwise distinct
inductive K | PAD|ACKNACK|HEARTBEAT|GAP|INFO_TS|INFO_SRC|INFO_REPLY_IP4
            |INFO_DST|INFO_REPLY|NACK_FRAG|HEARTBEAT_FRAG|DATA|DATA_FRAG
  deriving DecidableEq
def code : K→Nat
  | .PAD=>0x01| .ACKNACK=>0x06| .HEARTBEAT=>0x07| .GAP=>0x08| .INFO_TS=>0x09
  | .INFO_SRC=>0x0c| .INFO_REPLY_IP4=>0x0d| .INFO_DST=>0x0e| .INFO_REPLY=>0x0f
  | .NACK_FRAG=>0x12| .HEARTBEAT_FRAG=>0x13| .DATA=>0x15| .DATA_FRAG=>0x16
def ofCode : Nat→Option K
  | 0x01=>some .PAD| 0x06=>some .ACKNACK| 0x07=>some .HEARTBEAT| 0x08=>some .GAP
  | 0x09=>some .INFO_TS| 0x0c=>some .INFO_SRC| 0x0d=>some .INFO_REPLY_IP4
  | 0x0e=>some .INFO_DST| 0x0f=>some .INFO_REPLY| 0x12=>some .NACK_FRAG
  | 0x13=>some .HEARTBEAT_FRAG| 0x15=>some .DATA| 0x16=>some .DATA_FRAG| _=>none
/-- The 13 codes are pairwise distinct: decoding a kind's code gives back that kind. -/
theorem ofCode_code (k:K) : ofCode (code k) = some k := by cases k <;> rfl
/-- Therefore the codes are injective. -/
theorem code_injective (a b:K) (h:code a=code b) : a=b := by
  have := congrArg ofCode h; rw [ofCode_code, ofCode_code] at this; exact Option.some.inj this