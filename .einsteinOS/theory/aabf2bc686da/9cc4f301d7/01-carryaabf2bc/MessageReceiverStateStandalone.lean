-- MessageReceiverState standalone: "RTPS" magic check
def magic := ['R'.toNat,'T'.toNat,'P'.toNat,'S'.toNat]
def magicOk (b:List Nat):Bool := b.take 4 == magic
/-- 'R','T','P','S' are octets 82,84,80,83. -/
theorem rtpsMagic_values : magic = [82,84,80,83] := by decide
/-- A buffer shorter than 4 octets is rejected. -/
theorem magic_short (b:List Nat) (h:b.length<4) : magicOk b = false := by
  cases hq : magicOk b
  · rfl
  · exfalso; have := congrArg List.length (beq_iff_eq.mp hq); simp [magic] at this; omega
/-- A buffer starting with "RTPS" passes. -/
theorem magic_ok_prefix (t:List Nat) : magicOk (magic++t) = true := by
  simp [magicOk, magic]