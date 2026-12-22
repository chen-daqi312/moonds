-- MessageReceiverInterface standalone: short wraps at 32768
def toShort (n:Nat):Int := if n%65536<32768 then (n%65536:Nat) else (n%65536:Nat)-65536
/-- A length survives the short parameter exactly when it is at most 32767. -/
theorem short_exact_iff (n:Nat) (h:n<65536) : toShort n = n ↔ n ≤ 32767 := by
  unfold toShort; rw [Nat.mod_eq_of_lt h]; split <;> omega
/-- Every short value lies between −32768 and 32767. -/
theorem toShort_range (n:Nat) : -32768 ≤ toShort n ∧ toShort n ≤ 32767 := by
  unfold toShort; have := Nat.mod_lt n (show 65536>0 by decide); split <;> omega