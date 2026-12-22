-- DataSubmessageSerialization standalone: extra flags are always zero
inductive E|big|little
def u16:E→Nat→List Nat|.big,x=>[x/256%256,x%256]|.little,x=>[x%256,x/256%256]
/-- The extra-flags field is a zero ushort in either byte order. -/
theorem extra_flags_zero (e:E) : u16 e 0 = [0,0] := by cases e <;> rfl