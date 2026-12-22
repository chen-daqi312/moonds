-- GapSubmessageSerialization standalone: body length formula
/-- readerId(4)+writerId(4)+gapStart(8)+snSetBase(12)+4·words = 28+4·words. -/
theorem gapBody_len (w:Nat) : 4 + 4 + 8 + 12 + 4*w = 28 + 4*w := by omega