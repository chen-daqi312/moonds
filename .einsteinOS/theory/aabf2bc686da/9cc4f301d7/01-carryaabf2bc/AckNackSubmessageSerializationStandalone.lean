-- AckNackSubmessageSerialization standalone: body length formula
/-- readerId(4)+writerId(4)+snSetBase(12)+4·words+count(4) = 24+4·words. -/
theorem ackBody_len (w:Nat) : 4 + 4 + 12 + 4*w + 4 = 24 + 4*w := by omega