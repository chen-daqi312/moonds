-- HeartbeatSubmessageSerialization standalone: body length is 28
/-- readerId(4)+writerId(4)+firstSN(8)+lastSN(8)+count(4) = 28. -/
theorem hbBody_28 : 4 + 4 + 8 + 8 + 4 = 28 := by omega