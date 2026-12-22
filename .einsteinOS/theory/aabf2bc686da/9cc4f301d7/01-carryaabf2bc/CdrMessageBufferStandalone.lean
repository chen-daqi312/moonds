-- CdrMessageBuffer standalone: big-endian u16 round-trips
-- (space before ( required; match-with syntax to avoid def | parser ambiguity)
def u16b (x:Nat):List Nat:=[x/256%256,x%256]
def dU16 (l:List Nat):Nat:=match l with|[a,b]=>a*256+b|_=>0
/-- Big-endian 16-bit encodes the most significant byte first; decoding recovers the value. -/
theorem u16_big_roundtrip (x:Nat) (h:x<65536):dU16 (u16b x)=x:=by simp[u16b,dU16];omega