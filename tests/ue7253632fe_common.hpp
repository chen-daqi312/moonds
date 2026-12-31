// Unit ue7253632fe — shared helpers: the theory's encoding primitives over real octets.
#pragma once
#include <vector>
#include "check.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
using namespace moonds::rtps;
using C = CDRMessageCreator;
using B = std::vector<octet>;
static B cat(B a, const B& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
static B be16(uint32_t n) { return B{octet(n >> 8), octet(n)}; }
static B be32(uint32_t v) { return B{octet(v >> 24), octet(v >> 16), octet(v >> 8), octet(v)}; }
static B encSN(const SequenceNumber_t& s) { return cat(be32(uint32_t(s.high)), be32(s.low)); }
static B ent(const EntityId_t& e) { return B(e.value.begin(), e.value.end()); }
static B bv(const CDRMessage_t& m) { return B(m.buffer.begin(), m.buffer.begin() + m.w_pos); }
// The set's bitmap tail: numBits (4) then the bitmap words (the octets after the 8-octet base).
static B snTail(const SequenceNumberSet_t& s) {
    B t = be32(s.numBits);
    for (uint32_t w : s.bitmap) t = cat(t, be32(w));
    return t;
}
static B encSNSet(const SequenceNumberSet_t& s) { return cat(encSN(s.base), snTail(s)); }
// rtpsHeader pfx = "RTPS" ++ version 2.1 ++ vendor 0.0 ++ prefix
static B rtpsHeader(const GuidPrefix_t& p) {
    return cat(B{82, 84, 80, 83, 2, 1, 0, 0}, B(p.value.begin(), p.value.end()));
}
static GuidPrefix_t prefix12() {
    GuidPrefix_t p; for (int i = 0; i < 12; ++i) p.value[i] = octet(0xA0 + i); return p;
}
