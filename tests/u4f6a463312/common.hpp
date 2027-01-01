// Unit u4f6a463312: shared helpers for the per-definition tests (one .cpp per port row).
// Reuses the writer / message builders of unit u8eae1d3b63 and adds what this unit's sentences need.
#pragma once
#include "u8eae1d3b63/common.hpp"

namespace uf {
using namespace ub;

/// The DATA submessage a stateless writer sent, decoded from the finished message. This DATA layout carries
/// no writerSN on the wire, so a test change carries its sequence number as a one-octet payload (chgp).
struct SentData {
    octet id = 0, flags = 0;
    std::array<octet, 4> readerId{}, writerId{};
    int64_t seq = -1;  ///< the payload octet, or -1 when the message has no payload
};
inline CacheChange_t chgp(int64_t v) { CacheChange_t c = chg(v); c.data = {static_cast<octet>(v)}; return c; }
inline SentData decodeData(const Bytes& b) {
    SentData d;
    const size_t s = RTPSMESSAGE_HEADER_SIZE;  // the submessage follows the 20-octet header
    d.id = b[s];
    d.flags = b[s + 1];
    for (int i = 0; i < 4; ++i) { d.readerId[i] = b[s + 8 + i]; d.writerId[i] = b[s + 12 + i]; }
    if (b.size() > s + 16) d.seq = b.back();
    return d;
}
}  // namespace uf
