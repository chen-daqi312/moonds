// Unit u8eae1d3b63: shared helpers for the per-definition tests (one .cpp per port row).
#pragma once
#include <cstdio>
#include <vector>

#include "moonds/rtps/rtps_all.hpp"
#include "moonds/rtps_error_codes.h"

namespace ub {
using namespace moonds::rtps;

inline int& fails() { static int n = 0; return n; }
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++ub::fails(); } } while (0)
inline int done(const char* name) {
    std::printf("%s: %s\n", name, fails() ? "FAILED" : "ok");
    return fails() ? 1 : 0;
}

inline SequenceNumber_t sn(int64_t v) { return fromInt64(v); }
inline CacheChange_t chg(int64_t v) { CacheChange_t c; c.sequenceNumber = sn(v); return c; }
inline int64_t val(const SequenceNumber_t& s) { return toInt64(s); }
inline Locator_t loc(uint32_t port) { Locator_t l; l.port = port; l.address[15] = 1; return l; }
inline GUID_t guid(octet n, octet kind) {
    GUID_t g;
    g.guidPrefix.value[0] = 7;
    g.entityId.value[2] = n;
    g.entityId.value[3] = kind;
    return g;
}
inline GuidPrefix_t me() { GuidPrefix_t p; p.value[0] = 7; return p; }

/// A stateless writer whose transport records what it was asked to send.
struct Sent { uint32_t port; std::vector<octet> buf; };
inline StatelessWriter* makeWriter(std::size_t depth, std::vector<Sent>& out) {
    StatelessWriter* w = new StatelessWriter(guid(1, 0x03), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, depth);
    w->send_fn = [&out](const Locator_t& l, const CDRMessage_t& m) { out.push_back({l.port, m.buffer}); return true; };
    return w;
}

// ---- RTPS message building (MessageReceiverInterpreterState tests) ----
using Bytes = std::vector<octet>;
inline Bytes cat(Bytes a, const Bytes& b) { a.insert(a.end(), b.begin(), b.end()); return a; }
/// A header with the given source prefix first octet; prefix octets are p0, p0+1, ...
inline Bytes header(octet p0 = 40, octet maj = 2, octet min = 1, octet v0 = 1, octet v1 = 2) {
    Bytes h = {'R', 'T', 'P', 'S', maj, min, v0, v1};
    for (int i = 0; i < 12; ++i) h.push_back(static_cast<octet>(p0 + i));
    return h;
}
/// One little-endian submessage (flags bit 0 set).
inline Bytes submsg(octet id, octet flags, const Bytes& body) {
    Bytes s = {id, static_cast<octet>(flags | 1u), static_cast<octet>(body.size() & 0xFF), static_cast<octet>(body.size() >> 8)};
    return cat(s, body);
}
inline Bytes infoDst(octet p0) { Bytes b; for (int i = 0; i < 12; ++i) b.push_back(static_cast<octet>(p0 == 0 ? 0 : p0 + i)); return submsg(SUBMSG_INFO_DST, 0, b); }
inline Bytes infoSrc(octet p0, octet maj, octet min, octet v0, octet v1) {
    Bytes b = {0, 0, 0, 0, maj, min, v0, v1};
    for (int i = 0; i < 12; ++i) b.push_back(static_cast<octet>(p0 + i));
    return submsg(SUBMSG_INFO_SRC, 0, b);
}
inline Bytes infoTs(uint32_t sec) { return submsg(SUBMSG_INFO_TS, 0, Bytes{octet(sec), octet(sec >> 8), octet(sec >> 16), octet(sec >> 24), 0, 0, 0, 0}); }
inline Bytes infoTsInvalid() { return submsg(SUBMSG_INFO_TS, 2, Bytes()); }
inline Bytes locBytes(uint32_t port) {
    Bytes b = {1, 0, 0, 0, octet(port), octet(port >> 8), octet(port >> 16), octet(port >> 24)};
    for (int i = 0; i < 16; ++i) b.push_back(i == 15 ? 1 : 0);
    return b;
}
inline Bytes infoReply(const std::vector<uint32_t>& uni, const std::vector<uint32_t>* multi = nullptr) {
    Bytes b = {octet(uni.size()), 0, 0, 0};
    for (uint32_t p : uni) b = cat(b, locBytes(p));
    if (multi) { b = cat(b, Bytes{octet(multi->size()), 0, 0, 0}); for (uint32_t p : *multi) b = cat(b, locBytes(p)); }
    return submsg(SUBMSG_INFO_REPLY, multi ? 2 : 0, b);
}
inline Bytes pad() { return submsg(SUBMSG_PAD, 0, Bytes()); }
inline Bytes user(octet id) { return submsg(id, 0, Bytes()); }
inline bool feed(MessageReceiver& r, const Bytes& m, const GuidPrefix_t& who = me()) {
    octet addr[16] = {0};
    return r.processMsg(who, addr, m.data(), static_cast<short>(m.size()));
}
}  // namespace ub
