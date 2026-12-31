// Unit uaeab11ae8e: shared helpers for the per-definition tests (one .cpp per port row).
#pragma once
#include <cstdio>
#include <mutex>
#include <vector>

#include "moonds/rtps/rtps_all.hpp"

namespace ua {
using namespace moonds::rtps;

inline int& fails() { static int n = 0; return n; }
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++ua::fails(); } } while (0)
inline int done(const char* name) {
    std::printf("%s: %s\n", name, fails() ? "FAILED" : "ok");
    return fails() ? 1 : 0;
}

inline SequenceNumber_t sn(int64_t v) { return fromInt64(v); }
inline CacheChange_t chg(int64_t v) { CacheChange_t c; c.sequenceNumber = sn(v); return c; }
inline Locator_t loc(uint32_t port) { Locator_t l; l.port = port; return l; }
inline GUID_t mkguid() {
    GUID_t g;
    g.guidPrefix.value[0] = 7;
    g.entityId = EntityId_t(0, 0, 1, 3);
    return g;
}

/// What a writer's transport saw: the destination port and the finished message bytes.
struct Sent { uint32_t port; std::vector<octet> buf; };
inline StatelessWriter* makeWriter(std::size_t depth, std::vector<Sent>& out) {
    StatelessWriter* w = new StatelessWriter(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, depth);
    w->send_fn = [&out](const Locator_t& l, const CDRMessage_t& m) { out.push_back({l.port, m.buffer}); return true; };
    return w;
}
}  // namespace ua
