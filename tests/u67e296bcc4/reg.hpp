// Unit u67e296bcc4: shared helpers for the ParticipantEntityRegistry sentence tests.
#pragma once
#include <memory>
#include <set>

#include "check.hpp"
#include "moonds/rtps/rtps_all.hpp"

namespace reg {
using namespace moonds::rtps;

inline GuidPrefix_t prefix() { GuidPrefix_t p; p.value[0] = 7; return p; }
inline Locator_t udp(uint32_t port) {
    Locator_t l; l.port = port;
    l.address[12] = 127; l.address[15] = 1;
    return l;
}
inline WriterParams params(const LocatorList_t& ucast = {}, const LocatorList_t& mcast = {}) {
    WriterParams p; p.unicastLocatorList = ucast; p.multicastLocatorList = mcast;
    return p;
}
inline GUID_t readerGuid(octet key) {
    GUID_t g; g.guidPrefix = prefix(); g.entityId.value[2] = key; g.entityId.value[3] = 0x04;
    return g;
}
inline std::unique_ptr<RTPSReader> makeReader(octet key) {
    return std::unique_ptr<RTPSReader>(
        new RTPSReader(readerGuid(key), NO_KEY, BEST_EFFORT, STATELESS, {}, {}, false, 4));
}
/// Number of listen threads on `loc`.
inline int threadsOn(const Participant& p, const Locator_t& loc) {
    int n = 0;
    for (const auto& t : p.listenThreads())
        for (const Locator_t& l : t->locList) if (l == loc) ++n;
    return n;
}
}  // namespace reg
