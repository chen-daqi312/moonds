// Unit p31b375833d: shared helpers for the per-definition tests (one .cpp per port row).
#pragma once
#include <chrono>
#include <cstdio>
#include <functional>
#include <memory>
#include <thread>

#include "moonds/rtps/rtps_all.hpp"

namespace p31b {
using namespace moonds::rtps;

inline int& fails() { static int n = 0; return n; }
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++p31b::fails(); } } while (0)
inline int done(const char* name) {
    std::printf("%s: %s\n", name, fails() ? "FAILED" : "ok");
    return fails() ? 1 : 0;
}

/// A GUID under prefix `p` whose entityKind (RTPS 2.1 §9.3.1.2) is `kind`: 0x02/0x03 writer, 0x04/0x07 reader.
inline GUID_t guid(octet p, octet key, octet kind) {
    GUID_t g;
    g.guidPrefix.value[0] = p;
    g.entityId.value[2] = key;
    g.entityId.value[3] = kind;
    return g;
}
inline Locator_t loopback(uint32_t port) {
    Locator_t l; l.port = port;
    l.address[12] = 127; l.address[15] = 1;
    return l;
}
inline std::unique_ptr<RTPSWriter> makeWriter(octet key) {
    return std::unique_ptr<RTPSWriter>(new RTPSWriter(guid(1, key, 0x02), NO_KEY, BEST_EFFORT, STATELESS, {}, {}, true, 8));
}
inline std::unique_ptr<RTPSReader> makeReader(octet key) {
    return std::unique_ptr<RTPSReader>(new RTPSReader(guid(1, key, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {}, {}, false, 8));
}
/// Polls `pred` for up to two seconds.
inline bool eventually(const std::function<bool()>& pred) {
    for (int i = 0; i < 200; ++i) {
        if (pred()) return true;
        std::this_thread::sleep_for(std::chrono::milliseconds(10));
    }
    return pred();
}
}  // namespace p31b
