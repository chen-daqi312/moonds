// Unit uf25acd142f test harness: self-registering tests, no external framework.
#pragma once
#include <cstdio>
#include <functional>
#include <utility>
#include <vector>

#include "moonds/rtps/StatelessWriter.hpp"

inline int& uf_fails() { static int n = 0; return n; }
inline std::vector<std::pair<const char*, std::function<void()>>>& uf_tests() {
    static std::vector<std::pair<const char*, std::function<void()>>> v;
    return v;
}
struct UfReg { UfReg(const char* n, std::function<void()> f) { uf_tests().emplace_back(n, std::move(f)); } };
#define CHECK(c) do { if (!(c)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #c); ++uf_fails(); } } while (0)
#define UTEST(name) static void name(); static UfReg reg_##name(#name, name); static void name()

using namespace moonds::rtps;
inline SequenceNumber_t sn(int64_t v) { return fromInt64(v); }
inline CacheChange_t chg(int64_t v) { CacheChange_t c; c.sequenceNumber = sn(v); return c; }
inline Locator_t loc(uint32_t port) { Locator_t l; l.port = port; return l; }
inline GUID_t mkguid() { GUID_t g; g.guidPrefix.value[0] = 7; g.entityId = EntityId_t(0, 0, 1, 3); return g; }
