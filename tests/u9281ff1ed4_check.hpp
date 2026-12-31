// moonds — unit u9281ff1ed4 test helpers: a CHECK macro and wire-byte helpers.
#pragma once
#include <cstdio>
#include <cstdlib>
#include "moonds/rtps/CDRMessage.hpp"
#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/rtps_messages.hpp"

static int u9281_failures = 0;
#define CHECK(cond)                                                                \
    do {                                                                           \
        if (!(cond)) { std::printf("FAIL %s:%d %s\n", __FILE__, __LINE__, #cond); ++u9281_failures; } \
    } while (0)
#define U9281_DONE() return u9281_failures == 0 ? 0 : 1

namespace u9281 {
using namespace moonds::rtps;
inline GuidPrefix_t prefix() { GuidPrefix_t g; for (int i = 0; i < 12; ++i) g.value[i] = static_cast<octet>(i + 1); return g; }
inline uint16_t be16(const CDRMessage_t& m, size_t at) { return static_cast<uint16_t>((m.buffer[at] << 8) | m.buffer[at + 1]); }
}  // namespace u9281
