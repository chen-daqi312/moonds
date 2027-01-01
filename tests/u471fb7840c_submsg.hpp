// moonds — unit u471fb7840c: fixtures for the AckNack / Gap / Heartbeat builder tests.
#pragma once
#include "u471fb7840c_check.hpp"
namespace u471f {
inline SequenceNumberSet_t snset(int words) {
    SequenceNumberSet_t s; s.base.high = 0; s.base.low = 7; s.numBits = 32u * words;
    for (int i = 0; i < words; ++i) s.bitmap.push_back(0x80000000u >> i);
    return s;
}
inline void ids(EntityId_t& r, EntityId_t& w) { r = EntityId_t(0, 0, 1, 0xC7); w = EntityId_t(0, 0, 1, 0xC2); }
}  // namespace u471f
