// moonds — cache changes and the writer's history cache (clean-room; RTPS 2.1 §8.2/§8.4,
// HistoryCache behaviour from .einsteinOS/theory.md, history_cache).
#pragma once
#include <array>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "moonds/rtps/MessageReceiver.hpp"
#include "moonds/rtps/rtps_messages.hpp"

namespace moonds {
namespace rtps {

inline bool operator==(const EntityId_t& a, const EntityId_t& b) { return a.value == b.value; }
inline bool operator!=(const EntityId_t& a, const EntityId_t& b) { return !(a == b); }

/// A GUID is a 12-octet prefix and a 4-octet entity id.
struct GUID_t {
    GuidPrefix_t guidPrefix;
    EntityId_t entityId;
};
inline bool operator==(const GUID_t& a, const GUID_t& b) {
    return a.guidPrefix == b.guidPrefix && a.entityId == b.entityId;
}

/// A sequence number is the signed 64-bit value high * 2^32 + low.
inline int64_t toInt64(const SequenceNumber_t& s) {
    return static_cast<int64_t>((static_cast<uint64_t>(static_cast<uint32_t>(s.high)) << 32) | s.low);
}
inline SequenceNumber_t fromInt64(int64_t v) {
    SequenceNumber_t s;
    s.high = static_cast<int32_t>(static_cast<uint64_t>(v) >> 32);
    s.low = static_cast<uint32_t>(static_cast<uint64_t>(v) & 0xFFFFFFFFu);
    return s;
}
inline bool operator==(const SequenceNumber_t& a, const SequenceNumber_t& b) { return a.high == b.high && a.low == b.low; }
inline bool operator!=(const SequenceNumber_t& a, const SequenceNumber_t& b) { return !(a == b); }
inline bool operator<(const SequenceNumber_t& a, const SequenceNumber_t& b) { return toInt64(a) < toInt64(b); }

inline bool operator==(const Locator_t& a, const Locator_t& b) {
    return a.kind == b.kind && a.port == b.port && a.address == b.address;
}
inline bool operator!=(const Locator_t& a, const Locator_t& b) { return !(a == b); }

using InstanceHandle_t = std::array<octet, 16>;

enum ChangeKind_t : octet { ALIVE = 0, NOT_ALIVE_DISPOSED = 1, NOT_ALIVE_UNREGISTERED = 2 };

/// One change to a data-object: its kind, writer, instance, sequence number and payload.
struct CacheChange_t {
    ChangeKind_t kind = ALIVE;
    GUID_t writerGUID;
    InstanceHandle_t instanceHandle{};
    SequenceNumber_t sequenceNumber;
    std::vector<octet> data;
};

}  // namespace rtps
}  // namespace moonds
