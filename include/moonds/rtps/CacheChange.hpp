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

/// A bounded, insertion-ordered log of changes with tracked min/max sequence numbers.
class HistoryCache {
public:
    explicit HistoryCache(std::size_t cap) : cap_(cap) { changes_.reserve(cap); }

    /// Appends when there is room and records the new maximum; full → false, unchanged.
    bool add_change(const CacheChange_t& c) {
        if (changes_.size() >= cap_) return false;
        changes_.push_back(c);
        maxSeqNum_ = c.sequenceNumber;
        if (changes_.size() == 1) minSeqNum_ = c.sequenceNumber;
        return true;
    }
    /// Copies the first change with this sequence number; absent → false.
    bool get_change(const SequenceNumber_t& sn, CacheChange_t& out) const {
        for (const CacheChange_t& c : changes_)
            if (c.sequenceNumber == sn) { out = c; return true; }
        return false;
    }
    /// Erases the first change with this sequence number and rescans min/max; absent → false.
    bool remove_change(const SequenceNumber_t& sn) {
        for (auto it = changes_.begin(); it != changes_.end(); ++it) {
            if (it->sequenceNumber == sn) {
                changes_.erase(it);
                updateMaxMinSeqNum();
                return true;
            }
        }
        return false;
    }
    const std::vector<CacheChange_t>& changes() const { return changes_; }
    std::size_t capacity() const { return cap_; }
    SequenceNumber_t get_seq_num_min() const { return minSeqNum_; }
    SequenceNumber_t get_seq_num_max() const { return maxSeqNum_; }

private:
    void updateMaxMinSeqNum() {
        if (changes_.empty()) { minSeqNum_ = SequenceNumber_t{}; maxSeqNum_ = SequenceNumber_t{}; return; }
        minSeqNum_ = maxSeqNum_ = changes_[0].sequenceNumber;
        for (const CacheChange_t& c : changes_) {
            if (c.sequenceNumber < minSeqNum_) minSeqNum_ = c.sequenceNumber;
            if (maxSeqNum_ < c.sequenceNumber) maxSeqNum_ = c.sequenceNumber;
        }
    }
    std::size_t cap_;
    std::vector<CacheChange_t> changes_;
    SequenceNumber_t minSeqNum_;
    SequenceNumber_t maxSeqNum_;
};

}  // namespace rtps
}  // namespace moonds
