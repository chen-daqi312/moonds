// moonds — RTPS HistoryCache (clean-room; behaviour from .einsteinOS/theory.md, MODULE history_cache).
// A bounded, insertion-ordered log of CacheChange_t records backed by a pre-reserved std::vector,
// with linear lookup/removal and eagerly maintained min/max sequence numbers.
#pragma once
#include <cstddef>
#include <cstdint>
#include <vector>

#include "moonds/rtps/CacheChange.hpp"

namespace moonds {
namespace rtps {

/// "SeqNum := Int — high * 2^32 + low": the signed 64-bit value of a sequence number.
inline int64_t to_int64(const SequenceNumber_t& s) {
    return static_cast<int64_t>(static_cast<uint64_t>(static_cast<uint32_t>(s.high)) << 32 | s.low);
}
inline SequenceNumber_t make_seq_num(int64_t v) {
    SequenceNumber_t s;
    s.high = static_cast<int32_t>(v >> 32);
    s.low = static_cast<uint32_t>(v & 0xFFFFFFFFu);
    return s;
}
inline bool seq_eq(const SequenceNumber_t& a, const SequenceNumber_t& b) { return a.high == b.high && a.low == b.low; }
inline bool seq_lt(const SequenceNumber_t& a, const SequenceNumber_t& b) { return to_int64(a) < to_int64(b); }
inline bool seq_gt(const SequenceNumber_t& a, const SequenceNumber_t& b) { return to_int64(a) > to_int64(b); }

/// "structure Change where seqNum : SeqNum": CacheChange_t (CacheChange.hpp) carries the sequence number
/// that identifies the change, plus its kind, writer, instance and payload.

/// Capacity reserved when no capacity is given.
constexpr std::size_t HISTORYCACHE_DEFAULT_CAPACITY = 50;

class RTPSWriter;

/// "structure Cache where log, cap, minS, maxS".
class HistoryCache {
public:
    /// "capacity (pre-reserved) → cap": reserves cap slots; the log starts empty.
    explicit HistoryCache(std::size_t cap = HISTORYCACHE_DEFAULT_CAPACITY, RTPSWriter* writer = nullptr);
    virtual ~HistoryCache();

    std::size_t get_capacity() const { return capacity; }
    /// Sets the capacity and reserves room for it (the writer's init: "reserves room for the history size").
    /// Stored changes are kept; a capacity below the current size only stops further insertion.
    void reserve_capacity(std::size_t cap);

    /// "get_seq_num_min / get_seq_num_max are pure projections of the tracked fields."
    SequenceNumber_t get_seq_num_min();
    SequenceNumber_t get_seq_num_max();

    /// "add_change appends and sets maxSeqNum = a_change.sequenceNumber when size < capacity;
    /// it returns false (and does not modify the cache) when size == capacity."
    /// A change whose sequence number is already stored is refused the same way (unique sequence numbers).
    bool add_change(CacheChange_t a_change);

    /// "get_change performs a linear scan and copies the first entry whose sequenceNumber == seqNum
    /// into the out-parameter; returns false if absent."
    bool get_change(SequenceNumber_t seqNum, CacheChange_t* change) const;

    /// "remove_change(SequenceNumber_t) linearly scans, erases the first match, then calls
    /// updateMaxMinSeqNum; returns false if absent."
    bool remove_change(SequenceNumber_t seqnum);
    /// "remove_change(CacheChange_t) delegates to remove_change(SequenceNumber_t)."
    bool remove_change(CacheChange_t a_change);

    /// "updateMaxMinSeqNum rescans the entire list starting from changes[0]". On an empty list
    /// (listMinMax [] = none) it reads nothing and leaves minSeqNum/maxSeqNum as they were.
    void updateMaxMinSeqNum();

    /// HistoryCacheSequenceIndex minSeq / maxSeq: the least and greatest sequence numbers actually stored,
    /// recomputed on every call. An empty history has neither (returns false, outputs untouched); otherwise
    /// every stored number lies in [*lo, *hi], lo <= hi, and both bounds are stored (found by get_change).
    /// Either output may be null.
    bool get_seq_num_bounds(SequenceNumber_t* lo, SequenceNumber_t* hi) const;
    /// "changes (std::vector field) → log"
    std::vector<CacheChange_t> changes;
    /// The writer that owns this cache (null for a free-standing cache); a stateless writer is told of each added change.
    RTPSWriter* rtpswriter;

protected:
    std::size_t capacity;
    SequenceNumber_t minSeqNum;  ///< "minSeqNum → minS"
    SequenceNumber_t maxSeqNum;  ///< "maxSeqNum → maxS"
};

}  // namespace rtps
}  // namespace moonds
