// moonds — RTPS HistoryCache (clean-room; behaviour from .einsteinOS/theory.md, MODULE history_cache).
#include "moonds/rtps/HistoryCache.hpp"

#include "moonds/rtps/StatelessWriter.hpp"

namespace moonds {
namespace rtps {

// "capacity (pre-reserved) → cap"; "Cache.wf: c.log.length ≤ c.cap" holds for the empty log.
HistoryCache::HistoryCache(std::size_t cap, RTPSWriter* writer)
    : rtpswriter(writer), capacity(cap), minSeqNum(), maxSeqNum() {
    changes.reserve(capacity);
}

HistoryCache::~HistoryCache() {}

void HistoryCache::reserve_capacity(std::size_t cap) {
    capacity = cap;
    changes.reserve(capacity);
}

// "getSeqNumMin_proj (c : Cache) : c.minS = c.minS"
SequenceNumber_t HistoryCache::get_seq_num_min() { return minSeqNum; }

// "getSeqNumMax_proj (c : Cache) : c.maxS = c.maxS"
SequenceNumber_t HistoryCache::get_seq_num_max() { return maxSeqNum; }

bool HistoryCache::add_change(CacheChange_t a_change) {
    // "if(changes.size() == changes.capacity()) return false;" — addChange_none_iff_full (length ≥ cap).
    if (changes.size() >= capacity) return false;
    // HistoryCacheSequenceIndex add_ok_iff / add_refused / add_nodup: moonds refuses a change whose
    // sequence number is already stored and leaves the cache untouched, so sequence numbers stay unique.
    if (get_change(a_change.sequenceNumber, nullptr)) return false;
    // "changes.push_back(a_change);" — length + 1, the new change is a member, prior entries kept.
    changes.push_back(a_change);
    // "maxSeqNum = a_change.sequenceNumber;"
    maxSeqNum = a_change.sequenceNumber;
    // notifies .stateless = true: "if STATELESS, calls unsent_change_add(sn)"; stateful_not_notified: no call.
    if (rtpswriter != nullptr && rtpswriter->stateKind == STATELESS) {
        if (StatelessWriter* sw = dynamic_cast<StatelessWriter*>(rtpswriter)) sw->unsent_change_add(a_change.sequenceNumber);
    }
    return true;
}

bool HistoryCache::get_change(SequenceNumber_t seqNum, CacheChange_t* change) const {
    // "for(it = changes.begin(); it != changes.end(); it++)" — first match wins (find?).
    for (auto it = changes.begin(); it != changes.end(); ++it) {
        // "if(it->sequenceNumber == seqNum) { *change = *it; return true; }"
        if (seq_eq(it->sequenceNumber, seqNum)) {
            if (change != nullptr) *change = *it;
            return true;
        }
    }
    // "return false;" — no entry has that sequence number; the out-parameter is untouched.
    return false;
}

bool HistoryCache::remove_change(SequenceNumber_t seqnum) {
    for (auto it = changes.begin(); it != changes.end(); ++it) {
        // "if(it->sequenceNumber == seqnum)" ... "changes.erase(it);" — removeFirst: first match only.
        if (seq_eq(it->sequenceNumber, seqnum)) {
            changes.erase(it);
            // "updateMaxMinSeqNum is called only after erase"
            updateMaxMinSeqNum();
            return true;
        }
    }
    // "if(it == changes.end()) return false;" — removeFirst_none_iff: nothing is changed.
    return false;
}

// "return remove_change(a_change.sequenceNumber);" — remove_by_change_eq_by_seqNum.
bool HistoryCache::remove_change(CacheChange_t a_change) {
    return remove_change(a_change.sequenceNumber);
}

void HistoryCache::updateMaxMinSeqNum() {
    // listMinMax_nonempty_iff: a result exists only for a non-empty list.
    if (changes.empty()) return;
    // "maxSeqNum = minSeqNum = changes[0].sequenceNumber;"
    maxSeqNum = minSeqNum = changes[0].sequenceNumber;
    for (auto it = changes.begin(); it != changes.end(); ++it) {
        // "if(it->sequenceNumber > maxSeqNum) maxSeqNum = it->sequenceNumber;"
        if (seq_gt(it->sequenceNumber, maxSeqNum)) maxSeqNum = it->sequenceNumber;
        // "if(it->sequenceNumber < minSeqNum) minSeqNum = it->sequenceNumber;"
        if (seq_lt(it->sequenceNumber, minSeqNum)) minSeqNum = it->sequenceNumber;
    }
}
bool HistoryCache::get_seq_num_bounds(SequenceNumber_t* lo, SequenceNumber_t* hi) const {
    // minOpt_none_iff / maxOpt_none_iff / empty_bounds: no bounds exactly when nothing is stored.
    if (changes.empty()) return false;
    SequenceNumber_t mn = changes.front().sequenceNumber;
    SequenceNumber_t mx = mn;
    for (const CacheChange_t& c : changes) {
        // minOpt_le / le_maxOpt: each stored number tightens the bounds; minOpt_mem / maxOpt_mem: the bounds
        // are always taken from stored changes, so bounds_retrievable holds.
        if (seq_lt(c.sequenceNumber, mn)) mn = c.sequenceNumber;
        if (seq_gt(c.sequenceNumber, mx)) mx = c.sequenceNumber;
    }
    if (lo != nullptr) *lo = mn;
    if (hi != nullptr) *hi = mx;
    return true;
}
}  // namespace rtps
}  // namespace moonds
