// moonds — ReaderLocator (clean-room; RTPS 2.1).
#include "moonds/rtps/ReaderLocator.hpp"

#include <algorithm>

namespace moonds {
namespace rtps {

/// The change lists are value members; destroying the locator releases them.
ReaderLocator::~ReaderLocator() {}

ReaderLocator::ReaderLocator(const Locator_t& locator_, bool expectsInlineQos_)
    : locator(locator_), expectsInlineQos(expectsInlineQos_), requested_changes(), unsent_changes() {}

namespace {
/// Removes the change with the lowest sequence number from the list into out.
bool takeLowest(std::vector<CacheChange_t>& list, CacheChange_t& out) {
    if (list.empty()) return false;
    auto it = std::min_element(list.begin(), list.end(), [](const CacheChange_t& a, const CacheChange_t& b) {
        return a.sequenceNumber < b.sequenceNumber;
    });
    out = *it;
    list.erase(it);
    return true;
}
}  // namespace

namespace {
/// Erases the first change carrying this sequence number.
bool eraseFirst(std::vector<CacheChange_t>& list, const SequenceNumber_t& s) {
    for (auto it = list.begin(); it != list.end(); ++it) {
        if (it->sequenceNumber == s) {
            list.erase(it);
            return true;
        }
    }
    return false;
}
}  // namespace

const CacheChange_t* ReaderLocator::select_next_change(const std::vector<CacheChange_t>& list) {
    const CacheChange_t* p = nullptr;
    if (list.empty()) return p;
    SequenceNumber_t m = list.front().sequenceNumber;
    for (const CacheChange_t& x : list) {
        // "if m > x then scan x (some x) xs else scan m p xs": strictly smaller only.
        if (x.sequenceNumber < m) {
            m = x.sequenceNumber;
            p = &x;
        }
    }
    return p;
}

bool ReaderLocator::next_requested_change(CacheChange_t& change) {
    return takeLowest(requested_changes, change);
}

bool ReaderLocator::next_requested_change(const CacheChange_t* change) {
    // next_empty / next_empty_no_pointer: empty list -> false, nothing assigned.
    if (requested_changes.empty()) return false;
    // next_nonempty: the scan result goes to the by-value parameter only.
    change = select_next_change(requested_changes);
    static_cast<void>(change);
    return true;
}

bool ReaderLocator::next_unsent_change(CacheChange_t& change) {
    return takeLowest(unsent_changes, change);
}

bool ReaderLocator::next_unsent_change(const CacheChange_t* change) {
    if (unsent_changes.empty()) return false;
    change = select_next_change(unsent_changes);
    static_cast<void>(change);
    return true;
}

bool ReaderLocator::remove_requested_change(const SequenceNumber_t& seqNum) { return eraseFirst(requested_changes, seqNum); }

bool ReaderLocator::remove_unsent_change(const SequenceNumber_t& seqNum) { return eraseFirst(unsent_changes, seqNum); }

bool ReaderLocator::requested_changes_set(const std::vector<SequenceNumber_t>& seqNums,
                                          const HistoryCache& writerCache) {
    // The old requested list is discarded, then one entry is pushed per requested sequence number,
    // whether or not the writer's history still holds that change.
    requested_changes.clear();
    for (const SequenceNumber_t& s : seqNums) {
        CacheChange_t change;
        if (!writerCache.get_change(s, &change)) change.sequenceNumber = s;
        requested_changes.push_back(change);
    }
    return !requested_changes.empty();
}

}  // namespace rtps
}  // namespace moonds
