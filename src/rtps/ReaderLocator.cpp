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

bool ReaderLocator::next_requested_change(CacheChange_t& change) {
    return takeLowest(requested_changes, change);
}

bool ReaderLocator::next_unsent_change(CacheChange_t& change) {
    return takeLowest(unsent_changes, change);
}

bool ReaderLocator::requested_changes_set(const std::vector<SequenceNumber_t>& seqNums,
                                          const HistoryCache& writerCache) {
    bool added = false;
    for (const SequenceNumber_t& s : seqNums) {
        bool already = std::any_of(requested_changes.begin(), requested_changes.end(),
                                   [&](const CacheChange_t& c) { return c.sequenceNumber == s; });
        if (already) continue;
        CacheChange_t change;
        if (writerCache.get_change(s, &change)) {
            requested_changes.push_back(change);
            added = true;
        }
    }
    return added;
}

}  // namespace rtps
}  // namespace moonds
