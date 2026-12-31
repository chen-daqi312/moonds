// moonds — RTPS ReaderLocator (clean-room; RTPS 2.1 §8.4.7.5).
#pragma once
#include <vector>

#include "moonds/rtps/CacheChange.hpp"
#include "moonds/rtps/HistoryCache.hpp"

namespace moonds {
namespace rtps {

/// A locator a stateless writer sends to, with the changes still unsent and those requested.
class ReaderLocator {
public:
    ReaderLocator(const Locator_t& locator, bool expectsInlineQos);
    ~ReaderLocator();

    /// Takes the requested change with the lowest sequence number; none → false.
    bool next_requested_change(CacheChange_t& change);
    /// Takes the unsent change with the lowest sequence number; none → false.
    bool next_unsent_change(CacheChange_t& change);
    /// Replaces the requested list: one entry per listed sequence number (taken from the writer's history
    /// when it holds that change, otherwise an entry carrying only the sequence number). True if the list is non-empty.
    bool requested_changes_set(const std::vector<SequenceNumber_t>& seqNums, const HistoryCache& writerCache);
    /// Erases the first requested change with this sequence number; absent -> false.
    bool remove_requested_change(const SequenceNumber_t& seqNum);
    /// Erases the first unsent change with this sequence number; absent -> false.
    bool remove_unsent_change(const SequenceNumber_t& seqNum);

    Locator_t locator;
    bool expectsInlineQos;
    std::vector<CacheChange_t> requested_changes;
    std::vector<CacheChange_t> unsent_changes;
};

}  // namespace rtps
}  // namespace moonds
