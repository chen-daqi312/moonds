// moonds — RTPS Reader (clean-room; RTPS 2.1 §8.4.11).
#pragma once
#include <cstddef>

#include "moonds/rtps/Endpoint.hpp"
#include "moonds/rtps/HistoryCache.hpp"

namespace moonds {
namespace rtps {

/// Everything a reader is configured with besides its GUID. Defaults: no key, best effort,
/// stateless, no inline QoS, the HistoryCache default depth, empty locator lists.
struct ReaderParams {
    TopicKind_t topicKind = NO_KEY;
    ReliabilityKind_t reliabilityKind = BEST_EFFORT;
    StateKind_t stateKind = STATELESS;
    bool expectsInlineQos = false;
    std::size_t historySize = HISTORYCACHE_DEFAULT_CAPACITY;
    LocatorList_t unicastLocatorList;
    LocatorList_t multicastLocatorList;
};

/// A reader endpoint: whether it wants inline QoS with each sample, and the history it fills.
class RTPSReader : public Endpoint {
public:
    RTPSReader(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
               StateKind_t stateKind, const LocatorList_t& unicastLocatorList,
               const LocatorList_t& multicastLocatorList, bool expectsInlineQos,
               std::size_t historyDepth);
    ~RTPSReader() override;

    bool expectsInlineQos;
    HistoryCache reader_cache;
};

}  // namespace rtps
}  // namespace moonds
