// moonds — RTPS Writer (clean-room; RTPS 2.1 §8.4.7.1).
#pragma once
#include <cstddef>
#include <vector>

#include "moonds/rtps/Endpoint.hpp"
#include "moonds/rtps/HistoryCache.hpp"

namespace moonds {
namespace rtps {

/// 200 ms as an RTPS Time_t fraction (0.2 * 2^32).
constexpr Time_t NACK_RESPONSE_DELAY_DEFAULT{0, 858993459u};
constexpr Time_t HEARTBEAT_PERIOD_DEFAULT{3, 0u};
constexpr Time_t NACK_SUPPRESSION_DURATION_DEFAULT{0, 0u};
constexpr Time_t RESEND_DATA_PERIOD_DEFAULT{0, 0u};

/// Everything a writer is configured with besides its GUID, gathered so a writer (or a subclass
/// that fixes the state kind) can be built from one value. Defaults: no key, best effort, push mode,
/// the HistoryCache default depth, and the RTPS default heartbeat / NACK timing.
struct WriterParams {
    TopicKind_t topicKind = NO_KEY;
    ReliabilityKind_t reliabilityKind = BEST_EFFORT;
    StateKind_t stateKind = STATELESS;
    bool pushMode = true;
    std::size_t historySize = HISTORYCACHE_DEFAULT_CAPACITY;
    LocatorList_t unicastLocatorList;
    LocatorList_t multicastLocatorList;
    Time_t heartbeatPeriod = HEARTBEAT_PERIOD_DEFAULT;
    Time_t nackResponseDelay = NACK_RESPONSE_DELAY_DEFAULT;
    Time_t nackSuppressionDuration = NACK_SUPPRESSION_DURATION_DEFAULT;
    Time_t resendDataPeriod = RESEND_DATA_PERIOD_DEFAULT;
};

/// A writer endpoint: push mode, timing, the last sequence number it issued and its history.
class RTPSWriter : public Endpoint {
public:
    RTPSWriter(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
               StateKind_t stateKind, const LocatorList_t& unicastLocatorList,
               const LocatorList_t& multicastLocatorList, bool pushMode, std::size_t historyDepth);
    /// Builds the writer from params: kinds, locators, push mode, history depth and timing all come from it.
    RTPSWriter(const GUID_t& guid, const WriterParams& params);
    ~RTPSWriter() override;

    /// Issues the next sequence number and returns a change carrying it; the history is not touched.
    CacheChange_t new_change(ChangeKind_t kind, const std::vector<octet>& data,
                             const InstanceHandle_t& handle);

    bool pushMode;
    Time_t heartbeatPeriod;
    Time_t nackResponseDelay;
    Time_t nackSuppressionDuration;
    Time_t resendDataPeriod;
    SequenceNumber_t lastChangeSequenceNumber;
    HistoryCache writer_cache;
};

}  // namespace rtps
}  // namespace moonds
