// moonds — RTPS StatelessReader (clean-room; RTPS 2.1 §8.4.11).
#pragma once
#include <mutex>

#include "moonds/rtps/RTPSReader.hpp"

namespace moonds {
namespace rtps {

/// A reader that keeps no per-writer state: every change it is handed goes straight into its history.
class StatelessReader : public RTPSReader {
public:
    StatelessReader(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
                    const LocatorList_t& unicastLocatorList, const LocatorList_t& multicastLocatorList,
                    bool expectsInlineQos, std::size_t historyDepth);
    /// Builds from params; the state kind is always STATELESS, whatever params.stateKind says.
    StatelessReader(const GUID_t& guid, const ReaderParams& params);
    ~StatelessReader() override;

    /// Copies inline-QoS expectation and both locator lists from params, reserves room for
    /// params.historySize and marks the reader STATELESS.
    void init(const ReaderParams& params);

    /// Stores a received change in the history under the reader's lock. A sequence number already held
    /// or a full history → false, unchanged.
    bool change_received(const CacheChange_t& change);

    std::mutex mutex;
};

}  // namespace rtps
}  // namespace moonds
