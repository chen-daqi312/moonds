// moonds — RTPS Reader (clean-room; RTPS 2.1 §8.4.10). A reader endpoint attached to listen threads.
#pragma once
#include "moonds/rtps/Endpoint.hpp"

namespace moonds {
namespace rtps {

/// A reader endpoint: the GUID, kinds and locators of Endpoint plus whether it expects inline QoS.
class RTPSReader : public Endpoint {
public:
    RTPSReader(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
               StateKind_t stateKind, const LocatorList_t& unicastLocatorList,
               const LocatorList_t& multicastLocatorList, bool expectsInlineQos = false);
    ~RTPSReader() override;

    bool expectsInlineQos;
};

}  // namespace rtps
}  // namespace moonds
