// moonds — Endpoint (clean-room; RTPS 2.1).
#include "moonds/rtps/Endpoint.hpp"

namespace moonds {
namespace rtps {

/// An endpoint owns nothing beyond its value members; destroying it releases them.
Endpoint::~Endpoint() {}

Endpoint::Endpoint(const GUID_t& guid_, TopicKind_t topicKind_, ReliabilityKind_t reliabilityKind_,
                   StateKind_t stateKind_, const LocatorList_t& unicastLocatorList_,
                   const LocatorList_t& multicastLocatorList_)
    : guid(guid_),
      topicKind(topicKind_),
      reliabilityKind(reliabilityKind_),
      stateKind(stateKind_),
      unicastLocatorList(unicastLocatorList_),
      multicastLocatorList(multicastLocatorList_) {}

}  // namespace rtps
}  // namespace moonds
