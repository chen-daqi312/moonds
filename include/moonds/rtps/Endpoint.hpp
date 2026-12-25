// moonds — RTPS Endpoint (clean-room; RTPS 2.1 §8.2.6).
#pragma once
#include "moonds/rtps/CacheChange.hpp"

namespace moonds {
namespace rtps {

enum TopicKind_t : octet { NO_KEY = 1, WITH_KEY = 2 };
enum ReliabilityKind_t : octet { BEST_EFFORT = 1, RELIABLE = 3 };
enum StateKind_t : octet { STATELESS = 0, STATEFUL = 1 };

/// An endpoint: its GUID, topic kind, reliability, state kind and where it can be reached.
class Endpoint {
public:
    Endpoint(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
             StateKind_t stateKind, const LocatorList_t& unicastLocatorList,
             const LocatorList_t& multicastLocatorList);
    virtual ~Endpoint();

    GUID_t guid;
    TopicKind_t topicKind;
    ReliabilityKind_t reliabilityKind;
    StateKind_t stateKind;
    LocatorList_t unicastLocatorList;
    LocatorList_t multicastLocatorList;
};

}  // namespace rtps
}  // namespace moonds
