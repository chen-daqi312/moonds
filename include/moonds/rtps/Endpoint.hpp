// moonds — RTPS Endpoint (clean-room; RTPS 2.1 §8.2.6).
#pragma once
#include "moonds/rtps/CacheChange.hpp"

namespace moonds {
namespace rtps {

enum TopicKind_t : octet { NO_KEY = 1, WITH_KEY = 2 };
enum ReliabilityKind_t : octet { BEST_EFFORT = 1, RELIABLE = 3 };
enum StateKind_t : octet { STATELESS = 0, STATEFUL = 1 };

class Participant;   // owns the endpoint's send path (Participant.hpp)
class ThreadListen;  // the UDP thread that delivers the endpoint's traffic (ThreadListen.hpp)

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

    /// The participant this endpoint was added to; nullptr until Participant::addWriter/addReader.
    Participant* participant = nullptr;
    /// The listen thread this endpoint is attached to; nullptr until ThreadListen::addWriter/addReader.
    ThreadListen* threadListen = nullptr;

    /// True once the endpoint is registered with a participant.
    bool hasParticipant() const { return participant != nullptr; }
    /// True once the endpoint is attached to a listen thread.
    bool isListened() const { return threadListen != nullptr; }
};

}  // namespace rtps
}  // namespace moonds
