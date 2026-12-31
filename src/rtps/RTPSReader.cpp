// moonds — RTPSReader (clean-room; RTPS 2.1).
#include "moonds/rtps/RTPSReader.hpp"

namespace moonds {
namespace rtps {

/// The history cache and locator lists are value members; destroying the reader releases them.
RTPSReader::~RTPSReader() {}

RTPSReader::RTPSReader(const GUID_t& guid_, TopicKind_t topicKind_, ReliabilityKind_t reliabilityKind_,
                       StateKind_t stateKind_, const LocatorList_t& unicastLocatorList_,
                       const LocatorList_t& multicastLocatorList_, bool expectsInlineQos_,
                       std::size_t historyDepth)
    : Endpoint(guid_, topicKind_, reliabilityKind_, stateKind_, unicastLocatorList_, multicastLocatorList_),
      expectsInlineQos(expectsInlineQos_),
      reader_cache(historyDepth, nullptr) {}

}  // namespace rtps
}  // namespace moonds
