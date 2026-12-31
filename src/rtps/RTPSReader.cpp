// moonds — RTPS Reader (clean-room).
#include "moonds/rtps/RTPSReader.hpp"

namespace moonds {
namespace rtps {

RTPSReader::RTPSReader(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
                       StateKind_t stateKind, const LocatorList_t& unicastLocatorList,
                       const LocatorList_t& multicastLocatorList, bool expectsInlineQos_)
    : Endpoint(guid, topicKind, reliabilityKind, stateKind, unicastLocatorList, multicastLocatorList),
      expectsInlineQos(expectsInlineQos_) {}

RTPSReader::~RTPSReader() {}

}  // namespace rtps
}  // namespace moonds
