// moonds — StatelessReader (clean-room; RTPS 2.1).
#include "moonds/rtps/StatelessReader.hpp"

namespace moonds {
namespace rtps {

/// The history and locator lists are value members; destroying the reader releases them.
StatelessReader::~StatelessReader() {}

StatelessReader::StatelessReader(const GUID_t& guid_, TopicKind_t topicKind_, ReliabilityKind_t reliabilityKind_,
                                 const LocatorList_t& unicastLocatorList_,
                                 const LocatorList_t& multicastLocatorList_, bool expectsInlineQos_,
                                 std::size_t historyDepth)
    : RTPSReader(guid_, topicKind_, reliabilityKind_, STATELESS, unicastLocatorList_, multicastLocatorList_,
                 expectsInlineQos_, historyDepth) {
    ReaderParams p;
    p.topicKind = topicKind_;
    p.reliabilityKind = reliabilityKind_;
    p.expectsInlineQos = expectsInlineQos_;
    p.historySize = historyDepth;
    p.unicastLocatorList = unicastLocatorList_;
    p.multicastLocatorList = multicastLocatorList_;
    init(p);
}

namespace {
ReaderParams asStateless(ReaderParams params) {
    params.stateKind = STATELESS;
    return params;
}
}  // namespace

StatelessReader::StatelessReader(const GUID_t& guid_, const ReaderParams& params)
    : RTPSReader(guid_, asStateless(params).topicKind, params.reliabilityKind, STATELESS,
                 params.unicastLocatorList, params.multicastLocatorList, params.expectsInlineQos,
                 params.historySize) {
    init(params);
}

void StatelessReader::init(const ReaderParams& params) {
    expectsInlineQos = params.expectsInlineQos;
    unicastLocatorList = params.unicastLocatorList;
    multicastLocatorList = params.multicastLocatorList;
    reader_cache.reserve_capacity(params.historySize);
    stateKind = STATELESS;
}

bool StatelessReader::change_received(const CacheChange_t& change) {
    std::lock_guard<std::mutex> lock(mutex);
    return reader_cache.add_change(change);
}

}  // namespace rtps
}  // namespace moonds
