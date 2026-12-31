// moonds — RTPSWriter (clean-room; RTPS 2.1).
#include "moonds/rtps/RTPSWriter.hpp"

namespace moonds {
namespace rtps {

/// The history cache and locator lists are value members; destroying the writer releases them.
RTPSWriter::~RTPSWriter() {}

RTPSWriter::RTPSWriter(const GUID_t& guid_, TopicKind_t topicKind_, ReliabilityKind_t reliabilityKind_,
                       StateKind_t stateKind_, const LocatorList_t& unicastLocatorList_,
                       const LocatorList_t& multicastLocatorList_, bool pushMode_, std::size_t historyDepth)
    : Endpoint(guid_, topicKind_, reliabilityKind_, stateKind_, unicastLocatorList_, multicastLocatorList_),
      pushMode(pushMode_),
      heartbeatPeriod(HEARTBEAT_PERIOD_DEFAULT),
      nackResponseDelay(NACK_RESPONSE_DELAY_DEFAULT),
      nackSuppressionDuration(NACK_SUPPRESSION_DURATION_DEFAULT),
      resendDataPeriod(RESEND_DATA_PERIOD_DEFAULT),
      lastChangeSequenceNumber(),
      writer_cache(historyDepth, this) {}

RTPSWriter::RTPSWriter(const GUID_t& guid_, const WriterParams& params)
    : Endpoint(guid_, params.topicKind, params.reliabilityKind, params.stateKind, params.unicastLocatorList,
               params.multicastLocatorList),
      pushMode(params.pushMode),
      heartbeatPeriod(params.heartbeatPeriod),
      nackResponseDelay(params.nackResponseDelay),
      nackSuppressionDuration(params.nackSuppressionDuration),
      resendDataPeriod(params.resendDataPeriod),
      lastChangeSequenceNumber(),
      writer_cache(params.historySize, this) {}

CacheChange_t RTPSWriter::new_change(ChangeKind_t kind, const std::vector<octet>& data,
                                     const InstanceHandle_t& handle) {
    lastChangeSequenceNumber = fromInt64(toInt64(lastChangeSequenceNumber) + 1);
    CacheChange_t change;
    change.kind = kind;
    change.writerGUID = guid;
    change.instanceHandle = handle;
    change.sequenceNumber = lastChangeSequenceNumber;
    change.data = data;
    return change;
}

}  // namespace rtps
}  // namespace moonds
