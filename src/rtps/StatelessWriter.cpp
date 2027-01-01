// moonds — StatelessWriter (clean-room; RTPS 2.1).
#include "moonds/rtps/StatelessWriter.hpp"

#include <algorithm>

namespace moonds {
namespace rtps {

/// Forgets every reader locator before the writer's history goes away.
StatelessWriter::~StatelessWriter() { reader_locators.clear(); }

StatelessWriter::StatelessWriter(const GUID_t& guid_, TopicKind_t topicKind_, ReliabilityKind_t reliabilityKind_,
                                 const LocatorList_t& unicastLocatorList_,
                                 const LocatorList_t& multicastLocatorList_, bool pushMode_,
                                 std::size_t historyDepth)
    : RTPSWriter(guid_, topicKind_, reliabilityKind_, STATELESS, unicastLocatorList_, multicastLocatorList_,
                 pushMode_, historyDepth),
      reader_locators() {
    // Both constructors finish through init, so every StatelessWriter satisfies init_spec.
    WriterParams p;
    p.topicKind = topicKind_;
    p.reliabilityKind = reliabilityKind_;
    p.pushMode = pushMode_;
    p.historySize = historyDepth;
    p.unicastLocatorList = unicastLocatorList_;
    p.multicastLocatorList = multicastLocatorList_;
    init(p);
}

namespace {
WriterParams asStateless(WriterParams params) {
    params.stateKind = STATELESS;
    return params;
}
}  // namespace

StatelessWriter::StatelessWriter(const GUID_t& guid_, const WriterParams& params)
    : RTPSWriter(guid_, asStateless(params)), reader_locators() {
    init(params);
}

void StatelessWriter::init(const WriterParams& params) {
    // init_spec: params copied ...
    pushMode = params.pushMode;
    heartbeatPeriod = params.heartbeatPeriod;
    nackResponseDelay = params.nackResponseDelay;
    nackSuppressionDuration = params.nackSuppressionDuration;
    resendDataPeriod = params.resendDataPeriod;
    // [S1] ... and both locator lists.
    unicastLocatorList = params.unicastLocatorList;
    multicastLocatorList = params.multicastLocatorList;
    // ... cacheCapacity = historySize ...
    writer_cache.reserve_capacity(params.historySize);
    // ... lastChangeSequenceNumber = 0 ...
    lastChangeSequenceNumber = SequenceNumber_t();
    // ... stateType = stateless ...
    stateKind = STATELESS;
    // ... cacheOwnedBySelf (owner_stable: the cache's back-reference is this writer).
    writer_cache.rtpswriter = this;
}

bool StatelessWriter::reader_locator_add(const Locator_t& locator, bool expectsInlineQos) {
    for (const ReaderLocator& rl : reader_locators)
        if (rl.locator == locator) return false;
    reader_locators.emplace_back(locator, expectsInlineQos);
    // The new locator starts with every change already in the cache waiting to be sent.
    reader_locators.back().unsent_changes.insert(reader_locators.back().unsent_changes.end(),
                                                 writer_cache.changes.begin(), writer_cache.changes.end());
    return true;
}

bool StatelessWriter::reader_locator_remove(const Locator_t& locator) {
    auto it = std::find_if(reader_locators.begin(), reader_locators.end(),
                           [&](const ReaderLocator& rl) { return rl.locator == locator; });
    if (it == reader_locators.end()) return false;
    reader_locators.erase(it);
    return true;
}

void StatelessWriter::unsent_changes_reset() {
    // resetUnsent: every locator's queue becomes the whole cache, in cache order ...
    for (ReaderLocator& rl : reader_locators) rl.unsent_changes = writer_cache.changes;
    // ... then sends: locators x cache-size messages (resetUnsent_sends_all, resetUnsent_count).
    unsent_changes_not_empty();
}

void StatelessWriter::unsent_change_add(const SequenceNumber_t& seqNum) {
    // addUnsent: the change is looked up in the cache into an initialised object (the reference passes an
    // uninitialised pointer here); only a change the cache actually holds is queued (addUnsent_absent).
    CacheChange_t change;
    if (writer_cache.get_change(seqNum, &change)) {
        // It goes last into the unsent list of every reader locator.
        for (ReaderLocator& rl : reader_locators) rl.unsent_changes.push_back(change);
    }
    // "then sends" (addUnsent_sends): everything queued goes out now.
    unsent_changes_not_empty();
}

SubmsgData_t StatelessWriter::data_submessage(const CacheChange_t& change) const {
    // mkData: data and endianness flags set, no inline QoS, no key, reader ENTITYID_UNKNOWN,
    // writer the writer's entity id, the change's sequence number and payload (drain_wellformed).
    SubmsgData_t data;
    data.endiannessFlag = true;
    data.dataFlag = true;
    data.inlineQosFlag = false;
    data.keyFlag = false;
    data.readerId = EntityId_t();  // ENTITYID_UNKNOWN
    data.writerId = guid.entityId;
    data.writerSN = change.sequenceNumber;
    data.serializedPayload = change.data;
    // The creator serialises from the header flags: E = bit 0, Q = bit 1, D = bit 2, K = bit 3.
    const std::array<bool, SubmsgData_t::kNumFlags> flags = data.flagList();
    for (int i = 0; i < SubmsgData_t::kNumFlags; ++i) data.SubmessageHeader.flags[i] = flags[i];
    return data;
}

void StatelessWriter::unsent_changes_not_empty() {
    // sendMutex is held for the whole loop and released when the guard goes out of scope.
    std::lock_guard<std::mutex> guard(sendMutex);
    for (ReaderLocator& rl : reader_locators) {
        // drain / drain_order: the queue goes out in the order the changes were queued.
        for (const CacheChange_t& change : rl.unsent_changes) {
            SubmsgData_t data = data_submessage(change);
            CDRMessage_t msg;
            CDRMessageCreator::initCDRMsg(&msg);
            if (!CDRMessageCreator::createMessageData(&msg, guid.guidPrefix, &data)) continue;
            // drain_count / drain_sends: exactly one message per (locator, queued change).
            if (send_fn) send_fn(rl.locator, msg);
        }
        // drain_empties: afterwards the locator has no unsent changes (drain_idempotent).
        rl.unsent_changes.clear();
    }
}

}  // namespace rtps
}  // namespace moonds
