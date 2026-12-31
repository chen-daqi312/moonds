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
      reader_locators() {}

namespace {
WriterParams asStateless(WriterParams params) {
    params.stateKind = STATELESS;
    return params;
}
}  // namespace

StatelessWriter::StatelessWriter(const GUID_t& guid_, const WriterParams& params)
    : RTPSWriter(guid_, asStateless(params)), reader_locators() {}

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
    for (ReaderLocator& rl : reader_locators) rl.unsent_changes = writer_cache.changes;
}

void StatelessWriter::unsent_change_add(const CacheChange_t& change) {
    // The change goes last into the unsent list of every reader locator.
    for (ReaderLocator& rl : reader_locators) rl.unsent_changes.push_back(change);
}

void StatelessWriter::unsent_changes_not_empty() {
    // sendMutex is held for the whole loop and released when the guard goes out of scope.
    std::lock_guard<std::mutex> guard(sendMutex);
    for (ReaderLocator& rl : reader_locators) {
        CacheChange_t change;
        // next_unsent_change takes the change off the list, so the loop ends once the locator is caught up.
        while (rl.next_unsent_change(change)) {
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
            CDRMessage_t msg;
            CDRMessageCreator::initCDRMsg(&msg);
            if (!CDRMessageCreator::createMessageData(&msg, guid.guidPrefix, &data)) continue;
            if (send_fn) send_fn(rl.locator, msg);
        }
    }
}

}  // namespace rtps
}  // namespace moonds
