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

}  // namespace rtps
}  // namespace moonds
