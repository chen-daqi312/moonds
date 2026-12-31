// moonds — RTPS StatelessWriter (clean-room; RTPS 2.1 §8.4.8).
#pragma once
#include <functional>
#include <mutex>
#include <vector>

#include "moonds/rtps/CDRMessageCreator.hpp"
#include "moonds/rtps/RTPSWriter.hpp"
#include "moonds/rtps/ReaderLocator.hpp"

namespace moonds {
namespace rtps {

/// A writer that keeps no per-reader state, only the locators it sends to.
class StatelessWriter : public RTPSWriter {
public:
    StatelessWriter(const GUID_t& guid, TopicKind_t topicKind, ReliabilityKind_t reliabilityKind,
                    const LocatorList_t& unicastLocatorList, const LocatorList_t& multicastLocatorList,
                    bool pushMode, std::size_t historyDepth);
    /// Builds from params; the state kind is always STATELESS, whatever params.stateKind says.
    StatelessWriter(const GUID_t& guid, const WriterParams& params);
    ~StatelessWriter() override;

    /// Adds a locator to send to; already present → false, unchanged.
    bool reader_locator_add(const Locator_t& locator, bool expectsInlineQos);
    /// Removes a locator; absent → false.
    bool reader_locator_remove(const Locator_t& locator);
    /// Makes every change in the history unsent again for every locator.
    void unsent_changes_reset();

    /// Appends a change to the unsent list of every reader locator.
    void unsent_change_add(const CacheChange_t& change);
    /// Under sendMutex, sends one Data message per unsent change of every locator.
    void unsent_changes_not_empty();

    /// Delivers a finished message to a locator (the transport); unset → messages are built and dropped.
    using SendFn = std::function<bool(const Locator_t&, const CDRMessage_t&)>;
    SendFn send_fn;
    std::mutex sendMutex;
    std::vector<ReaderLocator> reader_locators;
};

}  // namespace rtps
}  // namespace moonds
