// Row: Participant::createStatelessWriter. Theorem: createStatelessWriter_spec (the parameters are kept and every
// locator of the new writer is served).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    Participant p(me());
    WriterParams wp;
    wp.pushMode = false; wp.historySize = 6; wp.heartbeatPeriod = Time_t{4, 0};
    wp.nackResponseDelay = Time_t{1, 0}; wp.nackSuppressionDuration = Time_t{2, 0}; wp.resendDataPeriod = Time_t{3, 0};
    wp.unicastLocatorList = {loc(1), loc(2)}; wp.multicastLocatorList = {loc(3)};
    StatelessWriter* w = p.createStatelessWriter(guid(1, 0x03), wp);
    CHECK(w != nullptr);
    // the parameters are copied into the writer before it is attached
    CHECK(!w->pushMode && w->writer_cache.get_capacity() == 6 && w->stateKind == STATELESS);
    CHECK(w->heartbeatPeriod.seconds == 4 && w->nackResponseDelay.seconds == 1);
    CHECK(w->nackSuppressionDuration.seconds == 2 && w->resendDataPeriod.seconds == 3);
    // every locator is served for the writer; it is registered and owned by the participant
    CHECK(p.allLocatorsServed(w, 'W') && p.writers().size() == 1 && p.writers()[0] == w && w->participant == &p);
    CHECK(p.listenThreads().size() == 3);
    // a reader-kind GUID is refused and nothing is registered
    CHECK(p.createStatelessWriter(guid(2, 0x04), wp) == nullptr && p.writers().size() == 1 && p.listenThreads().size() == 3);
    // removing the writer closes its threads (and destroys it with the participant's ownership)
    CHECK(p.removeEndpoint(guid(1, 0x03)) && p.writers().empty() && p.listenThreads().empty());
    return done("20_Participant__createStatelessWriter");
}
