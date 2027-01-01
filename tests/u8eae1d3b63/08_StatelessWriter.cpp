// Row: Participant.h StatelessWriter -> StatelessWriter.hpp StatelessWriter (type): what createStatelessWriter builds.
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::is_base_of<RTPSWriter, StatelessWriter>::value, "a stateless writer is a writer");

int main() {
    Participant p(me());
    WriterParams wp; wp.pushMode = false; wp.historySize = 5; wp.unicastLocatorList = {loc(1)}; wp.multicastLocatorList = {loc(2)};
    wp.heartbeatPeriod = Time_t{9, 0}; wp.stateKind = STATEFUL;   // the kind is forced to STATELESS
    StatelessWriter* w = p.createStatelessWriter(guid(1, 0x03), wp);
    CHECK(w != nullptr && w->stateKind == STATELESS && !w->pushMode && w->writer_cache.get_capacity() == 5);
    CHECK(w->heartbeatPeriod.seconds == 9);
    CHECK(w->writer_cache.rtpswriter == static_cast<RTPSWriter*>(w));
    CHECK(w->participant == &p && p.writers().size() == 1);
    return done("08_StatelessWriter");
}
