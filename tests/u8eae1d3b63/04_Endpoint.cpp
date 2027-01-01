// Row: Participant.h Endpoint -> Endpoint.hpp Endpoint (type): what a listen thread is attached to.
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::has_virtual_destructor<Endpoint>::value, "Endpoint is deletable through a base pointer");

int main() {
    Endpoint e(guid(1, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1), loc(2)}, {loc(3)});
    CHECK(e.guid == guid(1, 0x03) && e.stateKind == STATELESS);
    CHECK(e.unicastLocatorList.size() == 2 && e.multicastLocatorList.size() == 1);
    CHECK(!e.hasParticipant() && !e.isListened());
    // assignLoc_locs_preserved: assigning an endpoint to listen threads never edits its locator lists.
    Participant p(me());
    CHECK(p.assignEnpointToListenThreads(&e, 'W') == 0);
    CHECK(e.unicastLocatorList.size() == 2 && e.unicastLocatorList[0] == loc(1) && e.unicastLocatorList[1] == loc(2));
    CHECK(e.multicastLocatorList.size() == 1 && e.multicastLocatorList[0] == loc(3));
    // An endpoint's threads are recorded by pointer in the listen threads, not in the endpoint.
    CHECK(p.listenThreads().size() == 3);
    for (const auto& t : p.listenThreads()) CHECK(t->assocWriters.size() == 1 && t->assocWriters[0] == &e);
    return done("04_Endpoint");
}
