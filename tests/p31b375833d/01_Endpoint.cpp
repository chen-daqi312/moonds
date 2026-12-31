// Row: Endpoint.h Endpoint -> Endpoint.hpp Endpoint. A fresh endpoint keeps its values and
// belongs to no participant and no listen thread.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    LocatorList_t uni{loopback(7400)};
    Endpoint e(guid(3, 1, 0x03), WITH_KEY, RELIABLE, STATEFUL, uni, {});
    CHECK(e.guid == guid(3, 1, 0x03));
    CHECK(e.topicKind == WITH_KEY);
    CHECK(e.reliabilityKind == RELIABLE);
    CHECK(e.stateKind == STATEFUL);
    CHECK(e.unicastLocatorList.size() == 1 && e.unicastLocatorList[0].port == 7400);
    CHECK(e.multicastLocatorList.empty());
    CHECK(e.participant == nullptr && !e.hasParticipant());
    CHECK(e.threadListen == nullptr && !e.isListened());
    return done("01_Endpoint");
}
