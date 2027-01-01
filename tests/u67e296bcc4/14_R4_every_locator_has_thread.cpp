// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S4] every locator of an endpoint gets a listen thread, created only for a locator that has none.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    const Locator_t u = udp(7400), m = udp(7401);
    StatelessWriter* w = p.createStatelessWriter(params({u}, {m}));
    CHECK(w != nullptr);
    CHECK(p.allLocatorsServed(w, 'W'));
    CHECK(threadsOn(p, u) == 1 && threadsOn(p, m) == 1);
    CHECK(p.listenThreads().size() == 2u);
    // A second endpoint on the same unicast locator adds a thread only for its new locator.
    StatelessWriter* w2 = p.createStatelessWriter(params({u}, {udp(7402)}));
    CHECK(w2 != nullptr && p.allLocatorsServed(w2, 'W'));
    CHECK(threadsOn(p, u) == 1);
    CHECK(p.listenThreads().size() == 3u);
    DONE();
}
