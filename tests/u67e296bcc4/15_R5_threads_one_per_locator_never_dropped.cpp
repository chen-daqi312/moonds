// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S5] listen threads stay one per locator and endpoint creation never drops an existing thread.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    const Locator_t a = udp(7500), b = udp(7501);
    p.createStatelessWriter(params({a}));
    const ListenThread* first = p.listenThreads()[0].get();
    p.createStatelessWriter(params({a, b}));
    p.createStatelessWriter(params({b}));
    CHECK(threadsOn(p, a) == 1 && threadsOn(p, b) == 1);
    CHECK(p.listenThreads().size() == 2u);
    CHECK(p.listenThreads()[0].get() == first);  // the earlier thread is still there
    // Re-assigning the same endpoint adds no thread.
    Endpoint* w = p.writers()[0];
    CHECK(p.assignEnpointToListenThreads(w, 'W') == 0);
    CHECK(p.listenThreads().size() == 2u);
    DONE();
}
