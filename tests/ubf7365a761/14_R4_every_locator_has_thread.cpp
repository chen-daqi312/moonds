// Unit ubf7365a761, ParticipantEntityRegistry.lean [S4]: assigning an endpoint gives every one of its locators a
// listen thread, creating one only for a locator that has none yet.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    Locator_t u = udp(7400), m = udp(7401);
    StatelessWriter* w = p.createStatelessWriter(params({u}, {m}));
    CHECK(w != nullptr && p.allLocatorsServed(w, 'W'));
    CHECK(threadsOn(p, u) == 1 && threadsOn(p, m) == 1);
    CHECK(p.listenThreads().size() == 2u);
    StatelessWriter* w2 = p.createStatelessWriter(params({u}, {udp(7402)}));
    CHECK(w2 != nullptr && p.allLocatorsServed(w2, 'W'));
    CHECK(threadsOn(p, u) == 1);
    CHECK(p.listenThreads().size() == 3u);
    // A bare addNewListenThread opens a thread on a new locator with the endpoint attached.
    ListenThread* t = p.addNewListenThread(udp(7403), w, 'W');
    CHECK(t != nullptr && p.isServed(w, 'W', udp(7403)));
    CHECK(p.addNewListenThread(udp(7404), w, 'X') == nullptr);
    DONE();
}
