// Unit ubf7365a761, ParticipantEntityRegistry.lean [S5]: listen threads stay one per locator; creating endpoints never drops one.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    Locator_t a = udp(7500), b = udp(7501);
    CHECK(p.createStatelessWriter(params({a})) != nullptr);
    const ListenThread* first = p.listenThreads()[0].get();
    CHECK(p.createStatelessWriter(params({a, b})) != nullptr);
    CHECK(p.createStatelessWriter(params({b})) != nullptr);
    CHECK(threadsOn(p, a) == 1 && threadsOn(p, b) == 1);
    CHECK(p.listenThreads().size() == 2u);
    CHECK(p.listenThreads()[0].get() == first);
    CHECK(p.assignEnpointToListenThreads(p.writers()[0], 'W') == 0);
    CHECK(p.listenThreads().size() == 2u);
    DONE();
}
