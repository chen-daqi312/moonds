// Unit ubf7365a761, ParticipantEntityRegistry.lean [S7]: writers sharing a locator list share its listen threads,
// one thread per distinct locator.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    Locator_t x = udp(7700), y = udp(7701);
    for (int i = 0; i < 4; ++i) CHECK(p.createStatelessWriter(params({x, y})) != nullptr);
    CHECK(p.writers().size() == 4u);
    CHECK(p.listenThreads().size() == 2u);
    CHECK(threadsOn(p, x) == 1 && threadsOn(p, y) == 1);
    for (Endpoint* e : p.writers()) CHECK(p.allLocatorsServed(e, 'W'));
    DONE();
}
