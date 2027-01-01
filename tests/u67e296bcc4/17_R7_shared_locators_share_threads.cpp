// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S7] writers sharing a locator list share its listen threads: exactly one thread per distinct locator.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    const Locator_t shared = udp(2222);
    CHECK(p.createStatelessWriter(params()) != nullptr);
    CHECK(p.createStatelessWriter(params({shared})) != nullptr);
    CHECK(p.createStatelessWriter(params({shared})) != nullptr);
    CHECK(p.writers().size() == 3u);
    CHECK(p.listenThreads().size() == 1u);
    CHECK(threadsOn(p, shared) == 1);
    CHECK(p.idCounter() == 3u);
    DONE();
}
