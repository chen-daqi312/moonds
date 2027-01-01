// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S2] creating a stateless writer assigns the next counter value, appends it to the writer list, returns true.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    StatelessWriter* a = p.createStatelessWriter(params());
    CHECK(a != nullptr);
    CHECK(p.idCounter() == 1u);
    CHECK(p.writers().size() == 1u && p.writers()[0] == a);
    StatelessWriter* b = p.createStatelessWriter(params());
    CHECK(b != nullptr);
    CHECK(p.idCounter() == 2u);
    CHECK(p.writers().size() == 2u && p.writers()[1] == b);
    CHECK(a->guid.guidPrefix == prefix());
    CHECK(a->participant == &p);
    DONE();
}
