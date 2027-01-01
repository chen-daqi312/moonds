// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S1] a new participant has no writers, no readers, no listen threads and id counter 0.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    CHECK(p.writers().empty());
    CHECK(p.readers().empty());
    CHECK(p.listenThreads().empty());
    CHECK(p.idCounter() == 0u);
    DONE();
}
