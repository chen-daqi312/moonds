// Unit ubf7365a761, ParticipantEntityRegistry.lean [S2]: creating a stateless writer assigns the next counter
// value, appends it to the writer list and succeeds.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
static uint32_t key(const Endpoint* e) {
    const auto& v = e->guid.entityId.value;
    return (uint32_t(v[0]) << 16) | (uint32_t(v[1]) << 8) | v[2];
}
int main() {
    Participant p(prefix());
    StatelessWriter* a = p.createStatelessWriter(params());
    CHECK(a != nullptr);
    CHECK(p.idCounter() == 1u && key(a) == 1u);
    CHECK(p.writers().size() == 1u && p.writers()[0] == a);
    StatelessWriter* b = p.createStatelessWriter(params());
    CHECK(b != nullptr);
    CHECK(p.idCounter() == 2u && key(b) == 2u);
    CHECK(p.writers().size() == 2u && p.writers()[1] == b);
    CHECK(a->guid.guidPrefix == prefix());
    DONE();
}
