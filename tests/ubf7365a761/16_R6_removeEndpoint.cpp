// Unit ubf7365a761, ParticipantEntityRegistry.lean [S6]: removeEndpoint removes a registered writer or reader and
// returns true; for an unknown endpoint it returns false and changes nothing.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    StatelessWriter* w = p.createStatelessWriter(params({udp(7600)}));
    CHECK(w != nullptr);
    GUID_t wg = w->guid;
    auto r = makeReader(9);
    CHECK(p.addReader(r.get()) == 0);
    CHECK(!p.removeEndpoint(readerGuid(200)));
    CHECK(p.writers().size() == 1u && p.readers().size() == 1u && p.listenThreads().size() == 1u);
    CHECK(p.removeEndpoint(r->guid));
    CHECK(p.readers().empty() && p.writers().size() == 1u);
    CHECK(p.removeEndpoint(wg));
    CHECK(p.writers().empty());
    CHECK(!p.removeEndpoint(wg));
    DONE();
}
