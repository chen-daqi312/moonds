// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S6] removeEndpoint removes a registered writer or reader and returns true; an unknown endpoint returns false and changes nothing.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    StatelessWriter* w = p.createStatelessWriter(params({udp(7600)}));
    GUID_t wg = w->guid;
    auto r = makeReader(9);
    CHECK(p.addReader(r.get()) == 0);
    CHECK(p.readers().size() == 1u);
    // Unknown: false, nothing changes.
    GUID_t unknown = readerGuid(200);
    CHECK(!p.removeEndpoint(unknown));
    CHECK(p.writers().size() == 1u && p.readers().size() == 1u && p.listenThreads().size() == 1u);
    // Reader: true.
    CHECK(p.removeEndpoint(r->guid));
    CHECK(p.readers().empty() && p.writers().size() == 1u);
    // Writer: true, and its now-unused listen thread is closed.
    CHECK(p.removeEndpoint(wg));
    CHECK(p.writers().empty() && p.listenThreads().empty());
    CHECK(!p.removeEndpoint(wg));
    DONE();
}
