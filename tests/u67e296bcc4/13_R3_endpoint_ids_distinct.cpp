// Unit u67e296bcc4, ParticipantEntityRegistry.lean: [S3] endpoint ids handed out by one participant are pairwise distinct.
#include "u67e296bcc4/reg.hpp"
using namespace reg;
int main() {
    Participant p(prefix());
    std::set<uint32_t> ids;
    for (int i = 0; i < 40; ++i) {
        StatelessWriter* w = p.createStatelessWriter(params());
        CHECK(w != nullptr);
        const auto& v = w->guid.entityId.value;
        CHECK(ids.insert((uint32_t(v[0]) << 16) | (uint32_t(v[1]) << 8) | v[2]).second);
    }
    CHECK(ids.size() == 40u);
    CHECK(p.idCounter() == 40u);
    DONE();
}
