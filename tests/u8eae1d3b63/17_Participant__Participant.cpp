// Row: Participant::Participant (constructor): the participant starts with its GUID prefix, an open send socket
// and empty registries (ParticipantListenRegistry `Part` with no writers, readers or threads).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    Participant p(me());
    CHECK(p.guidPrefix == me());
    CHECK(p.isOpen());
    CHECK(p.writers().empty() && p.readers().empty() && p.listenThreads().empty());
    // removeEp_absent: on a fresh participant removal fails and changes nothing
    CHECK(!p.removeEndpoint(guid(1, 0x03)) && p.writers().empty() && p.listenThreads().empty());
    // the prefix is kept as given
    GuidPrefix_t other; other.value[3] = 9;
    Participant q(other);
    CHECK(q.guidPrefix == other && !(q.guidPrefix == p.guidPrefix));
    return done("17_Participant__Participant");
}
