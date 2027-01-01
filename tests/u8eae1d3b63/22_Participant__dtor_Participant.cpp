// Row: Participant::~Participant (destructor): the send socket is closed and the endpoints that outlive the
// participant no longer point at it.
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    RTPSWriter w(guid(1, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, true, 2);
    RTPSReader r(guid(2, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, false, 2);
    {
        Participant p(me());
        CHECK(p.addWriter(&w) == 0 && p.addReader(&r) == 0);
        CHECK(w.participant == &p && r.participant == &p);
    }
    CHECK(w.participant == nullptr && r.participant == nullptr);
    // the endpoints themselves are untouched
    CHECK(w.guid == guid(1, 0x03) && w.unicastLocatorList.size() == 1);
    // owned writers are destroyed with the participant without leaving a dangling registry entry
    {
        Participant p(me());
        WriterParams wp; wp.unicastLocatorList = {loc(4)};
        CHECK(p.createStatelessWriter(guid(5, 0x03), wp) != nullptr);
    }
    return done("22_Participant__dtor_Participant");
}
