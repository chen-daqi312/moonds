// Row: Endpoint.h Participant -> Participant.hpp Participant. Adding an endpoint points it at the
// participant; a refused add, a removal and the participant's destruction leave it pointing nowhere.
#include "p31b375833d/common.hpp"
using namespace p31b;

int main() {
    auto w = makeWriter(1);
    auto r = makeReader(2);
    {
        GuidPrefix_t prefix; prefix.value[0] = 1;
        Participant p(prefix);
        CHECK(p.addWriter(w.get()) == 0);
        CHECK(w->participant == &p && w->hasParticipant());
        CHECK(p.addReader(r.get()) == 0);
        CHECK(r->participant == &p);
        // A reader is not a writer: refused, and its back-pointer is untouched.
        auto r2 = makeReader(3);
        CHECK(p.addWriter(r2.get()) != 0);
        CHECK(r2->participant == nullptr);
        // Removal clears the back-pointer of the removed endpoint only.
        CHECK(p.removeEndpoint(w->guid));
        CHECK(w->participant == nullptr);
        CHECK(r->participant == &p);
    }
    // The participant is gone: the reader it held no longer points at it.
    CHECK(r->participant == nullptr);
    return done("02_Participant");
}
