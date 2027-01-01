// Row: Participant.h Participant -> Participant.hpp Participant (type): the participant owns its writers,
// its readers and one listen thread per receive locator (ParticipantListenRegistry `Part`).
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::is_class<Participant>::value, "Participant is a class type");
static_assert(!std::is_copy_constructible<Participant>::value, "a participant owns a socket and is not copyable");

int main() {
    Participant p(me());
    CHECK(p.guidPrefix == me() && p.writers().empty() && p.readers().empty() && p.listenThreads().empty());
    // Part.writers / Part.readers / Part.threads are filled by creating endpoints.
    RTPSReader r(guid(1, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(10)}, {}, false, 4);
    RTPSWriter w(guid(2, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(10)}, {loc(20)}, true, 4);
    CHECK(p.addReader(&r) == 0 && p.addWriter(&w) == 0);
    CHECK(p.assignEnpointToListenThreads(&r, 'R') == 0 && p.assignEnpointToListenThreads(&w, 'W') == 0);
    CHECK(p.readers().size() == 1 && p.writers().size() == 1 && p.listenThreads().size() == 2);
    // removeEp_keeps_others: removing one endpoint keeps the other registered.
    CHECK(p.removeEndpoint(w.guid));
    CHECK(p.writers().empty() && p.readers().size() == 1 && p.readers()[0] == &r);
    // removeEp_keeps_shared_thread: the thread the reader shares with the removed writer survives, same locator.
    CHECK(p.listenThreads().size() == 1 && p.listenThreads()[0]->locList[0] == loc(10));
    CHECK(p.listenThreads()[0]->assocReaders.size() == 1 && p.listenThreads()[0]->assocWriters.empty());
    return done("05_Participant");
}
