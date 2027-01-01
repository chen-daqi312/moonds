// Row: Participant::removeEndpoint. Theorems: removeEp_absent, removeEp_present, removeEp_gone, removeEp_detached,
// removeEp_threads_live, removeEp_keeps_others, removeEp_keeps_shared_thread.
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    Participant p(me());
    RTPSWriter w(guid(1, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1), loc(2)}, {}, true, 2);
    RTPSReader r(guid(2, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(2)}, {loc(3)}, false, 2);
    RTPSWriter w2(guid(3, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(2)}, {}, true, 2);
    for (RTPSWriter* x : {&w, &w2}) { CHECK(p.addWriter(x) == 0); CHECK(p.assignEnpointToListenThreads(x, 'W') == 0); }
    CHECK(p.addReader(&r) == 0 && p.assignEnpointToListenThreads(&r, 'R') == 0);
    CHECK(p.listenThreads().size() == 3);
    // removeEp_absent: false and nothing changes
    CHECK(!p.removeEndpoint(guid(9, 0x03)) && p.writers().size() == 2 && p.readers().size() == 1 && p.listenThreads().size() == 3);
    // removeEp_present / removeEp_gone
    CHECK(p.removeEndpoint(w.guid));
    for (const Endpoint* e : p.writers()) CHECK(!(e->guid == w.guid));
    for (const Endpoint* e : p.readers()) CHECK(!(e->guid == w.guid));
    CHECK(w.participant == nullptr);
    // removeEp_detached: no listen thread has it attached
    for (const auto& t : p.listenThreads()) {
        for (const Endpoint* e : t->assocWriters) CHECK(!(e->guid == w.guid));
        for (const Endpoint* e : t->assocReaders) CHECK(!(e->guid == w.guid));
        // removeEp_threads_live: every remaining thread still serves some endpoint
        CHECK(t->live());
    }
    // the thread only w used (loc 1) is closed
    CHECK(p.listenThreads().size() == 2);
    // removeEp_keeps_others: the other writer and the reader stay registered
    CHECK(p.writers().size() == 1 && p.writers()[0] == &w2 && p.readers().size() == 1 && p.readers()[0] == &r);
    // removeEp_keeps_shared_thread: the thread on loc 2 shared with r and w2 still listens there
    CHECK(p.isServed(&w2, 'W', loc(2)) && p.isServed(&r, 'R', loc(2)));
    // a reader is removed by GUID as well; the last owner of a thread closes it
    CHECK(p.removeEndpoint(r.guid) && p.readers().empty());
    CHECK(p.listenThreads().size() == 1 && p.listenThreads()[0]->locList[0] == loc(2));
    return done("21_Participant__removeEndpoint");
}
