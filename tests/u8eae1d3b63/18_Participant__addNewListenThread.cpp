// Row: Participant::addNewListenThread. Theorems: newThread_spec, source_ptr_stays_null, port_new_thread_attached,
// attach_locs, attach_mem.
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    Participant p(me());
    RTPSReader r(guid(1, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(5)}, {}, false, 2);
    RTPSWriter w(guid(2, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(5)}, {}, true, 2);
    // newThread_spec / attach_locs: a new thread listens on exactly its locator and has the endpoint attached
    ListenThread* t = p.addNewListenThread(loc(5), &r, 'R');
    CHECK(t != nullptr && t->locList.size() == 1 && t->locList[0] == loc(5));
    CHECK(t->assocReaders.size() == 1 && t->assocReaders[0] == &r && t->assocWriters.empty());   // attach_mem
    // source_ptr_stays_null: the source loses the new thread through a by-value pointer; moonds returns it
    CHECK(t == p.listenThreads()[0].get());
    // port_new_thread_attached: the locator is served for the endpoint
    CHECK(p.isServed(&r, 'R', loc(5)) && !p.isServed(&r, 'W', loc(5)));
    ListenThread* tw = p.addNewListenThread(loc(6), &w, 'W');
    CHECK(tw != nullptr && tw->assocWriters.size() == 1 && tw->assocReaders.empty() && p.isServed(&w, 'W', loc(6)));
    // an incorrect endpoint type creates nothing
    const std::size_t n = p.listenThreads().size();
    CHECK(p.addNewListenThread(loc(7), &r, 'X') == nullptr && p.listenThreads().size() == n);
    return done("18_Participant__addNewListenThread");
}
