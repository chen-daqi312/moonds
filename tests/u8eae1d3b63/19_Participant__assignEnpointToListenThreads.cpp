// Row: Participant::assignEnpointToListenThreads. Theorems: assignLoc_serves, assignLoc_mono, assignAll_serves,
// assignAll_mono, assignLoc_existing_no_new, assignLoc_fresh_one_new, assignLoc_locs_preserved.
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    Participant p(me());
    RTPSReader r1(guid(1, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(1), loc(2)}, {loc(3)}, false, 2);
    // assignLoc_fresh_one_new: each locator nobody listens on opens exactly one new thread
    CHECK(p.assignEnpointToListenThreads(&r1, 'R') == 0 && p.listenThreads().size() == 3);
    // assignLoc_serves / assignAll_serves: after assignment every locator is served for the endpoint
    CHECK(p.allLocatorsServed(&r1, 'R'));
    // unicast first then multicast: the thread order follows the locator order
    CHECK(p.listenThreads()[0]->locList[0] == loc(1) && p.listenThreads()[1]->locList[0] == loc(2) && p.listenThreads()[2]->locList[0] == loc(3));
    // assignLoc_existing_no_new: a locator that already had a thread opens none
    RTPSWriter w(guid(2, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(2)}, {loc(3)}, true, 2);
    CHECK(p.assignEnpointToListenThreads(&w, 'W') == 0 && p.listenThreads().size() == 3);
    CHECK(p.allLocatorsServed(&w, 'W'));
    // assignLoc_mono / assignAll_mono: what was served before is still served
    CHECK(p.allLocatorsServed(&r1, 'R'));
    CHECK(p.listenThreads()[1]->assocReaders.size() == 1 && p.listenThreads()[1]->assocWriters.size() == 1);
    // assignLoc_locs_preserved: existing threads keep their locators and order
    CHECK(p.listenThreads()[0]->locList.size() == 1 && p.listenThreads()[0]->locList[0] == loc(1));
    // every thread already on the locator gets the endpoint
    RTPSReader r2(guid(3, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, false, 2);
    p.addNewListenThread(loc(1), &r2, 'R');   // a second thread on loc(1)
    CHECK(p.listenThreads().size() == 4);
    RTPSWriter w2(guid(4, 0x03), NO_KEY, BEST_EFFORT, STATELESS, {loc(1)}, {}, true, 2);
    CHECK(p.assignEnpointToListenThreads(&w2, 'W') == 0 && p.listenThreads().size() == 4);
    CHECK(p.listenThreads()[0]->assocWriters.size() == 1 && p.listenThreads()[3]->assocWriters.size() == 1);
    // an incorrect type is rejected and nothing changes
    CHECK(p.assignEnpointToListenThreads(&w2, 'Q') == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE && p.listenThreads().size() == 4);
    return done("19_Participant__assignEnpointToListenThreads");
}
