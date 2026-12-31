// Unit u40d97b1eb6: listen-thread registry (ParticipantListenRegistry) and receiver INFO_DST state.
#include <cstdio>
#include <vector>

#include "check.hpp"
#include "moonds/rtps/MessageReceiver.hpp"
#include "moonds/rtps/Participant.hpp"
#include "moonds/rtps_error_codes.h"

using namespace moonds::rtps;

static Locator_t loc(uint32_t port) { Locator_t l; l.port = port; l.address[15] = 1; return l; }
static GUID_t guid(octet n, octet kind) { GUID_t g; g.guidPrefix.value[0] = 7; g.entityId.value[2] = n; g.entityId.value[3] = kind; return g; }
static std::vector<octet> message(const std::vector<octet>& subs) {
    std::vector<octet> m = {'R', 'T', 'P', 'S', 2, 1, 1, 2};
    for (int i = 0; i < 12; ++i) m.push_back(static_cast<octet>(40 + i));
    m.insert(m.end(), subs.begin(), subs.end());
    return m;
}

int main() {
    GuidPrefix_t me; me.value[0] = 7;
    Participant p(me);

    // parse_spec / parse_reject: only 'W' and 'R'.
    ListenThread scratch;
    RTPSReader r1(guid(1, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(100)}, {loc(200)});
    CHECK(addEndpoint(scratch, &r1, 'R') == 0 && scratch.assocReaders.size() == 1);
    CHECK(addEndpoint(scratch, &r1, 'W') == 0 && scratch.assocWriters.size() == 1);
    CHECK(addEndpoint(scratch, &r1, 'X') == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
    CHECK(scratch.assocWriters.size() == 1 && scratch.assocReaders.size() == 1);

    // newThread_spec: one locator, endpoint attached; a bad type creates nothing.
    CHECK(p.addNewListenThread(loc(1), &r1, 'Q') == nullptr && p.listenThreads().empty());
    ListenThread* t = p.addNewListenThread(loc(1), &r1, 'R');
    CHECK(t != nullptr && t->locList.size() == 1 && t->locList[0] == loc(1));
    CHECK(t->assocReaders.size() == 1 && t->assocWriters.empty());
    p.removeEndpoint(guid(0, 0));  // absent: no effect on the thread
    CHECK(p.listenThreads().size() == 1);

    // createStatelessWriter_spec: every unicast and multicast locator is served.
    WriterParams wp; wp.unicastLocatorList = {loc(1), loc(2)}; wp.multicastLocatorList = {loc(3)};
    wp.pushMode = false; wp.historySize = 5;
    StatelessWriter* w = p.createStatelessWriter(guid(2, 0x03), wp);
    CHECK(w != nullptr && w->pushMode == false && w->stateKind == STATELESS);
    CHECK(p.writers().size() == 1);
    // assignLoc_existing_no_new: loc(1) existed, locs 2 and 3 open one thread each.
    CHECK(p.listenThreads().size() == 3);
    CHECK(p.listenThreads()[0]->assocWriters.size() == 1 && p.listenThreads()[0]->assocReaders.size() == 1);
    for (const auto& th : p.listenThreads()) CHECK(th->assocWriters.size() == 1);

    // assignAll_serves for a reader sharing a locator with the writer.
    RTPSReader r2(guid(3, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(2)}, {});
    CHECK(p.assignEnpointToListenThreads(&r2, 'R') == 0);
    CHECK(p.listenThreads().size() == 3 && p.listenThreads()[1]->assocReaders.size() == 1);
    CHECK(p.assignEnpointToListenThreads(&r2, 'Z') == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);
    CHECK(p.assignEnpointToListenThreads(nullptr, 'R') == ERR_PARTICIPANT_INCORRECT_ENDPOINT_TYPE);

    // removeEp_absent: false, nothing changes.
    CHECK(!p.removeEndpoint(guid(9, 0x03)) && p.listenThreads().size() == 3 && p.writers().size() == 1);
    // removeEp_present / detached / threads_live: the writer goes, its sole threads close.
    CHECK(p.removeEndpoint(guid(2, 0x03)));
    CHECK(p.writers().empty());
    CHECK(p.listenThreads().size() == 2 && p.listenThreads()[0]->locList[0] == loc(1) && p.listenThreads()[1]->locList[0] == loc(2));  // loc(3) thread closed
    for (const auto& th : p.listenThreads()) { CHECK(th->live()); CHECK(th->assocWriters.empty()); }

    // Receiver: INFO_DST unknown prefix = this participant; known prefix replaces it.
    MessageReceiver rx;
    octet addr[16] = {0};
    std::vector<octet> known = {SUBMSG_INFO_DST, 1, 12, 0};
    for (int i = 0; i < 12; ++i) known.push_back(static_cast<octet>(90 + i));
    std::vector<octet> m1 = message(known);
    CHECK(rx.processMsg(me, addr, m1.data(), static_cast<short>(m1.size())));
    CHECK(rx.getDestGuidPrefix().value[0] == 90);
    std::vector<octet> unknown = {SUBMSG_INFO_DST, 1, 12, 0};
    for (int i = 0; i < 12; ++i) unknown.push_back(0);
    std::vector<octet> m2 = message(unknown);
    CHECK(rx.processMsg(me, addr, m2.data(), static_cast<short>(m2.size())));
    CHECK(rx.getDestGuidPrefix() == me);
    // process_bad_magic: dropped, no state change.
    std::vector<octet> m3 = m1; m3[0] = 'X';
    CHECK(!rx.processMsg(me, addr, m3.data(), static_cast<short>(m3.size())));
    DONE();
}
