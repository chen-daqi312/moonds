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
    RTPSReader r1(guid(1, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(100)}, {loc(200)}, false, 16);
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
    RTPSReader r2(guid(3, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(2)}, {}, false, 16);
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

    // ---- MessageReceiverInterpreterState ----
    // process_header_sets_source: a valid header sets source version, vendor and prefix.
    { MessageReceiver q; std::vector<octet> m = message({SUBMSG_PAD, 1, 0, 0});
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.getSourceVersion().major == 2 && q.getSourceVersion().minor == 1);
      CHECK(q.getSourceVendorId().v[0] == 1 && q.getSourceVendorId().v[1] == 2);
      for (int i = 0; i < 12; ++i) CHECK(q.getSourceGuidPrefix().value[i] == octet(40 + i));
      // reset_spec / process_starts_from_reset: destination is this participant, no timestamp.
      CHECK(q.getDestGuidPrefix() == me && !q.getHaveTimestamp()); }
    // readHeader_short / process_bad_magic: shorter than the header, or no "RTPS", is dropped.
    { MessageReceiver q; std::vector<octet> m = message({}); m.resize(19);
      CHECK(!q.processMsg(me, addr, m.data(), static_cast<short>(m.size()))); CHECK(q.dispatched().empty()); }
    // step_infoSrc: INFO_SRC replaces version, vendor and prefix, the destination stays.
    { std::vector<octet> s = {SUBMSG_INFO_SRC, 1, 20, 0, 0, 0, 0, 0, 2, 2, 9, 9};
      for (int i = 0; i < 12; ++i) s.push_back(static_cast<octet>(60 + i));
      MessageReceiver q; std::vector<octet> m = message(s);
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.getSourceVersion().minor == 2 && q.getSourceVendorId().v[0] == 9);
      CHECK(q.getSourceGuidPrefix().value[0] == 60 && q.getDestGuidPrefix() == me); }
    // step_infoTs_set / step_infoTs_invalidate.
    { std::vector<octet> s = {SUBMSG_INFO_TS, 1, 8, 0, 5, 0, 0, 0, 0, 0, 0, 0,   // set, then
                              SUBMSG_INFO_TS, 3, 0, 0};                          // invalidate
      MessageReceiver q; std::vector<octet> m = message(s);
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(!q.getHaveTimestamp() && q.dispatched().size() == 2);
      std::vector<octet> s1(s.begin(), s.begin() + 12); std::vector<octet> m1 = message(s1);
      CHECK(q.processMsg(me, addr, m1.data(), static_cast<short>(m1.size())));
      CHECK(q.getHaveTimestamp() && q.getTimestamp().seconds == 5); }
    // walk_skip_unknown / walk_skip_pad / walk_delivery_count: PAD and an unknown kind change
    // nothing; the user submessages reached are each delivered once.
    { std::vector<octet> s = {SUBMSG_PAD, 1, 0, 0, 0x7F, 1, 2, 0, 0xAA, 0xBB,
                              SUBMSG_DATA, 1, 0, 0, SUBMSG_GAP, 1, 0, 0};
      MessageReceiver q; std::vector<octet> m = message(s);
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.getDestGuidPrefix() == me && q.dispatched().size() == 4);
      size_t users = 0;
      for (const auto& d : q.dispatched())
          if (d.action.handled && (d.action.handler == SubmessageHandler::Data || d.action.handler == SubmessageHandler::Gap)) ++users;
      CHECK(users == 2 && !q.dispatched()[1].action.handled);
      // walk_stops_at_last / walk_end: only the submessage reaching the end is marked last.
      for (size_t i = 0; i + 1 < q.dispatched().size(); ++i) CHECK(!q.dispatched()[i].last);
      CHECK(q.dispatched().back().last); }
    // A zero-length user submessage is not the last one: the walk goes on past it.
    { std::vector<octet> s = {SUBMSG_DATA, 1, 0, 0, SUBMSG_HEARTBEAT, 1, 0, 0};
      MessageReceiver q; std::vector<octet> m = message(s);
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.dispatched().size() == 2 && !q.dispatched()[0].last && q.dispatched()[1].last); }
    // infoDst_then_user / forMe_other: after INFO_DST with another prefix the destination is not me;
    // an unknown prefix afterwards brings it back (step_infoDst_unknown).
    { std::vector<octet> s = known; s.insert(s.end(), {SUBMSG_DATA, 1, 0, 0});
      MessageReceiver q; std::vector<octet> m = message(s);
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(!(q.getDestGuidPrefix() == me) && q.getDestGuidPrefix().value[0] == 90);
      std::vector<octet> s2 = s; s2.insert(s2.end(), unknown.begin(), unknown.end());
      std::vector<octet> m2b = message(s2);
      CHECK(q.processMsg(me, addr, m2b.data(), static_cast<short>(m2b.size())));
      CHECK(q.getDestGuidPrefix() == me); }

    // ---- Delivery: DATA, HEARTBEAT, GAP and ACKNACK carry the current interpreter state ----
    // fresh_user_forMe / walk_delivers_current_state: right after the header a DATA is for me and
    // sees the header's source prefix.
    { MessageReceiver q; std::vector<octet> m = message({SUBMSG_DATA, 1, 0, 0});
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.deliveries().size() == 1 && q.deliveries()[0].kind == SubmessageHandler::Data);
      CHECK(q.deliveries()[0].index == 0 && deliveredForMe(me, q.deliveries()[0]));
      CHECK(q.deliveries()[0].state.sourceGuidPrefix == q.getSourceGuidPrefix()); }
    // infoDst_then_user / forMe_other: INFO_DST(known) before a HEARTBEAT addresses it elsewhere;
    // INFO_DST(unknown) then brings the next ACKNACK back to me. INFO_TS before a GAP is seen by it.
    { std::vector<octet> s = known;
      s.insert(s.end(), {SUBMSG_HEARTBEAT, 1, 0, 0});
      s.insert(s.end(), unknown.begin(), unknown.end());
      s.insert(s.end(), {SUBMSG_INFO_TS, 1, 8, 0, 7, 0, 0, 0, 0, 0, 0, 0, SUBMSG_GAP, 1, 0, 0,
                         SUBMSG_ACKNACK, 1, 0, 0});
      MessageReceiver q; std::vector<octet> m = message(s);
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.deliveries().size() == 3);
      CHECK(q.deliveries()[0].kind == SubmessageHandler::Heartbeat && !deliveredForMe(me, q.deliveries()[0]));
      CHECK(q.deliveries()[0].state.destGuidPrefix.value[0] == 90 && !q.deliveries()[0].state.haveTimestamp);
      CHECK(q.deliveries()[1].kind == SubmessageHandler::Gap && deliveredForMe(me, q.deliveries()[1]));
      CHECK(q.deliveries()[1].state.haveTimestamp && q.deliveries()[1].state.timestamp.seconds == 7);
      CHECK(q.deliveries()[2].kind == SubmessageHandler::AckNack && q.deliveries()[2].index == 5); }
    // walk_delivery_count / step_inert: PAD, INFO_* and unknown kinds are never delivered.
    { MessageReceiver q; std::vector<octet> m = message({SUBMSG_PAD, 1, 0, 0, 0x7F, 1, 0, 0, SUBMSG_INFO_TS, 3, 0, 0});
      CHECK(q.processMsg(me, addr, m.data(), static_cast<short>(m.size())));
      CHECK(q.dispatched().size() == 3 && q.deliveries().empty()); }
    // process_bad_magic: a dropped message delivers nothing; the next one starts from no deliveries.
    { MessageReceiver q; std::vector<octet> m = message({SUBMSG_DATA, 1, 0, 0}); m[0] = 'X';
      CHECK(!q.processMsg(me, addr, m.data(), static_cast<short>(m.size())) && q.deliveries().empty()); }

    // ---- ParticipantListenRegistry: the remaining sentences ----
    { GuidPrefix_t pp; pp.value[0] = 8; Participant q(pp);
      RTPSReader ra(guid(11, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(10)}, {loc(20)}, false, 16);
      RTPSReader rb(guid(12, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(10)}, {}, false, 16);
      RTPSReader rc(guid(13, 0x07), NO_KEY, BEST_EFFORT, STATELESS, {loc(30)}, {}, false, 16);
      CHECK(q.addReader(&ra) == 0 && q.addReader(&rb) == 0 && q.addReader(&rc) == 0);
      // assignLoc_fresh_one_new: every locator nobody listens on opens exactly one thread.
      CHECK(q.assignEnpointToListenThreads(&ra, 'R') == 0 && q.listenThreads().size() == 2);
      // assignLoc_existing_no_new / attach_keeps: loc(10) is reused, ra stays attached.
      CHECK(q.assignEnpointToListenThreads(&rb, 'R') == 0 && q.listenThreads().size() == 2);
      CHECK(q.listenThreads()[0]->assocReaders.size() == 2);
      // assignLoc_locs_preserved / assignAll_mono: existing threads keep locators and endpoints.
      CHECK(q.assignEnpointToListenThreads(&rc, 'R') == 0 && q.listenThreads().size() == 3);
      CHECK(q.listenThreads()[0]->locList.size() == 1 && q.listenThreads()[0]->locList[0] == loc(10));
      CHECK(q.listenThreads()[1]->locList[0] == loc(20) && q.listenThreads()[1]->assocReaders.size() == 1);
      // A writer on a reader's locator is attached to that thread as a writer, readers untouched.
      WriterParams wq; wq.unicastLocatorList = {loc(30)};
      StatelessWriter* wx = q.createStatelessWriter(guid(14, 0x03), wq);
      CHECK(wx != nullptr && q.listenThreads().size() == 3);
      CHECK(q.listenThreads()[2]->assocWriters.size() == 1 && q.listenThreads()[2]->assocReaders.size() == 1);
      // removeEp_keeps_shared_thread / removeEp_keeps_others: removing ra keeps the loc(10)
      // thread (rb still on it), closes the loc(20) one, and rb, rc and the writer stay.
      CHECK(q.removeEndpoint(guid(11, 0x04)));
      CHECK(q.readers().size() == 2 && q.writers().size() == 1 && q.listenThreads().size() == 2);
      CHECK(q.listenThreads()[0]->locList[0] == loc(10) && q.listenThreads()[0]->assocReaders.size() == 1);
      CHECK(q.listenThreads()[0]->assocReaders[0] == &rb);
      // removeEp_gone: a second removal of the same GUID finds nothing.
      CHECK(!q.removeEndpoint(guid(11, 0x04)) && q.listenThreads().size() == 2);
      // Removing the writer leaves the loc(30) thread alive for rc (removeEp_threads_live).
      CHECK(q.removeEndpoint(guid(14, 0x03)) && q.writers().empty() && q.listenThreads().size() == 2);
      CHECK(q.listenThreads()[1]->assocWriters.empty() && q.listenThreads()[1]->assocReaders.size() == 1);
      // The last endpoints go: no listen thread is left.
      CHECK(q.removeEndpoint(guid(12, 0x04)) && q.removeEndpoint(guid(13, 0x07)) && q.listenThreads().empty()); }
    // ---- Served: after creation every locator of the endpoint is served for it ----
    { GuidPrefix_t pp; pp.value[0] = 9; Participant q(pp);
      RTPSReader rd(guid(21, 0x04), NO_KEY, BEST_EFFORT, STATELESS, {loc(40)}, {loc(41)}, false, 16);
      CHECK(q.addReader(&rd) == 0 && !q.isServed(&rd, 'R', loc(40)));
      CHECK(q.assignEnpointToListenThreads(&rd, 'R') == 0 && q.allLocatorsServed(&rd, 'R'));
      // Served depends on the type it was attached as, and parse_reject: any other type is not served.
      CHECK(!q.isServed(&rd, 'W', loc(40)) && !q.isServed(&rd, 'X', loc(40)) && !q.isServed(&rd, 'R', loc(42)));
      // createStatelessWriter_spec: the parameters are kept, and unicast and multicast locators are
      // all served, one of them on the reader's existing thread (no new thread for it).
      WriterParams wp; wp.unicastLocatorList = {loc(40), loc(43)}; wp.multicastLocatorList = {loc(44)};
      wp.pushMode = false; wp.historySize = 7; wp.heartbeatPeriod = Time_t{2, 0}; wp.resendDataPeriod = Time_t{5, 0};
      StatelessWriter* w = q.createStatelessWriter(guid(22, 0x03), wp);
      CHECK(w != nullptr && q.allLocatorsServed(w, 'W') && q.listenThreads().size() == 4);
      CHECK(!w->pushMode && w->heartbeatPeriod.seconds == 2 && w->resendDataPeriod.seconds == 5);
      // assignAll_mono: the reader stays served after the writer's assignment.
      CHECK(q.allLocatorsServed(&rd, 'R'));
      // removeEp_detached: once removed, the writer is served nowhere; the reader still is.
      CHECK(q.removeEndpoint(guid(22, 0x03)) && q.listenThreads().size() == 2 && q.allLocatorsServed(&rd, 'R')); }
    DONE();
}
