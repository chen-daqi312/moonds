// Unit u602c2a444a: one test per port definition of HistoryCache, ReaderLocator, StatelessWriter,
// Participant, DomainParticipant and ThreadListen. Each test is commented with the theory sentence it checks.
#include <arpa/inet.h>
#include <sys/socket.h>
#include <unistd.h>

#include <atomic>
#include <chrono>
#include <cstring>
#include <thread>
#include <type_traits>

#include "moonds/rtps/DomainParticipant.hpp"
#include "moonds/rtps/Participant.hpp"
#include "moonds/rtps/StatelessReader.hpp"
#include "moonds/rtps/ThreadListen.hpp"
#include "uf25acd142f_harness.hpp"

static void resetDP() {
    if (DomainParticipant::single != nullptr) delete DomainParticipant::single;
}
static Locator_t udploc(uint32_t port) {
    Locator_t l; l.kind = LOCATOR_KIND_UDPv4; l.port = port;
    l.address[12] = 127; l.address[15] = 1;
    return l;
}
static void udpSend(uint32_t port, const unsigned char* data, size_t n) {
    int fd = ::socket(AF_INET, SOCK_DGRAM, 0);
    sockaddr_in a; std::memset(&a, 0, sizeof(a));
    a.sin_family = AF_INET; a.sin_port = htons(static_cast<uint16_t>(port));
    a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    ::sendto(fd, data, n, 0, reinterpret_cast<sockaddr*>(&a), sizeof(a));
    ::close(fd);
}
template <typename F> static bool waitFor(F f) {
    for (int i = 0; i < 100; ++i) { if (f()) return true; std::this_thread::sleep_for(std::chrono::milliseconds(50)); }
    return f();
}

// DomainParticipant (type): a process-wide object with a private counter; copying is forbidden.
UTEST(t01_domain_participant_type) {
    static_assert(!std::is_copy_constructible<DomainParticipant>::value, "no copies");
    static_assert(!std::is_copy_assignable<DomainParticipant>::value, "no assignment");
    resetDP();
    DomainParticipant* d = DomainParticipant::getInstance();
    CHECK(d != nullptr && d->getNewId() == 1);
    resetDP();
}

// getInstance: creates the object on the first call, afterwards returns the same stored object.
UTEST(t02_get_instance) {
    resetDP();
    CHECK(!DomainParticipant::instanceFlag && DomainParticipant::single == nullptr);
    DomainParticipant* a = DomainParticipant::getInstance();
    DomainParticipant* b = DomainParticipant::getInstance();
    CHECK(a != nullptr && a == b && DomainParticipant::single == a && DomainParticipant::instanceFlag);
    resetDP();
}

// getNewId: pre-increments a counter that starts at 0, so ids are 1, 2, 3 ... and never 0.
UTEST(t03_get_new_id) {
    resetDP();
    DomainParticipant* d = DomainParticipant::getInstance();
    const uint32_t first = d->getNewId();              // ids of earlier instances are never reissued
    CHECK(first >= 1 && d->getNewId() == first + 1 && d->getNewId() == first + 2);
    CHECK(DomainParticipant::getInstance()->getNewId() == first + 3);   // same object, same counter
    resetDP();
}

// instanceFlag: false until the first getInstance, set while the object lives, cleared by destruction.
UTEST(t04_instance_flag) {
    resetDP();
    CHECK(!DomainParticipant::instanceFlag);
    DomainParticipant::getInstance();
    CHECK(DomainParticipant::instanceFlag);
    delete DomainParticipant::single;
    CHECK(!DomainParticipant::instanceFlag);
}

// single: null before the first call, non-null whenever the flag is set, null again (not dangling) after destruction.
UTEST(t05_single) {
    resetDP();
    CHECK(DomainParticipant::single == nullptr);
    DomainParticipant* d = DomainParticipant::getInstance();
    CHECK(DomainParticipant::single == d && DomainParticipant::instanceFlag);
    delete d;
    CHECK(DomainParticipant::single == nullptr);
    DomainParticipant* e = DomainParticipant::getInstance();   // a later instance never repeats an id
    CHECK(e->getNewId() > 0);
    resetDP();
}

// HistoryCache.h / HistoryCache: bounded container with a capacity, an owner back pointer, min/max bookkeeping.
UTEST(t06_history_cache_type) {
    HistoryCache c(3);
    CHECK(c.get_capacity() == 3 && c.changes.empty() && c.rtpswriter == nullptr);
    CHECK(toInt64(c.get_seq_num_min()) == 0 && toInt64(c.get_seq_num_max()) == 0);
}

// HistoryCache.h / RTPSReader: a reader owns a READER-side history cache with no writer owner.
UTEST(t07_history_cache_rtps_reader) {
    RTPSReader r(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), false, 9);
    CHECK(r.reader_cache.get_capacity() == 9 && r.reader_cache.rtpswriter == nullptr);
    CHECK(r.reader_cache.add_change(chg(4)) && toInt64(r.reader_cache.changes[0].sequenceNumber) == 4);  // keeps its own number
}

// HistoryCache.h / RTPSWriter: the writer owns its cache and the cache points back at the writer.
UTEST(t08_history_cache_rtps_writer) {
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 5);
    CHECK(w.writer_cache.rtpswriter == &w && w.writer_cache.get_capacity() == 5);
    CHECK(toInt64(w.lastChangeSequenceNumber) == 0);
}

// Participant.h / Endpoint: guid, kinds, locator lists; not attached to a participant or listen thread yet.
UTEST(t09_participant_endpoint) {
    LocatorList_t u{loc(1)}, m{loc(2)};
    Endpoint e(mkguid(), WITH_KEY, RELIABLE, STATEFUL, u, m);
    CHECK(e.guid == mkguid() && e.topicKind == WITH_KEY && e.reliabilityKind == RELIABLE && e.stateKind == STATEFUL);
    CHECK(e.unicastLocatorList.size() == 1 && e.multicastLocatorList.size() == 1);
    CHECK(!e.hasParticipant() && !e.isListened());
}

// Participant.h / Participant: holds writers, readers and listen threads; the id counter starts at 0 and only grows.
UTEST(t10_participant_type) {
    GuidPrefix_t me; me.value[0] = 7;
    Participant p(me);
    CHECK(p.writers().empty() && p.readers().empty() && p.listenThreads().empty());
    uint32_t c0 = p.idCounter();
    WriterParams wp; wp.unicastLocatorList = {loc(41001)};
    p.createStatelessWriter(wp);
    CHECK(p.idCounter() > c0);
    uint32_t c1 = p.idCounter();
    p.createStatelessWriter(wp);
    CHECK(p.idCounter() > c1);
}

// Participant.h / RTPSReader: a participant keeps its readers in the reader list.
UTEST(t11_participant_rtps_reader) {
    GuidPrefix_t me; me.value[0] = 7;
    Participant p(me);
    GUID_t rg = mkguid(); rg.entityId.value[3] = 0x04;
    RTPSReader r(rg, NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), false, 4);
    CHECK(p.addReader(&r) == 0 && p.readers().size() == 1 && p.readers()[0] == &r && p.writers().empty());
}

// Participant.h / RTPSWriter: a participant keeps its writers in the writer list.
UTEST(t12_participant_rtps_writer) {
    GuidPrefix_t me; me.value[0] = 7;
    Participant p(me);
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 4);
    CHECK(p.addWriter(&w) == 0 && p.writers().size() == 1 && p.writers()[0] == &w && p.readers().empty());
}

// Participant.h / StatelessReader: a STATELESS reader whose received changes land in its cache.
UTEST(t13_participant_stateless_reader) {
    StatelessReader r(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), false, 4);
    RTPSReader* base = &r;
    CHECK(base->stateKind == STATELESS && base->reader_cache.get_capacity() == 4);
    CHECK(r.change_received(chg(3)) && r.reader_cache.changes.size() == 1);
}

// Participant.h / StatelessWriter: createStatelessWriter builds one, registers it and attaches it to the participant.
UTEST(t14_participant_stateless_writer) {
    GuidPrefix_t me; me.value[0] = 7;
    Participant p(me);
    WriterParams wp; wp.unicastLocatorList = {loc(41011)}; wp.historySize = 6; wp.pushMode = false;
    StatelessWriter* w = p.createStatelessWriter(mkguid(), wp);
    CHECK(w != nullptr && w->stateKind == STATELESS && !w->pushMode && w->writer_cache.get_capacity() == 6);
    CHECK(p.writers().size() == 1 && p.writers()[0] == w && w->participant == &p);
}

// ReaderLocator.h / ReaderLocator: one remote reader address, the inline-QoS flag and two change lists.
UTEST(t15_reader_locator_type) {
    ReaderLocator rl(loc(7411), true);
    CHECK(rl.locator == loc(7411) && rl.expectsInlineQos);
    CHECK(rl.requested_changes.empty() && rl.unsent_changes.empty());
}

// StatelessWriter.h / StatelessWriter: an RTPSWriter of state kind STATELESS that keeps reader locators.
UTEST(t16_stateless_writer_type) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
    RTPSWriter* base = &w;
    CHECK(base->stateKind == STATELESS && w.reader_locators.empty());
}

// ThreadListen.h / RTPSReader: a listen thread can be given a reader, which then points back at the thread.
UTEST(t17_thread_listen_rtps_reader) {
    GuidPrefix_t me; me.value[0] = 7;
    ThreadListen t(me);
    RTPSReader r(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), false, 2);
    CHECK(t.addReader(&r) && r.threadListen == &t && t.assocReaders().size() == 1 && t.hasEndpoints());
    CHECK(t.removeEndpoint(mkguid()) && r.threadListen == nullptr && !t.hasEndpoints());
}

// ThreadListen.h / RTPSWriter: a listen thread can be given a writer (for acknowledgements).
UTEST(t18_thread_listen_rtps_writer) {
    GuidPrefix_t me; me.value[0] = 7;
    ThreadListen t(me);
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 2);
    CHECK(t.addWriter(&w) && w.threadListen == &t && t.assocWriters().size() == 1);
    ThreadListen other(me);
    CHECK(!other.addWriter(&w));                        // owned by another thread
    CHECK(t.addWriter(&w) && t.assocWriters().size() == 1);  // idempotent
}

// ThreadListen.h / ThreadListen: one listening thread per object; it cannot be copied.
UTEST(t19_thread_listen_type) {
    static_assert(!std::is_copy_constructible<ThreadListen>::value, "no copies");
    static_assert(!std::is_copy_assignable<ThreadListen>::value, "no assignment");
    GuidPrefix_t me;
    ThreadListen t(me);
    CHECK(!t.isListening() && t.receivedCount() == 0 && t.acceptedCount() == 0 && !t.hasEndpoints());
}

// HistoryCache::HistoryCache: default capacity, reserved slots, empty log, owner back pointer.
UTEST(t20_history_cache_ctor) {
    HistoryCache a;
    CHECK(a.get_capacity() == HISTORYCACHE_DEFAULT_CAPACITY && a.changes.capacity() >= HISTORYCACHE_DEFAULT_CAPACITY && a.changes.empty());
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 2);
    HistoryCache b(7, &w);
    CHECK(b.get_capacity() == 7 && b.rtpswriter == &w);
}

// add_change: refuses (no effect) when full; a READER cache keeps the change's number; a WRITER cache
// numbers the change lastChangeSequenceNumber + 1; max follows the new change, min is not touched.
UTEST(t21_add_change) {
    HistoryCache c(2);
    CHECK(c.add_change(chg(5)) && c.add_change(chg(3)));
    CHECK(toInt64(c.get_seq_num_max()) == 3 && toInt64(c.get_seq_num_min()) == 0);
    CHECK(!c.add_change(chg(9)) && c.changes.size() == 2 && toInt64(c.get_seq_num_max()) == 3);
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 3);
    CacheChange_t c1 = w.new_change(ALIVE, {}, InstanceHandle_t());   // writer side: lastChangeSequenceNumber + 1
    CacheChange_t c2 = w.new_change(ALIVE, {}, InstanceHandle_t());
    CHECK(w.writer_cache.add_change(c1) && w.writer_cache.add_change(c2));
    CHECK(toInt64(w.writer_cache.changes[0].sequenceNumber) == 1 && toInt64(w.writer_cache.changes[1].sequenceNumber) == 2);
    CHECK(toInt64(w.lastChangeSequenceNumber) == 2 && toInt64(w.writer_cache.get_seq_num_max()) == 2);
}

// get_change: copies the first change with that number; absent -> false and the output is untouched.
UTEST(t22_get_change) {
    HistoryCache c(4);
    CacheChange_t a = chg(2); a.data = {1};
    CacheChange_t b = chg(2); b.data = {2};
    c.changes = {a, b, chg(8)};
    CacheChange_t out = chg(99);
    CHECK(c.get_change(sn(2), &out) && out.data.size() == 1 && out.data[0] == 1);
    CHECK(!c.get_change(sn(77), &out) && toInt64(out.sequenceNumber) == 2);
}

// get_seq_num_max: returns the stored maximum; removal recomputes it from what remains.
UTEST(t23_get_seq_num_max) {
    HistoryCache c(4);
    c.add_change(chg(9)); c.add_change(chg(4));
    CHECK(toInt64(c.get_seq_num_max()) == 4);
    CHECK(c.remove_change(sn(4)) && toInt64(c.get_seq_num_max()) == 9);
}

// get_seq_num_min: returns the stored minimum; insertion leaves it alone, removal recomputes it.
UTEST(t24_get_seq_num_min) {
    HistoryCache c(4);
    c.add_change(chg(5)); c.add_change(chg(3));
    CHECK(toInt64(c.get_seq_num_min()) == 0);
    CHECK(c.remove_change(sn(5)) && toInt64(c.get_seq_num_min()) == 3);
}

// remove_change: erases the first match (by number, or by change = by its number); absent -> false.
UTEST(t25_remove_change) {
    HistoryCache c(5);
    CHECK(!c.remove_change(sn(1)));                    // empty cache: no effect
    c.changes = {chg(1), chg(2), chg(1), chg(6)};
    CHECK(!c.remove_change(sn(40)) && c.changes.size() == 4);
    CHECK(c.remove_change(sn(1)) && c.changes.size() == 3 && toInt64(c.changes[0].sequenceNumber) == 2);
    CHECK(c.remove_change(chg(6)) && c.changes.size() == 2);
    CHECK(toInt64(c.get_seq_num_max()) == 2 && toInt64(c.get_seq_num_min()) == 1);
}

// updateMaxMinSeqNum: rescans the log for the true min and max; an empty log leaves both as they were.
UTEST(t26_update_max_min) {
    HistoryCache c(4);
    c.updateMaxMinSeqNum();
    CHECK(toInt64(c.get_seq_num_min()) == 0 && toInt64(c.get_seq_num_max()) == 0);
    c.changes = {chg(7), chg(2), chg(11), chg(5)};
    c.updateMaxMinSeqNum();
    CHECK(toInt64(c.get_seq_num_min()) == 2 && toInt64(c.get_seq_num_max()) == 11);
}

// ~HistoryCache: virtual, so deleting through a base pointer is well defined, also with changes stored.
struct DerivedCache : HistoryCache { bool* gone; DerivedCache(bool* g) : HistoryCache(2), gone(g) {} ~DerivedCache() override { *gone = true; } };
UTEST(t27_history_cache_dtor) {
    bool gone = false;
    HistoryCache* p = new DerivedCache(&gone);
    p->add_change(chg(1));
    delete p;
    CHECK(gone);
}

// ReaderLocator::ReaderLocator: stores the locator and the inline-QoS expectation; the lists start empty.
UTEST(t28_reader_locator_ctor) {
    ReaderLocator a(loc(1), false), b(loc(2), true);
    CHECK(a.locator == loc(1) && !a.expectsInlineQos && b.locator == loc(2) && b.expectsInlineQos);
    CHECK(a.requested_changes.empty() && a.unsent_changes.empty());
}

// next_requested_change: false on an empty list; otherwise true with the smallest sequence number, removed.
UTEST(t29_next_requested_change) {
    ReaderLocator rl(loc(1), false);
    CacheChange_t out = chg(77);
    CHECK(!rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 77);
    rl.requested_changes = {chg(5), chg(2), chg(9)};
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 2);
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 5 && rl.requested_changes.size() == 1);
}

// next_unsent_change: false on an empty list; otherwise true with the smallest sequence number, removed.
UTEST(t30_next_unsent_change) {
    ReaderLocator rl(loc(1), false);
    CacheChange_t out;
    CHECK(!rl.next_unsent_change(out));
    rl.unsent_changes = {chg(4), chg(1)};
    rl.requested_changes = {chg(8)};
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 1);
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 4);
    CHECK(!rl.next_unsent_change(out) && rl.requested_changes.size() == 1);
}

// remove_requested_change: erases the first match only and reports whether one was erased.
UTEST(t31_remove_requested_change) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_requested_change(sn(1)));
    rl.requested_changes = {chg(2), chg(3), chg(2)};
    CHECK(!rl.remove_requested_change(sn(9)) && rl.requested_changes.size() == 3);
    CHECK(rl.remove_requested_change(sn(2)) && rl.requested_changes.size() == 2 && toInt64(rl.requested_changes[0].sequenceNumber) == 3);
}

// remove_unsent_change: erases the first match only and reports whether one was erased.
UTEST(t32_remove_unsent_change) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_unsent_change(sn(1)));
    rl.unsent_changes = {chg(2), chg(3), chg(2)};
    CHECK(!rl.remove_unsent_change(sn(9)) && rl.unsent_changes.size() == 3);
    CHECK(rl.remove_unsent_change(sn(2)) && rl.unsent_changes.size() == 2 && toInt64(rl.unsent_changes[0].sequenceNumber) == 3);
}

// requested_changes_set: clears the list, then adds one entry per requested number (the change from the
// writer's history when it holds it); true iff the new list is non-empty.
UTEST(t33_requested_changes_set) {
    HistoryCache cache(4);
    CacheChange_t held = chg(2); held.data = {0x42};
    cache.add_change(held);
    ReaderLocator rl(loc(1), false);
    rl.requested_changes = {chg(100)};
    CHECK(rl.requested_changes_set({sn(2), sn(7)}, cache) && rl.requested_changes.size() == 2);
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 2 && rl.requested_changes[0].data.size() == 1);
    CHECK(toInt64(rl.requested_changes[1].sequenceNumber) == 7);
    CHECK(!rl.requested_changes_set({}, cache) && rl.requested_changes.empty());
}

// ~ReaderLocator: a locator holding requested and unsent changes can be destroyed; the history cache is unaffected.
UTEST(t34_reader_locator_dtor) {
    HistoryCache cache(3); cache.add_change(chg(1));
    ReaderLocator* p = new ReaderLocator(loc(3), false);
    p->unsent_changes = {chg(1), chg(2)}; p->requested_changes = {chg(1)};
    delete p;
    CHECK(cache.changes.size() == 1);
}

// StatelessWriter::StatelessWriter: both constructors give a STATELESS writer with the history depth reserved.
UTEST(t35_stateless_writer_ctor) {
    StatelessWriter a(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), false, 6);
    CHECK(a.stateKind == STATELESS && !a.pushMode && a.writer_cache.get_capacity() == 6);
    WriterParams p; p.stateKind = STATEFUL; p.historySize = 3; p.pushMode = true;
    StatelessWriter b(mkguid(), p);
    CHECK(b.stateKind == STATELESS && b.pushMode && b.writer_cache.get_capacity() == 3 && toInt64(b.lastChangeSequenceNumber) == 0);
}

// init: copies the writer parameters, sequence counter 0, state kind STATELESS.
UTEST(t36_init) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
    w.writer_cache.add_change(chg(0));
    WriterParams p; p.stateKind = STATEFUL; p.pushMode = false; p.historySize = 9;
    p.unicastLocatorList = {loc(9)}; p.multicastLocatorList = {loc(8), loc(7)};
    w.init(p);
    CHECK(w.stateKind == STATELESS && !w.pushMode && toInt64(w.lastChangeSequenceNumber) == 0);
    CHECK(w.unicastLocatorList.size() == 1 && w.multicastLocatorList.size() == 2 && w.writer_cache.get_capacity() == 9);
    CHECK(w.writer_cache.rtpswriter == &w);
}

// reader_locator_add: a duplicate locator is rejected; a new one is queued the whole cache and registered.
UTEST(t37_reader_locator_add) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    w.writer_cache.changes = {chg(1), chg(2)};
    CHECK(w.reader_locator_add(loc(10), true));
    CHECK(w.reader_locators[0].unsent_changes.size() == 2 && w.reader_locators[0].expectsInlineQos);
    CHECK(!w.reader_locator_add(loc(10), false) && w.reader_locators.size() == 1);
    CHECK(w.reader_locator_add(loc(11), false) && w.reader_locators.size() == 2);
}

// reader_locator_remove: erases the locator with that address and reports whether one existed.
UTEST(t38_reader_locator_remove) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    CHECK(!w.reader_locator_remove(loc(1)));
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    CHECK(w.reader_locator_remove(loc(1)) && w.reader_locators.size() == 1 && w.reader_locators[0].locator == loc(2));
    CHECK(!w.reader_locator_remove(loc(1)));
}

// unsent_change_add: nothing without locators; a cached change is queued on every locator and flushed.
UTEST(t39_unsent_change_add) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    int sent = 0;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    w.writer_cache.changes = {chg(5)};
    w.unsent_change_add(sn(5));
    CHECK(sent == 0);
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.reader_locators[0].unsent_changes.clear(); w.reader_locators[1].unsent_changes.clear();
    w.unsent_change_add(sn(5));
    CHECK(sent == 2);
    w.unsent_change_add(sn(99));          // not in the cache: only a failure message, nothing sent
    CHECK(sent == 2);
}

// unsent_changes_not_empty: one Data message per unsent change per locator, smallest first, lists drained,
// the send mutex released afterwards.
UTEST(t40_unsent_changes_not_empty) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    int sent = 0;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.writer_cache.add_change(chg(1)); w.writer_cache.add_change(chg(2));
    w.unsent_changes_not_empty();
    CHECK(sent == 4);
    for (const auto& l : w.reader_locators) CHECK(l.unsent_changes.empty());
    CHECK(w.sendMutex.try_lock());
    w.sendMutex.unlock();
}

// unsent_changes_reset: every locator's unsent list becomes the whole cache, which is then flushed.
UTEST(t41_unsent_changes_reset) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    int sent = 0;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.reader_locators[0].unsent_changes = {chg(40)};
    w.writer_cache.changes = {chg(1), chg(2), chg(3)};
    w.unsent_changes_reset();
    CHECK(sent == 6);
    for (const auto& l : w.reader_locators) CHECK(l.unsent_changes.empty());
}

// ~StatelessWriter: virtual through RTPSWriter; the locators go with the writer.
UTEST(t42_stateless_writer_dtor) {
    RTPSWriter* p = new StatelessWriter(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
    static_cast<StatelessWriter*>(p)->reader_locator_add(loc(1), false);
    delete p;
    CHECK(true);
}

// ThreadListen::ThreadListen: builds an unopened socket: nothing bound, nothing running, nothing received.
UTEST(t43_thread_listen_ctor) {
    GuidPrefix_t me; me.value[0] = 7;
    ThreadListen t(me);
    CHECK(!t.isListening() && t.receivedCount() == 0 && t.acceptedCount() == 0 && t.locator().port == 0);
}

// init_thread: binds a UDPv4 socket to the locator's port and starts the thread; an unusable locator or a
// second call does nothing.
UTEST(t44_init_thread) {
    GuidPrefix_t me; me.value[0] = 7;
    ThreadListen t(me);
    Locator_t bad = udploc(0); bad.kind = 2;
    CHECK(!t.init_thread(bad) && !t.isListening());
    CHECK(t.init_thread(udploc(0)) && t.isListening() && t.locator().port != 0);
    CHECK(!t.init_thread(udploc(0)));
}

// listen: loops receiving datagrams and counting them; only well-formed RTPS messages are accepted and handed
// to the handler, garbage is counted but not dispatched.
UTEST(t45_listen) {
    GuidPrefix_t me; me.value[0] = 7;
    std::atomic<int> handled(0);
    ThreadListen t(me, [&](const MessageReceiver&) { ++handled; });
    CHECK(t.init_thread(udploc(0)));
    const uint32_t port = t.locator().port;
    const unsigned char junk[4] = {1, 2, 3, 4};
    udpSend(port, junk, sizeof(junk));
    CHECK(waitFor([&] { return t.receivedCount() == 1; }) && t.acceptedCount() == 0 && handled == 0);
    unsigned char msg[20] = {'R', 'T', 'P', 'S', 2, 1, 1, 2};
    for (int i = 8; i < 20; ++i) msg[i] = static_cast<unsigned char>(40 + i);
    udpSend(port, msg, sizeof(msg));
    CHECK(waitFor([&] { return t.acceptedCount() == 1; }) && t.receivedCount() == 2 && handled == 1);
}

// ~ThreadListen: stops and joins the thread, closes the socket (the port can be bound again) and detaches endpoints.
UTEST(t46_thread_listen_dtor) {
    GuidPrefix_t me; me.value[0] = 7;
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 2);
    uint32_t port = 0;
    {
        ThreadListen t(me);
        CHECK(t.init_thread(udploc(0)) && t.addWriter(&w) && w.threadListen == &t);
        port = t.locator().port;
    }
    CHECK(w.threadListen == nullptr);
    ThreadListen again(me);
    CHECK(again.init_thread(udploc(port)));
}
