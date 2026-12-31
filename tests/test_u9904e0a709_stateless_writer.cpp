// Unit u9904e0a709, module StatelessWriterReaderLocators.lean: one check group per theorem group.
#include "uf25acd142f_harness.hpp"

namespace {
struct Sent { uint32_t port; std::vector<octet> buf; };
StatelessWriter* mk(std::size_t depth, std::vector<Sent>& out) {
    StatelessWriter* w = new StatelessWriter(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, depth);
    w->send_fn = [&out](const Locator_t& l, const CDRMessage_t& m) { out.push_back({l.port, m.buffer}); return true; };
    return w;
}
}  // namespace

// § Initialisation — init_spec
UTEST(u99_sw_init) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), false, 2);
    w.lastChangeSequenceNumber = sn(41);
    w.stateKind = STATEFUL;
    w.writer_cache.rtpswriter = nullptr;
    WriterParams p;
    p.pushMode = true; p.historySize = 9;
    p.heartbeatPeriod = Time_t{5, 0u}; p.nackResponseDelay = Time_t{1, 2u};
    p.nackSuppressionDuration = Time_t{0, 7u}; p.resendDataPeriod = Time_t{2, 3u};
    w.init(p);
    CHECK(w.pushMode && w.writer_cache.get_capacity() == 9);
    CHECK(w.heartbeatPeriod.seconds == 5 && w.nackResponseDelay.fraction == 2u);
    CHECK(w.nackSuppressionDuration.fraction == 7u && w.resendDataPeriod.seconds == 2);
    CHECK(toInt64(w.lastChangeSequenceNumber) == 0 && w.stateKind == STATELESS && w.writer_cache.rtpswriter == &w);
}

// § Adding and removing reader locators — addLocator_dup/new/queues_cache/unique/keeps,
// removeLocator_ok_iff/gone/keeps/absent
UTEST(u99_sw_locators) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->writer_cache.changes = {chg(1), chg(2)};
    CHECK(w->reader_locator_add(loc(10), false) && w->reader_locators.size() == 1);
    CHECK(w->reader_locators[0].unsent_changes.size() == 2 && toInt64(w->reader_locators[0].unsent_changes[1].sequenceNumber) == 2);
    CHECK(!w->reader_locator_add(loc(10), true) && w->reader_locators.size() == 1 && !w->reader_locators[0].expectsInlineQos);
    CHECK(w->reader_locator_add(loc(11), false) && w->reader_locators[0].locator == loc(10));
    CHECK(!w->reader_locator_remove(loc(12)) && w->reader_locators.size() == 2);
    CHECK(w->reader_locator_remove(loc(10)) && w->reader_locators.size() == 1 && w->reader_locators[0].locator == loc(11));
    CHECK(!w->reader_locator_remove(loc(10)));
    CHECK(s.empty());  // registering does not send
    delete w;
}

// § Sending — drain_empties, drain_keeps, drain_count, drain_sends, drain_wellformed, drain_order, drain_idempotent
UTEST(u99_sw_drain) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->reader_locator_add(loc(1), false); w->reader_locator_add(loc(2), false);
    CacheChange_t c1 = chg(1), c3 = chg(3);
    c1.data = {0x11}; c3.data = {0x33};
    w->writer_cache.changes = {c1, chg(2), c3};
    w->reader_locators[0].unsent_changes = {c3, c1};
    w->reader_locators[1].unsent_changes = {chg(2)};
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);
    CHECK(s[0].port == 1 && s[1].port == 1 && s[2].port == 2);
    // DATA (0x15), flags E|D = 5, no inline QoS / key; reader ENTITYID_UNKNOWN, writer this writer's id
    for (const Sent& m : s) {
        CHECK(m.buf.size() >= 36 && m.buf[20] == 0x15 && m.buf[21] == 5);
        CHECK(m.buf[28] == 0 && m.buf[29] == 0 && m.buf[30] == 0 && m.buf[31] == 0);
        CHECK(m.buf[34] == 1 && m.buf[35] == 3);
    }
    CHECK(s[0].buf.back() == 0x33 && s[1].buf.back() == 0x11);  // queue order: 3 then 1
    for (const auto& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    CHECK(w->reader_locators[0].locator == loc(1) && w->writer_cache.changes.size() == 3);
    w->unsent_changes_not_empty();
    CHECK(s.size() == 3);
    delete w;
}

// § Reset and add — resetUnsent_sends_all, resetUnsent_count, addUnsent_sends, addUnsent_absent, reset_add_empty
UTEST(u99_sw_reset_add) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->reader_locator_add(loc(1), false); w->reader_locator_add(loc(2), false);
    w->writer_cache.changes = {chg(1), chg(2), chg(3)};
    w->unsent_changes_reset();
    CHECK(s.size() == 2 * 3);
    for (const auto& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    s.clear();
    w->unsent_change_add(sn(2));
    CHECK(s.size() == 2 && s[0].port == 1 && s[1].port == 2);
    s.clear();
    w->unsent_change_add(sn(99));
    CHECK(s.empty());
    for (const auto& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    delete w;
}

// § Send mutex — sendTrace_bracketed, sendTrace_one_lock: every send runs with sendMutex held,
// and it is free again afterwards.
UTEST(u99_sw_mutex) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 4);
    int sends = 0, held = 0;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) {
        ++sends;
        if (!w.sendMutex.try_lock()) ++held; else w.sendMutex.unlock();
        return true;
    };
    w.reader_locator_add(loc(1), false);
    w.writer_cache.changes = {chg(1), chg(2)};
    w.unsent_changes_reset();
    CHECK(sends == 2 && held == 2);
    CHECK(w.sendMutex.try_lock());
    w.sendMutex.unlock();
}

namespace {
// The parts of a reader locator the theory's RL carries: its address and its unsent queue.
bool sameRL(const ReaderLocator& a, const ReaderLocator& b) {
    if (!(a.locator == b.locator) || a.expectsInlineQos != b.expectsInlineQos) return false;
    if (a.unsent_changes.size() != b.unsent_changes.size()) return false;
    for (std::size_t i = 0; i < a.unsent_changes.size(); ++i)
        if (a.unsent_changes[i].sequenceNumber != b.unsent_changes[i].sequenceNumber) return false;
    return true;
}
bool holds(const std::vector<ReaderLocator>& v, const ReaderLocator& r) {
    for (const ReaderLocator& x : v) if (sameRL(x, r)) return true;
    return false;
}
bool unique(const std::vector<ReaderLocator>& v) {
    for (std::size_t i = 0; i < v.size(); ++i)
        for (std::size_t j = i + 1; j < v.size(); ++j) if (v[i].locator == v[j].locator) return false;
    return true;
}
}  // namespace

// § addLocator_new — a fresh address is accepted and the list grows by exactly one.
UTEST(u99_sw_addLocator_new) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    CHECK(w->reader_locator_add(loc(20), false) && w->reader_locators.size() == 1);
    CHECK(w->reader_locator_add(loc(21), true) && w->reader_locators.size() == 2);
    delete w;
}

// § addLocator_queues_cache — the added locator is registered with its own queue followed by the whole cache,
// in cache order (a fresh locator's own queue is empty, so the queue is the cache).
UTEST(u99_sw_addLocator_queues_cache) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->writer_cache.changes = {chg(4), chg(1), chg(9)};
    CHECK(w->reader_locator_add(loc(30), false));
    const ReaderLocator& r = w->reader_locators.back();
    CHECK(r.locator == loc(30) && r.unsent_changes.size() == 3);
    CHECK(toInt64(r.unsent_changes[0].sequenceNumber) == 4 && toInt64(r.unsent_changes[1].sequenceNumber) == 1 &&
          toInt64(r.unsent_changes[2].sequenceNumber) == 9);
    delete w;
}

// § addLocator_unique — whatever is added, accepted or refused, no two locators share an address.
UTEST(u99_sw_addLocator_unique) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    const uint32_t ports[] = {5, 6, 5, 7, 6, 6, 8, 5};
    for (uint32_t p : ports) { w->reader_locator_add(loc(p), p % 2 == 0); CHECK(unique(w->reader_locators)); }
    CHECK(w->reader_locators.size() == 4);
    delete w;
}

// § addLocator_keeps — every locator registered before an add, queue included, is still there after it,
// whether the add is accepted or refused.
UTEST(u99_sw_addLocator_keeps) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->reader_locator_add(loc(40), false);
    w->reader_locator_add(loc(41), true);
    w->reader_locators[0].unsent_changes = {chg(3)};
    w->writer_cache.changes = {chg(5)};
    const std::vector<ReaderLocator> before = w->reader_locators;
    CHECK(w->reader_locator_add(loc(42), false));                 // accepted
    for (const ReaderLocator& r : before) CHECK(holds(w->reader_locators, r));
    CHECK(!w->reader_locator_add(loc(40), true));                 // refused
    for (const ReaderLocator& r : before) CHECK(holds(w->reader_locators, r));
    delete w;
}

// § removeLocator_gone — after a removal no remaining locator has that address.
UTEST(u99_sw_removeLocator_gone) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->reader_locator_add(loc(50), false); w->reader_locator_add(loc(51), false); w->reader_locator_add(loc(52), false);
    CHECK(w->reader_locator_remove(loc(51)));
    for (const ReaderLocator& r : w->reader_locators) CHECK(!(r.locator == loc(51)));
    CHECK(!w->reader_locator_remove(loc(53)));
    for (const ReaderLocator& r : w->reader_locators) CHECK(!(r.locator == loc(53)));
    delete w;
}

// § removeLocator_keeps — a locator with a different address survives the removal unchanged, queue included.
UTEST(u99_sw_removeLocator_keeps) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->writer_cache.changes = {chg(1), chg(2)};
    w->reader_locator_add(loc(60), false); w->reader_locator_add(loc(61), true); w->reader_locator_add(loc(62), false);
    w->reader_locators[2].unsent_changes = {chg(2)};
    const std::vector<ReaderLocator> before = w->reader_locators;
    CHECK(w->reader_locator_remove(loc(61)));
    CHECK(holds(w->reader_locators, before[0]) && holds(w->reader_locators, before[2]));
    CHECK(w->reader_locators.size() == 2);
    delete w;
}

// § removeLocator_absent — removing an address nobody has returns false and changes nothing at all.
UTEST(u99_sw_removeLocator_absent) {
    std::vector<Sent> s;
    StatelessWriter* w = mk(4, s);
    w->writer_cache.changes = {chg(7)};
    w->reader_locator_add(loc(70), true); w->reader_locator_add(loc(71), false);
    w->reader_locators[1].unsent_changes.clear();
    const std::vector<ReaderLocator> before = w->reader_locators;
    CHECK(!w->reader_locator_remove(loc(72)));
    CHECK(w->reader_locators.size() == before.size());
    for (std::size_t i = 0; i < before.size(); ++i) CHECK(sameRL(w->reader_locators[i], before[i]));
    CHECK(w->writer_cache.changes.size() == 1 && s.empty());
    delete w;
}
