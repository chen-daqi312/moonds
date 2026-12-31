#include "uf25acd142f_harness.hpp"

// StatelessWriter (type): an RTPSWriter that is STATELESS and owns a list of reader locators.
UTEST(stateless_writer_type) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 3);
    RTPSWriter* base = &w;
    CHECK(base->stateKind == STATELESS);
    CHECK(w.reader_locators.empty());
    CHECK(w.writer_cache.rtpswriter == &w);
}

// StatelessWriter::StatelessWriter: copies every parameter, reserves HistorySize slots, last sequence
// number 0, state kind STATELESS whatever the parameters say.
UTEST(stateless_writer_ctor) {
    WriterParams p;
    p.pushMode = false; p.stateKind = STATEFUL; p.historySize = 6;
    p.heartbeatPeriod = Time_t{1, 2u}; p.nackResponseDelay = Time_t{3, 4u};
    p.nackSuppressionDuration = Time_t{5, 6u}; p.resendDataPeriod = Time_t{7, 8u};
    StatelessWriter w(mkguid(), p);
    CHECK(!w.pushMode);
    CHECK(w.heartbeatPeriod.seconds == 1 && w.heartbeatPeriod.fraction == 2u);
    CHECK(w.nackResponseDelay.seconds == 3 && w.nackResponseDelay.fraction == 4u);
    CHECK(w.nackSuppressionDuration.seconds == 5 && w.nackSuppressionDuration.fraction == 6u);
    CHECK(w.resendDataPeriod.seconds == 7 && w.resendDataPeriod.fraction == 8u);
    CHECK(w.writer_cache.get_capacity() == 6 && w.writer_cache.changes.capacity() >= 6);
    CHECK(toInt64(w.lastChangeSequenceNumber) == 0);
    CHECK(w.stateKind == STATELESS);
}

// StatelessWriter::reader_locator_add: duplicate -> false and nothing changes; new locator is appended at the
// end and receives the whole cache, in order, as its unsent list.
UTEST(stateless_writer_reader_locator_add) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    w.writer_cache.changes = {chg(1), chg(2)};
    CHECK(w.reader_locator_add(loc(10), true));
    CHECK(w.reader_locators.size() == 1 && w.reader_locators[0].expectsInlineQos);
    CHECK(w.reader_locators[0].unsent_changes.size() == 2);
    CHECK(toInt64(w.reader_locators[0].unsent_changes[0].sequenceNumber) == 1);
    CHECK(!w.reader_locator_add(loc(10), false) && w.reader_locators.size() == 1);
    CHECK(w.reader_locators[0].expectsInlineQos);
    CHECK(w.reader_locator_add(loc(11), false) && w.reader_locators.size() == 2);
    CHECK(w.reader_locators[1].locator == loc(11));
}

// StatelessWriter::reader_locator_remove: erases the first equal locator -> true; absent -> false.
UTEST(stateless_writer_reader_locator_remove) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    CHECK(!w.reader_locator_remove(loc(1)));
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    CHECK(!w.reader_locator_remove(loc(3)) && w.reader_locators.size() == 2);
    CHECK(w.reader_locator_remove(loc(1)) && w.reader_locators.size() == 1);
    CHECK(w.reader_locators[0].locator == loc(2));
    CHECK(!w.reader_locator_remove(loc(1)));
}

// StatelessWriter::unsent_change_add(sn): a cached change is queued for every locator and sent at once;
// an sn the cache does not hold queues nothing, but what was already queued is still sent.
UTEST(stateless_writer_unsent_change_add) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    std::vector<uint32_t> ports;
    w.send_fn = [&](const Locator_t& l, const CDRMessage_t&) { ports.push_back(l.port); return true; };
    w.unsent_change_add(chg(1).sequenceNumber);  // no locators, not cached: nothing to do
    CHECK(ports.empty());
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.writer_cache.changes = {chg(5)};
    w.unsent_change_add(chg(5).sequenceNumber);
    CHECK(w.reader_locators.size() == 2 && w.reader_locators[0].locator == loc(1));
    CHECK((ports == std::vector<uint32_t>{1, 2}));
    CHECK(w.reader_locators[0].unsent_changes.empty() && w.reader_locators[1].unsent_changes.empty());
    w.reader_locators[0].unsent_changes = {chg(4)};
    w.unsent_change_add(chg(9).sequenceNumber);   // not cached: only the queued 4 goes out
    CHECK(ports.size() == 3 && ports[2] == 1);
}

// StatelessWriter::unsent_changes_not_empty: under sendMutex, one Data message per unsent change per locator
// (flags E+D = 5, reader id unknown, writer's entity id, the change's sequence number and payload), in
// queue order; the lock is released afterwards and the lists are drained.
UTEST(stateless_writer_unsent_changes_not_empty) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    std::vector<std::pair<uint32_t, std::vector<octet>>> sent;
    w.send_fn = [&](const Locator_t& l, const CDRMessage_t& m) { sent.emplace_back(l.port, m.buffer); return true; };
    w.unsent_changes_not_empty();                       // nothing to send
    CHECK(sent.empty());
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    CacheChange_t c = chg(1); c.data = {0xAA, 0xBB, 0xCC, 0xDD};
    w.writer_cache.changes = {c, chg(2)};
    w.reader_locators[0].unsent_changes = {chg(2), c};  // queue order, not sequence order
    w.reader_locators[1].unsent_changes = {c, chg(2)};
    w.unsent_changes_not_empty();
    CHECK(sent.size() == 4);
    CHECK(sent[0].first == 1 && sent[2].first == 2);
    CHECK(sent[1].second.size() > 21 && sent[1].second[20] == 0x15 && sent[1].second[21] == 5);
    for (const auto& l : w.reader_locators) CHECK(l.unsent_changes.empty());
    CHECK(w.sendMutex.try_lock());
    w.sendMutex.unlock();
    w.unsent_changes_not_empty();
    CHECK(sent.size() == 4);
}

// StatelessWriter::unsent_changes_reset: every locator gets the whole cache again and it is sent,
// locators x cache-size messages, queues empty afterwards.
UTEST(stateless_writer_unsent_changes_reset) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    int sent = 0;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.reader_locators[0].unsent_changes = {chg(40)};
    w.writer_cache.changes = {chg(1), chg(2), chg(3)};
    w.unsent_changes_reset();
    CHECK(w.reader_locators.size() == 2);
    CHECK(sent == 6);
    for (const auto& l : w.reader_locators) CHECK(l.unsent_changes.empty());
}

// StatelessWriter::~StatelessWriter: deleting through the base pointer runs it and drops the locators.
UTEST(stateless_writer_dtor) {
    RTPSWriter* p = new StatelessWriter(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
    static_cast<StatelessWriter*>(p)->reader_locator_add(loc(1), false);
    delete p;
    CHECK(true);
}
