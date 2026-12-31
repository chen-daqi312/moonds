// Unit u0d32789f83: one test per port definition of HistoryCache, ReaderLocator and StatelessWriter.
#include "uf25acd142f_harness.hpp"

// HistoryCache (type): a bounded log with a capacity, no owning writer by default.
UTEST(u0d3_history_cache_type) {
    HistoryCache c(3);
    CHECK(c.get_capacity() == 3);
    CHECK(c.changes.empty());
    CHECK(c.rtpswriter == nullptr);
}

// RTPSWriter (type): the writer base owns its history cache and the cache points back at it.
UTEST(u0d3_rtps_writer_type) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 4);
    RTPSWriter& base = w;
    CHECK(base.writer_cache.rtpswriter == &w);
    CHECK(base.writer_cache.get_capacity() == 4);
    CHECK(base.pushMode);
}

// ReaderLocator (type): a locator, the inline-QoS flag and two change lists.
UTEST(u0d3_reader_locator_type) {
    ReaderLocator rl(loc(7411), true);
    CHECK(rl.locator == loc(7411) && rl.expectsInlineQos);
    CHECK(rl.requested_changes.empty() && rl.unsent_changes.empty());
}

// StatelessWriter (type): an RTPSWriter whose state kind is STATELESS and that keeps reader locators.
UTEST(u0d3_stateless_writer_type) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
    RTPSWriter* base = &w;
    CHECK(base->stateKind == STATELESS);
    CHECK(w.reader_locators.empty());
}

// HistoryCache::HistoryCache: default capacity, reserved slots, empty log, zero min/max.
UTEST(u0d3_history_cache_ctor) {
    HistoryCache a;
    CHECK(a.get_capacity() == HISTORYCACHE_DEFAULT_CAPACITY && a.changes.capacity() >= HISTORYCACHE_DEFAULT_CAPACITY);
    HistoryCache b(7);
    CHECK(b.get_capacity() == 7 && b.changes.empty());
    CHECK(toInt64(b.get_seq_num_min()) == 0 && toInt64(b.get_seq_num_max()) == 0);
}

// HistoryCache::add_change: appends until full; a full cache refuses and stays unchanged; max is the last added.
UTEST(u0d3_history_cache_add_change) {
    HistoryCache c(2);
    CHECK(c.add_change(chg(5)));
    CHECK(c.add_change(chg(3)));
    CHECK(toInt64(c.get_seq_num_max()) == 3);          // last added, not a true maximum
    CHECK(!c.add_change(chg(9)));
    CHECK(c.changes.size() == 2 && toInt64(c.get_seq_num_max()) == 3);
    CHECK(toInt64(c.changes[0].sequenceNumber) == 5 && toInt64(c.changes[1].sequenceNumber) == 3);
}

// HistoryCache::get_change: copies the first entry with that sequence number; absent -> false, out untouched.
UTEST(u0d3_history_cache_get_change) {
    HistoryCache c(4);
    CacheChange_t a = chg(2); a.data = {1};
    CacheChange_t b = chg(2); b.data = {2};
    c.add_change(a); c.add_change(b); c.add_change(chg(8));
    CacheChange_t out = chg(99);
    CHECK(c.get_change(sn(2), &out) && out.data.size() == 1 && out.data[0] == 1);
    CHECK(!c.get_change(sn(77), &out) && toInt64(out.sequenceNumber) == 2);
    HistoryCache empty(1);
    CHECK(!empty.get_change(sn(1), &out));
}

// HistoryCache::get_seq_num_max: the stored field; after a removal it is recomputed as the true maximum.
UTEST(u0d3_history_cache_get_seq_num_max) {
    HistoryCache c(4);
    c.add_change(chg(9)); c.add_change(chg(4));
    CHECK(toInt64(c.get_seq_num_max()) == 4);
    CHECK(c.remove_change(sn(4)));
    CHECK(toInt64(c.get_seq_num_max()) == 9);
}

// HistoryCache::get_seq_num_min: the stored field; insertion leaves it alone, removal recomputes it.
UTEST(u0d3_history_cache_get_seq_num_min) {
    HistoryCache c(4);
    c.add_change(chg(5)); c.add_change(chg(3));
    CHECK(toInt64(c.get_seq_num_min()) == 0);
    CHECK(c.remove_change(sn(5)));
    CHECK(toInt64(c.get_seq_num_min()) == 3);
}

// HistoryCache::remove_change: erases the first match (by number or by change) and returns true; absent -> false.
UTEST(u0d3_history_cache_remove_change) {
    HistoryCache c(5);
    CHECK(!c.remove_change(sn(1)));
    c.changes = {chg(1), chg(2), chg(1), chg(6)};  // duplicates: add_change would refuse the second 1
    CHECK(!c.remove_change(sn(40)) && c.changes.size() == 4);
    CHECK(c.remove_change(sn(1)) && c.changes.size() == 3);
    CHECK(toInt64(c.changes[0].sequenceNumber) == 2 && toInt64(c.changes[1].sequenceNumber) == 1);
    CHECK(c.remove_change(chg(6)) && c.changes.size() == 2);
    CHECK(toInt64(c.get_seq_num_max()) == 2 && toInt64(c.get_seq_num_min()) == 1);
}

// HistoryCache::updateMaxMinSeqNum: rescans the log for true min/max; an empty log leaves both as they were.
UTEST(u0d3_history_cache_update_max_min) {
    HistoryCache c(4);
    c.updateMaxMinSeqNum();
    CHECK(toInt64(c.get_seq_num_min()) == 0 && toInt64(c.get_seq_num_max()) == 0);
    c.changes = {chg(7), chg(2), chg(11), chg(5)};
    c.updateMaxMinSeqNum();
    CHECK(toInt64(c.get_seq_num_min()) == 2 && toInt64(c.get_seq_num_max()) == 11);
    c.changes = {chg(4)};
    c.updateMaxMinSeqNum();
    CHECK(toInt64(c.get_seq_num_min()) == 4 && toInt64(c.get_seq_num_max()) == 4);
}

// HistoryCache::~HistoryCache: virtual, so deleting through a base pointer is well defined.
UTEST(u0d3_history_cache_dtor) {
    HistoryCache* p = new HistoryCache(3);
    p->add_change(chg(1));
    delete p;
    CHECK(true);
}

// ReaderLocator::ReaderLocator: stores the locator and the flag; both change lists start empty.
UTEST(u0d3_reader_locator_ctor) {
    ReaderLocator a(loc(1), false), b(loc(2), true);
    CHECK(a.locator == loc(1) && !a.expectsInlineQos);
    CHECK(b.locator == loc(2) && b.expectsInlineQos);
    CHECK(a.requested_changes.empty() && a.unsent_changes.empty());
}

// ReaderLocator::next_requested_change: hands out the lowest sequence number and removes it; empty -> false.
UTEST(u0d3_reader_locator_next_requested) {
    ReaderLocator rl(loc(1), false);
    CacheChange_t out = chg(77);
    CHECK(!rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 77);
    rl.requested_changes = {chg(5), chg(2), chg(9)};
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 2);
    CHECK(rl.next_requested_change(out) && toInt64(out.sequenceNumber) == 5);
    CHECK(rl.requested_changes.size() == 1);
}

// ReaderLocator::next_unsent_change: same selection on the unsent list; the requested list is untouched.
UTEST(u0d3_reader_locator_next_unsent) {
    ReaderLocator rl(loc(1), false);
    CacheChange_t out;
    CHECK(!rl.next_unsent_change(out));
    rl.unsent_changes = {chg(4), chg(1)};
    rl.requested_changes = {chg(8)};
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 1);
    CHECK(rl.next_unsent_change(out) && toInt64(out.sequenceNumber) == 4);
    CHECK(!rl.next_unsent_change(out) && rl.requested_changes.size() == 1);
}

// ReaderLocator::remove_requested_change: erases only the first match; absent -> false.
UTEST(u0d3_reader_locator_remove_requested) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_requested_change(sn(1)));
    rl.requested_changes = {chg(2), chg(3), chg(2)};
    rl.unsent_changes = {chg(3)};
    CHECK(!rl.remove_requested_change(sn(9)) && rl.requested_changes.size() == 3);
    CHECK(rl.remove_requested_change(sn(2)) && rl.requested_changes.size() == 2);
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 3);
    CHECK(rl.unsent_changes.size() == 1);
}

// ReaderLocator::remove_unsent_change: erases only the first match; absent -> false.
UTEST(u0d3_reader_locator_remove_unsent) {
    ReaderLocator rl(loc(1), false);
    CHECK(!rl.remove_unsent_change(sn(1)));
    rl.unsent_changes = {chg(2), chg(3), chg(2)};
    rl.requested_changes = {chg(3)};
    CHECK(!rl.remove_unsent_change(sn(9)) && rl.unsent_changes.size() == 3);
    CHECK(rl.remove_unsent_change(sn(2)) && rl.unsent_changes.size() == 2);
    CHECK(toInt64(rl.unsent_changes[0].sequenceNumber) == 3);
    CHECK(rl.requested_changes.size() == 1);
}

// ReaderLocator::requested_changes_set: replaces the requested list, one entry per listed number, taking the
// change from the writer's history when it holds it; true iff the new list is non-empty.
UTEST(u0d3_reader_locator_requested_changes_set) {
    HistoryCache cache(4);
    CacheChange_t held = chg(2); held.data = {0x42};
    cache.add_change(held);
    ReaderLocator rl(loc(1), false);
    rl.requested_changes = {chg(100)};
    CHECK(rl.requested_changes_set({sn(2), sn(7)}, cache));
    CHECK(rl.requested_changes.size() == 2);
    CHECK(toInt64(rl.requested_changes[0].sequenceNumber) == 2 && rl.requested_changes[0].data.size() == 1);
    CHECK(toInt64(rl.requested_changes[1].sequenceNumber) == 7 && rl.requested_changes[1].data.empty());
    CHECK(!rl.requested_changes_set({}, cache) && rl.requested_changes.empty());
}

// ReaderLocator::~ReaderLocator: a locator holding changes can be destroyed.
UTEST(u0d3_reader_locator_dtor) {
    ReaderLocator* p = new ReaderLocator(loc(3), false);
    p->unsent_changes = {chg(1), chg(2)};
    delete p;
    CHECK(true);
}

// StatelessWriter::StatelessWriter: both constructors give a STATELESS writer with the history depth reserved.
UTEST(u0d3_stateless_writer_ctor) {
    StatelessWriter a(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), false, 6);
    CHECK(a.stateKind == STATELESS && !a.pushMode && a.writer_cache.get_capacity() == 6);
    WriterParams p; p.stateKind = STATEFUL; p.historySize = 3; p.pushMode = true;
    StatelessWriter b(mkguid(), p);
    CHECK(b.stateKind == STATELESS && b.pushMode && b.writer_cache.get_capacity() == 3);
    CHECK(toInt64(b.lastChangeSequenceNumber) == 0);
}

// StatelessWriter::reader_locator_add: a new locator gets the whole cache as unsent; a duplicate -> false.
UTEST(u0d3_stateless_writer_reader_locator_add) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    w.writer_cache.changes = {chg(1), chg(2)};
    CHECK(w.reader_locator_add(loc(10), true));
    CHECK(w.reader_locators[0].unsent_changes.size() == 2 && w.reader_locators[0].expectsInlineQos);
    CHECK(!w.reader_locator_add(loc(10), false) && w.reader_locators.size() == 1);
    CHECK(w.reader_locator_add(loc(11), false) && w.reader_locators.size() == 2);
}

// StatelessWriter::reader_locator_remove: removes the matching locator; absent -> false.
UTEST(u0d3_stateless_writer_reader_locator_remove) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    CHECK(!w.reader_locator_remove(loc(1)));
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    CHECK(w.reader_locator_remove(loc(1)) && w.reader_locators.size() == 1);
    CHECK(w.reader_locators[0].locator == loc(2));
    CHECK(!w.reader_locator_remove(loc(1)));
}

// StatelessWriter::unsent_change_add: a cached sequence number is queued for every locator and sent; the
// cache is the one that tells the writer, so adding to the history reaches (and is sent to) every locator.
UTEST(u0d3_stateless_writer_unsent_change_add) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    int sent = 0;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.reader_locators[0].unsent_changes = {chg(4)};
    w.writer_cache.changes = {chg(5)};
    w.unsent_change_add(chg(5).sequenceNumber);
    CHECK(sent == 3);
    CHECK(w.reader_locators[0].unsent_changes.empty() && w.reader_locators[1].unsent_changes.empty());
    CHECK(w.writer_cache.add_change(chg(6)));
    CHECK(sent == 5);
}

// StatelessWriter::unsent_changes_not_empty: one Data message per unsent change per locator, lists drained,
// sendMutex released afterwards.
UTEST(u0d3_stateless_writer_unsent_changes_not_empty) {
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

// StatelessWriter::unsent_changes_reset: every locator gets the whole cache again, which is then sent.
UTEST(u0d3_stateless_writer_unsent_changes_reset) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 5);
    std::vector<int64_t> sns;
    w.send_fn = [&](const Locator_t&, const CDRMessage_t&) { sns.push_back(0); return true; };
    w.reader_locator_add(loc(1), false); w.reader_locator_add(loc(2), false);
    w.reader_locators[0].unsent_changes = {chg(40)};
    w.writer_cache.changes = {chg(1), chg(2), chg(3)};
    w.unsent_changes_reset();
    CHECK(sns.size() == 6);
    for (const auto& l : w.reader_locators) CHECK(l.unsent_changes.empty());
}

// StatelessWriter::~StatelessWriter: virtual through RTPSWriter; the locators are dropped with the writer.
UTEST(u0d3_stateless_writer_dtor) {
    RTPSWriter* p = new StatelessWriter(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 2);
    static_cast<StatelessWriter*>(p)->reader_locator_add(loc(1), false);
    delete p;
    CHECK(true);
}
