#include "uf25acd142f_harness.hpp"

// HistoryCache (type): bounded log, owning-writer pointer, min/max fields.
UTEST(history_cache_type) {
    HistoryCache h(4);
    CHECK(h.get_capacity() == 4);
    CHECK(h.changes.empty());
    CHECK(h.rtpswriter == nullptr);
    HistoryCache d;
    CHECK(d.get_capacity() == HISTORYCACHE_DEFAULT_CAPACITY);
}

// RTPSWriter (type used by HistoryCache): the writer's cache points back at the writer.
UTEST(rtps_writer_type) {
    RTPSWriter w(mkguid(), NO_KEY, BEST_EFFORT, STATEFUL, LocatorList_t(), LocatorList_t(), true, 5);
    CHECK(w.writer_cache.rtpswriter == &w);
    CHECK(w.writer_cache.get_capacity() == 5);
    WriterParams p; p.historySize = 9;
    RTPSWriter w2(mkguid(), p);
    CHECK(w2.writer_cache.rtpswriter == &w2 && w2.writer_cache.get_capacity() == 9);
}

// HistoryCache::HistoryCache: reserves `cap` slots, empty log, min/max start at the default sequence number.
UTEST(history_cache_ctor) {
    HistoryCache h(3);
    CHECK(h.changes.capacity() >= 3 && h.changes.empty());
    CHECK(toInt64(h.get_seq_num_min()) == 0 && toInt64(h.get_seq_num_max()) == 0);
    HistoryCache w(2, nullptr);
    CHECK(w.rtpswriter == nullptr);
}

// HistoryCache::add_change: refuses when full (unchanged), else appends and sets max to the last added;
// notifies a stateless writer only.
UTEST(history_cache_add_change) {
    HistoryCache h(2);
    CHECK(h.add_change(chg(5)));
    CHECK(h.add_change(chg(3)));
    CHECK(toInt64(h.get_seq_num_max()) == 3);          // last added, not a true maximum
    CHECK(toInt64(h.get_seq_num_min()) == 0);          // untouched by insertion
    CHECK(!h.add_change(chg(9)));                      // full
    CHECK(h.changes.size() == 2 && toInt64(h.changes[1].sequenceNumber) == 3);
    CHECK(toInt64(h.get_seq_num_max()) == 3);
    StatelessWriter sw(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 4);
    CHECK(sw.reader_locator_add(loc(1), false));
    int sent = 0;
    sw.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    CHECK(sw.writer_cache.add_change(chg(8)));
    CHECK(sent == 1 && sw.reader_locators[0].unsent_changes.empty());  // notified, queued and sent
    RTPSWriter st(mkguid(), NO_KEY, RELIABLE, STATEFUL, LocatorList_t(), LocatorList_t(), true, 4);
    CHECK(st.writer_cache.add_change(chg(1)) && st.writer_cache.changes.size() == 1);
}

// HistoryCache::get_change: first match is copied out; absent -> false and the out-parameter is untouched.
UTEST(history_cache_get_change) {
    HistoryCache h(4);
    CacheChange_t out = chg(77);
    CHECK(!h.get_change(sn(1), &out) && toInt64(out.sequenceNumber) == 77);
    CacheChange_t a = chg(1); a.data = {1, 2};
    CacheChange_t b = chg(1); b.data = {9};
    h.add_change(a); h.add_change(b); h.add_change(chg(2));
    CHECK(h.get_change(sn(1), &out) && out.data == std::vector<octet>({1, 2}));
    CHECK(h.get_change(sn(2), &out) && toInt64(out.sequenceNumber) == 2);
    CHECK(!h.get_change(sn(3), &out) && toInt64(out.sequenceNumber) == 2);
}

// HistoryCache::get_seq_num_max: the stored field (last added, recomputed on removal).
UTEST(history_cache_get_seq_num_max) {
    HistoryCache h(4);
    h.add_change(chg(2)); h.add_change(chg(9)); h.add_change(chg(4));
    CHECK(toInt64(h.get_seq_num_max()) == 4);
    h.remove_change(sn(4));
    CHECK(toInt64(h.get_seq_num_max()) == 9);
}

// HistoryCache::get_seq_num_min: the stored field, set by recomputation on removal.
UTEST(history_cache_get_seq_num_min) {
    HistoryCache h(4);
    h.add_change(chg(6)); h.add_change(chg(3)); h.add_change(chg(8));
    CHECK(toInt64(h.get_seq_num_min()) == 0);
    h.remove_change(sn(8));
    CHECK(toInt64(h.get_seq_num_min()) == 3);
}

// HistoryCache::remove_change: first match erased, min/max recomputed; absent -> false, nothing changes;
// the change overload delegates to the sequence-number overload.
UTEST(history_cache_remove_change) {
    HistoryCache h(5);
    CHECK(!h.remove_change(sn(1)));
    h.changes = {chg(4), chg(1), chg(4), chg(7)};  // duplicates: add_change would refuse the second 4
    CHECK(!h.remove_change(sn(99)) && h.changes.size() == 4);
    CHECK(h.remove_change(sn(4)) && h.changes.size() == 3);
    CHECK(toInt64(h.changes[0].sequenceNumber) == 1 && toInt64(h.changes[1].sequenceNumber) == 4);
    CHECK(h.remove_change(chg(7)) && h.changes.size() == 2);
    CHECK(toInt64(h.get_seq_num_max()) == 4 && toInt64(h.get_seq_num_min()) == 1);
    CHECK(!h.remove_change(chg(7)));
}

// HistoryCache::updateMaxMinSeqNum: min/max over every stored change; singleton gives (x,x); empty is left as it was.
UTEST(history_cache_update_max_min) {
    HistoryCache h(5);
    h.updateMaxMinSeqNum();
    CHECK(toInt64(h.get_seq_num_min()) == 0 && toInt64(h.get_seq_num_max()) == 0);
    h.changes = {chg(4), chg(9), chg(2)};
    h.updateMaxMinSeqNum();
    CHECK(toInt64(h.get_seq_num_min()) == 2 && toInt64(h.get_seq_num_max()) == 9);
    for (const CacheChange_t& c : h.changes) {
        CHECK(toInt64(h.get_seq_num_min()) <= toInt64(c.sequenceNumber));
        CHECK(toInt64(c.sequenceNumber) <= toInt64(h.get_seq_num_max()));
    }
    h.changes = {chg(5)};
    h.updateMaxMinSeqNum();
    CHECK(toInt64(h.get_seq_num_min()) == 5 && toInt64(h.get_seq_num_max()) == 5);
    h.changes.clear();
    h.updateMaxMinSeqNum();
    CHECK(toInt64(h.get_seq_num_min()) == 5);
}

// HistoryCache::~HistoryCache: virtual, releases the stored changes.
UTEST(history_cache_dtor) {
    HistoryCache* h = new HistoryCache(3);
    h->add_change(chg(1));
    delete h;
    struct Derived : HistoryCache { bool* gone; explicit Derived(bool* g) : HistoryCache(1), gone(g) {} ~Derived() override { *gone = true; } };
    bool gone = false;
    HistoryCache* d = new Derived(&gone);
    delete d;
    CHECK(gone);
}
