// Unit u9904e0a709, module HistoryCache.lean: one check group per theorem group.
#include "uf25acd142f_harness.hpp"

// § lookup — getChange_iff, getChange_empty
UTEST(u99_hc_lookup) {
    HistoryCache h(4);
    CHECK(!h.get_change(sn(1), nullptr));
    h.changes = {chg(3), chg(8)};
    CacheChange_t out;
    CHECK(h.get_change(sn(8), &out) && toInt64(out.sequenceNumber) == 8);
    CHECK(!h.get_change(sn(5), &out));
}

// § add — add_full, add_accepts, add_appends, add_grows, add_sets_max, add_max_is_last_added,
// add_keeps_cap, add_keeps_min
UTEST(u99_hc_add) {
    HistoryCache h(2);
    CHECK(h.add_change(chg(5)) && h.changes.size() == 1 && toInt64(h.get_seq_num_max()) == 5);
    CHECK(h.add_change(chg(3)) && toInt64(h.changes.back().sequenceNumber) == 3);
    CHECK(toInt64(h.get_seq_num_max()) == 3);  // last added, not the true maximum
    CHECK(toInt64(h.get_seq_num_min()) == 0);  // insertion leaves min alone
    CHECK(!h.add_change(chg(9)) && h.changes.size() == 2 && toInt64(h.get_seq_num_max()) == 3);
    CHECK(h.get_capacity() == 2);
}

// § stateless notification — stateless_notified, stateful_not_notified
UTEST(u99_hc_notify) {
    StatelessWriter sw(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 4);
    int sent = 0;
    sw.send_fn = [&](const Locator_t&, const CDRMessage_t&) { ++sent; return true; };
    sw.reader_locator_add(loc(1), false);
    CHECK(sw.writer_cache.add_change(chg(1)) && sent == 1);
    RTPSWriter st(mkguid(), NO_KEY, RELIABLE, STATEFUL, LocatorList_t(), LocatorList_t(), true, 4);
    CHECK(st.writer_cache.add_change(chg(1)) && st.writer_cache.changes.size() == 1);
}

// § removal — removeFirst_empty, removeFirst_head, removeFirst_length, removeFirst_absent,
// removeChangeObj_delegates
UTEST(u99_hc_remove) {
    HistoryCache h(5);
    CHECK(!h.remove_change(sn(1)));
    h.changes = {chg(2), chg(7), chg(2)};
    CHECK(h.remove_change(sn(2)) && h.changes.size() == 2 && toInt64(h.changes[0].sequenceNumber) == 7);
    CHECK(!h.remove_change(sn(40)) && h.changes.size() == 2);
    CHECK(h.remove_change(chg(7)) && h.changes.size() == 1);
}

// § min / max recomputation — updateMaxMin_empty, updateMaxMin_bounds, updateMaxMin_min_le_max,
// updateMaxMin_singleton; § accessors — get_seq_num_min, get_seq_num_max_after_add
UTEST(u99_hc_update_bounds) {
    HistoryCache h(5);
    h.updateMaxMinSeqNum();  // empty: nothing read, fields unchanged
    CHECK(toInt64(h.get_seq_num_min()) == 0 && toInt64(h.get_seq_num_max()) == 0);
    h.changes = {chg(6)};
    h.updateMaxMinSeqNum();
    CHECK(toInt64(h.get_seq_num_min()) == 6 && toInt64(h.get_seq_num_max()) == 6);
    h.changes = {chg(6), chg(2), chg(11)};
    h.updateMaxMinSeqNum();
    CHECK(toInt64(h.get_seq_num_min()) == 2 && toInt64(h.get_seq_num_max()) == 11);
    HistoryCache a(3);
    CHECK(a.add_change(chg(4)) && toInt64(a.get_seq_num_max()) == 4);
}

// § fold bounds — minSN_le_start, minSN_le_mem, le_maxSN_start, mem_le_maxSN: updateMaxMinSeqNum starts both
// folds at changes[0]; the minimum ends at or below that start and every stored number, the maximum at or above.
UTEST(u99_hc_fold_bounds) {
    HistoryCache h(8);
    h.changes = {chg(7), chg(4), chg(12), chg(9), chg(4)};
    h.updateMaxMinSeqNum();
    const int64_t start = toInt64(h.changes[0].sequenceNumber);
    const int64_t mn = toInt64(h.get_seq_num_min()), mx = toInt64(h.get_seq_num_max());
    CHECK(mn <= start);                                          // minSN_le_start
    CHECK(start <= mx);                                          // le_maxSN_start
    for (const CacheChange_t& c : h.changes) {
        CHECK(mn <= toInt64(c.sequenceNumber));                  // minSN_le_mem
        CHECK(toInt64(c.sequenceNumber) <= mx);                  // mem_le_maxSN
    }
    // the bounds also hold after remove_change, which recomputes them (start is the new head)
    CHECK(h.remove_change(sn(7)));
    const int64_t s2 = toInt64(h.changes[0].sequenceNumber);
    CHECK(toInt64(h.get_seq_num_min()) <= s2 && s2 <= toInt64(h.get_seq_num_max()));
    for (const CacheChange_t& c : h.changes)
        CHECK(toInt64(h.get_seq_num_min()) <= toInt64(c.sequenceNumber) &&
              toInt64(c.sequenceNumber) <= toInt64(h.get_seq_num_max()));
    CHECK(toInt64(h.get_seq_num_min()) == 4 && toInt64(h.get_seq_num_max()) == 12);
}
