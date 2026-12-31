// Unit u9904e0a709, module HistoryCacheSequenceIndex.lean: one check group per theorem group.
#include "uf25acd142f_harness.hpp"

static CacheChange_t pay(int64_t s, octet b) { CacheChange_t c = chg(s); c.data = {b}; return c; }

// § Lookup — get_seq, get_mem, get_none_iff
UTEST(u99_si_lookup) {
    HistoryCache h(4);
    h.add_change(pay(3, 0x33)); h.add_change(pay(5, 0x55));
    CacheChange_t out;
    CHECK(h.get_change(sn(5), &out) && toInt64(out.sequenceNumber) == 5 && out.data[0] == 0x55);
    CHECK(!h.get_change(sn(4), &out));
}

// § Insertion — add_ok_iff, add_refused, add_then_get, add_keeps, add_nodup
UTEST(u99_si_insert) {
    HistoryCache h(4);
    CHECK(h.add_change(pay(1, 1)) && h.add_change(pay(2, 2)));
    CHECK(!h.add_change(pay(1, 9)));  // number already stored: refused, cache unchanged
    CHECK(h.changes.size() == 2 && h.changes[0].data[0] == 1);
    CacheChange_t out;
    CHECK(h.get_change(sn(2), &out) && out.data[0] == 2);
    for (std::size_t i = 0; i < h.changes.size(); ++i)
        for (std::size_t j = i + 1; j < h.changes.size(); ++j) CHECK(h.changes[i].sequenceNumber != h.changes[j].sequenceNumber);
}

// § Removal — removeSeq_ok_iff, removeSeq_then_get, removeSeq_keeps, removeSeq_sub, removeChange_eq, add_remove
UTEST(u99_si_remove) {
    HistoryCache h(4);
    h.add_change(chg(1)); h.add_change(chg(2)); h.add_change(chg(3));
    CHECK(!h.remove_change(sn(9)));
    CHECK(h.remove_change(sn(2)) && !h.get_change(sn(2), nullptr));
    CHECK(h.get_change(sn(1), nullptr) && h.get_change(sn(3), nullptr) && h.changes.size() == 2);
    CHECK(h.remove_change(chg(3)) && !h.get_change(sn(3), nullptr));
    std::size_t before = h.changes.size();
    CHECK(h.add_change(chg(8)) && h.remove_change(sn(8)) && h.changes.size() == before);
}

// § Minimum and maximum — minOpt_le, le_maxOpt, minOpt_mem, maxOpt_mem, minOpt/maxOpt_none_iff,
// seq_between, bounds_retrievable, empty_bounds, min_le_max, add_within_bounds
UTEST(u99_si_bounds) {
    HistoryCache h(5);
    SequenceNumber_t lo = sn(77), hi = sn(77);
    CHECK(!h.get_seq_num_bounds(&lo, &hi) && toInt64(lo) == 77 && toInt64(hi) == 77);
    h.add_change(chg(5)); h.add_change(chg(3)); h.add_change(chg(9));
    CHECK(h.get_seq_num_bounds(&lo, &hi) && toInt64(lo) == 3 && toInt64(hi) == 9);
    for (const CacheChange_t& c : h.changes) CHECK(toInt64(lo) <= toInt64(c.sequenceNumber) && toInt64(c.sequenceNumber) <= toInt64(hi));
    CHECK(h.get_change(lo, nullptr) && h.get_change(hi, nullptr) && toInt64(lo) <= toInt64(hi));
    CHECK(h.add_change(chg(1)) && h.get_seq_num_bounds(&lo, nullptr) && toInt64(lo) == 1);
}

// § Ownership — owner_stable
UTEST(u99_si_owner) {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 3);
    CHECK(w.writer_cache.rtpswriter == &w);
    w.writer_cache.add_change(chg(1));
    CHECK(w.writer_cache.rtpswriter == &w);
}

// § minOpt_none_iff — both directions: no minimum exactly when the cache holds nothing, including after the
// last stored change is removed again.
UTEST(u99_si_minopt_none_iff) {
    HistoryCache h(3);
    SequenceNumber_t lo = sn(55);
    CHECK(h.changes.empty() && !h.get_seq_num_bounds(&lo, nullptr) && toInt64(lo) == 55);   // [] -> none
    CHECK(h.add_change(chg(2)));
    CHECK(!h.changes.empty() && h.get_seq_num_bounds(&lo, nullptr) && toInt64(lo) == 2);    // a :: t -> some
    CHECK(h.add_change(chg(6)) && h.get_seq_num_bounds(&lo, nullptr) && toInt64(lo) == 2);
    CHECK(h.remove_change(sn(2)) && h.get_seq_num_bounds(&lo, nullptr) && toInt64(lo) == 6);
    CHECK(h.remove_change(sn(6)) && h.changes.empty());
    lo = sn(55);
    CHECK(!h.get_seq_num_bounds(&lo, nullptr) && toInt64(lo) == 55);                         // none again
}
