// Row: HistoryCache::add_change. Theorems (HistoryCache.lean): add_full, add_accepts, add_appends, add_grows,
// add_sets_max, add_max_is_last_added, add_keeps_cap, add_keeps_min, stateless_notified, stateful_not_notified;
// (HistoryCacheSequenceIndex.lean): add_ok_iff, add_refused, add_then_get, add_keeps, add_nodup,
// add_within_bounds, add_remove, owner_stable.
#include <set>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    // add_full: a full cache is left unchanged and the call returns false
    HistoryCache c(2);
    CHECK(c.add_change(chg(1)) && c.add_change(chg(2)));
    const SequenceNumber_t maxBefore = c.get_seq_num_max();
    CHECK(!c.add_change(chg(3)) && c.changes.size() == 2 && c.get_seq_num_max() == maxBefore);
    // add_accepts / add_appends / add_grows / add_sets_max on a non-full cache
    HistoryCache d(4);
    d.add_change(chg(10));
    std::size_t before = d.changes.size();
    CHECK(d.add_change(chg(12)));
    CHECK(d.changes.size() == before + 1 && val(d.changes.back().sequenceNumber) == 12 && val(d.changes[0].sequenceNumber) == 10);
    CHECK(val(d.get_seq_num_max()) == 12);
    // add_max_is_last_added: adding 3 after 5 gives 3 (maxSeqNum is the last added, not a true maximum)
    HistoryCache e(4);
    e.add_change(chg(5));
    const SequenceNumber_t minBefore = e.get_seq_num_min();
    CHECK(e.add_change(chg(3)) && val(e.get_seq_num_max()) == 3);
    // add_keeps_min / add_keeps_cap: insertion does not touch minSeqNum or the capacity
    CHECK(e.get_seq_num_min() == minBefore && e.get_capacity() == 4);
    // add_ok_iff / add_refused: success exactly when the sequence number is new; a refusal changes nothing
    HistoryCache f(5);
    CHECK(f.add_change(chg(1)));
    CacheChange_t dup = chg(1); dup.data = {9, 9};
    CHECK(!f.add_change(dup) && f.changes.size() == 1 && f.changes[0].data.empty());
    // add_then_get: the change is found by its sequence number afterwards
    CacheChange_t fresh = chg(7); fresh.data = {1, 2, 3};
    CHECK(f.add_change(fresh));
    CacheChange_t got;
    CHECK(f.get_change(sn(7), &got) && got.data == fresh.data);
    // add_keeps: every earlier change is still stored; add_nodup: sequence numbers stay unique
    CHECK(f.get_change(sn(1), nullptr));
    std::set<int64_t> seen;
    for (const CacheChange_t& x : f.changes) CHECK(seen.insert(val(x.sequenceNumber)).second);
    // add_within_bounds: the new number lies within the bounds
    SequenceNumber_t lo, hi;
    CHECK(f.get_seq_num_bounds(&lo, &hi) && val(lo) <= 7 && 7 <= val(hi));
    // add_remove: adding then removing a fresh change restores the history
    HistoryCache g(5);
    g.add_change(chg(1)); g.add_change(chg(2));
    CHECK(g.add_change(chg(3)) && g.remove_change(sn(3)));
    CHECK(g.changes.size() == 2 && val(g.changes[0].sequenceNumber) == 1 && val(g.changes[1].sequenceNumber) == 2);
    // stateless_notified / stateful_not_notified / owner_stable
    std::vector<Sent> out;
    std::unique_ptr<StatelessWriter> sw(makeWriter(4, out));
    sw->reader_locator_add(loc(7400), false);
    CHECK(sw->writer_cache.add_change(chg(1)) && out.size() == 1);
    CHECK(sw->writer_cache.rtpswriter == static_cast<RTPSWriter*>(sw.get()));
    RTPSWriter st(guid(3, 0x03), NO_KEY, RELIABLE, STATEFUL, LocatorList_t(), LocatorList_t(), true, 4);
    HistoryCache sc(4, &st);
    CHECK(sc.add_change(chg(1)) && sc.rtpswriter == &st);
    return done("10_HistoryCache__add_change");
}
