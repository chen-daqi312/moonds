// Row: HistoryCache::updateMaxMinSeqNum. Theorems: updateMaxMin_empty, updateMaxMin_bounds, updateMaxMin_min_le_max,
// updateMaxMin_singleton (HistoryCache.lean); seq_between, bounds_retrievable, empty_bounds, min_le_max
// (HistoryCacheSequenceIndex.lean).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    HistoryCache c(8);
    // updateMaxMin_empty: nothing to read, fields stay as they were
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 0 && val(c.get_seq_num_max()) == 0);
    // updateMaxMin_singleton: one change gives (x, x)
    c.add_change(chg(5));
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 5 && val(c.get_seq_num_max()) == 5);
    // updateMaxMin_bounds: every stored number lies between the computed min and max
    for (int v : {9, 1, 6}) c.add_change(chg(v));
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 1 && val(c.get_seq_num_max()) == 9);
    for (const CacheChange_t& x : c.changes) CHECK(val(c.get_seq_num_min()) <= val(x.sequenceNumber) && val(x.sequenceNumber) <= val(c.get_seq_num_max()));
    // updateMaxMin_min_le_max / min_le_max
    CHECK(val(c.get_seq_num_min()) <= val(c.get_seq_num_max()));
    // seq_between / bounds_retrievable: the index projections agree and both bounds are retrievable
    SequenceNumber_t lo, hi;
    CHECK(c.get_seq_num_bounds(&lo, &hi) && lo == c.get_seq_num_min() && hi == c.get_seq_num_max());
    CHECK(c.get_change(lo, nullptr) && c.get_change(hi, nullptr));
    // empty_bounds: after removing everything the index has no bounds again
    for (int v : {5, 9, 1, 6}) c.remove_change(sn(v));
    CHECK(c.changes.empty() && !c.get_seq_num_bounds(&lo, &hi));
    // a last-added maximum that is not the true maximum is corrected by the recomputation
    HistoryCache d(4);
    d.add_change(chg(8)); d.add_change(chg(2));
    CHECK(val(d.get_seq_num_max()) == 2);
    d.updateMaxMinSeqNum();
    CHECK(val(d.get_seq_num_max()) == 8 && val(d.get_seq_num_min()) == 2);
    return done("15_HistoryCache__updateMaxMinSeqNum");
}
