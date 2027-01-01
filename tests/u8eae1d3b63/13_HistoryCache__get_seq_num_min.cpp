// Row: HistoryCache::get_seq_num_min. Theorems: get_seq_num_min, minSN_le_start, minSN_le_mem (HistoryCache.lean);
// minOpt_le, minOpt_mem, minOpt_none_iff (HistoryCacheSequenceIndex.lean).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    HistoryCache c(8);
    // get_seq_num_min: returns the stored field (unchanged by adds, refreshed by a recomputation)
    const SequenceNumber_t initial = c.get_seq_num_min();
    for (int v : {6, 3, 9}) c.add_change(chg(v));
    CHECK(c.get_seq_num_min() == initial);
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 3);
    // minSN_le_start: the minimum is at most the first change; minSN_le_mem / minOpt_le: at most every stored one
    SequenceNumber_t lo, hi;
    CHECK(c.get_seq_num_bounds(&lo, &hi));
    CHECK(val(lo) <= val(c.changes[0].sequenceNumber));
    for (const CacheChange_t& x : c.changes) CHECK(val(lo) <= val(x.sequenceNumber));
    // minOpt_mem: the minimum is itself stored
    CHECK(c.get_change(lo, nullptr));
    // removing the minimum moves it to the next least
    CHECK(c.remove_change(sn(3)) && val(c.get_seq_num_min()) == 6);
    // minOpt_none_iff: no minimum exactly when nothing is stored
    HistoryCache e(2);
    CHECK(!e.get_seq_num_bounds(&lo, nullptr));
    e.add_change(chg(8));
    CHECK(e.get_seq_num_bounds(&lo, nullptr) && val(lo) == 8);
    return done("13_HistoryCache__get_seq_num_min");
}
