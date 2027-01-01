// Row: HistoryCache::get_seq_num_max. Theorems: get_seq_num_max_after_add, le_maxSN_start, mem_le_maxSN
// (HistoryCache.lean); le_maxOpt, maxOpt_mem, maxOpt_none_iff (HistoryCacheSequenceIndex.lean).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    HistoryCache c(8);
    // get_seq_num_max_after_add: the stored field after an accepted add
    CHECK(c.add_change(chg(4)) && val(c.get_seq_num_max()) == 4);
    for (int v : {9, 2, 7}) c.add_change(chg(v));
    // after removal the maximum is recomputed over the stored numbers
    CHECK(c.remove_change(sn(7)));
    SequenceNumber_t lo, hi;
    CHECK(c.get_seq_num_bounds(&lo, &hi));
    // le_maxSN_start / mem_le_maxSN / le_maxOpt: every stored number is at most the maximum
    for (const CacheChange_t& x : c.changes) CHECK(val(x.sequenceNumber) <= val(hi));
    CHECK(val(c.get_seq_num_max()) == 9 && val(hi) == 9);
    // maxOpt_mem: the maximum is itself stored, hence retrievable
    CHECK(c.get_change(hi, nullptr));
    // maxOpt_none_iff: no maximum exactly when nothing is stored
    HistoryCache e(2);
    CHECK(!e.get_seq_num_bounds(nullptr, &hi));
    e.add_change(chg(1));
    CHECK(e.get_seq_num_bounds(nullptr, &hi) && val(hi) == 1);
    e.remove_change(sn(1));
    CHECK(!e.get_seq_num_bounds(nullptr, &hi));
    return done("12_HistoryCache__get_seq_num_max");
}
