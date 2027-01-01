// Row: HistoryCache::HistoryCache (constructor). Theorems: getChange_empty, updateMaxMin_empty, empty_bounds,
// minOpt_none_iff, maxOpt_none_iff, add_full (a cache built at capacity 0 is full at once).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    HistoryCache c(3);
    CHECK(c.changes.empty() && c.get_capacity() == 3);
    // getChange_empty: an empty cache never yields a change
    CacheChange_t out = chg(99);
    CHECK(!c.get_change(sn(1), &out) && val(out.sequenceNumber) == 99);
    // updateMaxMin_empty: recomputation on an empty cache reads nothing and leaves the fields alone
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 0 && val(c.get_seq_num_max()) == 0);
    // empty_bounds / minOpt_none_iff / maxOpt_none_iff: an empty history has neither bound
    SequenceNumber_t lo = sn(5), hi = sn(6);
    CHECK(!c.get_seq_num_bounds(&lo, &hi) && val(lo) == 5 && val(hi) == 6);
    // the writer back-reference defaults to none and can be given
    CHECK(c.rtpswriter == nullptr);
    RTPSWriter w(guid(1, 0x03), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 2);
    HistoryCache owned(2, &w);
    CHECK(owned.rtpswriter == &w);
    // add_full: capacity 0 is full from the start
    HistoryCache zero(0);
    CHECK(!zero.add_change(chg(1)) && zero.changes.empty());
    return done("09_HistoryCache__HistoryCache");
}
