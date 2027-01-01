// Unit ubf7365a761, HistoryCacheSequenceIndex.lean: min / max are the least / greatest stored numbers, kept up to date;
// every stored number lies between them, both are stored, and an empty history has neither.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    SequenceNumber_t lo, hi;
    CHECK(!c.get_seq_num_bounds(&lo, &hi));
    for (int64_t v : {7, 3, 9, 5}) CHECK(c.add_change(chg(v)));
    CHECK(c.get_seq_num_bounds(&lo, &hi) && val(lo) == 3 && val(hi) == 9);
    CHECK(c.get_change(lo, nullptr) && c.get_change(hi, nullptr));
    for (const CacheChange_t& x : c.changes) CHECK(val(lo) <= val(x.sequenceNumber) && val(x.sequenceNumber) <= val(hi));
    CHECK(c.remove_change(sn(9)));
    CHECK(val(c.get_seq_num_max()) == 7 && val(c.get_seq_num_min()) == 3);  // fields updated after removal
    CHECK(c.get_seq_num_bounds(&lo, &hi) && val(lo) == 3 && val(hi) == 7);
    CHECK(c.remove_change(sn(3)) && c.remove_change(sn(5)) && c.remove_change(sn(7)));
    CHECK(!c.get_seq_num_bounds(&lo, &hi));
    return done("Q4 bounds");
}
