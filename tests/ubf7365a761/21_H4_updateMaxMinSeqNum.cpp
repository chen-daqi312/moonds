// Unit ubf7365a761, HistoryCache.lean: updateMaxMinSeqNum starts from changes[0] and takes min / max
// (the reference is undefined on an empty cache; moonds leaves the fields as they are).
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    for (int64_t v : {5, 2, 9, 4}) c.changes.push_back(chg(v));
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 2 && val(c.get_seq_num_max()) == 9);
    c.changes.clear();
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 2 && val(c.get_seq_num_max()) == 9);
    c.changes.push_back(chg((int64_t(1) << 32) + 3));  // high word counts
    c.changes.push_back(chg(8));
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 8 && val(c.get_seq_num_max()) == (int64_t(1) << 32) + 3);
    return done("H4 updateMaxMinSeqNum");
}
