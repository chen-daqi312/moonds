// Unit ubf7365a761, HistoryCache.lean: get_seq_num_min / get_seq_num_max return the stored fields.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    SequenceNumber_t mn0 = c.get_seq_num_min();
    CHECK(c.add_change(chg(4)));
    CHECK(val(c.get_seq_num_max()) == 4);
    CHECK(seq_eq(c.get_seq_num_min(), mn0));  // add_change only sets the max field
    CHECK(seq_eq(c.get_seq_num_min(), c.get_seq_num_min()) && seq_eq(c.get_seq_num_max(), c.get_seq_num_max()));
    c.updateMaxMinSeqNum();
    CHECK(val(c.get_seq_num_min()) == 4);
    return done("H5 get_seq_num_min/max");
}
