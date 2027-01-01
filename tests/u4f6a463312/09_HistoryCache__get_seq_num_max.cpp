// Row: HistoryCache.cpp HistoryCache::get_seq_num_max. Returns the stored maxSeqNum field.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(4);
    CHECK(val(h.get_seq_num_max()) == 0);
    h.add_change(chg(8)); h.add_change(chg(3));
    CHECK(val(h.get_seq_num_max()) == 3);                             // the stored field (last added), as written
    h.updateMaxMinSeqNum();
    CHECK(val(h.get_seq_num_max()) == 8);
    SequenceNumber_t hi; CHECK(h.get_seq_num_bounds(nullptr, &hi) && val(hi) == 8);   // kept up to date after recompute
    CHECK(val(h.get_seq_num_max()) == val(h.get_seq_num_max()));     // a pure read
    return done("09_HistoryCache__get_seq_num_max");
}
