// Row: HistoryCache.cpp HistoryCache::get_seq_num_min. Returns the stored minSeqNum field.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(4);
    CHECK(val(h.get_seq_num_min()) == 0);
    h.add_change(chg(8)); h.add_change(chg(3)); h.add_change(chg(5));
    CHECK(val(h.get_seq_num_min()) == 0);                             // add_change does not touch min
    h.remove_change(sn(5));                                            // removal recomputes
    CHECK(val(h.get_seq_num_min()) == 3);
    SequenceNumber_t lo; CHECK(h.get_seq_num_bounds(&lo, nullptr) && val(lo) == 3);
    return done("10_HistoryCache__get_seq_num_min");
}
