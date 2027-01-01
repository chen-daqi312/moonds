// Row: HistoryCache.cpp HistoryCache::updateMaxMinSeqNum. Starts from changes[0], takes min / max over all.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(6);
    h.changes = {chg(5), chg(9), chg(-2), chg(0x100000000LL)};
    h.updateMaxMinSeqNum();
    CHECK(val(h.get_seq_num_min()) == -2 && val(h.get_seq_num_max()) == 0x100000000LL);
    h.changes = {chg(6)};
    h.updateMaxMinSeqNum();
    CHECK(val(h.get_seq_num_min()) == 6 && val(h.get_seq_num_max()) == 6);   // from changes[0] alone
    h.changes.clear();
    h.updateMaxMinSeqNum();                                            // empty: nothing to read, fields kept
    CHECK(val(h.get_seq_num_min()) == 6 && val(h.get_seq_num_max()) == 6);
    return done("12_HistoryCache__updateMaxMinSeqNum");
}
