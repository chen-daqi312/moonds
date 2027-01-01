// Row: HistoryCache.cpp HistoryCache::add_change.
// size == capacity -> false, cache unchanged; otherwise append, maxSeqNum := sn, STATELESS writer notified;
// a duplicate sequence number is refused.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(2);
    CHECK(h.add_change(chg(4)) && val(h.get_seq_num_max()) == 4);
    CHECK(h.add_change(chg(1)) && val(h.get_seq_num_max()) == 1);     // max is set to the new change, not recomputed
    CHECK(h.changes.size() == 2 && val(h.changes.back().sequenceNumber) == 1);
    CHECK(!h.add_change(chg(9)));                                       // full
    CHECK(h.changes.size() == 2 && val(h.get_seq_num_max()) == 1);
    HistoryCache u(4); CHECK(u.add_change(chg(3)) && !u.add_change(chg(3)) && u.changes.size() == 1);
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false); w->reader_locator_add(loc(2), false);
    CHECK(w->writer_cache.add_change(chgp(6)));
    CHECK(s.size() == 2 && decodeData(s[0].buf).seq == 6 && decodeData(s[1].buf).seq == 6);   // unsent_change_add(sn)
    delete w;
    return done("07_HistoryCache__add_change");
}
