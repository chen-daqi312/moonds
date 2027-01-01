// Row: HistoryCache.cpp HistoryCache::remove_change. By change delegates to by-number; erases the first match,
// recomputes min/max and returns true; false and nothing changed when absent; every other change is kept.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(6);
    for (int v : {4, 1, 7, 3}) h.add_change(chg(v));
    CHECK(h.remove_change(sn(7)));
    CHECK(h.changes.size() == 3 && !h.get_change(sn(7), nullptr));
    CHECK(val(h.get_seq_num_max()) == 4 && val(h.get_seq_num_min()) == 1);
    CHECK(h.get_change(sn(4), nullptr) && h.get_change(sn(1), nullptr) && h.get_change(sn(3), nullptr));
    CHECK(h.remove_change(chg(1)));                                   // by change = by its sequence number
    CHECK(val(h.get_seq_num_min()) == 3 && h.changes.size() == 2);
    CHECK(!h.remove_change(sn(50)) && !h.remove_change(chg(50)) && h.changes.size() == 2);
    HistoryCache d(4); d.changes = {chg(2), chg(2)};
    CHECK(d.remove_change(sn(2)) && d.changes.size() == 1);           // only the first match
    return done("11_HistoryCache__remove_change");
}
