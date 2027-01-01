// Unit ubf7365a761, HistoryCache.lean: remove_change(change) delegates to remove_change(sn), which erases the first
// change with that number, recomputes min/max and returns true; false if there is none.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    for (int64_t v : {1, 2, 3}) CHECK(c.add_change(chg(v)));
    CHECK(c.remove_change(chg(2)));
    CHECK(c.changes.size() == 2u && !c.get_change(sn(2), nullptr));
    CHECK(val(c.get_seq_num_min()) == 1 && val(c.get_seq_num_max()) == 3);
    CHECK(!c.remove_change(sn(9)));
    CHECK(c.changes.size() == 2u);
    CHECK(c.remove_change(sn(3)));
    CHECK(val(c.get_seq_num_min()) == 1 && val(c.get_seq_num_max()) == 1);
    // first match only
    c.changes.push_back(chg(7)); c.changes.back().data = {1};
    c.changes.push_back(chg(7)); c.changes.back().data = {2};
    CHECK(c.remove_change(sn(7)));
    CacheChange_t out;
    CHECK(c.get_change(sn(7), &out) && out.data == std::vector<octet>{2});
    return done("H3 remove_change");
}
