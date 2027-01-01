// Unit ubf7365a761, HistoryCacheSequenceIndex.lean: remove_change(seq) and remove_change(change) delete the change
// with that number and keep every other change.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    for (int64_t v = 1; v <= 5; ++v) CHECK(c.add_change(chg(v)));
    CHECK(c.remove_change(sn(3)));
    CHECK(c.remove_change(chg(5)));
    for (int64_t v = 1; v <= 5; ++v) CHECK(c.get_change(sn(v), nullptr) == (v != 3 && v != 5));
    CHECK(c.changes.size() == 3u);
    return done("Q3 remove keeps others");
}
