// Unit ubf7365a761, HistoryCacheSequenceIndex.lean: get_change(seq) succeeds exactly when a change with that
// number is stored, and then yields that change.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    for (int64_t v : {10, 20, 30}) { CacheChange_t x = chg(v); x.data = {octet(v)}; CHECK(c.add_change(x)); }
    for (int64_t v = 0; v <= 40; ++v) {
        CacheChange_t out;
        bool stored = v == 10 || v == 20 || v == 30;
        CHECK(c.get_change(sn(v), &out) == stored);
        if (stored) CHECK(val(out.sequenceNumber) == v && out.data == std::vector<octet>{octet(v)});
    }
    return done("Q1 get_change iff stored");
}
