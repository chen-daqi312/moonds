// Unit ubf7365a761, HistoryCacheSequenceIndex.lean: a stored change is found by its number afterwards; moonds
// refuses a change whose number is already present, so sequence numbers stay unique.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    CacheChange_t a = chg(7); a.data = {1};
    CHECK(c.add_change(a));
    CacheChange_t out;
    CHECK(c.get_change(sn(7), &out) && out.data == std::vector<octet>{1});
    CacheChange_t dup = chg(7); dup.data = {2};
    CHECK(!c.add_change(dup));
    CHECK(c.changes.size() == 1u);
    CHECK(c.get_change(sn(7), &out) && out.data == std::vector<octet>{1});
    return done("Q2 add / no duplicate");
}
