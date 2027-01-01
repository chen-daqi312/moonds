// Unit ubf7365a761, HistoryCache.lean: get_change(sn, out) scans in order and copies the first change with that
// sequence number; it returns false when none matches.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    HistoryCache c(10);
    CacheChange_t a = chg(5); a.data = {1};
    CacheChange_t b = chg(5); b.data = {2};
    c.changes.push_back(chg(3));
    c.changes.push_back(a);
    c.changes.push_back(b);  // same number, later: never returned
    CacheChange_t out = chg(99); out.data = {9};
    CHECK(c.get_change(sn(5), &out));
    CHECK(val(out.sequenceNumber) == 5 && out.data == std::vector<octet>{1});
    CacheChange_t keep = chg(42); keep.data = {7};
    CHECK(!c.get_change(sn(6), &keep));
    CHECK(val(keep.sequenceNumber) == 42 && keep.data == std::vector<octet>{7});  // out untouched
    return done("H1 get_change");
}
