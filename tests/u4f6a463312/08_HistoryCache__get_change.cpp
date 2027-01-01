// Row: HistoryCache.cpp HistoryCache::get_change. Scans in order, copies the first match; false when none.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(4);
    CacheChange_t a = chg(2); a.data = {1};
    h.changes = {chg(1), a, chg(3)};
    CacheChange_t b = chg(2); b.data = {2};
    h.changes.push_back(b);                                           // a later entry with the same number
    CacheChange_t out; CHECK(h.get_change(sn(2), &out) && out.data == Bytes{1});   // the first one wins
    CacheChange_t keep = chg(77); keep.data = {5};
    CHECK(!h.get_change(sn(42), &keep));
    CHECK(val(keep.sequenceNumber) == 77 && keep.data == Bytes{5});   // untouched on a miss
    return done("08_HistoryCache__get_change");
}
