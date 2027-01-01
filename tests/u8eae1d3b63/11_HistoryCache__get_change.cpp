// Row: HistoryCache::get_change. Theorems: getChange_iff, getChange_empty (HistoryCache.lean);
// get_seq, get_mem, get_none_iff (HistoryCacheSequenceIndex.lean).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    HistoryCache c(6);
    // getChange_empty
    CHECK(!c.get_change(sn(1), nullptr));
    for (int v : {4, 8, 15}) { CacheChange_t x = chg(v); x.data = {octet(v)}; c.add_change(x); }
    // getChange_iff: succeeds exactly when a change with that sequence number is stored
    for (int64_t s = 0; s <= 16; ++s) {
        const bool stored = (s == 4 || s == 8 || s == 15);
        CHECK(c.get_change(sn(s), nullptr) == stored);
        CacheChange_t out = chg(-1);
        // get_none_iff: failure exactly when it is not stored, and the out-parameter is untouched
        CHECK(c.get_change(sn(s), &out) == stored);
        if (!stored) CHECK(val(out.sequenceNumber) == -1);
        // get_seq: the returned change carries the requested sequence number; get_mem: it is a stored change
        if (stored) {
            CHECK(val(out.sequenceNumber) == s && out.data.size() == 1 && out.data[0] == octet(s));
            bool member = false;
            for (const CacheChange_t& x : c.changes) member = member || (x.sequenceNumber == out.sequenceNumber && x.data == out.data);
            CHECK(member);
        }
    }
    // sequence numbers beyond 32 bits are looked up by both halves
    HistoryCache big(2);
    big.add_change(chg((int64_t(3) << 32) + 5));
    CHECK(big.get_change(sn((int64_t(3) << 32) + 5), nullptr) && !big.get_change(sn(5), nullptr));
    return done("11_HistoryCache__get_change");
}
