// Row: HistoryCache::remove_change (both overloads). Theorems: removeFirst_empty, removeFirst_head,
// removeFirst_length, removeFirst_absent, removeChangeObj_delegates (HistoryCache.lean); removeSeq_ok_iff,
// removeSeq_then_get, removeSeq_keeps, removeSeq_sub, removeChange_eq (HistoryCacheSequenceIndex.lean).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

int main() {
    // removeFirst_empty: removing from an empty cache fails
    HistoryCache e(2);
    CHECK(!e.remove_change(sn(1)) && !e.remove_change(chg(1)));
    // removeFirst_head: if the head matches exactly the head is dropped
    HistoryCache c(6);
    for (int v : {1, 2, 3, 4}) c.add_change(chg(v));
    CHECK(c.remove_change(sn(1)) && c.changes.size() == 3 && val(c.changes[0].sequenceNumber) == 2);
    // removeFirst_length / removeSeq_ok_iff: a successful removal shrinks the list by exactly one
    std::size_t n = c.changes.size();
    CHECK(c.remove_change(sn(3)) && c.changes.size() == n - 1);
    // removeSeq_then_get: afterwards no change with that number is found
    CHECK(!c.get_change(sn(3), nullptr));
    // removeSeq_keeps / removeSeq_sub: every other change stays, nothing new appears
    CHECK(c.get_change(sn(2), nullptr) && c.get_change(sn(4), nullptr) && c.changes.size() == 2);
    // removeFirst_absent / removeSeq_ok_iff: an absent number reports failure and changes nothing
    CHECK(!c.remove_change(sn(3)) && !c.remove_change(sn(99)) && c.changes.size() == 2);
    // removeChangeObj_delegates / removeChange_eq: remove_change(change) is remove_change(change.sequenceNumber)
    HistoryCache a(4), b(4);
    for (int v : {5, 6, 7}) { a.add_change(chg(v)); b.add_change(chg(v)); }
    CacheChange_t probe = chg(6); probe.data = {42};          // payload is irrelevant to the lookup
    CHECK(a.remove_change(probe) == b.remove_change(sn(6)));
    CHECK(a.changes.size() == b.changes.size() && !a.get_change(sn(6), nullptr));
    CHECK(a.remove_change(chg(6)) == b.remove_change(sn(6)));  // both fail the second time
    // min/max are recomputed after an erase (updateMaxMinSeqNum is called only after erase)
    CHECK(val(a.get_seq_num_min()) == 5 && val(a.get_seq_num_max()) == 7);
    return done("14_HistoryCache__remove_change");
}
