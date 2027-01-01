// Row: HistoryCache.h HistoryCache -> HistoryCache.hpp HistoryCache (type).
// HistoryCacheSequenceIndex: an ordered collection of changes indexed by sequence number, with min/max bounds,
// belonging to exactly one writer; an empty history has no bounds.
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::is_class<HistoryCache>::value, "HistoryCache is a class type");
static_assert(std::is_same<decltype(HistoryCache::changes), std::vector<CacheChange_t>>::value, "ordered change list");
static_assert(std::is_same<decltype(HistoryCache::rtpswriter), RTPSWriter*>::value, "back-reference to its writer");
int main() {
    HistoryCache h(8);
    SequenceNumber_t lo, hi;
    CHECK(!h.get_seq_num_bounds(&lo, &hi));                       // an empty history has neither bound
    CHECK(h.add_change(chg(5)) && h.add_change(chg(2)) && h.add_change(chg(9)));
    CHECK(h.changes.size() == 3 && val(h.changes[0].sequenceNumber) == 5 && val(h.changes[2].sequenceNumber) == 9);  // insertion order
    CHECK(h.get_seq_num_bounds(&lo, &hi) && val(lo) == 2 && val(hi) == 9);
    for (const CacheChange_t& c : h.changes) CHECK(val(lo) <= val(c.sequenceNumber) && val(c.sequenceNumber) <= val(hi));
    CHECK(h.get_change(lo, nullptr) && h.get_change(hi, nullptr));   // both bounds are themselves stored
    CHECK(!h.add_change(chg(2)) && h.changes.size() == 3);           // sequence numbers stay unique
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    CHECK(w->writer_cache.rtpswriter == w);                           // the history belongs to exactly one writer
    delete w;
    return done("01_HistoryCache");
}
