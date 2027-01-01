// Row: HistoryCache.h HistoryCache -> HistoryCache.hpp HistoryCache (type): the writer-side history.
// Theory: HistoryCache.lean `Cache` (changes, cap, minSN, maxSN); HistoryCacheSequenceIndex.lean `History`.
#include <type_traits>
#include "u8eae1d3b63/common.hpp"
using namespace ub;

static_assert(std::is_class<HistoryCache>::value, "HistoryCache is a class type");
static_assert(std::has_virtual_destructor<HistoryCache>::value, "HistoryCache is deletable through a base pointer");
static_assert(std::is_same<decltype(HistoryCache::changes), std::vector<CacheChange_t>>::value, "changes field");
static_assert(std::is_same<decltype(HistoryCache::rtpswriter), RTPSWriter*>::value, "rtpswriter back-reference");

int main() {
    // Cache.changes / Cache.cap: a fresh cache holds no change and reports the capacity it was given.
    HistoryCache c(4);
    CHECK(c.changes.empty() && c.get_capacity() == 4 && c.rtpswriter == nullptr);
    // add_keeps_cap: insertion never changes the capacity, refused or not.
    for (int i = 1; i <= 6; ++i) c.add_change(chg(i));
    CHECK(c.get_capacity() == 4 && c.changes.size() == 4);
    // The default capacity is the documented one.
    HistoryCache d;
    CHECK(d.get_capacity() == HISTORYCACHE_DEFAULT_CAPACITY);
    // The changes are kept in insertion order (History.changes : List Change).
    for (int i = 0; i < 4; ++i) CHECK(val(c.changes[i].sequenceNumber) == i + 1);
    return done("01_HistoryCache");
}
