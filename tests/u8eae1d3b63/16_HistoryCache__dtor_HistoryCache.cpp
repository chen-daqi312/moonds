// Row: HistoryCache::~HistoryCache (destructor). Virtual, releases the stored changes, leaves the owning writer alone
// (owner_stable: the history never changes the writer it belongs to).
#include "u8eae1d3b63/common.hpp"
using namespace ub;

namespace {
int g_destroyed = 0;
struct Tracked : HistoryCache {
    explicit Tracked(std::size_t n, RTPSWriter* w = nullptr) : HistoryCache(n, w) {}
    ~Tracked() override { ++g_destroyed; }
};
}  // namespace

int main() {
    HistoryCache* h = new Tracked(4);
    h->add_change(chg(1));
    delete h;                       // through the base pointer: the derived destructor runs
    CHECK(g_destroyed == 1);
    // destroying a history does not touch the writer that owned it
    RTPSWriter w(guid(1, 0x03), NO_KEY, BEST_EFFORT, STATELESS, LocatorList_t(), LocatorList_t(), true, 2);
    { HistoryCache owned(2, &w); owned.add_change(chg(1)); }
    CHECK(w.stateKind == STATELESS && w.writer_cache.changes.empty());
    { Tracked t(2, &w); }
    CHECK(g_destroyed == 2);
    return done("16_HistoryCache__dtor_HistoryCache");
}
