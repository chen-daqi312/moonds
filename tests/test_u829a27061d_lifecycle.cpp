// unit u829a27061d — HistoryCache::HistoryCache and HistoryCache::~HistoryCache.
#include "check.hpp"
#include "moonds/rtps/HistoryCache.hpp"
using namespace moonds::rtps;

static int g_derived_dtors = 0;
struct Derived : HistoryCache {
    Derived() : HistoryCache(3) {}
    ~Derived() override { ++g_derived_dtors; }
};

int main() {
    // "capacity (pre-reserved) → cap": the vector reserves cap slots and starts empty.
    HistoryCache h(7);
    CHECK(h.changes.empty());
    CHECK(h.get_capacity() == 7);
    CHECK(h.changes.capacity() >= 7);
    // "Cache.wf: c.log.length ≤ c.cap" holds for the initial state.
    CHECK(h.changes.size() <= h.get_capacity());
    // default capacity
    HistoryCache d;
    CHECK(d.get_capacity() == HISTORYCACHE_DEFAULT_CAPACITY);
    CHECK(d.changes.empty());
    // zero capacity is a valid (always-full) cache
    HistoryCache z(0);
    CHECK(z.get_capacity() == 0 && z.changes.empty());
    // the destructor is virtual: deleting through the base runs the derived destructor.
    HistoryCache* p = new Derived();
    delete p;
    CHECK(g_derived_dtors == 1);
    DONE();
}
