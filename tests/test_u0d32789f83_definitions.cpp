// Unit u0d32789f83: one test per port definition of HistoryCache, ReaderLocator and StatelessWriter.
#include "uf25acd142f_harness.hpp"

// HistoryCache (type): a bounded log with a capacity, no owning writer by default.
UTEST(u0d3_history_cache_type) {
    HistoryCache c(3);
    CHECK(c.get_capacity() == 3);
    CHECK(c.changes.empty());
    CHECK(c.rtpswriter == nullptr);
}

// HistoryCache (type): a bounded log with a capacity, no owning writer by default.
UTEST(u0d3_history_cache_type) {
    HistoryCache c(3);
    CHECK(c.get_capacity() == 3);
    CHECK(c.changes.empty());
    CHECK(c.rtpswriter == nullptr);
}
