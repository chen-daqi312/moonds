// Unit ubf7365a761, HistoryCacheSequenceIndex.lean: the history belongs to exactly one writer (rtpswriter back-reference).
#include "u8eae1d3b63/common.hpp"
using namespace ub;
int main() {
    std::vector<Sent> o1, o2;
    StatelessWriter* a = makeWriter(4, o1);
    StatelessWriter* b = makeWriter(4, o2);
    CHECK(a->writer_cache.rtpswriter == a);
    CHECK(b->writer_cache.rtpswriter == b);
    CHECK(&a->writer_cache != &b->writer_cache);
    HistoryCache free_standing(4);
    CHECK(free_standing.rtpswriter == nullptr);
    delete a; delete b;
    return done("Q5 one writer");
}
