// Row: HistoryCache.cpp HistoryCache::HistoryCache. An empty, bounded history with the given capacity and writer.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    HistoryCache h(3);
    CHECK(h.changes.empty() && h.get_capacity() == 3 && h.rtpswriter == nullptr);
    CHECK(h.changes.capacity() >= 3);                                  // pre-reserved
    HistoryCache d;
    CHECK(d.get_capacity() == HISTORYCACHE_DEFAULT_CAPACITY && d.changes.empty());
    WriterParams wp; RTPSWriter wr(guid(3, 0x03), wp);
    HistoryCache owned(2, &wr);
    CHECK(owned.rtpswriter == &wr);
    return done("06_HistoryCache__HistoryCache");
}
