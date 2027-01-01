// Row: HistoryCache.cpp HistoryCache::~HistoryCache. Destroying a history releases its changes; the writer survives.
#include <memory>
#include <type_traits>
#include "u4f6a463312/common.hpp"
using namespace uf;
static_assert(std::has_virtual_destructor<HistoryCache>::value, "virtual destructor");
int main() {
    WriterParams wp; RTPSWriter wr(guid(4, 0x03), wp);
    std::unique_ptr<HistoryCache> h(new HistoryCache(4, &wr));
    CacheChange_t c = chg(1); c.data.assign(1024, 7);
    h->add_change(c);
    h.reset();
    CHECK(h == nullptr && wr.guid == guid(4, 0x03));
    return done("13_HistoryCache__dtor_HistoryCache");
}
