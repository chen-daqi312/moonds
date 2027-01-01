// Row: StatelessWriter.cpp StatelessWriter::unsent_changes_reset. [S8] refills every queue with the whole cache and
// flushes, so every locator receives every cached change.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->reader_locator_add(loc(1), false); w->reader_locator_add(loc(2), false);
    w->reader_locators[0].unsent_changes = {chgp(50)};                 // stale queue content is replaced
    w->writer_cache.changes = {chgp(7), chgp(8), chgp(9)};
    w->unsent_changes_reset();
    CHECK(s.size() == 6);
    for (size_t i = 0; i < 6; ++i) CHECK(s[i].port == (i < 3 ? 1u : 2u) && decodeData(s[i].buf).seq == int64_t(7 + i % 3));
    for (const ReaderLocator& r : w->reader_locators) CHECK(r.unsent_changes.empty());
    CHECK(w->writer_cache.changes.size() == 3);                       // the cache itself is kept
    delete w;
    return done("27_StatelessWriter__unsent_changes_reset");
}
