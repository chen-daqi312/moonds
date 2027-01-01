// Row: StatelessWriter.cpp StatelessWriter::StatelessWriter. Both constructors finish through init: STATELESS,
// empty cache owned by the writer, no reader locators.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    StatelessWriter a(guid(1, 0x03), NO_KEY, BEST_EFFORT, LocatorList_t{loc(1)}, LocatorList_t{loc(2)}, false, 6);
    CHECK(a.stateKind == STATELESS && a.writer_cache.changes.empty() && a.writer_cache.rtpswriter == &a);
    CHECK(a.writer_cache.get_capacity() == 6 && !a.pushMode && a.reader_locators.empty());
    CHECK(a.unicastLocatorList == LocatorList_t{loc(1)} && a.multicastLocatorList == LocatorList_t{loc(2)});
    WriterParams wp; wp.stateKind = STATEFUL; wp.historySize = 3;
    StatelessWriter b(guid(2, 0x03), wp);
    CHECK(b.stateKind == STATELESS && b.writer_cache.get_capacity() == 3 && b.writer_cache.rtpswriter == &b);
    return done("21_StatelessWriter__StatelessWriter");
}
