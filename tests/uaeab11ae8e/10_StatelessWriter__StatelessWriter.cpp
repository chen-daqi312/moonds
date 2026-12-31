// Row: StatelessWriter.cpp StatelessWriter::StatelessWriter. Both constructors finish through init, so every
// stateless writer satisfies init_spec; the params form is stateless whatever params.stateKind says.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    StatelessWriter a(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), true, 6);
    CHECK(a.guid == mkguid() && a.pushMode);
    CHECK(a.stateKind == STATELESS && toInt64(a.lastChangeSequenceNumber) == 0);
    CHECK(a.writer_cache.get_capacity() == 6 && a.writer_cache.rtpswriter == &a);
    CHECK(a.reader_locators.empty());

    WriterParams p;
    p.stateKind = STATEFUL;                                             // must be overridden
    p.pushMode = false;
    p.historySize = 3;
    p.heartbeatPeriod = Time_t{4, 0u};
    StatelessWriter b(mkguid(), p);
    CHECK(b.stateKind == STATELESS);
    CHECK(!b.pushMode && b.writer_cache.get_capacity() == 3 && b.heartbeatPeriod.seconds == 4);
    CHECK(b.writer_cache.rtpswriter == &b && b.reader_locators.empty());
    return done("10_StatelessWriter__StatelessWriter");
}
