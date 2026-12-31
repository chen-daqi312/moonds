// Row: StatelessWriter.cpp StatelessWriter::init. init_spec: copies the params, last change sequence number 0,
// stateless, cache capacity = history size, the writer owns its cache.
#include "uaeab11ae8e/common.hpp"
using namespace ua;

int main() {
    StatelessWriter w(mkguid(), NO_KEY, BEST_EFFORT, LocatorList_t(), LocatorList_t(), false, 2);
    w.lastChangeSequenceNumber = sn(41);                                // disturb everything init must reset
    w.stateKind = STATEFUL;
    w.writer_cache.rtpswriter = nullptr;
    WriterParams p;
    p.pushMode = true;
    p.historySize = 9;
    p.heartbeatPeriod = Time_t{5, 0u};
    p.nackResponseDelay = Time_t{1, 2u};
    p.nackSuppressionDuration = Time_t{0, 7u};
    p.resendDataPeriod = Time_t{2, 3u};
    w.init(p);
    CHECK(w.pushMode);
    CHECK(w.heartbeatPeriod.seconds == 5 && w.heartbeatPeriod.fraction == 0u);
    CHECK(w.nackResponseDelay.seconds == 1 && w.nackResponseDelay.fraction == 2u);
    CHECK(w.nackSuppressionDuration.seconds == 0 && w.nackSuppressionDuration.fraction == 7u);
    CHECK(w.resendDataPeriod.seconds == 2 && w.resendDataPeriod.fraction == 3u);
    CHECK(w.writer_cache.get_capacity() == 9);
    CHECK(toInt64(w.lastChangeSequenceNumber) == 0);
    CHECK(w.stateKind == STATELESS);
    CHECK(w.writer_cache.rtpswriter == &w);
    return done("11_StatelessWriter__init");
}
