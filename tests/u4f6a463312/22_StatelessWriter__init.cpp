// Row: StatelessWriter.cpp StatelessWriter::init. [S1] copies push mode, the four timing parameters and both locator
// lists, sets the last sequence number to 0, marks the writer STATELESS, and starts with an empty cache.
#include "u4f6a463312/common.hpp"
using namespace uf;
int main() {
    std::vector<Sent> s; StatelessWriter* w = makeWriter(4, s);
    w->lastChangeSequenceNumber = sn(33);
    w->stateKind = STATEFUL;
    WriterParams p;
    p.pushMode = false; p.historySize = 9;
    p.heartbeatPeriod = {1, 2}; p.nackResponseDelay = {3, 4}; p.nackSuppressionDuration = {5, 6}; p.resendDataPeriod = {7, 8};
    p.unicastLocatorList = {loc(10), loc(11)}; p.multicastLocatorList = {loc(12)};
    w->init(p);
    CHECK(!w->pushMode);
    CHECK(w->heartbeatPeriod.seconds == 1 && w->heartbeatPeriod.fraction == 2);
    CHECK(w->nackResponseDelay.seconds == 3 && w->nackSuppressionDuration.seconds == 5 && w->resendDataPeriod.fraction == 8);
    CHECK(w->unicastLocatorList.size() == 2 && w->unicastLocatorList[1].port == 11);
    CHECK(w->multicastLocatorList.size() == 1 && w->multicastLocatorList[0].port == 12);
    CHECK(val(w->lastChangeSequenceNumber) == 0 && w->stateKind == STATELESS);
    CHECK(w->writer_cache.changes.empty() && w->writer_cache.get_capacity() == 9);
    delete w;
    return done("22_StatelessWriter__init");
}
