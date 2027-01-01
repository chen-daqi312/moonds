// u471fb7840c · definition 32/36: main (utils/pcTests/ParticipantTest/ParticipantTest.cpp)
// u471fb7840c · ParticipantTest.cpp main's fixtures [S5][S6][S8] and the whole run.
#include "ParticipantTest.hpp"
#include "u471fb7840c_check.hpp"
using namespace moonds::pctest;
int main() {
    const auto w = testWriterParams();
    CHECK(w.historySize == 2 && w.pushMode);
    for (const auto* t : {&w.resendDataPeriod, &w.heartbeatPeriod, &w.nackResponseDelay, &w.nackSuppressionDuration})
        CHECK(t->seconds == 1 && t->fraction == 0);
    const auto l = testLocator();
    CHECK(l.kind == 1 && l.port == 2222 && l.address.size() == 16);
    for (int i = 0; i < 12; ++i) CHECK(l.address[i] == 0);
    CHECK(l.address[12] == 192 && l.address[13] == 168 && l.address[14] == 1 && l.address[15] == 74);
    CHECK(runParticipantTest(nullptr) == 0);  // [S8] checked inside: one shared listen thread
    U471F_DONE();
}
