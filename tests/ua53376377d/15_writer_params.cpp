// ua53376377d · ParticipantTestChecks [S5]: writer parameters are history size 2, push mode on, and all
// four periods 1 s with fraction 0.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
static bool oneSec(const rtps::Time_t& t) { return t.seconds == 1 && t.fraction == 0; }
int main() {
    const rtps::WriterParams w = testWriterParams();
    CHECK(w.historySize == 2);
    CHECK(w.pushMode == true);
    CHECK(oneSec(w.resendDataPeriod));
    CHECK(oneSec(w.heartbeatPeriod));
    CHECK(oneSec(w.nackResponseDelay));
    CHECK(oneSec(w.nackSuppressionDuration));
    DONE();
}
