// ua53376377d · ParticipantTestChecks [S1]: the protocol-version check passes exactly when the version is 2.1.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
int main() {
    for (unsigned maj = 0; maj < 4; ++maj)
        for (unsigned min = 0; min < 4; ++min) {
            rtps::ProtocolVersion_t v;
            v.major = static_cast<rtps::octet>(maj);
            v.minor = static_cast<rtps::octet>(min);
            CHECK(versionOk(v) == (maj == 2 && min == 1));   // versionOk_iff
        }
    rtps::Participant p(pfx());
    CHECK(versionOk(p.protocolVersion));                       // a fresh participant speaks 2.1
    DONE();
}
