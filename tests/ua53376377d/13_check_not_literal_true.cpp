// ua53376377d · ParticipantTestChecks [S3]: the reference's checkParticipant returned true whatever the
// checks found; the port returns the accumulated result, so a wrong version or vendor fails the test.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
int main() {
    rtps::Participant p(pfx());
    p.protocolVersion.major = 1; p.protocolVersion.minor = 0;
    p.vendorId.v = {{0, 0}};                                   // the theorem's <1,0,0,0>
    CHECK(!versionOk(p.protocolVersion) && !vendorOk(p.vendorId));
    CHECK(checkParticipant(p, nullptr) == false);              // not the literal true
    DONE();
}
