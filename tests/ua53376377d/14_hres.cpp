// ua53376377d · ParticipantTestChecks [S4]: the accumulated result (hres) is true exactly when both checks pass.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
int main() {
    rtps::Participant p(pfx());
    for (int vOk = 0; vOk < 2; ++vOk)
        for (int idOk = 0; idOk < 2; ++idOk) {
            p.protocolVersion = rtps::PROTOCOLVERSION;
            if (!vOk) p.protocolVersion.minor = 0;
            p.vendorId.v = {{0x2A, 0x2A}};
            if (!idOk) p.vendorId.v[0] = 0x01;
            CHECK(checkParticipant(p, nullptr) == (vOk && idOk));   // hres_iff
        }
    DONE();
}
