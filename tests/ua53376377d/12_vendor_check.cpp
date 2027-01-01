// ua53376377d · ParticipantTestChecks [S2]: the vendor-id check passes exactly when both bytes are 0x2A.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
int main() {
    const unsigned bytes[] = {0x00, 0x01, 0x29, 0x2A, 0x2B, 0xFF};
    for (unsigned a : bytes)
        for (unsigned b : bytes) {
            rtps::VendorId_t v;
            v.v = {{static_cast<rtps::octet>(a), static_cast<rtps::octet>(b)}};
            CHECK(vendorOk(v) == (a == 0x2A && b == 0x2A));    // vendorOk_iff
        }
    rtps::Participant p(pfx());
    CHECK(vendorOk(p.vendorId));
    DONE();
}
