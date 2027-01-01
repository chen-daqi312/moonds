// ua53376377d · ParticipantTestChecks [S6]: the shared locator is UDPv4 (kind 1), port 2222, address
// 192.168.1.74 in the last four of the 16 address bytes, the first twelve zero.
#include "ParticipantTest.hpp"
#include "check.hpp"
using namespace moonds;
using namespace moonds::pctest;
inline rtps::GuidPrefix_t pfx() { rtps::GuidPrefix_t g; for (unsigned i = 0; i < 12; ++i) g.value[i] = static_cast<rtps::octet>(i + 1); return g; }
int main() {
    const rtps::Locator_t l = testLocator();
    CHECK(l.kind == rtps::LOCATOR_KIND_UDPv4 && l.kind == 1);
    CHECK(l.port == 2222);
    CHECK(l.address.size() == 16);
    for (unsigned i = 0; i < 12; ++i) CHECK(l.address[i] == 0);
    CHECK(l.address[12] == 192 && l.address[13] == 168 && l.address[14] == 1 && l.address[15] == 74);
    DONE();
}
