// u471fb7840c · definition 31/36: checkParticipant (utils/pcTests/ParticipantTest/ParticipantTest.cpp)
// u471fb7840c · ParticipantTest.cpp checkParticipant [S1]-[S4]: returns hres, not a literal true.
#include "ParticipantTest.hpp"
#include "u471fb7840c_check.hpp"
using namespace moonds::pctest;
int main() {
    moonds::rtps::Participant p(u471f::prefix());
    CHECK(versionOk(p.protocolVersion) && vendorOk(p.vendorId));
    CHECK(checkParticipant(p, nullptr) == true);                     // [S4] both pass
    p.protocolVersion.minor = 0;
    CHECK(!versionOk(p.protocolVersion));                            // [S1]
    CHECK(checkParticipant(p, nullptr) == false);                    // [S3] a failure fails
    p.protocolVersion = moonds::rtps::PROTOCOLVERSION;
    p.vendorId.v[1] = 0x01;
    CHECK(!vendorOk(p.vendorId));                                    // [S2]
    CHECK(checkParticipant(p, nullptr) == false);
    p.protocolVersion.major = 1; p.protocolVersion.minor = 0; p.vendorId.v = {{0, 0}};
    CHECK(checkParticipant(p, nullptr) == false);                    // the theorem's <1,0,0,0>
    U471F_DONE();
}
