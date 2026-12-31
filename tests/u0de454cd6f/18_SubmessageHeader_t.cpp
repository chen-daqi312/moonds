#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    SubmessageHeader_t s; CHECK(s.submessageLength == 0 && s.flagsOctet() == 0);
    s.flags[0] = true; s.flags[2] = true; s.flags[7] = true; CHECK(s.flagsOctet() == 0x85);
    DONE();
}
