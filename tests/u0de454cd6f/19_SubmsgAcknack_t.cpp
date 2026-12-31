#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    SubmsgAcknack_t a; CHECK(a.SubmessageHeader.submessageId == ACKNACK); CHECK(a.headerFlags() == 1);
    a.finalFlag = true; CHECK(a.headerFlags() == 3); CHECK(SubmsgAcknack_t::kNumFlags == 2);
    DONE();
}
