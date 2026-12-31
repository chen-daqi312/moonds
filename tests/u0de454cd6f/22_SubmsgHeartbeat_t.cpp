#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    SubmsgHeartbeat_t h; CHECK(h.SubmessageHeader.submessageId == HEARTBEAT); CHECK(h.headerFlags() == 1);
    h.finalFlag = h.livelinessFlag = true; CHECK(h.headerFlags() == 7); CHECK(SubmsgHeartbeat_t::kNumFlags == 3);
    DONE();
}
