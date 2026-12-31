#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    SubmsgHeartbeat_t h;
    CHECK(h.SubmessageHeader.submessageId == HEARTBEAT);
    h.finalFlag = true; h.livelinessFlag = true;
    CHECK(h.headerFlags() == (BIT(0) | BIT(1) | BIT(2)));
    CHECK(SubmsgHeartbeat_t::kNumFlags == 3);
    CHECK(RTPSMESSAGE_HEARTBEAT_BODY_SIZE == 28);
    U9281_DONE();
}
