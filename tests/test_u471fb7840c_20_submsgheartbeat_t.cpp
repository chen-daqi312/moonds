// u471fb7840c · definition 20/36: SubmsgHeartbeat_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    SubmsgHeartbeat_t h;
    CHECK(h.SubmessageHeader.submessageId == HEARTBEAT);
    h.finalFlag = true; h.livelinessFlag = true;
    CHECK(h.headerFlags() == (BIT(0) | BIT(1) | BIT(2)));
    CHECK(SubmsgHeartbeat_t::kNumFlags == 3);
    CHECK(RTPSMESSAGE_HEARTBEAT_BODY_SIZE == 28);
    U471F_DONE();
}
