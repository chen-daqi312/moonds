// u471fb7840c · definition 18/36: SubmsgData_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    SubmsgData_t d;
    CHECK(d.SubmessageHeader.submessageId == DATA);
    d.inlineQosFlag = true; d.dataFlag = true; d.keyFlag = true;
    CHECK(d.headerFlags() == (BIT(0) | BIT(1) | BIT(2) | BIT(3)));  // bits 4..7 cleared
    CHECK(SubmsgData_t::kNumFlags == 4);
    CHECK(RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG == 16);
    U471F_DONE();
}
