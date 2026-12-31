#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    SubmsgData_t d;
    CHECK(d.SubmessageHeader.submessageId == DATA);
    d.inlineQosFlag = true; d.dataFlag = true; d.keyFlag = true;
    CHECK(d.headerFlags() == (BIT(0) | BIT(1) | BIT(2) | BIT(3)));  // bits 4..7 cleared
    CHECK(SubmsgData_t::kNumFlags == 4);
    CHECK(RTPSMESSAGE_OCTETSTOINLINEQOS_DATASUBMSG == 16);
    U9281_DONE();
}
