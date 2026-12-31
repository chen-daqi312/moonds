#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    SubmsgData_t d; CHECK(d.SubmessageHeader.submessageId == DATA); CHECK(d.headerFlags() == 1);
    d.inlineQosFlag = d.dataFlag = d.keyFlag = true; CHECK(d.headerFlags() == 15); CHECK(SubmsgData_t::kNumFlags == 4);
    DONE();
}
