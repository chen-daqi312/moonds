#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    SubmsgInfoTS_t t; CHECK(t.SubmessageHeader.submessageId == INFO_TS);
    CHECK(t.timestamp.seconds == 0 && t.timestamp.fraction == 0); CHECK(SubmsgInfoTS_t::kNumFlags == 0);
    DONE();
}
