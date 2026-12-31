#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    SubmsgGap_t g; CHECK(g.SubmessageHeader.submessageId == GAP); CHECK(g.headerFlags() == 1);
    g.endiannessFlag = false; CHECK(g.headerFlags() == 0); CHECK(SubmsgGap_t::kNumFlags == 1);
    DONE();
}
