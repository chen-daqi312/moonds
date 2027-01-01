// u471fb7840c · definition 19/36: SubmsgGap_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    SubmsgGap_t g;
    CHECK(g.SubmessageHeader.submessageId == GAP);
    CHECK(g.headerFlags() == BIT(0));
    g.endiannessFlag = false;
    CHECK(g.headerFlags() == 0);                      // Gap has no other flag
    CHECK(SubmsgGap_t::kNumFlags == 1);
    U471F_DONE();
}
