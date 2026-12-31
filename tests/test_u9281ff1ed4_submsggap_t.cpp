#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    SubmsgGap_t g;
    CHECK(g.SubmessageHeader.submessageId == GAP);
    CHECK(g.headerFlags() == BIT(0));
    g.endiannessFlag = false;
    CHECK(g.headerFlags() == 0);                      // Gap has no other flag
    CHECK(SubmsgGap_t::kNumFlags == 1);
    U9281_DONE();
}
