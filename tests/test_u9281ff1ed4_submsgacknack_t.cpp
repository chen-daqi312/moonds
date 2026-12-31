#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    SubmsgAcknack_t a;
    CHECK(a.SubmessageHeader.submessageId == ACKNACK);
    CHECK(a.headerFlags() == BIT(0));                 // endianness on, final off
    a.finalFlag = true; a.endiannessFlag = false;
    CHECK(a.headerFlags() == BIT(1));
    CHECK(SubmsgAcknack_t::kNumFlags == 2);
    U9281_DONE();
}
