// u471fb7840c · definition 17/36: SubmsgAcknack_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    SubmsgAcknack_t a;
    CHECK(a.SubmessageHeader.submessageId == ACKNACK);
    CHECK(a.headerFlags() == BIT(0));                 // endianness on, final off
    a.finalFlag = true; a.endiannessFlag = false;
    CHECK(a.headerFlags() == BIT(1));
    CHECK(SubmsgAcknack_t::kNumFlags == 2);
    U471F_DONE();
}
