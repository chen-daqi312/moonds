// u471fb7840c · definition 16/36: SubmessageHeader_t (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // Submessage header: id, flags, 16-bit length; 4 octets; flag i is BIT(i).
    SubmessageHeader_t sh;
    CHECK(sh.flagsOctet() == 0);
    sh.flags[0] = true; sh.flags[2] = true; sh.flags[7] = true;
    CHECK(sh.flagsOctet() == (BIT(0) | BIT(2) | BIT(7)));
    CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4);
    CHECK(submessageHeaderWireOffset(SubmessageHeaderField::flags) == 1);
    CHECK(submessageHeaderWireOffset(SubmessageHeaderField::submessageLength) == 2);
    U471F_DONE();
}
