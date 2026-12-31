#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    // Submessage header: id, flags, 16-bit length; 4 octets; flag i is BIT(i).
    SubmessageHeader_t sh;
    CHECK(sh.flagsOctet() == 0);
    sh.flags[0] = true; sh.flags[2] = true; sh.flags[7] = true;
    CHECK(sh.flagsOctet() == (BIT(0) | BIT(2) | BIT(7)));
    CHECK(RTPSMESSAGE_SUBMESSAGEHEADER_SIZE == 4);
    CHECK(submessageHeaderWireOffset(SubmessageHeaderField::flags) == 1);
    CHECK(submessageHeaderWireOffset(SubmessageHeaderField::submessageLength) == 2);
    U9281_DONE();
}
