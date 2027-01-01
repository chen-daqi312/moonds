// u471fb7840c · definition 13/36: PAD (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // PAD is the RTPS 2.x submessage id 0x01: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(PAD) == 0x01);
    CHECK(sizeof(octet(PAD)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x01), &k) && k == PAD);
    CHECK(submessageIdOf("PAD") == 0x01);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == PAD);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
