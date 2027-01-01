// u471fb7840c · definition 6/36: HEARTBEAT_FRAG (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // HEARTBEAT_FRAG is the RTPS 2.x submessage id 0x13: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(HEARTBEAT_FRAG) == 0x13);
    CHECK(sizeof(octet(HEARTBEAT_FRAG)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x13), &k) && k == HEARTBEAT_FRAG);
    CHECK(submessageIdOf("HEARTBEAT_FRAG") == 0x13);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == HEARTBEAT_FRAG);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
