#include "u9281ff1ed4_check.hpp"
using namespace u9281;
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
    U9281_DONE();
}
