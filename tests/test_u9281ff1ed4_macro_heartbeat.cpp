#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    // HEARTBEAT is the RTPS 2.x submessage id 0x07: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(HEARTBEAT) == 0x07);
    CHECK(sizeof(octet(HEARTBEAT)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x07), &k) && k == HEARTBEAT);
    CHECK(submessageIdOf("HEARTBEAT") == 0x07);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == HEARTBEAT);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U9281_DONE();
}
