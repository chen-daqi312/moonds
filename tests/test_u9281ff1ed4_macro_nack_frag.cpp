#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    // NACK_FRAG is the RTPS 2.x submessage id 0x12: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(NACK_FRAG) == 0x12);
    CHECK(sizeof(octet(NACK_FRAG)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x12), &k) && k == NACK_FRAG);
    CHECK(submessageIdOf("NACK_FRAG") == 0x12);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == NACK_FRAG);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U9281_DONE();
}
