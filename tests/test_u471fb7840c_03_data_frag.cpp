// u471fb7840c · definition 3/36: DATA_FRAG (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // DATA_FRAG is the RTPS 2.x submessage id 0x16: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(DATA_FRAG) == 0x16);
    CHECK(sizeof(octet(DATA_FRAG)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x16), &k) && k == DATA_FRAG);
    CHECK(submessageIdOf("DATA_FRAG") == 0x16);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == DATA_FRAG);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
