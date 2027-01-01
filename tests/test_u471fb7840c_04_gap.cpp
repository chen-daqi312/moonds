// u471fb7840c · definition 4/36: GAP (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // GAP is the RTPS 2.x submessage id 0x08: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(GAP) == 0x08);
    CHECK(sizeof(octet(GAP)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x08), &k) && k == GAP);
    CHECK(submessageIdOf("GAP") == 0x08);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == GAP);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
