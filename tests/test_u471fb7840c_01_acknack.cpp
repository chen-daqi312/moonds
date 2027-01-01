// u471fb7840c · definition 1/36: ACKNACK (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // ACKNACK is the RTPS 2.x submessage id 0x06: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(ACKNACK) == 0x06);
    CHECK(sizeof(octet(ACKNACK)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x06), &k) && k == ACKNACK);
    CHECK(submessageIdOf("ACKNACK") == 0x06);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == ACKNACK);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
