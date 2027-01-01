// u471fb7840c · definition 7/36: INFO_DST (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // INFO_DST is the RTPS 2.x submessage id 0x0e: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(INFO_DST) == 0x0e);
    CHECK(sizeof(octet(INFO_DST)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x0e), &k) && k == INFO_DST);
    CHECK(submessageIdOf("INFO_DST") == 0x0e);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == INFO_DST);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
