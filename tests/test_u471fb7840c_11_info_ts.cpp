// u471fb7840c · definition 11/36: INFO_TS (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // INFO_TS is the RTPS 2.x submessage id 0x09: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(INFO_TS) == 0x09);
    CHECK(sizeof(octet(INFO_TS)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x09), &k) && k == INFO_TS);
    CHECK(submessageIdOf("INFO_TS") == 0x09);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == INFO_TS);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
