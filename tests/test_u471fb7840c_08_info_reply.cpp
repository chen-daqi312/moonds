// u471fb7840c · definition 8/36: INFO_REPLY (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // INFO_REPLY is the RTPS 2.x submessage id 0x0f: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(INFO_REPLY) == 0x0f);
    CHECK(sizeof(octet(INFO_REPLY)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x0f), &k) && k == INFO_REPLY);
    CHECK(submessageIdOf("INFO_REPLY") == 0x0f);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == INFO_REPLY);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
