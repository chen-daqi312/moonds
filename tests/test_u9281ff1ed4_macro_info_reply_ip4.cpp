#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    // INFO_REPLY_IP4 is the RTPS 2.x submessage id 0x0d: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(INFO_REPLY_IP4) == 0x0d);
    CHECK(sizeof(octet(INFO_REPLY_IP4)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x0d), &k) && k == INFO_REPLY_IP4);
    CHECK(submessageIdOf("INFO_REPLY_IP4") == 0x0d);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == INFO_REPLY_IP4);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U9281_DONE();
}
