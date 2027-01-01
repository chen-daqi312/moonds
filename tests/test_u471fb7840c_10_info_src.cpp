// u471fb7840c · definition 10/36: INFO_SRC (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // INFO_SRC is the RTPS 2.x submessage id 0x0c: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(INFO_SRC) == 0x0c);
    CHECK(sizeof(octet(INFO_SRC)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x0c), &k) && k == INFO_SRC);
    CHECK(submessageIdOf("INFO_SRC") == 0x0c);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == INFO_SRC);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
