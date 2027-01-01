// u471fb7840c · definition 2/36: DATA (include/eprosimartps/common/rtps_messages.h)
#include "u471fb7840c_check.hpp"
using namespace u471f;
int main() {
    // DATA is the RTPS 2.x submessage id 0x15: one octet, a known kind, found by name in the id table.
    CHECK(static_cast<int>(DATA) == 0x15);
    CHECK(sizeof(octet(DATA)) == 1);
    SubmessageKind k = SUBMSG_PAD;
    CHECK(submessageKindFromCode(static_cast<octet>(0x15), &k) && k == DATA);
    CHECK(submessageIdOf("DATA") == 0x15);
    int same = 0;
    for (SubmessageKind x : kAllSubmessageKinds) same += (x == DATA);
    CHECK(same == 1);  // pairwise distinct from the other twelve ids
    U471F_DONE();
}
