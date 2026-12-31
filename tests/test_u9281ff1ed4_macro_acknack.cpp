#include "u9281ff1ed4_check.hpp"
using namespace u9281;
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
    U9281_DONE();
}
