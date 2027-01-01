// Unit ubf7365a761, MessageReceiverInterpreterState.lean: a valid header sets source version, vendor and GUID prefix.
#include "u8eae1d3b63/common.hpp"
using namespace ub;
static bool isUnknown(const GuidPrefix_t& p) { return p == GUIDPREFIX_UNKNOWN; }
int main() {
    MessageReceiver r;
    CHECK(feed(r, cat(header(40, 2, 1, 1, 2), user(SUBMSG_DATA))));
    CHECK(r.getSourceVersion().major == 2 && r.getSourceVersion().minor == 1);
    CHECK(r.getSourceVendorId().v[0] == 1 && r.getSourceVendorId().v[1] == 2);
    for (int i = 0; i < 12; ++i) CHECK(r.getSourceGuidPrefix().value[i] == octet(40 + i));
    CHECK(r.deliveries().size() == 1u);
    const ReceiverState& s = r.deliveries()[0].state;
    CHECK(s.sourceVersion.major == 2 && s.sourceVersion.minor == 1);
    CHECK(s.sourceVendorId.v[0] == 1 && s.sourceVendorId.v[1] == 2);
    CHECK(s.sourceGuidPrefix.value[0] == 40 && s.sourceGuidPrefix.value[11] == 51);
    return done("M3 header sets source");
}
