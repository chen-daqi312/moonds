#include "u9281ff1ed4_check.hpp"
using namespace u9281;
int main() {
    // Default header: protocol version 2.1, unknown vendor 0.0, prefix unset; 20 octets on the wire.
    Header_t h;
    CHECK(h.version.major == 2 && h.version.minor == 1);
    CHECK(h.vendorId.v[0] == 0 && h.vendorId.v[1] == 0);
    CHECK(!h.hasGuidPrefix());
    h.guidPrefix = prefix();
    CHECK(h.hasGuidPrefix());
    CHECK(RTPSMESSAGE_HEADER_SIZE == 20);
    U9281_DONE();
}
