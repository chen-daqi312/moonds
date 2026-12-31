#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    Header_t h; CHECK(h.version.major == 2 && h.version.minor == 1);
    CHECK(h.vendorId.v[0] == 0 && h.vendorId.v[1] == 0); CHECK(sizeof(h.guidPrefix.value) == 12);
    Header_t g; CHECK(h == g); g.guidPrefix.value[3] = 9; CHECK(h != g);
    DONE();
}
