#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(HEARTBEAT_FRAG == SUBMSG_HEARTBEAT_FRAG); CHECK(static_cast<int>(HEARTBEAT_FRAG) == 0x13);
    DONE();
}
