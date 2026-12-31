#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(HEARTBEAT == SUBMSG_HEARTBEAT); CHECK(static_cast<int>(HEARTBEAT) == 0x07);
    DONE();
}
