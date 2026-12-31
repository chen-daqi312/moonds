#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(NACK_FRAG == SUBMSG_NACK_FRAG); CHECK(static_cast<int>(NACK_FRAG) == 0x12);
    DONE();
}
