#include "check.hpp"
#include "moonds/rtps/CDRMessage.hpp"
using namespace moonds::rtps;
int main() {
    CHECK(PAD == SUBMSG_PAD); CHECK(static_cast<int>(PAD) == 0x01);
    DONE();
}
